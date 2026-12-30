import EntryGame.Moments34

/-! Simulated moment functions: the integral over `ν` in the inequality moments is replaced by the average over
`R` draws `ζ₁, ..., ζ_R` with the distribution of `ν`, drawn independently of the data. The augmented
observation is `(W, ζ)`, with distribution `Fw ⊗ κ^R`. The simulated moment functions are measurable and
bounded by 2, their means equal those of the moment functions with the exact integral, and therefore the
coverage results of the one-step and the two-step confidence sets hold for the augmented data, for every fixed
number of draws `R ≥ 1`. -/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Finset
open scoped ENNReal

namespace EntryGame

universe w

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]
variable {J G : Type*} [Fintype J] [Fintype G] [DecidableEq J] [DecidableEq G]

/-- The largest of the values of the direction `u` at the three vertices, at `(x, n)` -/
noncomputable def maxV (E : Env X N) (Fe : Measure (ℝ × ℝ)) (u : Fin 3 → ℝ) (z : X × N) : ℝ :=
  max (dot u fun y => pC E Fe y z) (max (dot u fun y => pN1 E Fe y z) (dot u fun y => pN2 E Fe y z))

/-- The simulated moment functions at an augmented observation `(W, ζ)`, `W = (Y, x)`: the equality is
unchanged, and in the inequality the expectation over `ν` is replaced by the average over the draws. -/
noncomputable def momS (E : Env X N) (Fe : Measure (ℝ × ℝ)) (R : ℕ) (U : X → J → Fin 3 → ℝ)
    (g : G → X → ℝ) (W' : ((Bool × Bool) × X) × (Fin R → N)) (i : Option J × G) : ℝ :=
  match i.1 with
  | none => (indW (false, false) W'.1.1 - P0 E Fe W'.1.2) * g i.2 W'.1.2
  | some j => ((1 / (R : ℝ)) * ∑ r, maxV E Fe (U W'.1.2 j) (W'.1.2, W'.2 r) -
      dot (U W'.1.2 j) fun y => indW y W'.1.1) * g i.2 W'.1.2

lemma GenAt.prob {κ : Measure N} {E : Env X N} {Fe : Measure (ℝ × ℝ)} {Fw : Measure ((Bool × Bool) × X)}
    (h : GenAt.{w} κ E Fe Fw) : IsProbabilityMeasure Fw := by
  obtain ⟨-, -, μ, hμ, Ω, mΩ, P, hP, v, hv⟩ := h
  rw [← hv]; exact (Measure.isProbabilityMeasure_map_iff (v.mY.prodMk v.mx).aemeasurable).2 hP

section model
variable {E : Env X N} {Fe : Measure (ℝ × ℝ)} [IsProbabilityMeasure Fe] {κ : Measure N}
  [IsProbabilityMeasure κ]

lemma meas_maxV_comp {Z : Type*} [MeasurableSpace Z] {u : Z → Fin 3 → ℝ} {z : Z → X × N}
    (hu : ∀ k, Measurable fun a => u a k) (hz : Measurable z) :
    Measurable fun a => maxV E Fe (u a) (z a) := by
  have h : ∀ (p : Bool × Bool → X × N → ℝ), (∀ y, Measurable (p y)) →
      Measurable fun a => dot (u a) fun y => p y (z a) := by
    intro p hp
    unfold dot
    exact Finset.measurable_sum _ fun k _ => (hu k).mul ((hp _).comp hz)
  exact (h _ (meas_pC E Fe)).max ((h _ (meas_pN1 E Fe)).max (h _ (meas_pN2 E Fe)))

lemma maxV_bdd (hF : NoTies Fe) {u : Fin 3 → ℝ} (hu : ∀ k, |u k| ≤ 1) (z : X × N) :
    |maxV E Fe u z| ≤ 1 := by
  obtain ⟨a, b, c⟩ := vertex_dot (E := E) hF hu z
  exact abs_max_le_max_abs_abs.trans (max_le a (abs_max_le_max_abs_abs.trans (max_le b c)))

lemma avg_bdd {R : ℕ} {a : Fin R → ℝ} (h : ∀ r, |a r| ≤ 1) : |(1 / (R : ℝ)) * ∑ r, a r| ≤ 1 := by
  rcases Nat.eq_zero_or_pos R with e | e
  · subst e; simp
  · have hR : (0 : ℝ) < R := by exact_mod_cast e
    rw [abs_mul, abs_of_pos (one_div_pos.2 hR)]
    have : |∑ r, a r| ≤ R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r, |a r| ≤ ∑ _r : Fin R, (1 : ℝ) := Finset.sum_le_sum fun r _ => h r
        _ = R := by simp
    rw [one_div, inv_mul_le_iff₀ hR, mul_one]
    exact this

lemma meas_momS {R : ℕ} {U : X → J → Fin 3 → ℝ} (hU : ∀ j k, Measurable fun x => U x j k)
    {g : G → X → ℝ} (hg : ∀ c, Measurable (g c)) : Measurable (momS E Fe R U g) := by
  refine measurable_pi_iff.2 fun i => ?_
  have mx : Measurable fun W' : ((Bool × Bool) × X) × (Fin R → N) => W'.1.2 :=
    measurable_snd.comp measurable_fst
  have mY : Measurable fun W' : ((Bool × Bool) × X) × (Fin R → N) => W'.1.1 :=
    measurable_fst.comp measurable_fst
  obtain ⟨_ | j, c⟩ := i
  · exact (((meas_indW (false, false)).comp mY).sub ((meas_P0 E Fe).comp mx)).mul ((hg c).comp mx)
  · have hu : ∀ k, Measurable fun W' : ((Bool × Bool) × X) × (Fin R → N) => U W'.1.2 j k :=
      fun k => (hU j k).comp mx
    have h1 : Measurable fun W' : ((Bool × Bool) × X) × (Fin R → N) =>
        (1 / (R : ℝ)) * ∑ r, maxV E Fe (U W'.1.2 j) (W'.1.2, W'.2 r) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
        meas_maxV_comp (E := E) (Fe := Fe) hu (mx.prodMk ((measurable_pi_apply r).comp measurable_snd)))
    have h2 : Measurable fun W' : ((Bool × Bool) × X) × (Fin R → N) =>
        dot (U W'.1.2 j) fun y => indW y W'.1.1 := by
      unfold dot
      exact Finset.measurable_sum _ fun k _ => (hu k).mul ((meas_indW _).comp mY)
    exact (h1.sub h2).mul ((hg c).comp mx)

lemma momS_bdd (hF : NoTies Fe) {R : ℕ} {U : X → J → Fin 3 → ℝ} (hU1 : ∀ x j, ∑ k, U x j k ^ 2 = 1)
    {g : G → X → ℝ} (hg0 : ∀ c x, 0 ≤ g c x) (hg1 : ∀ c x, g c x ≤ 1)
    (W' : ((Bool × Bool) × X) × (Fin R → N)) (i : Option J × G) : |momS E Fe R U g W' i| ≤ 2 := by
  have hb : ∀ {a b : ℝ}, |a| ≤ 2 → 0 ≤ b → b ≤ 1 → |a * b| ≤ 2 := fun {a b} ha hb0 hb1 => by
    rw [abs_mul, abs_of_nonneg hb0]; nlinarith [abs_nonneg a]
  obtain ⟨⟨Y, x⟩, ζ⟩ := W'
  obtain ⟨_ | j, c⟩ := i
  · have e : momS E Fe R U g ((Y, x), ζ) (none, c) = (indW (false, false) Y - P0 E Fe x) * g c x := rfl
    rw [e]
    refine hb ?_ (hg0 c x) (hg1 c x)
    have a0 := indW_nonneg (false, false) Y; have a1 := indW_le_one (false, false) Y
    have b0 : 0 ≤ P0 E Fe x := by unfold P0; exact measureReal_nonneg
    have b1 : P0 E Fe x ≤ 1 := by unfold P0; exact measureReal_le_one
    rw [abs_le]; constructor <;> linarith
  · have e : momS E Fe R U g ((Y, x), ζ) (some j, c) = ((1 / (R : ℝ)) * ∑ r, maxV E Fe (U x j) (x, ζ r) -
        dot (U x j) fun y => indW y Y) * g c x := rfl
    rw [e]
    refine hb ?_ (hg0 c x) (hg1 c x)
    have hu := unit_le (hU1 x j)
    have a := avg_bdd fun r => maxV_bdd (E := E) (Fe := Fe) hF hu (x, ζ r)
    have b := abs_dot_indW hu Y
    have := abs_sub ((1 / (R : ℝ)) * ∑ r, maxV E Fe (U x j) (x, ζ r)) (dot (U x j) fun y => indW y Y)
    linarith

/-- For each observation `W`, the expectation of the simulated moment functions over the draws equals the moment
function with the exact integral over `ν`, for every number of draws `R ≥ 1`. -/
lemma momS_inner (hF : NoTies Fe) {R : ℕ} (hR : 0 < R) {U : X → J → Fin 3 → ℝ}
    (hU1 : ∀ x j, ∑ k, U x j k ^ 2 = 1) {g : G → X → ℝ}
    (W : (Bool × Bool) × X) (i : Option J × G) :
    ∫ ζ, momS E Fe R U g (W, ζ) i ∂(Measure.pi fun _ : Fin R => κ) = momU E Fe κ U g W i := by
  obtain ⟨Y, x⟩ := W
  obtain ⟨_ | j, c⟩ := i
  · have e : (fun ζ : Fin R → N => momS E Fe R U g ((Y, x), ζ) (none, c)) =
        fun _ => (indW (false, false) Y - P0 E Fe x) * g c x := rfl
    rw [e, integral_const, momU_none]
    simp
  · have e : (fun ζ : Fin R → N => momS E Fe R U g ((Y, x), ζ) (some j, c)) =
        fun ζ => ((1 / (R : ℝ)) * ∑ r, maxV E Fe (U x j) (x, ζ r) -
          dot (U x j) fun y => indW y Y) * g c x := rfl
    have mz : Measurable fun n : N => maxV E Fe (U x j) (x, n) :=
      meas_maxV_comp (u := fun _ => U x j) (fun _ => measurable_const)
        (measurable_const.prodMk measurable_id)
    have hu := unit_le (hU1 x j)
    have ir : ∀ r : Fin R, Integrable (fun ζ : Fin R → N => maxV E Fe (U x j) (x, ζ r))
        (Measure.pi fun _ : Fin R => κ) := fun r =>
      integrable_of_bdd (mz.comp (measurable_pi_apply r)) 1 fun ζ => maxV_bdd (E := E) hF hu _
    have isum : Integrable (fun ζ : Fin R → N => (1 / (R : ℝ)) * ∑ r, maxV E Fe (U x j) (x, ζ r))
        (Measure.pi fun _ : Fin R => κ) :=
      (integrable_finsetSum _ fun r _ => ir r).const_mul _
    have ev : ∀ r : Fin R, ∫ ζ : Fin R → N, maxV E Fe (U x j) (x, ζ r) ∂(Measure.pi fun _ : Fin R => κ) =
        suppU E Fe κ (U x j) x := fun r =>
      integral_comp_eval (μ := fun _ : Fin R => κ) (i := r) (f := fun n => maxV E Fe (U x j) (x, n))
        mz.aestronglyMeasurable
    rw [e, integral_mul_const, integral_sub isum (integrable_const _), integral_const_mul,
      integral_finsetSum _ fun r _ => ir r, Finset.sum_congr rfl fun r _ => ev r, integral_const,
      momU_some]
    have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, probReal_univ,
      one_smul]
    field_simp

/-- Under the distribution of the augmented data, the simulated equalities have mean zero and the simulated
inequalities nonnegative means. -/
lemma momS_means {Fw : Measure ((Bool × Bool) × X)} (hgen : GenAt.{w} κ E Fe Fw) {R : ℕ} (hR : 0 < R)
    {U : X → J → Fin 3 → ℝ} (hUm : ∀ j k, Measurable fun x => U x j k)
    (hU1 : ∀ x j, ∑ k, U x j k ^ 2 = 1) {g : G → X → ℝ} (hgm : ∀ c, Measurable (g c))
    (hg0 : ∀ c x, 0 ≤ g c x) (hg1 : ∀ c x, g c x ≤ 1) :
    (∀ c, ∫ W', momS E Fe R U g W' (none, c) ∂(Fw.prod (Measure.pi fun _ : Fin R => κ)) = 0) ∧
      ∀ j c, 0 ≤ ∫ W', momS E Fe R U g W' (some j, c) ∂(Fw.prod (Measure.pi fun _ : Fin R => κ)) := by
  have hFw := hgen.prob
  have hNT := hgen.2.1
  have red : ∀ i, ∫ W', momS E Fe R U g W' i ∂(Fw.prod (Measure.pi fun _ : Fin R => κ)) =
      ∫ W, momU E Fe κ U g W i ∂Fw := by
    intro i
    have mi : Measurable fun W' => momS E Fe R U g W' i :=
      (measurable_pi_apply i).comp (meas_momS (E := E) (Fe := Fe) hUm hgm)
    rw [integral_prod _ (integrable_of_bdd mi 2 fun W' => momS_bdd hNT hU1 hg0 hg1 W' i)]
    exact integral_congr_ae (ae_of_all _ fun W => momS_inner hNT hR hU1 W i)
  obtain ⟨h1, h2⟩ := momU_means hgen hUm hU1 hgm hg0 hg1
  exact ⟨fun c => (red _).trans (h1 c), fun j c => (red _).symm ▸ h2 j c⟩

end model

/-- The simulated moment functions satisfy the conditions of the coverage results, with bound 2, over the class
of pairs `(θ, Fw ⊗ κ^R)` such that `Fw` is generated by the model at `θ`. -/
theorem cls_sim {Θ : Type*} (κ : Measure N) [IsProbabilityMeasure κ] (Ep : Θ → Env X N)
    (Fe : Θ → Measure (ℝ × ℝ)) (U : Θ → X → J → Fin 3 → ℝ)
    (hUm : ∀ θ j k, Measurable fun x => U θ x j k) (hU1 : ∀ θ x j, ∑ k, U θ x j k ^ 2 = 1)
    (g : Θ → G → X → ℝ) (hgm : ∀ θ c, Measurable (g θ c)) (hg0 : ∀ θ c x, 0 ≤ g θ c x)
    (hg1 : ∀ θ c x, g θ c x ≤ 1) {R : ℕ} (hR : 0 < R)
    {𝓕 : Set (Θ × Measure (((Bool × Bool) × X) × (Fin R → N)))}
    (h𝓕 : ∀ p ∈ 𝓕, ∃ Fw, GenAt.{w} κ (Ep p.1) (Fe p.1) Fw ∧
      p.2 = Fw.prod (Measure.pi fun _ : Fin R => κ)) :
    P34.Cls (P34.isEq J G) (fun θ => momS (Ep θ) (Fe θ) R (U θ) (g θ)) 2 𝓕 := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨Fw, hg, e⟩ := h𝓕 p hp
    have := hg.prob
    rw [e]; infer_instance
  · obtain ⟨Fw, ⟨hFe, -⟩, -⟩ := h𝓕 p hp
    exact meas_momS (hUm p.1) (hgm p.1)
  · obtain ⟨Fw, ⟨hFe, hNT, -⟩, -⟩ := h𝓕 p hp
    exact fun W' i => momS_bdd hNT (hU1 p.1) (hg0 p.1) (hg1 p.1) W' i
  · intro i hi
    obtain ⟨j, c⟩ := i
    simp only [P34.isEq] at hi
    subst hi
    obtain ⟨Fw, hg, e⟩ := h𝓕 p hp
    have hFe := hg.1
    rw [e]
    exact (momS_means hg hR (hUm p.1) (hU1 p.1) (hgm p.1) (hg0 p.1) (hg1 p.1)).1 c
  · intro i
    obtain ⟨Fw, hg, e⟩ := h𝓕 p hp
    have hFe := hg.1
    have h := momS_means hg hR (hUm p.1) (hU1 p.1) (hgm p.1) (hg0 p.1) (hg1 p.1)
    rw [e]
    obtain ⟨_ | j, c⟩ := i
    · exact (h.1 c).ge
    · exact h.2 j c

section cov
variable {Θ : Type*} (κ : Measure N) [IsProbabilityMeasure κ] (Ep : Θ → Env X N)
  (Fe : Θ → Measure (ℝ × ℝ)) (U : Θ → X → J → Fin 3 → ℝ)
  (hUm : ∀ θ j k, Measurable fun x => U θ x j k) (hU1 : ∀ θ x j, ∑ k, U θ x j k ^ 2 = 1)
  (g : Θ → G → X → ℝ) (hgm : ∀ θ c, Measurable (g θ c)) (hg0 : ∀ θ c x, 0 ≤ g θ c x)
  (hg1 : ∀ θ c x, g θ c x ≤ 1) {R : ℕ} (hR : 0 < R)
  {𝓕 : Set (Θ × Measure (((Bool × Bool) × X) × (Fin R → N)))} (hne : 𝓕.Nonempty)
  (h𝓕 : ∀ p ∈ 𝓕, ∃ Fw, GenAt.{w} κ (Ep p.1) (Fe p.1) Fw ∧ p.2 = Fw.prod (Measure.pi fun _ : Fin R => κ))
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop)
include hUm hU1 hgm hg0 hg1 hR hne h𝓕 hB

/-- **Coverage of the one-step confidence set with simulated moments**, for every fixed `R ≥ 1`, uniformly
over the class of pairs `(θ, Fw ⊗ κ^R)` such that `Fw` is generated by the model at `θ`; the bootstrap
resamples the augmented observations, so that each one keeps its draws. -/
theorem prop34_sim (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α η : ℝ} (hα : α < 1) (hη : 0 < η)
    (hηα : η ≤ α) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      (P34.cover (P34.KS3 J G) (P34.isEq J G) ε α η (√(0.3 * Real.log n)) (bn n)
        (momS (Ep p.1.1) (Fe p.1.1) R (U p.1.1) (g p.1.1)) n (B n))) atTop :=
  P34.prop34_KS3 hne (cls_sim κ Ep Fe U hUm hU1 g hgm hg0 hg1 hR h𝓕) hB bn hε hα hη hηα

/-- The same for the sum function and for the Cramér-von Mises statistic with either function. -/
theorem prop34_sim_others (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α η : ℝ} (hα : α < 1) (hη : 0 < η)
    (hηα : η ≤ α) (c : G → ℝ) (hc : ∀ g, 0 ≤ c g) :
    ∀ Φ ∈ ({P34.KS1 J G, P34.CvM3 J c hc, P34.CvM1 J c hc} : Set (P34.Agg (Option J × G))),
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      (P34.cover Φ (P34.isEq J G) ε α η (√(0.3 * Real.log n)) (bn n)
        (momS (Ep p.1.1) (Fe p.1.1) R (U p.1.1) (g p.1.1)) n (B n))) atTop :=
  P34.prop34_others hne (cls_sim κ Ep Fe U hUm hU1 g hgm hg0 hg1 hR h𝓕) hB bn hε hα hη hηα c hc

end cov

section twostep
variable {Γ V : Type*} (κ : Measure N) [IsProbabilityMeasure κ] (Ep : Γ × V → Env X N)
  (Fe : Γ × V → Measure (ℝ × ℝ)) (U : Γ × V → X → J → Fin 3 → ℝ)
  (hUm : ∀ θ j k, Measurable fun x => U θ x j k) (hU1 : ∀ θ x j, ∑ k, U θ x j k ^ 2 = 1)
  (g : Γ × V → G → X → ℝ) (hgm : ∀ θ c, Measurable (g θ c)) (hg0 : ∀ θ c x, 0 ≤ g θ c x)
  (hg1 : ∀ θ c x, g θ c x ≤ 1) {R : ℕ} (hR : 0 < R)
  {𝓕 : Set ((Γ × V) × Measure (((Bool × Bool) × X) × (Fin R → N)))} (hne : 𝓕.Nonempty)
  (h𝓕 : ∀ p ∈ 𝓕, ∃ Fw, GenAt.{w} κ (Ep p.1) (Fe p.1) Fw ∧ p.2 = Fw.prod (Measure.pi fun _ : Fin R => κ))
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
  (CSg : ∀ n, (Fin n → ((Bool × Bool) × X) × (Fin R → N)) → Set Γ) {α1 α2 : ℝ}
  (h1 : 1 - α1 ≤ liminf (fun n => ⨅ p : 𝓕, (Measure.pi fun _ : Fin n => p.1.2).real
    {w | p.1.1.1 ∈ CSg n w}) atTop)
include hUm hU1 hgm hg0 hg1 hR hne h𝓕 hB hε h1

/-- **Coverage of the two-step confidence sets with simulated moments**, for every fixed `R ≥ 1`. -/
theorem prop35_sim (Φ : P34.Agg (J × G)) {η : ℝ} (hα : α2 < 1) (hη : 0 < η) (hηα : η ≤ α2) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      {q | p.1.1.2 ∈ P34.CStheta Φ ε α2 η (√(0.3 * Real.log n)) (bn n)
        (fun θ => momS (Ep θ) (Fe θ) R (U θ) (g θ)) (CSg n) q}) atTop ∧
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      {q | p.1.1 ∈ P34.CSboth Φ ε α2 η (√(0.3 * Real.log n)) (bn n)
        (fun θ => momS (Ep θ) (Fe θ) R (U θ) (g θ)) (CSg n) q}) atTop :=
  P34.prop35_gen hne (by norm_num) (cls_sim κ Ep Fe U hUm hU1 g hgm hg0 hg1 hR h𝓕) hB bn hε CSg h1
    Φ hα hη hηα

end twostep

end EntryGame
