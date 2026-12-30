import EntryGame.P34Main
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Uniform coverage: the uniform statement, and the conditions on the moments. -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Agg ι} {eq : ι → Prop} [DecidablePred eq]
variable {𝓦 : Type*} [MeasurableSpace 𝓦] {Θ : Type*}

/-- The class of pairs `(θ,F)` of the proposition: the moments are bounded, have mean zero for the
equality and a nonnegative mean for the inequalities. -/
structure Cls (eq : ι → Prop) (v : Θ → 𝓦 → ι → ℝ) (M : ℝ) (𝓕 : Set (Θ × Measure 𝓦)) : Prop where
  prob : ∀ p ∈ 𝓕, IsProbabilityMeasure p.2
  meas : ∀ p ∈ 𝓕, Measurable (v p.1)
  bdd : ∀ p ∈ 𝓕, ∀ x i, |v p.1 x i| ≤ M
  mean_eq : ∀ p ∈ 𝓕, ∀ i, eq i → ∫ x, v p.1 x i ∂p.2 = 0
  mean_nonneg : ∀ p ∈ 𝓕, ∀ i, 0 ≤ ∫ x, v p.1 x i ∂p.2

/-- Subsequences: any sequence in the class has a subsequence as in `Sq`. -/
lemma extract {v : Θ → 𝓦 → ι → ℝ} {M : ℝ} {𝓕 : Set (Θ × Measure 𝓦)} (h𝓕 : Cls eq v M 𝓕)
    {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop) (bn : ℕ → ℝ)
    (Bad : Measure 𝓦 → (𝓦 → ι → ℝ) → ℕ → ℕ → ℝ → ℝ → Prop) (n : ℕ → ℕ) (hn : ∀ m, m + 1 ≤ n m)
    (p : ℕ → Θ × Measure 𝓦) (hp : ∀ m, p m ∈ 𝓕)
    (hbad : ∀ m, Bad (p m).2 (v (p m).1) (n m) (B (n m)) (κ (n m)) (bn (n m))) :
    ∃ (D : Finset ι) (S : Matrix ι ι ℝ) (Q : Sq eq 𝓦 D S M),
      ∀ k, Bad (Q.F k) (Q.v k) (Q.n k) (Q.B k) (Q.κ k) (Q.bn k) := by
  classical
  have hcb : ∀ m i j, pcv (p m).2 (v (p m).1) i j ∈ Set.Icc (-(2 * (M * M))) (2 * (M * M)) := by
    intro m i j
    have := h𝓕.prob _ (hp m)
    have hb := h𝓕.bdd _ (hp m)
    have a1 := mean_bdd (p m).2 hb i
    have a2 := mean_bdd (p m).2 hb j
    have a3 : |∫ x, v (p m).1 x i * v (p m).1 x j ∂(p m).2| ≤ M * M := by
      have := norm_integral_le_of_norm_le_const (μ := (p m).2)
        (f := fun x => v (p m).1 x i * v (p m).1 x j) (C := M * M) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hb x i)))
      simpa using this
    have a4 : |(∫ x, v (p m).1 x i ∂(p m).2) * ∫ x, v (p m).1 x j ∂(p m).2| ≤ M * M := by
      rw [abs_mul]; exact mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
    rw [abs_le] at a3 a4
    unfold pcv
    constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]
  obtain ⟨S, -, σ, hσ, hS⟩ := (isCompact_univ_pi fun i : ι => isCompact_univ_pi fun j : ι =>
    isCompact_Icc (a := -(2 * (M * M))) (b := 2 * (M * M))).tendsto_subseq
    (x := fun m => fun i j => pcv (p m).2 (v (p m).1) i j)
    (fun m i _ j _ => hcb m i j)
  obtain ⟨h, -, τ, hτ, hh⟩ := (isCompact_univ (X := ι → ENNReal)).tendsto_subseq
    (x := fun m => fun i => ENNReal.ofReal (√(n (σ m)) * ∫ x, v (p (σ m)).1 x i ∂(p (σ m)).2))
    (fun m => Set.mem_univ _)
  have hστ : Tendsto (σ ∘ τ) atTop atTop := (hσ.comp hτ).tendsto_atTop
  have hnlim : Tendsto (fun k => n (σ (τ k))) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ _).trans (hn _)) hστ
  rw [tendsto_pi_nhds] at hh
  refine ⟨univ.filter fun i => h i ≠ ⊤, S,
    { F := fun k => (p (σ (τ k))).2
      prob := fun k => h𝓕.prob _ (hp _)
      v := fun k => v (p (σ (τ k))).1
      meas := fun k => h𝓕.meas _ (hp _)
      bdd := fun k => h𝓕.bdd _ (hp _)
      n := fun k => n (σ (τ k))
      n0 := fun k => by have := hn (σ (τ k)); omega
      nlim := hnlim
      B := fun k => B (n (σ (τ k)))
      Blim := hB.comp hnlim
      κ := fun k => κ (n (σ (τ k)))
      κlim := hκ.comp hnlim
      bn := fun k => bn (n (σ (τ k)))
      mean_eq := fun k => h𝓕.mean_eq _ (hp _)
      mean_nonneg := fun k => h𝓕.mean_nonneg _ (hp _)
      cov := fun i j => by
        have := (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hS) i) j).comp hτ.tendsto_atTop
        exact this
      fin := fun i hi => by
        have hi' : h i ≠ ⊤ := by simpa using hi
        refine ⟨(h i + 1).toReal, ?_⟩
        filter_upwards [(hh i).eventually_lt_const (ENNReal.lt_add_right hi' one_ne_zero)] with k hk
        exact (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 hk.le
      inf := fun i hi => by
        have hi' : h i = ⊤ := by simpa using hi
        have := hh i
        rw [hi'] at this
        exact ENNReal.tendsto_ofReal_nhds_top.1 this }, fun k => hbad _⟩

/-- The coverage event `θ ∈ CS_n`, i.e. `T_n ≤ c_n` -/
def cover (Φ : Agg ι) (eq : ι → Prop) [DecidablePred eq] (ε α η κ bn : ℝ) (v : 𝓦 → ι → ℝ) (n B : ℕ) :
    Set ((Fin n → 𝓦) × (Fin B → Fin n → Fin n)) :=
  {p | Tn Φ eq ε (fun m => v (p.1 m)) ≤ crit Φ eq ε κ bn α η (fun m => v (p.1 m)) p.2}

lemma cover_compl (F : Measure 𝓦) [IsProbabilityMeasure F] (ε α η κ bn : ℝ) (v : 𝓦 → ι → ℝ) {n : ℕ}
    (hn : n ≠ 0) (B : ℕ) : 1 ≤ (PP F n B).real (cover Φ eq ε α η κ bn v n B) + (PP F n B).real
      {p | crit Φ eq ε κ bn α η (fun m => v (p.1 m)) p.2 < Tn Φ eq ε (fun m => v (p.1 m))} := by
  have := unif_prob hn
  rw [← probReal_univ (μ := PP F n B)]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro p _
  rcases le_or_gt (Tn Φ eq ε (fun m => v (p.1 m))) (crit Φ eq ε κ bn α η (fun m => v (p.1 m)) p.2) with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Uniform coverage, `0 < η ≤ α`. -/
theorem uniform1 {v : Θ → 𝓦 → ι → ℝ} {M : ℝ} (hM : 0 ≤ M) {𝓕 : Set (Θ × Measure 𝓦)}
    (h𝓕 : Cls eq v M 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α η : ℝ} (hα : α < 1)
    (hη : 0 < η) (hηα : η ≤ α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ 𝓕,
      1 - α - δ ≤ (PP p.2 n (B n)).real (cover Φ eq ε α η (κ n) (bn n) (v p.1) n (B n)) := by
  by_contra hcon
  push Not at hcon
  choose n hn p hp hbad using fun m : ℕ => hcon (m + 1)
  obtain ⟨D, S, Q, hQ⟩ := extract h𝓕 hB hκ bn
    (fun F v n B κ bn => (PP F n B).real (cover Φ eq ε α η κ bn v n B) < 1 - α - δ) n hn p hp hbad
  obtain ⟨k, hk⟩ := (Q.part1 hM hε hα hη hηα hδ).exists
  have := cover_compl (Φ := Φ) (eq := eq) (Q.F k) ε α η (Q.κ k) (Q.bn k) (Q.v k) (Q.n0 k) (Q.B k)
  linarith [hQ k]

/-- Uniform coverage with `η = 0`: `0 < α < 1/2`, each variance is zero or at least `c`. -/
theorem uniform2 {v : Θ → 𝓦 → ι → ℝ} {M : ℝ} (hM : 0 ≤ M) {𝓕 : Set (Θ × Measure 𝓦)}
    (h𝓕 : Cls eq v M 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα0 : 0 < α)
    (hα : α < 1 / 2) {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, pcv p.2 (v p.1) i i = 0 ∨ c ≤ pcv p.2 (v p.1) i i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ 𝓕,
      1 - α - δ ≤ (PP p.2 n (B n)).real (cover (Agg.max' ι) eq ε α 0 (κ n) (bn n) (v p.1) n (B n)) := by
  by_contra hcon
  push Not at hcon
  choose n hn p hp hbad using fun m : ℕ => hcon (m + 1)
  obtain ⟨D, S, Q, hQ⟩ := extract h𝓕 hB hκ bn
    (fun F v n B κ bn => (PP F n B).real (cover (Agg.max' ι) eq ε α 0 κ bn v n B) < 1 - α - δ ∧
      ∀ i, pcv F v i i = 0 ∨ c ≤ pcv F v i i) n hn p hp fun m => ⟨hbad m, hvar _ (hp m)⟩
  obtain ⟨k, hk⟩ := (Q.part2 hM hε hα0 hα hc (fun k => (hQ k).2) hδ).exists
  have := cover_compl (Φ := Agg.max' ι) (eq := eq) (Q.F k) ε α 0 (Q.κ k) (Q.bn k) (Q.v k) (Q.n0 k) (Q.B k)
  linarith [(hQ k).1]

/-- From the `δ` form to the form of the proposition -/
lemma to_liminf {X : Type*} {𝓕 : Set X} (hne : 𝓕.Nonempty) {P : ℕ → X → ℝ} (h1 : ∀ n, ∀ p ∈ 𝓕, 0 ≤ P n p)
    (h2 : ∀ᶠ n in atTop, ∀ p ∈ 𝓕, P n p ≤ 1) {l : ℝ}
    (h : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ 𝓕, l - δ ≤ P n p) :
    l ≤ liminf (fun n => ⨅ p : 𝓕, P n p) atTop := by
  have : Nonempty 𝓕 := hne.to_subtype
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨N, hN⟩ := h δ hδ
  have hb : ∀ n, BddBelow (Set.range fun p : 𝓕 => P n p) := fun n => ⟨0, by
    rintro _ ⟨p, rfl⟩; exact h1 n p p.2⟩
  have : l - δ ≤ liminf (fun n => ⨅ p : 𝓕, P n p) atTop := by
    refine le_liminf_of_le ?_ ?_
    · refine Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1, ?_⟩
      rw [eventually_map]
      filter_upwards [h2] with n hn
      obtain ⟨p, hp⟩ := hne
      exact (ciInf_le (hb n) ⟨p, hp⟩).trans (hn p hp)
    · filter_upwards [eventually_ge_atTop N] with n hn
      exact le_ciInf fun p => hN n hn p p.2
  linarith

lemma cover_le_one {v : Θ → 𝓦 → ι → ℝ} {M : ℝ} {𝓕 : Set (Θ × Measure 𝓦)} (h𝓕 : Cls eq v M 𝓕)
    (B : ℕ → ℕ) (A : ∀ (n : ℕ) (_ : Θ × Measure 𝓦), Set ((Fin n → 𝓦) × (Fin (B n) → Fin n → Fin n))) :
    ∀ᶠ n in atTop, ∀ p ∈ 𝓕, (PP p.2 n (B n)).real (A n p) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1] with n hn p hp
  have := h𝓕.prob p hp
  have := unif_prob (n := n) (by omega)
  exact measureReal_le_one

/-- The tuning constant of the paper diverges -/
lemma kappa_lim : Tendsto (fun n : ℕ => √(0.3 * Real.log n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (by norm_num))

/-- **Uniform coverage**: `liminf inf_{(θ,F)} P_F(θ ∈ CS_n) ≥ 1-α`, with `κ_n = (0.3 ln n)^{1/2}`. -/
theorem prop34 {v : Θ → 𝓦 → ι → ℝ} {𝓕 : Set (Θ × Measure 𝓦)} (hne : 𝓕.Nonempty)
    (h𝓕 : Cls eq v 2 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {α η : ℝ} (hα : α < 1) (hη : 0 < η) (hηα : η ≤ α) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      (cover Φ eq ε α η (√(0.3 * Real.log n)) (bn n) (v p.1.1) n (B n))) atTop :=
  to_liminf (P := fun n p => (PP p.2 n (B n)).real
      (cover Φ eq ε α η (√(0.3 * Real.log n)) (bn n) (v p.1) n (B n))) hne
    (fun _ _ _ => measureReal_nonneg) (cover_le_one h𝓕 B _)
    fun _ hδ => uniform1 (by norm_num) h𝓕 hB kappa_lim bn hε hα hη hηα hδ

/-- **The case `η = 0`**. -/
theorem prop34_eta0 {v : Θ → 𝓦 → ι → ℝ} {𝓕 : Set (Θ × Measure 𝓦)} (hne : 𝓕.Nonempty)
    (h𝓕 : Cls eq v 2 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, pcv p.2 (v p.1) i i = 0 ∨ c ≤ pcv p.2 (v p.1) i i) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      (cover (Agg.max' ι) eq ε α 0 (√(0.3 * Real.log n)) (bn n) (v p.1.1) n (B n))) atTop :=
  to_liminf (P := fun n p => (PP p.2 n (B n)).real
      (cover (Agg.max' ι) eq ε α 0 (√(0.3 * Real.log n)) (bn n) (v p.1) n (B n))) hne
    (fun _ _ _ => measureReal_nonneg) (cover_le_one h𝓕 B _)
    fun _ hδ => uniform2 (by norm_num) h𝓕 hB kappa_lim bn hε hα0 hα hc hvar hδ

/-! The conditions on the moments -/

lemma simplex_norm (p : EuclideanSpace ℝ (Fin 3)) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i ≤ 1) : ‖p‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  refine le_trans (sum_le_sum fun i _ => ?_) h1
  have : p i ≤ 1 := (single_le_sum (fun j _ => h0 j) (mem_univ i)).trans h1
  nlinarith [h0 i]

/-- `|V| ≤ 2` for an inequality: the support function of three points of the simplex, averaged over
`ν`, minus `u'd`, times an instrument in `[0,1]` -/
lemma V_bdd {N : Type*} [MeasurableSpace N] (P : Measure N) [IsProbabilityMeasure P]
    (u d : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hd : ‖d‖ ≤ 1)
    (pC p1 p2 : N → EuclideanSpace ℝ (Fin 3)) (hC : ∀ x, ‖pC x‖ ≤ 1) (h1 : ∀ x, ‖p1 x‖ ≤ 1)
    (h2 : ∀ x, ‖p2 x‖ ≤ 1) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    |(∫ x, max (max ⟪u, pC x⟫ ⟪u, p1 x⟫) ⟪u, p2 x⟫ ∂P - ⟪u, d⟫) * g| ≤ 2 := by
  have k : ∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ ≤ 1 → |⟪u, q⟫| ≤ 1 := fun q hq =>
    (abs_real_inner_le_norm u q).trans (by rw [hu, one_mul]; exact hq)
  have a : |∫ x, max (max ⟪u, pC x⟫ ⟪u, p1 x⟫) ⟪u, p2 x⟫ ∂P| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun x => max (max ⟪u, pC x⟫ ⟪u, p1 x⟫) ⟪u, p2 x⟫) (C := 1) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact (abs_max_le_max_abs_abs.trans (max_le (abs_max_le_max_abs_abs.trans
          (max_le (k _ (hC x)) (k _ (h1 x)))) (k _ (h2 x)))))
    simpa using this
  have b := k d hd
  rw [abs_mul, abs_of_nonneg hg0]
  have := abs_sub (∫ x, max (max ⟪u, pC x⟫ ⟪u, p1 x⟫) ⟪u, p2 x⟫ ∂P) ⟪u, d⟫
  nlinarith [abs_nonneg (∫ x, max (max ⟪u, pC x⟫ ⟪u, p1 x⟫) ⟪u, p2 x⟫ ∂P - ⟪u, d⟫)]

/-- Conditional moment inequality and `g ≥ 0` yield the unconditional one -/
lemma mean_of_cond {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {F : Measure Ω}
    [IsProbabilityMeasure F] {f g : Ω → ℝ} (hf : Integrable f F) (hg : StronglyMeasurable[m] g)
    (hfg : Integrable (f * g) F) :
    ((0 ≤ᵐ[F] F[f|m]) → (∀ x, 0 ≤ g x) → 0 ≤ ∫ x, f x * g x ∂F) ∧
      ((F[f|m] =ᵐ[F] 0) → ∫ x, f x * g x ∂F = 0) := by
  have e : ∫ x, f x * g x ∂F = ∫ x, (F[f|m]) x * g x ∂F := by
    have h1 := condExp_mul_of_stronglyMeasurable_right hg hfg hf
    have h2 := integral_condExp (μ := F) hm (f := f * g)
    have h3 := integral_congr_ae h1
    simp only [Pi.mul_apply] at h2 h3
    rw [← h2, h3]
  refine ⟨fun h hg0 => ?_, fun h => ?_⟩
  · rw [e]; refine integral_nonneg_of_ae ?_
    filter_upwards [h] with x hx using mul_nonneg hx (hg0 x)
  · rw [e]; refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with x hx
    simp [hx]

end EntryGame.P34
