import EntryGame.Sharp
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! From random variables that satisfy the assumptions of the paper to selection mechanisms, and back;
and the moment equality for no entry. -/

set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped ENNReal

namespace EntryGame

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- Random variables on a probability space that satisfy Assumptions G1, G2 and B1 at one parameter value.
`xi = true` is JPM. `μ` is the distribution of the observables, `κ` that of `ν`, `F` that of `ε`. -/
structure RV (E : Env X N) (F : Measure (ℝ × ℝ)) (μ : Measure X) (κ : Measure N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  x : Ω → X
  n : Ω → N
  e : Ω → ℝ × ℝ
  xi : Ω → Bool
  Y : Ω → Bool × Bool
  mx : Measurable x
  mn : Measurable n
  me : Measurable e
  mxi : Measurable xi
  mY : Measurable Y
  /-- `ν` is independent of the observables, and `ε` of both. -/
  law : P.map (fun ω => ((x ω, n ω), e ω)) = (μ.prod κ).prod F
  /-- `π(x,n)` -/
  pi : X × N → ℝ
  mpi : Measurable pi
  pi0 : ∀ z, 0 ≤ pi z
  pi1 : ∀ z, pi z ≤ 1
  /-- B1(i)-(ii): `Pr(ξ = 1 | x, n, ε) = π(x, n)`. -/
  B1 : ∀ S : Set ((X × N) × (ℝ × ℝ)), MeasurableSet S →
    P.real {ω | xi ω = true ∧ ((x ω, n ω), e ω) ∈ S} = ∫ w in S, pi w.1 ∂((μ.prod κ).prod F)
  /-- JPM behavior -/
  jpm : ∀ᵐ ω ∂P, xi ω = true →
    ((x ω, n ω), e ω) ∈ E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (Y ω)
  /-- PSNE behavior, with unrestricted equilibrium selection -/
  psne : ∀ᵐ ω ∂P, xi ω = false →
    ((x ω, n ω), e ω) ∈ E.ev fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) (Y ω)

section
variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace RV
variable (v : RV E F μ κ P)

/-- `((x, n), ε)` -/
def w (ω : Ω) : (X × N) × (ℝ × ℝ) := ((v.x ω, v.n ω), v.e ω)
theorem mw : Measurable v.w := (v.mx.prodMk v.mn).prodMk v.me

/-- `Pr(ξ = b | x, n)` -/
def pb (b : Bool) (z : X × N) : ℝ := if b then v.pi z else 1 - v.pi z
theorem mpb (b) : Measurable (v.pb b) := by
  cases b
  · exact measurable_const.sub v.mpi
  · exact v.mpi
theorem pb0 (b z) : 0 ≤ v.pb b z := by
  cases b
  · simp only [pb, Bool.false_eq_true, ite_false]; linarith [v.pi1 z]
  · exact v.pi0 z
theorem pb1 (b z) : v.pb b z ≤ 1 := by
  cases b
  · simp only [pb, Bool.false_eq_true, ite_false]; linarith [v.pi0 z]
  · exact v.pi1 z

theorem law_real {S} (hS : MeasurableSet S) : P.real (v.w ⁻¹' S) = ((μ.prod κ).prod F).real S := by
  have h := v.law
  change P.map v.w = _ at h
  rw [← h, map_measureReal_apply v.mw hS]

theorem B1b (b : Bool) {S} (hS : MeasurableSet S) :
    P.real (v.xi ⁻¹' {b} ∩ v.w ⁻¹' S) = ∫ w in S, v.pb b w.1 ∂((μ.prod κ).prod F) := by
  cases b
  · have h := v.B1 S hS
    have hA : MeasurableSet (v.xi ⁻¹' {true} ∩ v.w ⁻¹' S) :=
      (v.mxi (measurableSet_singleton _)).inter (v.mw hS)
    have e1 : v.w ⁻¹' S = (v.xi ⁻¹' {true} ∩ v.w ⁻¹' S) ∪ (v.xi ⁻¹' {false} ∩ v.w ⁻¹' S) := by
      ext ω; cases h : v.xi ω <;> simp [h]
    have e2 : P.real (v.w ⁻¹' S) = P.real (v.xi ⁻¹' {true} ∩ v.w ⁻¹' S)
        + P.real (v.xi ⁻¹' {false} ∩ v.w ⁻¹' S) := by
      conv_lhs => rw [e1]
      refine measureReal_union ?_ ((v.mxi (measurableSet_singleton _)).inter (v.mw hS))
      rw [Set.disjoint_left]; rintro ω ⟨a, -⟩ ⟨b, -⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at a b; rw [a] at b; cases b
    have e3 : P.real (v.xi ⁻¹' {true} ∩ v.w ⁻¹' S) = ∫ w in S, v.pi w.1 ∂((μ.prod κ).prod F) := h
    have i : Integrable (fun w : (X × N) × (ℝ × ℝ) => v.pi w.1) ((μ.prod κ).prod F) :=
      integrable_of_bdd (v.mpi.comp measurable_fst) 1 fun w => by
        rw [abs_of_nonneg (v.pi0 _)]; exact v.pi1 _
    simp only [pb, Bool.false_eq_true, ite_false]
    rw [integral_sub (integrable_const _).integrableOn i.integrableOn, ← e3, setIntegral_const,
      smul_eq_mul, mul_one, ← v.law_real hS, e2]
    ring
  · exact v.B1 S hS

/-- The measure of `((x,n),ε)` on the event `ξ = b`. -/
theorem B1m (b : Bool) : (P.restrict (v.xi ⁻¹' {b})).map v.w =
    ((μ.prod κ).prod F).withDensity fun w => ENNReal.ofReal (v.pb b w.1) := by
  ext S hS
  rw [Measure.map_apply v.mw hS, Measure.restrict_apply (v.mw hS), withDensity_apply _ hS, Set.inter_comm,
    ← ofReal_integral_eq_lintegral_ofReal, ← v.B1b b hS, ofReal_measureReal]
  · exact (integrable_of_bdd ((v.mpb b).comp measurable_fst) 1 fun w => by
      rw [Function.comp, abs_of_nonneg (v.pb0 _ _)]; exact v.pb1 _ _).integrableOn
  · exact Eventually.of_forall fun w => v.pb0 _ _

/-- **The moment equality for no entry.** `Pr(Y = (0,0) | x, n, ξ) = P0(x)`: for every event that depends on
`(x, n, ξ)`, the probability that it occurs together with `Y = (0,0)` is the integral of `P0(x)` over it. -/
theorem S0 (hF : NoTies F) (b : Bool) {S : Set (X × N)} (hS : MeasurableSet S) :
    P.real {ω | v.Y ω = (false, false) ∧ v.xi ω = b ∧ (v.x ω, v.n ω) ∈ S} =
      ∫ ω in {ω | v.xi ω = b ∧ (v.x ω, v.n ω) ∈ S}, P0 E F (v.x ω) ∂P := by
  let L := (μ.prod κ).prod F
  let A : Set ((X × N) × (ℝ × ℝ)) := E.ev (RU (false, false))
  have hA : MeasurableSet A := E.meas_RU _
  have hS' : MeasurableSet (Prod.fst ⁻¹' S : Set ((X × N) × (ℝ × ℝ))) := measurable_fst hS
  have nt : ∀ᵐ ω ∂P, NT (E.t1 (v.x ω) - (v.e ω).1) (E.t2 (v.x ω) - (v.e ω).2) (E.D1 (v.x ω, v.n ω))
      (E.D2 (v.x ω, v.n ω)) := by
    have mNT : MeasurableSet (E.ev NT) := by
      have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
      have o : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
      exact (measurableSet_eq_fun a o).compl.inter ((measurableSet_eq_fun b o).compl.inter
        ((measurableSet_eq_fun a b).compl.inter ((measurableSet_eq_fun a c).compl.inter
        ((measurableSet_eq_fun b d).compl.inter ((measurableSet_eq_fun a (c.add d)).compl.inter
        (measurableSet_eq_fun b (c.add d)).compl)))))
    have : ∀ᵐ w ∂(P.map v.w), w ∈ E.ev NT := by
      change ∀ᵐ w ∂(P.map (fun ω => ((v.x ω, v.n ω), v.e ω))), w ∈ E.ev NT
      rw [v.law]
      exact (Measure.ae_prod_iff_ae_ae (p := fun w => w ∈ E.ev NT) mNT).2
        (Eventually.of_forall fun z => E.nt_ae hF z)
    exact ae_of_ae_map v.mw.aemeasurable this
  have ev0 : ∀ᵐ ω ∂P, (v.Y ω = (false, false) ↔ v.w ω ∈ A) := by
    filter_upwards [nt, v.jpm, v.psne] with ω h h1 h2
    refine no_entry_common (E.h1 (v.x ω, v.n ω)) (E.h2 (v.x ω, v.n ω)) h.1 h.2.1 ?_
    cases c : v.xi ω
    · exact Or.inr (h2 c)
    · exact Or.inl (h1 c)
  have mP0 : Measurable fun z : X × N => P0 E F z.1 := by
    have : (fun z : X × N => P0 E F z.1) = E.pr F (RU (false, false)) := by
      funext z
      unfold Env.pr P0 Env.ev
      congr 1; ext e
      simp only [RU, Set.mem_setOf_eq, sub_neg]
    rw [this]; exact E.meas_pr (E.meas_RU _)
  have P0eq : ∀ z : X × N, F.real {e | (z, e) ∈ A} = P0 E F z.1 := by
    intro z
    unfold P0
    congr 1; ext e
    change (_ < _ ∧ _ < _) ↔ _
    simp only [sub_neg, Set.mem_setOf_eq]
  have l1 : P.real {ω | v.Y ω = (false, false) ∧ v.xi ω = b ∧ (v.x ω, v.n ω) ∈ S}
      = P.real (v.xi ⁻¹' {b} ∩ v.w ⁻¹' (A ∩ Prod.fst ⁻¹' S)) := by
    refine measureReal_congr ?_
    filter_upwards [ev0] with ω h
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [h]; exact ⟨fun ⟨p, q, r⟩ => ⟨q, p, r⟩, fun ⟨p, q, r⟩ => ⟨q, p, r⟩⟩
  have mpiw : Measurable fun w : (X × N) × (ℝ × ℝ) => v.pb b w.1 := (v.mpb b).comp measurable_fst
  have bd : ∀ z, 0 ≤ P0 E F z ∧ P0 E F z ≤ 1 := fun z => ⟨measureReal_nonneg, measureReal_le_one⟩
  have r1 : ∫ ω in {ω | v.xi ω = b ∧ (v.x ω, v.n ω) ∈ S}, P0 E F (v.x ω) ∂P
      = ∫ w in (Prod.fst ⁻¹' S : Set ((X × N) × (ℝ × ℝ))), v.pb b w.1 * P0 E F w.1.1 ∂L := by
    have c1 : {ω | v.xi ω = b ∧ (v.x ω, v.n ω) ∈ S} = v.w ⁻¹' (Prod.fst ⁻¹' S) ∩ v.xi ⁻¹' {b} := by
      ext ω; exact ⟨fun ⟨p, q⟩ => ⟨q, p⟩, fun ⟨p, q⟩ => ⟨q, p⟩⟩
    rw [c1, ← Measure.restrict_restrict (v.mw hS')]
    have c2 := setIntegral_map (μ := P.restrict (v.xi ⁻¹' {b})) (g := v.w) (f := fun w => P0 E F w.1.1) hS'
      (mP0.comp measurable_fst).aestronglyMeasurable v.mw.aemeasurable
    rw [show (fun ω => P0 E F (v.x ω)) = fun ω => (fun w : (X × N) × (ℝ × ℝ) => P0 E F w.1.1) (v.w ω) from rfl,
      ← c2, v.B1m b, setIntegral_withDensity_eq_setIntegral_toReal_smul mpiw.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hS']
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (v.pb0 b w.1)]
  rw [l1, v.B1b b (hA.inter hS'), r1]
  rw [← integral_indicator (hA.inter hS'), ← integral_indicator hS']
  have i1 : Integrable ((A ∩ Prod.fst ⁻¹' S).indicator fun w => v.pb b w.1) L :=
    (integrable_of_bdd mpiw 1 fun w => by rw [abs_of_nonneg (v.pb0 _ _)]; exact v.pb1 _ _).indicator
      (hA.inter hS')
  have i2 : Integrable ((Prod.fst ⁻¹' S).indicator fun w : (X × N) × (ℝ × ℝ) => v.pb b w.1 * P0 E F w.1.1) L :=
    (integrable_of_bdd (mpiw.mul (mP0.comp measurable_fst)) 1 fun w => by
      have a := v.pb0 b w.1; have b' := v.pb1 b w.1; obtain ⟨c, d⟩ := bd w.1.1
      change |v.pb b w.1 * P0 E F w.1.1| ≤ 1
      rw [abs_of_nonneg (mul_nonneg a c)]; nlinarith).indicator hS'
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases h : z ∈ S
  · have e1 : (fun e => (A ∩ Prod.fst ⁻¹' S).indicator (fun w => v.pb b w.1) (z, e))
        = fun e => v.pb b z * A.indicator (fun _ => (1 : ℝ)) (z, e) := by
      funext e; by_cases k : (z, e) ∈ A <;> simp [Set.indicator, h, k]
    simp only [e1, integral_const_mul, int_ind hA, P0eq]
    simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- **Random variables to mechanisms.** If the assumptions hold, there are selection mechanisms in the sense
of `Mech` that generate the distribution of the outcome given `(x,n)`, and hence given `x`. -/
theorem to_mech (hF : NoTies F) : ∃ m : Mech E, m.pi = v.pi ∧
    (∀ y (S : Set (X × N)), MeasurableSet S → P.real {ω | v.Y ω = y ∧ (v.x ω, v.n ω) ∈ S} =
      ∫ z in S, m.cond F y z ∂(μ.prod κ)) ∧
    ∀ y (B : Set X), MeasurableSet B → P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} =
      ∫ x in B, m.gen F κ y x ∂μ := by
  classical
  let L := (μ.prod κ).prod F
  let Q : Bool → Bool × Bool → Measure ((X × N) × (ℝ × ℝ)) := fun b y =>
    (P.restrict (v.xi ⁻¹' {b} ∩ v.Y ⁻¹' {y})).map v.w
  have mby : ∀ b y, MeasurableSet (v.xi ⁻¹' {b} ∩ v.Y ⁻¹' {y}) := fun b y =>
    (v.mxi (measurableSet_singleton _)).inter (v.mY (measurableSet_singleton _))
  have Qap : ∀ b y S, MeasurableSet S → (Q b y).real S = P.real (v.w ⁻¹' S ∩ (v.xi ⁻¹' {b} ∩ v.Y ⁻¹' {y})) := by
    intro b y S hS
    rw [map_measureReal_apply v.mw hS, measureReal_restrict_apply (v.mw hS)]
  have Qac : ∀ b y, Q b y ≪ L := by
    intro b y
    have : L = P.map v.w := v.law.symm
    rw [this]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map v.mw
  have : ∀ b y, IsFiniteMeasure (Q b y) := fun b y => by dsimp only [Q]; infer_instance
  let g : Bool → Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun b y w => ((Q b y).rnDeriv L w).toReal
  have mg : ∀ b y, Measurable (g b y) := fun b y => (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have g0 : ∀ b y w, 0 ≤ g b y w := fun b y w => ENNReal.toReal_nonneg
  have ig : ∀ b y, Integrable (g b y) L := fun b y => Measure.integrable_toReal_rnDeriv
  have gS : ∀ b y S, ∫ w in S, g b y w ∂L = (Q b y).real S := fun b y S =>
    Measure.setIntegral_toReal_rnDeriv (Qac b y) S
  -- the densities add up to `Pr(ξ = b | x, n)`
  have gsum : ∀ b, ∀ᵐ w ∂L, ∑ y, g b y w = v.pb b w.1 := by
    intro b
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun S _ _ => (integrable_finsetSum _ fun y _ => ig b y).integrableOn)
      (fun S _ _ => (integrable_of_bdd ((v.mpb b).comp measurable_fst) 1 fun w => by
        rw [Function.comp, abs_of_nonneg (v.pb0 _ _)]; exact v.pb1 _ _).integrableOn) ?_
    intro S hS _
    rw [integral_finsetSum _ fun y _ => (ig b y).integrableOn]
    simp only [gS, Qap _ _ _ hS]
    refine Eq.trans ?_ (v.B1b b hS)
    rw [← measureReal_biUnion_finset]
    · congr 1; ext ω; simp; tauto
    · intro y _ y' _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨-, -, h⟩ ⟨-, -, h'⟩
      exact hne (h.symm.trans h')
    · intro y _; exact (v.mw hS).inter (mby b y)
  -- they vanish where the outcome is not a prediction
  let T : Bool → Bool × Bool → Set ((X × N) × (ℝ × ℝ)) := fun b y =>
    if b then E.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y)
    else E.ev (fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) y)
  have mT : ∀ b y, MeasurableSet (T b y) := by
    intro b y; cases b
    · exact E.meas_psne y
    · exact E.meas_jpm y
  have gsupp : ∀ b y, ∀ᵐ w ∂L, w ∉ T b y → g b y w = 0 := by
    intro b y
    have z : ∫ w in (T b y)ᶜ, g b y w ∂L = 0 := by
      rw [gS, Qap _ _ _ (mT b y).compl, measureReal_eq_zero_iff]
      have : ∀ᵐ ω ∂P, ω ∉ v.w ⁻¹' (T b y)ᶜ ∩ (v.xi ⁻¹' {b} ∩ v.Y ⁻¹' {y}) := by
        filter_upwards [v.jpm, v.psne] with ω h1 h2
        rintro ⟨p, q, r⟩
        refine p ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at q r
        subst r
        cases b
        · exact h2 q
        · exact h1 q
      rw [ae_iff] at this; simp only [not_not] at this; exact this
    have := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w => g0 b y w)
      (ig b y).integrableOn).1 z
    exact (ae_restrict_iff' (mT b y).compl).1 this
  -- fallback selections
  obtain ⟨sC, c1, c2, c3, c4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => T true y) (mT true) (fun w => jpm_exists (E.h1 w.1) (E.h2 w.1))
  obtain ⟨sN, n1, n2, n3, n4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => T false y) (mT false) (fun w => psne_exists (E.h1 w.1) (E.h2 w.1))
  let s : Bool → Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun b => if b then sC else sN
  have hs : ∀ b, (∀ y, Measurable (s b y)) ∧ (∀ y w, 0 ≤ s b y w) ∧ (∀ w, ∑ y, s b y w = 1) ∧
      ∀ y w, w ∉ T b y → s b y w = 0 := by
    intro b; cases b
    exacts [⟨n1, n2, n3, n4⟩, ⟨c1, c2, c3, c4⟩]
  let G : Bool → Set ((X × N) × (ℝ × ℝ)) := fun b =>
    {w | 0 < v.pb b w.1} ∩ ({w | ∑ y, g b y w = v.pb b w.1} ∩ ⋂ y, (T b y ∪ {w | g b y w = 0}))
  have mG : ∀ b, MeasurableSet (G b) := fun b =>
    (measurableSet_lt measurable_const ((v.mpb b).comp measurable_fst)).inter
      ((measurableSet_eq_fun (Finset.measurable_sum _ fun y _ => mg b y) ((v.mpb b).comp measurable_fst)).inter
        (MeasurableSet.iInter fun y => (mT b y).union (measurableSet_eq_fun (mg b y) measurable_const)))
  let r : Bool → Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun b y =>
    (G b).piecewise (fun w => g b y w / v.pb b w.1) (s b y)
  have mr : ∀ b y, Measurable (r b y) := fun b y =>
    ((mg b y).div ((v.mpb b).comp measurable_fst)).piecewise (mG b) ((hs b).1 y)
  have r0 : ∀ b y w, 0 ≤ r b y w := by
    intro b y w
    by_cases h : w ∈ G b
    · simp only [r, Set.piecewise_eq_of_mem _ _ _ h]; exact div_nonneg (g0 _ _ _) (v.pb0 _ _)
    · simp only [r, Set.piecewise_eq_of_notMem _ _ _ h]; exact (hs b).2.1 y w
  have r1 : ∀ b w, ∑ y, r b y w = 1 := by
    intro b w
    by_cases h : w ∈ G b
    · simp only [r, Set.piecewise_eq_of_mem _ _ _ h, ← Finset.sum_div]
      rw [show ∑ y, g b y w = v.pb b w.1 from h.2.1]; exact div_self (ne_of_gt h.1)
    · simp only [r, Set.piecewise_eq_of_notMem _ _ _ h]; exact (hs b).2.2.1 w
  have rs : ∀ b y w, w ∉ T b y → r b y w = 0 := by
    intro b y w hw
    by_cases h : w ∈ G b
    · simp only [r, Set.piecewise_eq_of_mem _ _ _ h]
      rw [show g b y w = 0 from (Set.mem_iInter.1 h.2.2 y).resolve_left hw, zero_div]
    · simp only [r, Set.piecewise_eq_of_notMem _ _ _ h]; exact (hs b).2.2.2 y w hw
  have rg : ∀ b y, ∀ᵐ w ∂L, v.pb b w.1 * r b y w = g b y w := by
    intro b y
    filter_upwards [gsum b, ae_all_iff.2 (gsupp b)] with w h1 h2
    by_cases h : 0 < v.pb b w.1
    · have hG : w ∈ G b := ⟨h, h1, Set.mem_iInter.2 fun y => by
        by_cases k : w ∈ T b y
        exacts [Or.inl k, Or.inr (h2 y k)]⟩
      simp only [r, Set.piecewise_eq_of_mem _ _ _ hG]; exact mul_div_cancel₀ _ h.ne'
    · have z : v.pb b w.1 = 0 := le_antisymm (not_lt.1 h) (v.pb0 _ _)
      rw [z] at h1 ⊢
      rw [zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => g0 b y w).1 h1 y (Finset.mem_univ y)).symm
  let m : Mech E :=
    { pi := v.pi, rC := r true, rN := r false, mpi := v.mpi, pi0 := v.pi0, pi1 := v.pi1
      mC := mr true, mN := mr false, C0 := r0 true, N0 := r0 false, C1 := r1 true, N1 := r1 false
      Cs := rs true, Ns := rs false }
  have mo : ∀ y, Measurable (m.out y) := fun y => ((v.mpi.comp measurable_fst).mul (mr true y)).add
      ((measurable_const.sub (v.mpi.comp measurable_fst)).mul (mr false y))
  have oa : ∀ y, ∀ᵐ w ∂L, m.out y w = g true y w + g false y w := by
    intro y
    filter_upwards [rg true y, rg false y] with w h1 h2
    rw [← h1, ← h2]; rfl
  have io : ∀ y, Integrable (m.out y) L := fun y => by
    refine ((ig true y).add (ig false y)).congr ?_
    filter_upwards [oa y] with w h using h.symm
  have main : ∀ y (S : Set (X × N)), MeasurableSet S →
      P.real {ω | v.Y ω = y ∧ (v.x ω, v.n ω) ∈ S} = ∫ z in S, m.cond F y z ∂(μ.prod κ) := by
    intro y S hS
    have hS' : MeasurableSet (Prod.fst ⁻¹' S : Set ((X × N) × (ℝ × ℝ))) := measurable_fst hS
    have a1 : ∫ w in (Prod.fst ⁻¹' S : Set ((X × N) × (ℝ × ℝ))), m.out y w ∂L
        = ∫ z in S, m.cond F y z ∂(μ.prod κ) := by
      have : (Prod.fst ⁻¹' S : Set ((X × N) × (ℝ × ℝ))) = S ×ˢ Set.univ := by ext; simp
      rw [this, setIntegral_prod _ (io y).integrableOn]
      simp only [Measure.restrict_univ]; rfl
    rw [← a1, integral_congr_ae (ae_restrict_of_ae (oa y)),
      integral_add (ig true y).integrableOn (ig false y).integrableOn, gS, gS, Qap _ _ _ hS', Qap _ _ _ hS',
      ← measureReal_union]
    · congr 1; ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, w]
      cases v.xi ω <;> simp <;> tauto
    · rw [Set.disjoint_left]
      rintro ω ⟨-, h, -⟩ ⟨-, h', -⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h h'
      rw [h] at h'; cases h'
    · exact (v.mw hS').inter (mby _ _)
  refine ⟨m, rfl, main, fun y B hB => ?_⟩
  have h := main y (B ×ˢ Set.univ) (hB.prod MeasurableSet.univ)
  have e1 : {ω | v.Y ω = y ∧ (v.x ω, v.n ω) ∈ B ×ˢ (Set.univ : Set N)} = {ω | v.Y ω = y ∧ v.x ω ∈ B} := by
    ext ω; simp
  rw [e1] at h
  rw [h, setIntegral_prod]
  · simp only [Measure.restrict_univ]; rfl
  · exact (integrable_of_bdd (cond_meas hF m y) 1 fun z => by
      rw [abs_of_nonneg (cond_bdd F m y z).1]; exact (cond_bdd F m y z).2).integrableOn

end RV

/-- **Mechanisms to random variables.** Every selection mechanism is realized by random variables that satisfy
the assumptions. -/
theorem from_mech (hF : NoTies F) (m : Mech E) :
    ∃ (P : Measure (((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RV E F μ κ P), v.pi = m.pi ∧ ∀ y (B : Set X), MeasurableSet B →
        P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, m.gen F κ y x ∂μ := by
  classical
  let L := (μ.prod κ).prod F
  let f : Bool → Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun b y w =>
    if b then m.pi w.1 * m.rC y w else (1 - m.pi w.1) * m.rN y w
  have mpw : Measurable fun w : (X × N) × (ℝ × ℝ) => m.pi w.1 := m.mpi.comp measurable_fst
  have mf : ∀ b y, Measurable (f b y) := by
    intro b y; cases b
    · exact (measurable_const.sub mpw).mul (m.mN y)
    · exact mpw.mul (m.mC y)
  have f0 : ∀ b y w, 0 ≤ f b y w := by
    intro b y w; cases b
    · exact mul_nonneg (by linarith [m.pi1 w.1]) (m.N0 _ _)
    · exact mul_nonneg (m.pi0 _) (m.C0 _ _)
  have f1 : ∀ b y w, f b y w ≤ 1 := by
    intro b y w; cases b
    · exact mul_le_one₀ (by linarith [m.pi0 w.1]) (m.N0 _ _) (m.N_le _ _)
    · exact mul_le_one₀ (m.pi1 _) (m.C0 _ _) (m.C_le _ _)
  have fi : ∀ b y, Integrable (f b y) L := fun b y => integrable_of_bdd (mf b y) 1 fun w => by
    rw [abs_of_nonneg (f0 _ _ _)]; exact f1 _ _ _
  have fsT : ∀ w, ∑ y, f true y w = m.pi w.1 := fun w => by
    change ∑ y, m.pi w.1 * m.rC y w = _
    rw [← Finset.mul_sum, m.C1, mul_one]
  have fsF : ∀ w, ∑ y, f false y w = 1 - m.pi w.1 := fun w => by
    change ∑ y, (1 - m.pi w.1) * m.rN y w = _
    rw [← Finset.mul_sum, m.N1, mul_one]
  let ι : Bool × (Bool × Bool) → (X × N) × (ℝ × ℝ) → ((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)) :=
    fun c w => (w, c)
  have mι : ∀ c, Measurable (ι c) := fun c => measurable_prodMk_right
  let P : Measure (((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool))) :=
    ∑ c, (L.withDensity fun w => ENNReal.ofReal (f c.1 c.2 w)).map (ι c)
  have Pap : ∀ S, MeasurableSet S → P S = ENNReal.ofReal (∑ c, ∫ w in ι c ⁻¹' S, f c.1 c.2 w ∂L) := by
    intro S hS
    rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg
      fun c _ => integral_nonneg_of_ae (Eventually.of_forall fun w => f0 _ _ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Measure.map_apply (mι c) hS, withDensity_apply _ (mι c hS),
      ofReal_integral_eq_lintegral_ofReal (fi _ _).integrableOn (Eventually.of_forall fun w => f0 _ _ _)]
  have Pr : ∀ S, MeasurableSet S → P.real S = ∑ c, ∫ w in ι c ⁻¹' S, f c.1 c.2 w ∂L := by
    intro S hS
    rw [Measure.real, Pap S hS, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun c _ => integral_nonneg_of_ae (Eventually.of_forall fun w => f0 _ _ _)
  have tot : ∀ S : Set ((X × N) × (ℝ × ℝ)), MeasurableSet S →
      ∑ c : Bool × (Bool × Bool), ∫ w in S, f c.1 c.2 w ∂L = L.real S := by
    intro S hS
    rw [← integral_finsetSum _ fun c _ => (fi _ _).integrableOn]
    have : ∀ w, ∑ c : Bool × (Bool × Bool), f c.1 c.2 w = 1 := fun w => by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, fsT, fsF]; ring
    simp [this]
  have hP : IsProbabilityMeasure P := ⟨by
    rw [Pap _ MeasurableSet.univ]
    simp only [Set.preimage_univ]
    rw [tot _ MeasurableSet.univ]; simp [L]⟩
  have law : P.map Prod.fst = L := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS, Pap _ (measurable_fst hS)]
    have : ∀ c, ι c ⁻¹' (Prod.fst ⁻¹' S) = S := fun c => rfl
    simp only [this]
    rw [tot S hS, ofReal_measureReal]
  have beh : ∀ (b : Bool) (T : Bool × Bool → Set ((X × N) × (ℝ × ℝ))), (∀ y, MeasurableSet (T y)) →
      (∀ y w, w ∉ T y → f b y w = 0) → ∀ᵐ ω ∂P, ω.2.1 = b → ω.1 ∈ T ω.2.2 := by
    intro b T mT h
    have e : {ω : ((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)) | ¬ (ω.2.1 = b → ω.1 ∈ T ω.2.2)}
        = ⋃ y, (T y)ᶜ ×ˢ {(b, y)} := by
      ext ⟨w, c, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff,
        Prod.mk.injEq]
      constructor
      · intro k; push Not at k; exact ⟨y, k.2, k.1, rfl⟩
      · rintro ⟨y', k1, k2, k3⟩ k; subst k3; exact k1 (k k2)
    rw [ae_iff, e, measure_iUnion_null_iff]
    intro y
    rw [Pap _ ((mT y).compl.prod (measurableSet_singleton _)), ENNReal.ofReal_eq_zero]
    refine le_of_eq (Finset.sum_eq_zero fun c _ => ?_)
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    obtain ⟨k1, k2⟩ := hw
    rw [show c = (b, y) from k2]; exact h y w k1
  let v : RV E F μ κ P :=
    { x := fun ω => ω.1.1.1, n := fun ω => ω.1.1.2, e := fun ω => ω.1.2, xi := fun ω => ω.2.1
      Y := fun ω => ω.2.2
      mx := measurable_fst.comp (measurable_fst.comp measurable_fst)
      mn := measurable_snd.comp (measurable_fst.comp measurable_fst)
      me := measurable_snd.comp measurable_fst
      mxi := measurable_fst.comp measurable_snd
      mY := measurable_snd.comp measurable_snd
      law := law
      pi := m.pi, mpi := m.mpi, pi0 := m.pi0, pi1 := m.pi1
      B1 := by
        intro S hS
        have e : {ω : ((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)) | ω.2.1 = true ∧ ω.1 ∈ S}
            = S ×ˢ (Prod.fst ⁻¹' {true}) := by
          ext ω; exact ⟨fun ⟨p, q⟩ => ⟨q, p⟩, fun ⟨p, q⟩ => ⟨q, p⟩⟩
        change P.real {ω : ((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)) | ω.2.1 = true ∧ ω.1 ∈ S} = _
        rw [e, Pr _ (hS.prod (measurable_fst (measurableSet_singleton _))), Fintype.sum_prod_type,
          Fintype.sum_bool]
        have k1 : ∀ y, ι (true, y) ⁻¹' (S ×ˢ (Prod.fst ⁻¹' {true})) = S := fun y => by
          ext w; simp [ι]
        have k2 : ∀ y, ι (false, y) ⁻¹' (S ×ˢ (Prod.fst ⁻¹' {true})) = ∅ := fun y => by
          ext w; simp [ι]
        simp only [k1, k2, setIntegral_empty, Finset.sum_const_zero, add_zero]
        rw [← integral_finsetSum _ fun y _ => (fi _ _).integrableOn]
        simp only [fsT]; rfl
      jpm := beh true _ E.meas_jpm fun y w h => by
        change m.pi w.1 * m.rC y w = 0; rw [m.Cs y w h, mul_zero]
      psne := beh false _ E.meas_psne fun y w h => by
        change (1 - m.pi w.1) * m.rN y w = 0; rw [m.Ns y w h, mul_zero] }
  refine ⟨P, hP, v, rfl, fun y B hB => ?_⟩
  have hS : MeasurableSet ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) :=
    (hB.prod MeasurableSet.univ).prod MeasurableSet.univ
  have e : {ω | v.Y ω = y ∧ v.x ω ∈ B} =
      ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) ×ˢ (Prod.snd ⁻¹' {y}) := by
    ext ω; simp [v, and_comm]
  rw [e, Pr _ (hS.prod (measurable_snd (measurableSet_singleton _))), Fintype.sum_prod_type, Fintype.sum_bool]
  have k : ∀ b, ∑ y', ∫ w in ι (b, y') ⁻¹' (((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) ×ˢ
      (Prod.snd ⁻¹' {y})), f b y' w ∂L
      = ∫ w in ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))), f b y w ∂L := by
    intro b
    rw [Finset.sum_eq_single y]
    · congr 2; ext w; simp [ι]
    · intro y' _ hne
      have : ι (b, y') ⁻¹' (((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) ×ˢ
          (Prod.snd ⁻¹' {y})) = ∅ := by ext w; simp [ι, hne]
      rw [this, setIntegral_empty]
    · simp
  rw [k true, k false, ← integral_add (fi _ _).integrableOn (fi _ _).integrableOn]
  change ∫ w in ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))), m.out y w ∂L = _
  have io : Integrable (m.out y) L := (fi true y).add (fi false y)
  rw [setIntegral_prod _ io.integrableOn, Measure.restrict_univ]
  change ∫ z in B ×ˢ Set.univ, m.cond F y z ∂(μ.prod κ) = _
  rw [setIntegral_prod]
  · simp only [Measure.restrict_univ]; rfl
  · exact (integrable_of_bdd (cond_meas hF m y) 1 fun z => by
      rw [abs_of_nonneg (cond_bdd F m y z).1]; exact (cond_bdd F m y z).2).integrableOn

end

end EntryGame
