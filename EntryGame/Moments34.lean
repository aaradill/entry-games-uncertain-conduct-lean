import EntryGame.Final
import EntryGame.P35Gen

/-! The coverage of the one-step and of the two-step confidence sets, for the moment functions of the paper,
in one statement each.

The class of pairs (parameter value, distribution of the observed data) is defined through the model: a
distribution `Fw` of `W = (Y, x)`, where `x` collects the observed covariates, belongs to the class with the
parameter value `θ` if there are random variables that satisfy the assumptions of the model at `θ` and give
`(Y, x)` the distribution `Fw`. The moment functions are the equality for the outcome `(0,0)` and the
inequalities for finitely many unit directions, times instruments with values in `[0,1]`. That these moment
functions are measurable and bounded by 2, and that their means have the right signs under every element of
the class, is proved here. -/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Finset
open scoped ENNReal

namespace EntryGame

universe w

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- The indicator `1{Y = y}` -/
def indW (y Y : Bool × Bool) : ℝ := if Y = y then 1 else 0

/-- The expectation over `ν` of the largest of the values of the direction `u` at the three vertices of the
triangle of predictions, at the observed covariates `x`. -/
noncomputable def suppU (E : Env X N) (Fe : Measure (ℝ × ℝ)) (κ : Measure N) (u : Fin 3 → ℝ) (x : X) : ℝ :=
  ∫ n, max (dot u fun y => pC E Fe y (x, n)) (max (dot u fun y => pN1 E Fe y (x, n))
    (dot u fun y => pN2 E Fe y (x, n))) ∂κ

variable {J G : Type*} [Fintype J] [Fintype G] [DecidableEq J] [DecidableEq G]

/-- The moment functions, each multiplied by an instrument, at one observation `W = (Y, x)`. The index
`(none, c)` is the equality for `(0,0)`, `(1{Y = (0,0)} - P0(x)) g_c(x)`. The index `(some j, c)` is the
inequality in the direction `U x j`, `(suppU(U x j)(x) - (U x j)'d) g_c(x)`, where `d` collects the indicators
of `(1,0)`, `(0,1)` and `(1,1)`. Directions and instruments may depend on `x`. -/
noncomputable def momU (E : Env X N) (Fe : Measure (ℝ × ℝ)) (κ : Measure N) (U : X → J → Fin 3 → ℝ)
    (g : G → X → ℝ) (W : (Bool × Bool) × X) (i : Option J × G) : ℝ :=
  match i.1 with
  | none => (indW (false, false) W.1 - P0 E Fe W.2) * g i.2 W.2
  | some j => (suppU E Fe κ (U W.2 j) W.2 - dot (U W.2 j) fun y => indW y W.1) * g i.2 W.2

lemma momU_none (E : Env X N) (Fe : Measure (ℝ × ℝ)) (κ : Measure N) (U : X → J → Fin 3 → ℝ)
    (g : G → X → ℝ) (Y : Bool × Bool) (x : X) (c : G) :
    momU E Fe κ U g (Y, x) (none, c) = (indW (false, false) Y - P0 E Fe x) * g c x := rfl

lemma momU_some (E : Env X N) (Fe : Measure (ℝ × ℝ)) (κ : Measure N) (U : X → J → Fin 3 → ℝ)
    (g : G → X → ℝ) (Y : Bool × Bool) (x : X) (j : J) (c : G) :
    momU E Fe κ U g (Y, x) (some j, c) =
      (suppU E Fe κ (U x j) x - dot (U x j) fun y => indW y Y) * g c x := rfl

/-- `Fw`, a distribution of `W = (Y, x)`, is generated at the parameter value whose primitives are `E` and
whose distribution of the payoff shocks is `Fe`: `Fe` is a probability distribution without ties, and on some
probability space there are random variables `(x, ν, ε, ξ, Y)` that satisfy the assumptions of the model
(the structure `RV`: `ν` with the known distribution `κ`, the observed covariates, `ν` and `ε` independent,
nonnegative strategic-interaction effects, behavioral selection that given `(x, ν)` does not depend on `ε`,
optimal joint play when `ξ` selects it and a pure-strategy Nash equilibrium otherwise, with any selection
among equilibria) and give `(Y, x)` the distribution `Fw`. -/
def GenAt (κ : Measure N) (E : Env X N) (Fe : Measure (ℝ × ℝ)) (Fw : Measure ((Bool × Bool) × X)) : Prop :=
  IsProbabilityMeasure Fe ∧ NoTies Fe ∧ ∃ (μ : Measure X) (_ : IsProbabilityMeasure μ) (Ω : Type w)
    (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (v : RV E Fe μ κ P),
    P.map (fun ω => (v.Y ω, v.x ω)) = Fw

/-! Elementary facts -/

lemma indW_nonneg (y Y : Bool × Bool) : 0 ≤ indW y Y := by unfold indW; split_ifs <;> norm_num
lemma indW_le_one (y Y : Bool × Bool) : indW y Y ≤ 1 := by unfold indW; split_ifs <;> norm_num
lemma meas_indW (y : Bool × Bool) : Measurable (indW y) := measurable_of_countable _

lemma sum_mul_indW (q : Bool × Bool → ℝ) (y0 : Bool × Bool) : ∑ y, q y * indW y0 y = q y0 := by
  simp [indW]

lemma sum_indW (Y : Bool × Bool) : ∑ y, indW y Y = 1 := by
  simp [indW]

lemma sum_dot_indW (q : Bool × Bool → ℝ) (u : Fin 3 → ℝ) :
    ∑ y, q y * dot u (fun y' => indW y' y) = dot u q := by
  simp only [dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ y, q y * (u k * indW (yo k) y) = u k * (q y * indW (yo k) y) := fun y => by ring
  simp only [e, ← Finset.mul_sum, sum_mul_indW]

/-- a unit vector has coordinates in `[-1,1]` -/
lemma unit_le {u : Fin 3 → ℝ} (hu : ∑ k, u k ^ 2 = 1) (k : Fin 3) : |u k| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← hu]
  exact Finset.single_le_sum (f := fun k => u k ^ 2) (fun i _ => sq_nonneg (u i)) (Finset.mem_univ k)

/-- `|u'p| ≤ 1` when the coordinates of `u` lie in `[-1,1]` and `p` is a vector of probabilities that add up
to at most one -/
lemma abs_dot_le {u : Fin 3 → ℝ} {p : Bool × Bool → ℝ} (hu : ∀ k, |u k| ≤ 1) (h0 : ∀ j, 0 ≤ p (yo j))
    (h1 : ∑ j, p (yo j) ≤ 1) : |dot u p| ≤ 1 := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) h1)
  rw [abs_mul, abs_of_nonneg (h0 j)]
  exact mul_le_of_le_one_left (h0 j) (hu j)

/-- `|u'd| ≤ 1` for the vector `d` of indicators of `(1,0)`, `(0,1)` and `(1,1)` -/
lemma abs_dot_indW {u : Fin 3 → ℝ} (hu : ∀ k, |u k| ≤ 1) (Y : Bool × Bool) :
    |dot u fun y => indW y Y| ≤ 1 := by
  obtain ⟨y1, y2⟩ := Y
  cases y1 <;> cases y2 <;> simp [dot, yo, indW, Fin.sum_univ_three] <;> exact hu _

lemma simplex_yo {p : Bool × Bool → ℝ} (h0 : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) :
    (∀ j, 0 ≤ p (yo j)) ∧ ∑ j, p (yo j) ≤ 1 := by
  refine ⟨fun j => h0 _, ?_⟩
  have := sum_yo p
  linarith [h0 (false, false)]

lemma meas_dotW {Z : Type*} [MeasurableSpace Z] {u : Z → Fin 3 → ℝ} {p : Z → Bool × Bool → ℝ}
    (hu : ∀ k, Measurable fun z => u z k) (hp : ∀ y, Measurable fun z => p z y) :
    Measurable fun z => dot (u z) (p z) := by
  unfold dot
  exact Finset.measurable_sum _ fun k _ => (hu k).mul (hp _)

lemma meas_P0 (E : Env X N) (Fe : Measure (ℝ × ℝ)) [IsProbabilityMeasure Fe] : Measurable (P0 E Fe) := by
  have hS : MeasurableSet {p : X × (ℝ × ℝ) | E.t1 p.1 < p.2.1 ∧ E.t2 p.1 < p.2.2} :=
    (measurableSet_lt (E.mt1.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (E.mt2.comp measurable_fst) (measurable_snd.comp measurable_snd))
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

section model
variable {E : Env X N} {Fe : Measure (ℝ × ℝ)} [IsProbabilityMeasure Fe] {κ : Measure N}
  [IsProbabilityMeasure κ]

/-- Every mixture of the three vertices is a probability distribution of the outcome. -/
lemma mix_simplex (hF : NoTies Fe) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (z : X × N) :
    (∀ y, 0 ≤ a * pC E Fe y z + (1 - a) * (b * pN1 E Fe y z + (1 - b) * pN2 E Fe y z)) ∧
    ∑ y, (a * pC E Fe y z + (1 - a) * (b * pN1 E Fe y z + (1 - b) * pN2 E Fe y z)) = 1 := by
  obtain ⟨m, -, hm⟩ := exists_mech (E := E) hF (fun _ => a) (fun _ => b) measurable_const
    measurable_const (fun _ => ha0) (fun _ => ha1) (fun _ => hb0) (fun _ => hb1)
  have hm' : ∀ y, m.cond Fe y z =
      a * pC E Fe y z + (1 - a) * (b * pN1 E Fe y z + (1 - b) * pN2 E Fe y z) := fun y => hm y z
  refine ⟨fun y => ?_, ?_⟩
  · rw [← hm' y]; exact (cond_bdd Fe m y z).1
  · exact (Finset.sum_congr rfl fun y _ => (hm' y).symm).trans (cond_sum Fe m z)

/-- The values of a direction with coordinates in `[-1,1]` at the three vertices lie in `[-1,1]`. -/
lemma vertex_dot (hF : NoTies Fe) {u : Fin 3 → ℝ} (hu : ∀ k, |u k| ≤ 1) (z : X × N) :
    |dot u (fun y => pC E Fe y z)| ≤ 1 ∧ |dot u (fun y => pN1 E Fe y z)| ≤ 1 ∧
      |dot u (fun y => pN2 E Fe y z)| ≤ 1 := by
  obtain ⟨c0, c1⟩ := mix_simplex (E := E) hF (a := 1) (b := 1) zero_le_one le_rfl zero_le_one le_rfl z
  obtain ⟨n0, n1⟩ := mix_simplex (E := E) hF (a := 0) (b := 1) le_rfl zero_le_one zero_le_one le_rfl z
  obtain ⟨m0, m1⟩ := mix_simplex (E := E) hF (a := 0) (b := 0) le_rfl zero_le_one le_rfl zero_le_one z
  simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add] at c0 c1 n0 n1 m0 m1
  refine ⟨?_, ?_, ?_⟩
  · have s := simplex_yo (p := fun y => pC E Fe y z) c0 c1
    exact abs_dot_le hu s.1 s.2
  · have s := simplex_yo (p := fun y => pN1 E Fe y z) n0 n1
    exact abs_dot_le hu s.1 s.2
  · have s := simplex_yo (p := fun y => pN2 E Fe y z) m0 m1
    exact abs_dot_le hu s.1 s.2

lemma suppU_bdd (hF : NoTies Fe) {u : Fin 3 → ℝ} (hu : ∀ k, |u k| ≤ 1) (x : X) :
    |suppU E Fe κ u x| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := κ)
    (f := fun n => max (dot u fun y => pC E Fe y (x, n)) (max (dot u fun y => pN1 E Fe y (x, n))
      (dot u fun y => pN2 E Fe y (x, n)))) (C := 1) (ae_of_all _ fun n => by
        obtain ⟨a, b, c⟩ := vertex_dot (E := E) hF hu (x, n)
        rw [Real.norm_eq_abs]
        exact abs_max_le_max_abs_abs.trans (max_le a (abs_max_le_max_abs_abs.trans (max_le b c))))
  simpa [suppU] using this

lemma meas_suppU {U : X → Fin 3 → ℝ} (hU : ∀ k, Measurable fun x => U x k) :
    Measurable fun x => suppU E Fe κ (U x) x := by
  have a : ∀ k, Measurable fun z : X × N => U z.1 k := fun k => (hU k).comp measurable_fst
  have h : Measurable fun z : X × N => max (dot (U z.1) fun y => pC E Fe y z)
      (max (dot (U z.1) fun y => pN1 E Fe y z) (dot (U z.1) fun y => pN2 E Fe y z)) :=
    (meas_dotW (p := fun z y => pC E Fe y z) a fun y => meas_pC E Fe y).max
      ((meas_dotW (p := fun z y => pN1 E Fe y z) a fun y => meas_pN1 E Fe y).max
        (meas_dotW (p := fun z y => pN2 E Fe y z) a fun y => meas_pN2 E Fe y))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma meas_momU {U : X → J → Fin 3 → ℝ} (hU : ∀ j k, Measurable fun x => U x j k) {g : G → X → ℝ}
    (hg : ∀ c, Measurable (g c)) : Measurable (momU E Fe κ U g) := by
  refine measurable_pi_iff.2 fun i => ?_
  obtain ⟨_ | j, c⟩ := i
  · exact (((meas_indW (false, false)).comp measurable_fst).sub
      ((meas_P0 E Fe).comp measurable_snd)).mul ((hg c).comp measurable_snd)
  · have h1 : Measurable fun W : (Bool × Bool) × X => suppU E Fe κ (U W.2 j) W.2 :=
      (meas_suppU (E := E) (Fe := Fe) (κ := κ) (U := fun x => U x j) fun k => hU j k).comp
        measurable_snd
    have hu : ∀ k, Measurable fun W : (Bool × Bool) × X => U W.2 j k := fun k =>
      (hU j k).comp measurable_snd
    have hp : ∀ y, Measurable fun W : (Bool × Bool) × X => indW y W.1 := fun y =>
      (meas_indW y).comp measurable_fst
    have h2 : Measurable fun W : (Bool × Bool) × X => dot (U W.2 j) fun y => indW y W.1 := by
      unfold dot
      exact Finset.measurable_sum _ fun k _ => (hu k).mul (hp _)
    exact (h1.sub h2).mul ((hg c).comp measurable_snd)

/-- The moment functions times the instruments are bounded by 2. -/
lemma momU_bdd (hF : NoTies Fe) {U : X → J → Fin 3 → ℝ} (hU1 : ∀ x j, ∑ k, U x j k ^ 2 = 1)
    {g : G → X → ℝ} (hg0 : ∀ c x, 0 ≤ g c x) (hg1 : ∀ c x, g c x ≤ 1) (W : (Bool × Bool) × X)
    (i : Option J × G) : |momU E Fe κ U g W i| ≤ 2 := by
  have hb : ∀ {a b : ℝ}, |a| ≤ 2 → 0 ≤ b → b ≤ 1 → |a * b| ≤ 2 := fun {a b} ha hb0 hb1 => by
    rw [abs_mul, abs_of_nonneg hb0]; nlinarith [abs_nonneg a]
  obtain ⟨Y, x⟩ := W
  obtain ⟨_ | j, c⟩ := i
  · rw [momU_none]
    refine hb ?_ (hg0 c x) (hg1 c x)
    have a0 := indW_nonneg (false, false) Y; have a1 := indW_le_one (false, false) Y
    have b0 : 0 ≤ P0 E Fe x := by unfold P0; exact measureReal_nonneg
    have b1 : P0 E Fe x ≤ 1 := by unfold P0; exact measureReal_le_one
    rw [abs_le]; constructor <;> linarith
  · rw [momU_some]
    refine hb ?_ (hg0 c x) (hg1 c x)
    have hu := unit_le (hU1 x j)
    have a := suppU_bdd (E := E) (κ := κ) hF hu x
    have b := abs_dot_indW hu Y
    have := abs_sub (suppU E Fe κ (U x j) x) (dot (U x j) fun y => indW y Y)
    linarith

section rv
variable {μ : Measure X} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The distribution of the observed covariates is `μ` -/
lemma map_xW (v : RV E Fe μ κ P) : P.map v.x = μ := by
  have h1 : Measurable fun p : (X × N) × (ℝ × ℝ) => p.1.1 := measurable_fst.comp measurable_fst
  have h : (P.map fun ω => ((v.x ω, v.n ω), v.e ω)).map (fun p : (X × N) × (ℝ × ℝ) => p.1.1) =
      P.map v.x := Measure.map_map h1 (v.mw : Measurable fun ω => ((v.x ω, v.n ω), v.e ω))
  rw [← h, v.law]
  have h2 : (((μ.prod κ).prod Fe).map Prod.fst).map Prod.fst =
      ((μ.prod κ).prod Fe).map (fun p : (X × N) × (ℝ × ℝ) => p.1.1) :=
    Measure.map_map measurable_fst measurable_fst
  rw [← h2, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- From probabilities of events to integrals: if `q` gives the probability of `Y = y` together with every
event of the covariates, then it gives the expectation of `1{Y = y} f(x)` for every measurable `f`. -/
lemma int_indW (v : RV E Fe μ κ P) {q : X → ℝ} (hq : Measurable q) (q0 : ∀ x, 0 ≤ q x)
    (q1 : ∀ x, q x ≤ 1) {y : Bool × Bool}
    (h : ∀ B, MeasurableSet B → P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, q x ∂μ)
    {f : X → ℝ} (hf : Measurable f) :
    ∫ ω, indW y (v.Y ω) * f (v.x ω) ∂P = ∫ x, q x * f x ∂μ := by
  have hA : MeasurableSet {ω | v.Y ω = y} := v.mY (measurableSet_singleton y)
  have hqi : Integrable q μ := integrable_of_bdd hq 1 fun x => by rw [abs_of_nonneg (q0 x)]; exact q1 x
  have e : (P.restrict {ω | v.Y ω = y}).map v.x = μ.withDensity fun x => ENNReal.ofReal (q x) := by
    ext B hB
    rw [Measure.map_apply v.mx hB, Measure.restrict_apply (v.mx hB), withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal hqi.integrableOn (ae_of_all _ fun x => q0 x), ← h B hB,
      ofReal_measureReal (measure_ne_top P _), Set.inter_comm]
    rfl
  have pt : ∀ ω, indW y (v.Y ω) * f (v.x ω) = {ω | v.Y ω = y}.indicator (fun ω => f (v.x ω)) ω := by
    intro ω; by_cases hy : v.Y ω = y <;> simp [indW, Set.indicator, hy]
  simp_rw [pt]
  rw [integral_indicator hA, ← integral_map (μ := P.restrict {ω | v.Y ω = y}) v.mx.aemeasurable
    hf.aestronglyMeasurable, e]
  have : (fun x => ENNReal.ofReal (q x)) = fun x => ((Real.toNNReal (q x) : NNReal) : ℝ≥0∞) := rfl
  rw [this, integral_withDensity_eq_integral_smul hq.real_toNNReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (q0 x)]

/-- The distribution of `(Y, x)` in terms of the distribution `q` of the outcome given the covariates that the
model generates: `q` satisfies the moment equality for `(0,0)` everywhere and, for almost every `x`, the
inequality in every direction, and the expectation of every bounded measurable function of `(Y, x)` is the
expectation over `x` of its average over `Y` with the weights `q`. -/
lemma intW (hF : NoTies Fe) (v : RV E Fe μ κ P) : ∃ q : Bool × Bool → X → ℝ, (∀ y, Measurable (q y)) ∧
    (∀ y x, 0 ≤ q y x) ∧ (∀ x, ∑ y, q y x = 1) ∧ (∀ x, q (false, false) x = P0 E Fe x) ∧
    (∀ᵐ x ∂μ, ∀ u : Fin 3 → ℝ, dot u (fun y => q y x) ≤ suppU E Fe κ u x) ∧
    ∀ φ : (Bool × Bool) × X → ℝ, Measurable φ → (∃ C, ∀ W, |φ W| ≤ C) →
      ∫ W, φ W ∂(P.map fun ω => (v.Y ω, v.x ω)) = ∫ x, ∑ y, q y x * φ (y, x) ∂μ := by
  obtain ⟨m, -, -, hm⟩ := v.to_mech hF
  have mq : ∀ y, Measurable (m.gen Fe κ y) := fun y =>
    (cond_meas hF m y).stronglyMeasurable.integral_prod_right'.measurable
  have q0 : ∀ y x, 0 ≤ m.gen Fe κ y x := fun y x => integral_nonneg fun n => (cond_bdd Fe m y _).1
  have qs : ∀ x, ∑ y, m.gen Fe κ y x = 1 := fun x => gen_sum (κ := κ) hF m x
  have q1 : ∀ y x, m.gen Fe κ y x ≤ 1 := fun y x => by
    rw [← qs x]; exact Finset.single_le_sum (fun i _ => q0 i x) (Finset.mem_univ y)
  refine ⟨fun y => m.gen Fe κ y, mq, q0, qs, fun x => gen_00 hF m x, ?_, ?_⟩
  · have := (sharp_set (E := E) (μ := μ) (κ := κ) hF (fun y => m.gen Fe κ y) mq q0 qs).1
      ⟨m, ae_of_all _ fun x y => rfl⟩
    filter_upwards [this] with x hx
    exact hx.2
  · rintro φ hφ ⟨C, hC⟩
    have hYx : Measurable fun ω => (v.Y ω, v.x ω) := v.mY.prodMk v.mx
    rw [integral_map hYx.aemeasurable hφ.aestronglyMeasurable]
    have pt : ∀ ω, φ (v.Y ω, v.x ω) = ∑ y, indW y (v.Y ω) * φ (y, v.x ω) := by
      intro ω; simp [indW]
    have mφ : ∀ y, Measurable fun x => φ (y, x) := fun y => hφ.comp measurable_prodMk_left
    have i1 : ∀ y, Integrable (fun ω => indW y (v.Y ω) * φ (y, v.x ω)) P := fun y =>
      integrable_of_bdd (((meas_indW y).comp v.mY).mul ((mφ y).comp v.mx)) C fun ω => by
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hC _)
        rw [abs_of_nonneg (indW_nonneg _ _)]; exact indW_le_one _ _
    have i2 : ∀ y, Integrable (fun x => m.gen Fe κ y x * φ (y, x)) μ := fun y =>
      integrable_of_bdd ((mq y).mul (mφ y)) C fun x => by
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hC _)
        rw [abs_of_nonneg (q0 y x)]; exact q1 y x
    simp_rw [pt]
    rw [integral_finsetSum _ fun y _ => i1 y, integral_finsetSum _ fun y _ => i2 y]
    exact Finset.sum_congr rfl fun y _ => int_indW v (mq y) (q0 y) (q1 y) (hm y) (mφ y)

end rv

/-- Under a distribution generated by the model, the equalities have mean zero and the inequalities have
nonnegative means, with every choice of unit directions and of instruments with values in `[0,1]`. -/
lemma momU_means {Fw : Measure ((Bool × Bool) × X)} (hgen : GenAt.{w} κ E Fe Fw)
    {U : X → J → Fin 3 → ℝ} (hUm : ∀ j k, Measurable fun x => U x j k)
    (hU1 : ∀ x j, ∑ k, U x j k ^ 2 = 1) {g : G → X → ℝ} (hgm : ∀ c, Measurable (g c))
    (hg0 : ∀ c x, 0 ≤ g c x) (hg1 : ∀ c x, g c x ≤ 1) :
    (∀ c, ∫ W, momU E Fe κ U g W (none, c) ∂Fw = 0) ∧
      ∀ j c, 0 ≤ ∫ W, momU E Fe κ U g W (some j, c) ∂Fw := by
  obtain ⟨-, hNT, μ, hμ, Ω, mΩ, P, hP, v, hv⟩ := hgen
  obtain ⟨q, -, -, qs, q00, qineq, hint⟩ := intW hNT v
  have mm := meas_momU (E := E) (Fe := Fe) (κ := κ) hUm hgm
  have bd := momU_bdd (E := E) (κ := κ) hNT hU1 hg0 hg1
  have mi : ∀ i, Measurable fun W => momU E Fe κ U g W i := fun i => (measurable_pi_apply i).comp mm
  subst hv
  refine ⟨fun c => ?_, fun j c => ?_⟩
  · rw [hint _ (mi (none, c)) ⟨2, fun W => bd W _⟩]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    have e : ∀ y, q y x * ((indW (false, false) y - P0 E Fe x) * g c x) =
        (q y x * indW (false, false) y) * g c x - (P0 E Fe x * g c x) * q y x := fun y => by ring
    change ∑ y, q y x * momU E Fe κ U g (y, x) (none, c) = 0
    simp only [momU_none]
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_mul_indW, qs x, q00 x]
    ring
  · rw [hint _ (mi (some j, c)) ⟨2, fun W => bd W _⟩]
    refine integral_nonneg_of_ae ?_
    filter_upwards [qineq] with x hx
    have e : ∀ y, q y x * ((suppU E Fe κ (U x j) x - dot (U x j) fun y' => indW y' y) * g c x) =
        (suppU E Fe κ (U x j) x * g c x) * q y x -
          (q y x * dot (U x j) fun y' => indW y' y) * g c x := fun y => by ring
    change 0 ≤ ∑ y, q y x * momU E Fe κ U g (y, x) (some j, c)
    simp only [momU_some]
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_dot_indW, qs x, mul_one, ← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (hx _)) (hg0 c x)

end model

/-- The moment functions of the paper satisfy the conditions of the coverage results, with bound 2, over the
class of pairs `(θ, Fw)` such that `Fw` is generated by the model at `θ`. -/
theorem cls_ours {Θ : Type*} (κ : Measure N) [IsProbabilityMeasure κ] (Ep : Θ → Env X N)
    (Fe : Θ → Measure (ℝ × ℝ)) (U : Θ → X → J → Fin 3 → ℝ)
    (hUm : ∀ θ j k, Measurable fun x => U θ x j k) (hU1 : ∀ θ x j, ∑ k, U θ x j k ^ 2 = 1)
    (g : Θ → G → X → ℝ) (hgm : ∀ θ c, Measurable (g θ c)) (hg0 : ∀ θ c x, 0 ≤ g θ c x)
    (hg1 : ∀ θ c x, g θ c x ≤ 1) {𝓕 : Set (Θ × Measure ((Bool × Bool) × X))}
    (h𝓕 : ∀ p ∈ 𝓕, GenAt.{w} κ (Ep p.1) (Fe p.1) p.2) :
    P34.Cls (P34.isEq J G) (fun θ => momU (Ep θ) (Fe θ) κ (U θ) (g θ)) 2 𝓕 := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨-, -, μ, hμ, Ω, mΩ, P, hP, v, hv⟩ := h𝓕 p hp
    rw [← hv]; exact (Measure.isProbabilityMeasure_map_iff (v.mY.prodMk v.mx).aemeasurable).2 hP
  · obtain ⟨hFe, -⟩ := h𝓕 p hp
    exact meas_momU (hUm p.1) (hgm p.1)
  · obtain ⟨hFe, hNT, -⟩ := h𝓕 p hp
    exact fun W i => momU_bdd hNT (hU1 p.1) (hg0 p.1) (hg1 p.1) W i
  · intro i hi
    obtain ⟨j, c⟩ := i
    simp only [P34.isEq] at hi
    subst hi
    obtain ⟨hFe, -⟩ := h𝓕 p hp
    exact (momU_means (h𝓕 p hp) (hUm p.1) (hU1 p.1) (hgm p.1) (hg0 p.1) (hg1 p.1)).1 c
  · intro i
    obtain ⟨hFe, -⟩ := h𝓕 p hp
    have h := momU_means (h𝓕 p hp) (hUm p.1) (hU1 p.1) (hgm p.1) (hg0 p.1) (hg1 p.1)
    obtain ⟨_ | j, c⟩ := i
    · exact (h.1 c).ge
    · exact h.2 j c

/-! The coverage results -/

section cov
variable {Θ : Type*} (κ : Measure N) [IsProbabilityMeasure κ] (Ep : Θ → Env X N)
  (Fe : Θ → Measure (ℝ × ℝ)) (U : Θ → X → J → Fin 3 → ℝ)
  (hUm : ∀ θ j k, Measurable fun x => U θ x j k) (hU1 : ∀ θ x j, ∑ k, U θ x j k ^ 2 = 1)
  (g : Θ → G → X → ℝ) (hgm : ∀ θ c, Measurable (g θ c)) (hg0 : ∀ θ c x, 0 ≤ g θ c x)
  (hg1 : ∀ θ c x, g θ c x ≤ 1) {𝓕 : Set (Θ × Measure ((Bool × Bool) × X))} (hne : 𝓕.Nonempty)
  (h𝓕 : ∀ p ∈ 𝓕, GenAt.{w} κ (Ep p.1) (Fe p.1) p.2)
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop)
include hUm hU1 hgm hg0 hg1 hne h𝓕 hB

/-- **Coverage of the one-step confidence set** for the moment functions of the paper, with the
Kolmogorov-Smirnov statistic and the maximum function, the regularization `ε > 0`, the generalized moment
selection bootstrap critical value with `κ_n = (0.3 ln n)^{1/2}`, any sequence `b_n`, a number of bootstrap
samples that grows with `n`, and the uniformity constant `0 < η ≤ α`: uniformly over the class of pairs
`(θ, Fw)` such that `Fw` is generated by the model at `θ`. -/
theorem prop34_ours (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α η : ℝ} (hα : α < 1) (hη : 0 < η)
    (hηα : η ≤ α) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      (P34.cover (P34.KS3 J G) (P34.isEq J G) ε α η (√(0.3 * Real.log n)) (bn n)
        (momU (Ep p.1.1) (Fe p.1.1) κ (U p.1.1) (g p.1.1)) n (B n))) atTop :=
  P34.prop34_KS3 hne (cls_ours κ Ep Fe U hUm hU1 g hgm hg0 hg1 h𝓕) hB bn hε hα hη hηα

/-- The same with the constants of the paper: `ε = 1/20` and `b_n = (0.4 ln n / ln ln n)^{1/2}`. -/
theorem prop34_ours_paper {α η : ℝ} (hα : α < 1) (hη : 0 < η) (hηα : η ≤ α) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      (P34.cover (P34.KS3 J G) (P34.isEq J G) (1 / 20) α η (√(0.3 * Real.log n))
        (√(0.4 * Real.log n / Real.log (Real.log n)))
        (momU (Ep p.1.1) (Fe p.1.1) κ (U p.1.1) (g p.1.1)) n (B n))) atTop :=
  prop34_ours κ Ep Fe U hUm hU1 g hgm hg0 hg1 hne h𝓕 hB
    (fun n => √(0.4 * Real.log n / Real.log (Real.log n))) (by norm_num) hα hη hηα

/-- The same for the sum function and for the Cramér-von Mises statistic with either function. -/
theorem prop34_ours_others (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α η : ℝ} (hα : α < 1) (hη : 0 < η)
    (hηα : η ≤ α) (c : G → ℝ) (hc : ∀ g, 0 ≤ c g) :
    ∀ Φ ∈ ({P34.KS1 J G, P34.CvM3 J c hc, P34.CvM1 J c hc} : Set (P34.Agg (Option J × G))),
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      (P34.cover Φ (P34.isEq J G) ε α η (√(0.3 * Real.log n)) (bn n)
        (momU (Ep p.1.1) (Fe p.1.1) κ (U p.1.1) (g p.1.1)) n (B n))) atTop :=
  P34.prop34_others hne (cls_ours κ Ep Fe U hUm hU1 g hgm hg0 hg1 h𝓕) hB bn hε hα hη hηα c hc

/-- The same with `η = 0`, for the Kolmogorov-Smirnov statistic, when `0 < α < 1/2` and every moment
function has variance either zero or at least `c > 0`. -/
theorem prop34_ours_eta0 (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, P34.pcv p.2 (momU (Ep p.1) (Fe p.1) κ (U p.1) (g p.1)) i i = 0 ∨
      c ≤ P34.pcv p.2 (momU (Ep p.1) (Fe p.1) κ (U p.1) (g p.1)) i i) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      (P34.cover (P34.KS3 J G) (P34.isEq J G) ε α 0 (√(0.3 * Real.log n)) (bn n)
        (momU (Ep p.1.1) (Fe p.1.1) κ (U p.1.1) (g p.1.1)) n (B n))) atTop :=
  P34.prop34_KS3_eta0 hne (cls_ours κ Ep Fe U hUm hU1 g hgm hg0 hg1 h𝓕) hB bn hε hα0 hα hc hvar

end cov

section twostep
variable {Γ V : Type*} (κ : Measure N) [IsProbabilityMeasure κ] (Ep : Γ × V → Env X N)
  (Fe : Γ × V → Measure (ℝ × ℝ)) (U : Γ × V → X → J → Fin 3 → ℝ)
  (hUm : ∀ θ j k, Measurable fun x => U θ x j k) (hU1 : ∀ θ x j, ∑ k, U θ x j k ^ 2 = 1)
  (g : Γ × V → G → X → ℝ) (hgm : ∀ θ c, Measurable (g θ c)) (hg0 : ∀ θ c x, 0 ≤ g θ c x)
  (hg1 : ∀ θ c x, g θ c x ≤ 1) {𝓕 : Set ((Γ × V) × Measure ((Bool × Bool) × X))} (hne : 𝓕.Nonempty)
  (h𝓕 : ∀ p ∈ 𝓕, GenAt.{w} κ (Ep p.1) (Fe p.1) p.2)
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
  (CSg : ∀ n, (Fin n → (Bool × Bool) × X) → Set Γ) {α1 α2 : ℝ}
  (h1 : 1 - α1 ≤ liminf (fun n => ⨅ p : 𝓕, (Measure.pi fun _ : Fin n => p.1.2).real
    {w | p.1.1.1 ∈ CSg n w}) atTop)
include hUm hU1 hgm hg0 hg1 hne h𝓕 hB hε h1

/-- **Coverage of the two-step confidence sets** for the moment functions of the paper. The first-step set
`CSg` for `γ` is any set computed from the sample whose coverage of the value of `γ` in the pair is at least
`1 - α1` asymptotically, uniformly over the class; the second step uses the inequalities only, with any of
the statistics. Then the set of values of `ϑ` that pass the second step for some `γ` in the first-step set,
and the set of values `(γ, ϑ)` that pass both steps, have asymptotic coverage of at least `1 - (α1 + α2)`,
uniformly over the class of pairs `((γ, ϑ), Fw)` such that `Fw` is generated by the model at `(γ, ϑ)`. -/
theorem prop35_ours (Φ : P34.Agg (J × G)) {η : ℝ} (hα : α2 < 1) (hη : 0 < η) (hηα : η ≤ α2) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      {q | p.1.1.2 ∈ P34.CStheta Φ ε α2 η (√(0.3 * Real.log n)) (bn n)
        (fun θ => momU (Ep θ) (Fe θ) κ (U θ) (g θ)) (CSg n) q}) atTop ∧
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      {q | p.1.1 ∈ P34.CSboth Φ ε α2 η (√(0.3 * Real.log n)) (bn n)
        (fun θ => momU (Ep θ) (Fe θ) κ (U θ) (g θ)) (CSg n) q}) atTop :=
  P34.prop35_gen hne (by norm_num) (cls_ours κ Ep Fe U hUm hU1 g hgm hg0 hg1 h𝓕) hB bn hε CSg h1
    Φ hα hη hηα

/-- The same with `η = 0`, for the maximum statistic of the second step, when `0 < α2 < 1/2` and every
inequality moment has variance either zero or at least `c > 0`. -/
theorem prop35_ours_eta0 (hα0 : 0 < α2) (hα : α2 < 1 / 2) {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, P34.pcv p.2 (P34.ineq (momU (Ep p.1) (Fe p.1) κ (U p.1) (g p.1))) i i = 0 ∨
      c ≤ P34.pcv p.2 (P34.ineq (momU (Ep p.1) (Fe p.1) κ (U p.1) (g p.1))) i i) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      {q | p.1.1.2 ∈ P34.CStheta (P34.KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n)
        (fun θ => momU (Ep θ) (Fe θ) κ (U θ) (g θ)) (CSg n) q}) atTop ∧
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      {q | p.1.1 ∈ P34.CSboth (P34.KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n)
        (fun θ => momU (Ep θ) (Fe θ) κ (U θ) (g θ)) (CSg n) q}) atTop :=
  P34.prop35_gen_eta0 hne (by norm_num) (cls_ours κ Ep Fe U hUm hU1 g hgm hg0 hg1 h𝓕) hB bn hε CSg
    h1 hα0 hα hc hvar

end twostep

end EntryGame
