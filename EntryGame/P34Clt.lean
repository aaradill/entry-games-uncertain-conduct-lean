import EntryGame.P34Lln
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Central limit theorem for rows of bounded iid vectors whose distribution changes with the row. -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped RealInnerProductSpace

lemma norm_pow_sub_pow_le' {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [e]
    have h1 : ‖a ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
    calc _ ≤ ‖a ^ n * (a - b)‖ + ‖(a ^ n - b ^ n) * b‖ := norm_add_le _ _
      _ ≤ 1 * ‖a - b‖ + (n * ‖a - b‖) * 1 := by
          rw [norm_mul, norm_mul]
          gcongr
      _ = _ := by push_cast; ring

variable {𝓦 : Type*} [MeasurableSpace 𝓦]

/-- One factor: second-order expansion with an explicit remainder -/
lemma factor_bound (F : Measure 𝓦) [IsProbabilityMeasure F] {Y : 𝓦 → ℝ} (hY : Measurable Y) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x, |Y x| ≤ K) (h0 : ∫ x, Y x ∂F = 0) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1) :
    ‖(∫ x, cexp ((u * Y x : ℝ) * I) ∂F) - cexp ((-(u ^ 2 * ∫ x, Y x ^ 2 ∂F) / 2 : ℝ))‖
      ≤ u ^ 3 * (K ^ 3 * Real.exp K + K ^ 4 * Real.exp (K ^ 2)) := by
  set s := ∫ x, Y x ^ 2 ∂F with hs
  have iY : Integrable Y F := integrable_bdd hY hK
  have hK2 : ∀ x, |Y x ^ 2| ≤ K ^ 2 := fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  have iY2 : Integrable (fun x => Y x ^ 2) F := integrable_bdd (hY.pow_const 2) hK2
  have hs0 : 0 ≤ s := integral_nonneg fun x => sq_nonneg _
  have hsK : s ≤ K ^ 2 := by
    have := integral_mono iY2 (integrable_const (K ^ 2)) fun x => (le_abs_self _).trans (hK2 x)
    simpa using this
  have iE : Integrable (fun x => cexp ((u * Y x : ℝ) * I)) F := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have iP : Integrable (fun x => (1 : ℂ) + ((u * Y x : ℝ) : ℂ) * I - ((u ^ 2 * Y x ^ 2 / 2 : ℝ) : ℂ)) F := by
    refine Integrable.sub (Integrable.add (integrable_const _) ?_) ?_
    · exact ((iY.const_mul u).ofReal).mul_const I
    · exact ((iY2.const_mul (u ^ 2)).div_const 2).ofReal
  have hP : ∫ x, ((1 : ℂ) + ((u * Y x : ℝ) : ℂ) * I - ((u ^ 2 * Y x ^ 2 / 2 : ℝ) : ℂ)) ∂F
      = 1 + ((-(u ^ 2 * s) / 2 : ℝ) : ℂ) := by
    have i1 : Integrable (fun _ : 𝓦 => (1 : ℂ)) F := integrable_const _
    have i2 : Integrable (fun x => ((u * Y x : ℝ) : ℂ) * I) F := ((iY.const_mul u).ofReal).mul_const I
    have i3 : Integrable (fun x => ((u ^ 2 * Y x ^ 2 / 2 : ℝ) : ℂ)) F :=
      ((iY2.const_mul (u ^ 2)).div_const 2).ofReal
    have e1 := integral_sub (i1.add i2) i3
    simp only [Pi.add_apply] at e1
    rw [e1, integral_add i1 i2]
    rw [integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, integral_const_mul, h0,
      integral_div, integral_const_mul, ← hs]
    simp; ring
  have b1 : ‖(∫ x, cexp ((u * Y x : ℝ) * I) ∂F) - (1 + ((-(u ^ 2 * s) / 2 : ℝ) : ℂ))‖
      ≤ u ^ 3 * (K ^ 3 * Real.exp K) := by
    rw [← hP, ← integral_sub iE iP]
    refine (norm_integral_le_of_norm_le_const (C := u ^ 3 * (K ^ 3 * Real.exp K))
      (ae_of_all _ fun x => ?_)).trans (by simp)
    have h := norm_exp_sub_sum_le_norm_mul_exp (((u * Y x : ℝ) : ℂ) * I) 3
    have e : ∑ m ∈ range 3, (((u * Y x : ℝ) : ℂ) * I) ^ m / (m.factorial : ℂ)
        = 1 + ((u * Y x : ℝ) : ℂ) * I - ((u ^ 2 * Y x ^ 2 / 2 : ℝ) : ℂ) := by
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
      push_cast
      linear_combination ((u : ℂ) ^ 2 * (Y x : ℂ) ^ 2 / 2) * I_sq
    rw [e] at h
    refine h.trans ?_
    have hn : ‖((u * Y x : ℝ) : ℂ) * I‖ = u * |Y x| := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0]
    rw [hn, mul_pow, mul_assoc]
    have : u * |Y x| ≤ K := by nlinarith [hK x, abs_nonneg (Y x)]
    gcongr
    exact hK x
  have b2 : ‖cexp ((-(u ^ 2 * s) / 2 : ℝ)) - (1 + ((-(u ^ 2 * s) / 2 : ℝ) : ℂ))‖
      ≤ u ^ 3 * (K ^ 4 * Real.exp (K ^ 2)) := by
    have h := norm_exp_sub_sum_le_norm_mul_exp ((-(u ^ 2 * s) / 2 : ℝ) : ℂ) 2
    have e : ∑ m ∈ range 2, (((-(u ^ 2 * s) / 2 : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)
        = 1 + ((-(u ^ 2 * s) / 2 : ℝ) : ℂ) := by
      simp [sum_range_succ, Nat.factorial]
    rw [e] at h
    refine h.trans ?_
    have hn : ‖((-(u ^ 2 * s) / 2 : ℝ) : ℂ)‖ = u ^ 2 * s / 2 := by
      rw [norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    rw [hn]
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu
    have h1 : u ^ 2 * s / 2 ≤ u ^ 2 * K ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsK (sq_nonneg u), mul_nonneg (sq_nonneg u) hs0]
    have h2 : u ^ 2 * K ^ 2 ≤ K ^ 2 := by nlinarith [sq_nonneg K]
    calc _ ≤ (u ^ 2 * K ^ 2) ^ 2 * Real.exp (K ^ 2) := by
            gcongr; exact h1.trans h2
      _ = u ^ 4 * (K ^ 4 * Real.exp (K ^ 2)) := by ring
      _ ≤ _ := by
        have : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu (by norm_num)
        gcongr
  calc _ ≤ ‖(∫ x, cexp ((u * Y x : ℝ) * I) ∂F) - (1 + ((-(u ^ 2 * s) / 2 : ℝ) : ℂ))‖
        + ‖cexp ((-(u ^ 2 * s) / 2 : ℝ)) - (1 + ((-(u ^ 2 * s) / 2 : ℝ) : ℂ))‖ := by
          rw [norm_sub_rev (cexp ((-(u ^ 2 * s) / 2 : ℝ)))]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add b1 b2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `√n (V̄ - μ)` as a Euclidean vector -/
noncomputable def Zs (F : Measure 𝓦) (v : 𝓦 → ι → ℝ) {n : ℕ} (w : Fin n → 𝓦) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => √n * (avg (fun k => v (w k)) i - ∫ x, v x i ∂F)

lemma Zs_meas (F : Measure 𝓦) {v : 𝓦 → ι → ℝ} (hv : Measurable v) (n : ℕ) :
    Measurable (Zs F v (n := n)) := by
  refine (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_iff.2 fun i => ?_)
  unfold avg
  have : ∀ k : Fin n, Measurable fun w : Fin n → 𝓦 => v (w k) i := fun k =>
    (measurable_pi_apply i).comp (hv.comp (measurable_pi_apply k))
  fun_prop

/-- The linear combination that enters the characteristic function -/
noncomputable def lc (F : Measure 𝓦) (v : 𝓦 → ι → ℝ) (t : EuclideanSpace ℝ ι) (x : 𝓦) : ℝ :=
  ∑ i, t i * (v x i - ∫ y, v y i ∂F)

lemma inner_Zs (F : Measure 𝓦) (v : 𝓦 → ι → ℝ) (t : EuclideanSpace ℝ ι) {n : ℕ} (hn : n ≠ 0)
    (w : Fin n → 𝓦) : ⟪Zs F v w, t⟫ = ∑ k, (√n)⁻¹ * lc F v t (w k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have h2 : √(n : ℝ) * (n : ℝ)⁻¹ = (√n)⁻¹ := by
    field_simp; exact Real.sq_sqrt hn'.le
  simp only [Zs, lc, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, avg]
  rw [← mul_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← h2]; field_simp

lemma charFun_Zs (F : Measure 𝓦) [IsProbabilityMeasure F] {v : 𝓦 → ι → ℝ} (hv : Measurable v)
    (t : EuclideanSpace ℝ ι) {n : ℕ} (hn : n ≠ 0) :
    charFun ((Measure.pi fun _ : Fin n => F).map (Zs F v)) t
      = (∫ x, cexp (((√n)⁻¹ * lc F v t x : ℝ) * I) ∂F) ^ n := by
  rw [charFun_apply, integral_map (Zs_meas F hv n).aemeasurable (by fun_prop)]
  have : ∀ w : Fin n → 𝓦, cexp (⟪Zs F v w, t⟫ * I)
      = ∏ k, cexp (((√n)⁻¹ * lc F v t (w k) : ℝ) * I) := fun w => by
    rw [inner_Zs F v t hn, ← Complex.exp_sum, ← sum_mul]; push_cast; rfl
  simp_rw [this]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) x => cexp (((√n)⁻¹ * lc F v t x : ℝ) * I))]
  simp

lemma lc_meas (F : Measure 𝓦) {v : 𝓦 → ι → ℝ} (hv : Measurable v) (t : EuclideanSpace ℝ ι) :
    Measurable (lc F v t) := by
  unfold lc
  have : ∀ i, Measurable fun x => v x i := fun i => (measurable_pi_apply i).comp hv
  fun_prop

lemma mean_bdd (F : Measure 𝓦) [IsProbabilityMeasure F] {v : 𝓦 → ι → ℝ} {M : ℝ}
    (hb : ∀ x i, |v x i| ≤ M) (i : ι) : |∫ x, v x i ∂F| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := F) (f := fun x => v x i) (C := M)
    (ae_of_all _ fun x => by simpa using hb x i)
  simpa using this

lemma lc_bdd (F : Measure 𝓦) [IsProbabilityMeasure F] {v : 𝓦 → ι → ℝ} {M : ℝ}
    (hb : ∀ x i, |v x i| ≤ M) (t : EuclideanSpace ℝ ι) (x : 𝓦) :
    |lc F v t x| ≤ ∑ i, |t i| * (2 * M) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  gcongr
  have := abs_sub (v x i) (∫ y, v y i ∂F)
  linarith [hb x i, mean_bdd F hb i]

lemma lc_mean (F : Measure 𝓦) [IsProbabilityMeasure F] {v : 𝓦 → ι → ℝ} (hv : Measurable v) {M : ℝ}
    (hb : ∀ x i, |v x i| ≤ M) (t : EuclideanSpace ℝ ι) : ∫ x, lc F v t x ∂F = 0 := by
  have iv : ∀ i, Integrable (fun x => v x i) F := fun i =>
    integrable_bdd ((measurable_pi_apply i).comp hv) fun x => hb x i
  unfold lc
  have ivs : ∀ i ∈ (univ : Finset ι), Integrable (fun x => t i * (v x i - ∫ y, v y i ∂F)) F :=
    fun i _ => ((iv i).sub (integrable_const _)).const_mul _
  rw [integral_finsetSum _ ivs]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_sub (iv i) (integrable_const _)]; simp

lemma lc_sq (F : Measure 𝓦) [IsProbabilityMeasure F] {v : 𝓦 → ι → ℝ} (hv : Measurable v) {M : ℝ}
    (hb : ∀ x i, |v x i| ≤ M) (t : EuclideanSpace ℝ ι) :
    ∫ x, lc F v t x ^ 2 ∂F = ∑ i, ∑ j, t i * t j * pcv F v i j := by
  have mv : ∀ i, Measurable fun x => v x i := fun i => (measurable_pi_apply i).comp hv
  have iv : ∀ i, Integrable (fun x => v x i) F := fun i => integrable_bdd (mv i) fun x => hb x i
  have hc : ∀ i x, |v x i - ∫ y, v y i ∂F| ≤ 2 * M := fun i x => by
    have := abs_sub (v x i) (∫ y, v y i ∂F)
    linarith [hb x i, mean_bdd F hb i]
  have ivv : ∀ i j, Integrable (fun x => v x i * v x j) F := fun i j =>
    integrable_bdd ((mv i).mul (mv j)) (K := M * M) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hb x i))
  have e : ∀ i j, ∫ x, (v x i - ∫ y, v y i ∂F) * (v x j - ∫ y, v y j ∂F) ∂F = pcv F v i j := by
    intro i j
    have : ∀ x, (v x i - ∫ y, v y i ∂F) * (v x j - ∫ y, v y j ∂F)
        = v x i * v x j - v x i * (∫ y, v y j ∂F) - (∫ y, v y i ∂F) * v x j
          + (∫ y, v y i ∂F) * ∫ y, v y j ∂F := fun x => by ring
    simp_rw [this]
    have j1 : Integrable (fun x => v x i * (∫ y, v y j ∂F)) F := (iv i).mul_const _
    have j2 : Integrable (fun x => (∫ y, v y i ∂F) * v x j) F := (iv j).const_mul _
    have j3 : Integrable (fun x => v x i * v x j - v x i * (∫ y, v y j ∂F)) F := (ivv i j).sub j1
    have j4 : Integrable (fun x => v x i * v x j - v x i * (∫ y, v y j ∂F)
      - (∫ y, v y i ∂F) * v x j) F := j3.sub j2
    rw [integral_add j4 (integrable_const _), integral_sub j3 j2, integral_sub (ivv i j) j1,
      integral_mul_const, integral_const_mul]
    simp [pcv]
  have ivc : ∀ i j, Integrable (fun x => (v x i - ∫ y, v y i ∂F) * (v x j - ∫ y, v y j ∂F)) F :=
    fun i j => integrable_bdd (((mv i).sub_const _).mul ((mv j).sub_const _)) (K := 2 * M * (2 * M))
      fun x => by
        rw [abs_mul]
        exact mul_le_mul (hc _ _) (hc _ _) (abs_nonneg _) ((abs_nonneg _).trans (hc i x))
  have : ∀ x, lc F v t x ^ 2
      = ∑ i, ∑ j, t i * t j * ((v x i - ∫ y, v y i ∂F) * (v x j - ∫ y, v y j ∂F)) := fun x => by
    rw [lc, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [this]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (ivc i j).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (ivc i j).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, e]

/-- Explicit bound for the characteristic function of `√n (V̄ - μ)` -/
lemma charFun_bound (F : Measure 𝓦) [IsProbabilityMeasure F] {v : 𝓦 → ι → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x i, |v x i| ≤ M) (t : EuclideanSpace ℝ ι) {n : ℕ} (hn : n ≠ 0) :
    ‖charFun ((Measure.pi fun _ : Fin n => F).map (Zs F v)) t
        - cexp ((-(∑ i, ∑ j, t i * t j * pcv F v i j) / 2 : ℝ))‖
      ≤ (√n)⁻¹ * ((∑ i, |t i| * (2 * M)) ^ 3 * Real.exp (∑ i, |t i| * (2 * M))
          + (∑ i, |t i| * (2 * M)) ^ 4 * Real.exp ((∑ i, |t i| * (2 * M)) ^ 2)) := by
  set K := ∑ i, |t i| * (2 * M)
  have hK0 : 0 ≤ K := sum_nonneg fun i _ => by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hu1 : (√(n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hn1)
  have fb := factor_bound F (lc_meas F hv t) hK0 (lc_bdd F hb t) (lc_mean F hv hb t)
    (inv_nonneg.2 hs.le) hu1
  rw [lc_sq F hv hb t] at fb
  set s := ∑ i, ∑ j, t i * t j * pcv F v i j with hsdef
  have hs0 : 0 ≤ s := by rw [hsdef, ← lc_sq F hv hb t]; exact integral_nonneg fun _ => sq_nonneg _
  rw [charFun_Zs F hv t hn]
  have hu2 : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn'.le]
  have e : cexp ((-s / 2 : ℝ)) = cexp ((-((√(n : ℝ))⁻¹ ^ 2 * s) / 2 : ℝ)) ^ n := by
    rw [← Complex.exp_nat_mul]; congr 1
    rw [hu2]; push_cast
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
  rw [e]
  refine (norm_pow_sub_pow_le' ?_ ?_ n).trans ?_
  · refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans (by simp)
    rw [Complex.norm_exp_ofReal_mul_I]
  · rw [← ofReal_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ (√(n : ℝ))⁻¹ ^ 2 * s := by positivity
    linarith
  · refine (mul_le_mul_of_nonneg_left fb hn'.le).trans (le_of_eq ?_)
    have : (n : ℝ) * (√(n : ℝ))⁻¹ ^ 3 = (√n)⁻¹ := by
      rw [pow_succ, hu2]; field_simp
    rw [← mul_assoc, this]

lemma pcv_posSemidef (F : Measure 𝓦) [IsProbabilityMeasure F] {v : 𝓦 → ι → ℝ} (hv : Measurable v)
    {M : ℝ} (hb : ∀ x i, |v x i| ≤ M) (t : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, t i * t j * pcv F v i j := by
  rw [← lc_sq F hv hb t]; exact integral_nonneg fun _ => sq_nonneg _

/-- Central limit theorem for bounded arrays (rows iid, the distribution may change with the row). -/
theorem clt_array {𝓧 : ℕ → Type*} [∀ k, MeasurableSpace (𝓧 k)] (F : ∀ k, Measure (𝓧 k))
    [∀ k, IsProbabilityMeasure (F k)] (v : ∀ k, 𝓧 k → ι → ℝ) (hv : ∀ k, Measurable (v k)) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ k x i, |v k x i| ≤ M) {n : ℕ → ℕ} (hn0 : ∀ k, n k ≠ 0)
    (hn : Tendsto n atTop atTop) {S : Matrix ι ι ℝ}
    (hS : ∀ i j, Tendsto (fun k => pcv (F k) (v k) i j) atTop (𝓝 (S i j))) :
    S.PosSemidef ∧ ∀ C : Set (EuclideanSpace ℝ ι), IsClosed C → ∀ δ > 0, ∀ᶠ k in atTop,
      (Measure.pi fun _ : Fin (n k) => F k).real {w | Zs (F k) (v k) w ∈ C}
        ≤ (multivariateGaussian 0 S).real C + δ := by
  have hlim : ∀ t : EuclideanSpace ℝ ι, Tendsto (fun k => ∑ i, ∑ j, t i * t j * pcv (F k) (v k) i j)
      atTop (𝓝 (∑ i, ∑ j, t i * t j * S i j)) := fun t =>
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hS i j).const_mul _
  have hquad : ∀ t : ι → ℝ, t ⬝ᵥ S.mulVec t = ∑ i, ∑ j, t i * t j * S i j := fun t => by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hpsd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial]
      refine tendsto_nhds_unique (hS j i) ((hS i j).congr fun k => ?_)
      simp only [pcv, mul_comm]
    · rw [star_trivial, hquad]
      exact ge_of_tendsto' (hlim (WithLp.toLp 2 t)) fun k => pcv_posSemidef (F k) (hv k) (hb k) _
  refine ⟨hpsd, fun C hC δ hδ => ?_⟩
  have hprob : ∀ k, IsProbabilityMeasure ((Measure.pi fun _ : Fin (n k) => F k).map (Zs (F k) (v k))) :=
    fun k => (Measure.isProbabilityMeasure_map_iff (Zs_meas (F k) (hv k) _).aemeasurable).2 inferInstance
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι) := fun k => ⟨_, hprob k⟩
  let μ0 : ProbabilityMeasure (EuclideanSpace ℝ ι) := ⟨multivariateGaussian 0 S, inferInstance⟩
  have hconv : Tendsto μs atTop (𝓝 μ0) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    show Tendsto (fun k => charFun ((Measure.pi fun _ : Fin (n k) => F k).map (Zs (F k) (v k))) t)
      atTop (𝓝 (charFun (multivariateGaussian 0 S) t))
    have hg : charFun (multivariateGaussian 0 S) t
        = cexp ((-(∑ i, ∑ j, t i * t j * S i j) / 2 : ℝ)) := by
      rw [charFun_multivariateGaussian hpsd, hquad]; congr 1; simp; ring
    rw [hg]
    have hr : Tendsto (fun k => (√(n k : ℝ))⁻¹ * ((∑ i, |t i| * (2 * M)) ^ 3 *
        Real.exp (∑ i, |t i| * (2 * M)) + (∑ i, |t i| * (2 * M)) ^ 4 *
        Real.exp ((∑ i, |t i| * (2 * M)) ^ 2))) atTop (𝓝 0) := by
      have : Tendsto (fun k => (√(n k : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
      simpa using this.mul_const _
    have h1 := squeeze_zero_norm (fun k => charFun_bound (F k) (hv k) hM (hb k) t (hn0 k)) hr
    have h2 : Tendsto (fun k => cexp ((-(∑ i, ∑ j, t i * t j * pcv (F k) (v k) i j) / 2 : ℝ))) atTop
        (𝓝 (cexp ((-(∑ i, ∑ j, t i * t j * S i j) / 2 : ℝ)))) := by
      refine (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp ?_)
      exact ((hlim t).neg).div_const 2
    simpa using h1.add h2
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv hC
  have hlt : atTop.limsup (fun k => (μs k : Measure (EuclideanSpace ℝ ι)) C)
      < (multivariateGaussian 0 S) C + ENNReal.ofReal δ :=
    lt_of_le_of_lt hls (ENNReal.lt_add_right (measure_ne_top _ _) (by simpa using hδ))
  filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
  have hk' : (Measure.pi fun _ : Fin (n k) => F k) {w | Zs (F k) (v k) w ∈ C}
      ≤ (multivariateGaussian 0 S) C + ENNReal.ofReal δ := by
    have := hk.le
    simp only [μs, ProbabilityMeasure.coe_mk] at this
    rwa [Measure.map_apply (Zs_meas (F k) (hv k) _) hC.measurableSet] at this
  have := ENNReal.toReal_mono (by finiteness) hk'
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness), ENNReal.toReal_ofReal hδ.le] at this

end EntryGame.P34
