import EntryGame.P34Seq
import Mathlib.Probability.CDF

/-! Uniform coverage: conclusion, case `η = 0`, and uniformity. -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology

/-- The quantile `q = inf{x : H(x) ≥ 1-α}` -/
lemma exists_q {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] {T : X → ℝ}
    (hT : Measurable T) (h0 : ∀ z, 0 ≤ T z) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ q, q = sInf {x | l ≤ ν.real {z | T z ≤ x}} ∧ 0 ≤ q ∧ (∀ x < q, ν.real {z | T z ≤ x} < l) ∧
      l ≤ ν.real {z | T z ≤ q} := by
  have hc : ∀ x, cdf (ν.map T) x = ν.real {z | T z ≤ x} := fun x => by
    rw [cdf_eq_real, map_measureReal_apply hT measurableSet_Iic]; rfl
  have hne : {x | l ≤ ν.real {z | T z ≤ x}}.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop (ν.map T)).eventually_const_le hl1).exists
    exact ⟨x, by rw [Set.mem_setOf_eq, ← hc]; exact hx⟩
  have hlb : ∀ x ∈ {x | l ≤ ν.real {z | T z ≤ x}}, 0 ≤ x := fun x hx => by
    by_contra hcon
    have : {z | T z ≤ x} = ∅ := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [h0 z, not_le.1 hcon]
    simp only [Set.mem_setOf_eq, this, measureReal_empty] at hx
    linarith
  refine ⟨_, rfl, le_csInf hne hlb, fun x hx => not_le.1 (notMem_of_lt_csInf hx ⟨0, hlb⟩), ?_⟩
  rw [← hc]
  have hr := ((cdf (ν.map T)).right_continuous (sInf {x | l ≤ ν.real {z | T z ≤ x}})).tendsto
  refine ge_of_tendsto (hr.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
  exact (show l ≤ cdf (ν.map T) a by rw [hc]; exact ha).trans (monotone_cdf _ hay.le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Agg ι} {eq : ι → Prop} [DecidablePred eq]
variable {𝓦 : Type*} [MeasurableSpace 𝓦]
variable {D : Finset ι} {S : Matrix ι ι ℝ} {M : ℝ}

lemma T0_nonneg (ε : ℝ) (z : EuclideanSpace ℝ ι) : 0 ≤ T0 Φ eq D S ε z := Stat_nonneg _ _ _

lemma compl_le (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] (ε x : ℝ) :
    ν.real {z | x < T0 Φ eq D S ε z} = 1 - ν.real {z | T0 Φ eq D S ε z ≤ x} := by
  rw [← probReal_compl_eq_one_sub ((isClosed_le (T0_cont D S ε) continuous_const).measurableSet)]
  congr 1; ext z; simp

namespace Sq
variable (Q : Sq eq 𝓦 D S M)
include Q

/-- The quantile exceeds `x`, and the statistic exceeds `x + η` with limiting probability at most
`P(T⁰ ≥ (x+η)/r)` -/
lemma combine (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) {α η x r : ℝ} (hl : 1 - α + η ≤ 1) (hr : 1 < r)
    (hH : (multivariateGaussian 0 S).real {z | T0 Φ eq D S ε z ≤ r * x} < 1 - α + η) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ k in atTop, (PP (Q.F k) (Q.n k) (Q.B k)).real
      {p | crit Φ eq ε (Q.κ k) (Q.bn k) α η (fun m => Q.v k (p.1 m)) p.2 < Tn Φ eq ε (fun m => Q.v k (p.1 m))}
        ≤ (multivariateGaussian 0 S).real {z | (x + η) / r ≤ T0 Φ eq D S ε z} + ρ := by
  filter_upwards [Q.boot_prop hM hε hr hH (half_pos hρ), Q.stat_upper hM hε hr (x + η) (half_pos hρ),
    Q.Blim.eventually_gt_atTop 0] with k h1 h2 h3
  have := unif_prob (Q.n0 k)
  have hsub : {p : (Fin (Q.n k) → 𝓦) × (Fin (Q.B k) → Fin (Q.n k) → Fin (Q.n k)) |
      crit Φ eq ε (Q.κ k) (Q.bn k) α η (fun m => Q.v k (p.1 m)) p.2 < Tn Φ eq ε (fun m => Q.v k (p.1 m))} ⊆
      {p | 1 - α + η ≤ prop (fun b => Tb Φ eq ε (Q.κ k) (Q.bn k) (fun m => Q.v k (p.1 m)) (p.2 b)) x} ∪
      {p | p.1 ∈ {w | x + η < Tn Φ eq ε (fun m => Q.v k (w m))}} := by
    intro p hp
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, not_lt] at hc
    have g := le_quant h3.ne' _ hl hc.1
    have hp' : crit Φ eq ε (Q.κ k) (Q.bn k) α η (fun m => Q.v k (p.1 m)) p.2
        < Tn Φ eq ε (fun m => Q.v k (p.1 m)) := hp
    unfold crit at hp'
    linarith [hc.2]
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ ρ / 2 + ((multivariateGaussian 0 S).real {z | (x + η) / r ≤ T0 Φ eq D S ε z} + ρ / 2) :=
        add_le_add h1 ((Q.PP_fst k _).trans h2)
    _ = _ := by ring

/-- Part 1: `limsup P(T_n > c_n) ≤ α` when `0 < η ≤ α`. -/
theorem part1 (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) {α η : ℝ} (hα1 : α < 1) (hη : 0 < η)
    (hηα : η ≤ α) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ k in atTop, (PP (Q.F k) (Q.n k) (Q.B k)).real
      {p | crit Φ eq ε (Q.κ k) (Q.bn k) α η (fun m => Q.v k (p.1 m)) p.2 < Tn Φ eq ε (fun m => Q.v k (p.1 m))}
        ≤ α + ρ := by
  obtain ⟨q, -, hq0, hq1, hq2⟩ := exists_q (multivariateGaussian 0 S)
    (T0_cont (Φ := Φ) (eq := eq) D S ε).measurable (T0_nonneg ε) (l := 1 - α) (by linarith) (by linarith)
  set r := 1 + η / (4 * (q + 1)) with hr
  have hu : 0 < η / (4 * (q + 1)) := by positivity
  have hr1 : 1 < r := by linarith
  have hq4 : η / (4 * (q + 1)) * q ≤ η / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h1 : r * (q - η / 2) < q := by rw [hr]; nlinarith
  have h2 : q < (q - η / 2 + η) / r := by
    rw [lt_div_iff₀ (by linarith), hr]; nlinarith
  filter_upwards [Q.combine hM hε (α := α) (η := η) (x := q - η / 2) (r := r) (by linarith) hr1
    ((hq1 _ h1).trans (by linarith)) hρ] with k hk
  refine hk.trans (add_le_add_left ?_ _)
  have h3 : (multivariateGaussian 0 S).real {z | (q - η / 2 + η) / r ≤ T0 Φ eq D S ε z}
      ≤ (multivariateGaussian 0 S).real {z | q < T0 Φ eq D S ε z} :=
    measureReal_mono fun z hz => h2.trans_le hz
  rw [compl_le] at h3
  linarith

end Sq

/-! Part 2 -/

lemma gauss_point (hS : S.PosSemidef) (i : ι) {c : ℝ} (hc : c ≠ 0) :
    (multivariateGaussian 0 S) {z | z i = c} = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have : {z : EuclideanSpace ℝ ι | z i = c} = (fun z => z i) ⁻¹' {c} := rfl
  rw [this, hmp.measure_preimage (measurableSet_singleton c).nullMeasurableSet]
  by_cases hv : (S i i).toNNReal = 0
  · rw [hv, gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton c)]
    simp [Set.indicator, Ne.symm hc]
  · have := nullSingletonClass_gaussianReal (μ := (0 : EuclideanSpace ℝ ι) i) hv
    exact measure_singleton c

/-- `T⁰` has no atom at a positive value -/
lemma no_atom (hS : S.PosSemidef) {ε : ℝ} (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    (multivariateGaussian 0 S) {z | T0 (Agg.max' ι) eq D S ε z = q} = 0 := by
  have hsub : {z : EuclideanSpace ℝ ι | T0 (Agg.max' ι) eq D S ε z = q} ⊆
      ⋃ i, ({z | z i = √(q * (S i i + ε))} ∪ {z | z i = -√(q * (S i i + ε))}) := by
    intro z hz
    have hz' : T0 (Agg.max' ι) eq D S ε z = q := hz
    have h1 : q ≤ T0 (Agg.max' ι) eq D S ε z := hz'.ge
    simp only [T0, Stat, Agg.max', le_fold_max] at h1
    obtain h1 | ⟨i, -, h1⟩ := h1
    · linarith
    have hi : i ∈ D := by
      by_contra hi
      simp only [hi, if_false] at h1; linarith
    simp only [hi, if_true] at h1
    have h2 := (Stat_le.1 (show Stat (Agg.max' ι) eq D (fun i => z i) (fun i => S i i + ε) ≤ q from hz'.le)).2 i hi
    have hs : 0 < S i i + ε := by linarith [hS.diag_nonneg (i := i)]
    rw [tm_div _ _ hs] at h1 h2
    rw [le_div_iff₀ hs] at h1
    rw [div_le_iff₀ hs] at h2
    have h3 : z i ^ 2 = q * (S i i + ε) := by
      have := le_antisymm h2 h1
      unfold tm at this
      split_ifs at this
      · exact this
      · rcases le_total (z i) 0 with h | h
        · rwa [min_eq_left h] at this
        · rw [min_eq_right h] at this; nlinarith
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have h4 : |z i| = √(q * (S i i + ε)) := by rw [← h3, Real.sqrt_sq_eq_abs]
    rcases abs_choice (z i) with h | h
    · left; show z i = _; rw [← h4, h]
    · right; show z i = _; rw [← h4, h, neg_neg]
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_union_null ?_ ?_)
  · exact gauss_point hS i (Real.sqrt_pos.2 (mul_pos hq (by linarith [hS.diag_nonneg (i := i)]))).ne'
  · exact gauss_point hS i (neg_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hq (by linarith [hS.diag_nonneg (i := i)]))).ne')

/-- a Normal variable with positive variance is negative with probability one half -/
lemma gauss_half (hS : S.PosSemidef) {i : ι} (hi : 0 < S i i) :
    (multivariateGaussian 0 S).real {z | z i < 0} = 1 / 2 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have hv : (S i i).toNNReal ≠ 0 := by simpa using hi
  have e0 : (0 : EuclideanSpace ℝ ι) i = 0 := rfl
  rw [e0] at hmp
  set g := gaussianReal 0 (S i i).toNNReal with hg
  have h1 : (multivariateGaussian 0 S).real {z | z i < 0} = g.real (Set.Iio 0) := by
    rw [Measure.real, Measure.real]; congr 1
    exact hmp.measure_preimage measurableSet_Iio.nullMeasurableSet
  have h2 : g.real (Set.Iio 0) = g.real (Set.Ioi 0) := by
    have hn : g.map (fun x => -x) = g := by rw [hg, gaussianReal_map_neg]; simp
    conv_lhs => rw [← hn]
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1; ext x; simp
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv
  have h3 : g.real (Set.Iic 0) = g.real (Set.Iio 0) := by
    rw [Measure.real, Measure.real, measure_congr Iio_ae_eq_Iic]
  have h4 : g.real (Set.Ioi 0) = 1 - g.real (Set.Iic 0) := by
    rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  rw [h1]; linarith

namespace Sq
variable (Q : Sq eq 𝓦 D S M)
include Q

/-- a moment with zero variance equals its mean in the sample, with probability one -/
lemma zero_var {k : ℕ} {i : ι} (h : pcv (Q.F k) (Q.v k) i i = 0) :
    ∀ᵐ w ∂(Q.P k), avg (fun m => Q.v k (w m)) i = ∫ x, Q.v k x i ∂(Q.F k) := by
  have mi : Measurable fun x => Q.v k x i := (measurable_pi_apply i).comp (Q.meas k)
  have ii : Integrable (fun x => Q.v k x i) (Q.F k) := integrable_bdd mi fun x => Q.bdd k x i
  have i2 : Integrable (fun x => Q.v k x i * Q.v k x i) (Q.F k) :=
    integrable_bdd (mi.mul mi) (K := M * M) fun x => by
      rw [abs_mul]
      exact mul_le_mul (Q.bdd _ _ _) (Q.bdd _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (Q.bdd k x i))
  set μ := ∫ x, Q.v k x i ∂(Q.F k) with hμ
  have hsq : ∫ x, (Q.v k x i - μ) ^ 2 ∂(Q.F k) = 0 := by
    have e : ∀ x, (Q.v k x i - μ) ^ 2 = Q.v k x i * Q.v k x i - 2 * μ * Q.v k x i + μ ^ 2 :=
      fun x => by ring
    simp_rw [e]
    have j1 : Integrable (fun x => 2 * μ * Q.v k x i) (Q.F k) := ii.const_mul _
    have j2 : Integrable (fun x => Q.v k x i * Q.v k x i - 2 * μ * Q.v k x i) (Q.F k) := i2.sub j1
    rw [integral_add j2 (integrable_const _), integral_sub i2 j1, integral_const_mul, ← hμ]
    simp only [pcv, ← hμ] at h
    simp; linarith
  have hae : ∀ᵐ x ∂(Q.F k), Q.v k x i = μ := by
    have hint : Integrable (fun x => (Q.v k x i - μ) ^ 2) (Q.F k) := by
      refine integrable_bdd ((mi.sub_const _).pow_const 2) (K := (2 * M) ^ 2) fun x => ?_
      rw [abs_pow]
      have := abs_sub (Q.v k x i) μ
      have := mean_bdd (Q.F k) (Q.bdd k) i
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [Q.bdd k x i]) 2
    have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 hsq
    filter_upwards [this] with x hx
    have hx' : (Q.v k x i - μ) ^ 2 = 0 := hx
    have := pow_eq_zero_iff (two_ne_zero) |>.1 hx'
    linarith
  have hall : ∀ᵐ w ∂(Q.P k), ∀ m, Q.v k (w m) i = μ := by
    rw [ae_all_iff]; intro m
    exact (measurePreserving_eval (fun _ : Fin (Q.n k) => Q.F k) m).quasiMeasurePreserving.ae hae
  filter_upwards [hall] with w hw
  have hn : (Q.n k : ℝ) ≠ 0 := by exact_mod_cast Q.n0 k
  simp only [avg, hw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Part 2: `limsup P(T_n > c_n) ≤ α` with `η = 0`, `0 < α < 1/2`, and variances that are zero or at
least `c`. -/
theorem part2 (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) {c : ℝ}
    (hc : 0 < c) (hvar : ∀ k i, pcv (Q.F k) (Q.v k) i i = 0 ∨ c ≤ pcv (Q.F k) (Q.v k) i i)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ k in atTop, (PP (Q.F k) (Q.n k) (Q.B k)).real
      {p | crit (Agg.max' ι) eq ε (Q.κ k) (Q.bn k) α 0 (fun m => Q.v k (p.1 m)) p.2 < Tn (Agg.max' ι) eq ε (fun m => Q.v k (p.1 m))}
        ≤ α + ρ := by
  have hS := Q.psd hM
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hγ
  have hmeas : Measurable (T0 (Agg.max' ι) eq D S ε) := (T0_cont D S ε).measurable
  obtain ⟨q, -, hq0, hq1, hq2⟩ := exists_q γ hmeas (T0_nonneg ε) (l := 1 - α)
    (by linarith) (by linarith)
  rcases hq0.lt_or_eq with hq | hq
  · -- q > 0
    have hle : γ.real {z | q ≤ T0 (Agg.max' ι) eq D S ε z} ≤ α := by
      have h1 : γ.real {z | q ≤ T0 (Agg.max' ι) eq D S ε z} ≤ γ.real {z | T0 (Agg.max' ι) eq D S ε z = q}
          + γ.real {z | q < T0 (Agg.max' ι) eq D S ε z} := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro z hz
        rcases (show q ≤ T0 (Agg.max' ι) eq D S ε z from hz).lt_or_eq with h | h
        · exact Or.inr h
        · exact Or.inl h.symm
      have h2 : γ.real {z | T0 (Agg.max' ι) eq D S ε z = q} = 0 := by
        rw [Measure.real, no_atom hS hε hq, ENNReal.toReal_zero]
      rw [compl_le, h2] at h1
      linarith
    have hlt : ∃ t, 0 < t ∧ t < q ∧ γ.real {z | t ≤ T0 (Agg.max' ι) eq D S ε z} ≤ α + ρ / 2 := by
      have hmono : Monotone fun m : ℕ => {z | T0 (Agg.max' ι) eq D S ε z < q - 1 / ((m : ℝ) + 1)} := by
        intro a b hab z hz
        have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := Nat.one_div_le_one_div hab
        have hz' : T0 (Agg.max' ι) eq D S ε z < q - 1 / ((a : ℝ) + 1) := hz
        show T0 (Agg.max' ι) eq D S ε z < q - 1 / ((b : ℝ) + 1)
        linarith
      have hU : ⋃ m : ℕ, {z | T0 (Agg.max' ι) eq D S ε z < q - 1 / ((m : ℝ) + 1)} = {z | T0 (Agg.max' ι) eq D S ε z < q} := by
        ext z; simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        constructor
        · rintro ⟨m, hm⟩; have : 0 < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        · intro h
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h)
          exact ⟨m, by linarith⟩
      have ht := tendsto_measure_iUnion_atTop (μ := γ) hmono
      rw [hU] at ht
      have ht' : Tendsto (fun m : ℕ => γ.real {z | T0 (Agg.max' ι) eq D S ε z < q - 1 / ((m : ℝ) + 1)}) atTop
          (𝓝 (γ.real {z | T0 (Agg.max' ι) eq D S ε z < q})) := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
      have e1 : ∀ t, γ.real {z | t ≤ T0 (Agg.max' ι) eq D S ε z} = 1 - γ.real {z | T0 (Agg.max' ι) eq D S ε z < t} := fun t => by
        rw [← probReal_compl_eq_one_sub (measurableSet_lt hmeas measurable_const)]
        congr 1; ext z; simp
      have hz : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨m, h1, h2⟩ := ((ht'.eventually_const_lt
        (show γ.real {z | T0 (Agg.max' ι) eq D S ε z < q} - ρ / 2 < γ.real {z | T0 (Agg.max' ι) eq D S ε z < q} by linarith)).and
        (hz.eventually_lt_const hq)).exists
      refine ⟨q - 1 / ((m : ℝ) + 1), by linarith, ?_, ?_⟩
      · have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      · rw [e1]; rw [e1] at hle; linarith
    obtain ⟨t, ht0, htq, ht⟩ := hlt
    set r := 1 + (q - t) / (4 * (q + 1)) with hr
    have hqt : 0 < q - t := by linarith
    have hu : 0 < (q - t) / (4 * (q + 1)) := by positivity
    have hq4 : (q - t) / (4 * (q + 1)) * q ≤ (q - t) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h1 : r * ((t + q) / 2) < q := by rw [hr]; nlinarith
    have h2 : t ≤ ((t + q) / 2 + 0) / r := by
      rw [le_div_iff₀ (by linarith), hr]; nlinarith
    filter_upwards [Q.combine (Φ := Agg.max' ι) hM hε (α := α) (η := 0) (x := (t + q) / 2) (r := r) (by linarith)
      (by linarith) (by rw [add_zero]; exact hq1 _ h1) (half_pos hρ)] with k hk
    have h3 : γ.real {z | ((t + q) / 2 + 0) / r ≤ T0 (Agg.max' ι) eq D S ε z} ≤ γ.real {z | t ≤ T0 (Agg.max' ι) eq D S ε z} :=
      measureReal_mono fun z hz => h2.trans hz
    linarith
  · -- q = 0
    rw [← hq] at hq2
    have hpos : γ.real {z | 0 < T0 (Agg.max' ι) eq D S ε z} ≤ α := by rw [compl_le]; linarith
    have hz : ∀ i ∈ D, S i i = 0 := by
      intro i hi
      by_contra hne
      have hSi : 0 < S i i := lt_of_le_of_ne hS.diag_nonneg (Ne.symm hne)
      have h1 : γ.real {z | z i < 0} ≤ γ.real {z | 0 < T0 (Agg.max' ι) eq D S ε z} := by
        refine measureReal_mono fun z hz => ?_
        have hz' : z i < 0 := hz
        show 0 < T0 (Agg.max' ι) eq D S ε z
        simp only [T0, Stat, Agg.max', lt_fold_max]; right
        refine ⟨i, mem_univ _, ?_⟩
        simp only [hi, if_true]
        rw [tm_div _ _ (by linarith)]
        refine div_pos ?_ (by linarith)
        unfold tm; split_ifs
        · exact sq_pos_of_neg hz'
        · rw [min_eq_left hz'.le]; exact sq_pos_of_neg hz'
      rw [gauss_half hS hSi] at h1
      linarith
    have hv : ∀ᶠ k in atTop, ∀ i, i ∈ D → pcv (Q.F k) (Q.v k) i i = 0 := by
      rw [eventually_all]; intro i
      by_cases hi : i ∈ D
      · have := Q.cov i i
        rw [hz i hi] at this
        filter_upwards [this.eventually_lt_const hc] with k hk _
        rcases hvar k i with h | h
        · exact h
        · linarith
      · exact Eventually.of_forall fun _ h => absurd h hi
    filter_upwards [hv, Q.inf_pos hρ, Q.Blim.eventually_gt_atTop 0] with k h1 h2 h3
    have hae : ∀ᵐ w ∂(Q.P k), ∀ i, i ∈ D → avg (fun m => Q.v k (w m)) i = ∫ x, Q.v k x i ∂(Q.F k) := by
      rw [ae_all_iff]; intro i
      by_cases hi : i ∈ D
      · filter_upwards [Q.zero_var (h1 i hi)] with w hw _ using hw
      · exact ae_of_all _ fun _ h => absurd h hi
    set N : Set (Fin (Q.n k) → 𝓦) :=
      {w | ¬ ∀ i, i ∈ D → avg (fun m => Q.v k (w m)) i = ∫ x, Q.v k x i ∂(Q.F k)} with hN
    have hN0 : (Q.P k).real N = 0 := by
      have h0 : (Q.P k) N = 0 := hae
      rw [Measure.real, h0, ENNReal.toReal_zero]
    have hsub : {p : (Fin (Q.n k) → 𝓦) × (Fin (Q.B k) → Fin (Q.n k) → Fin (Q.n k)) |
        crit (Agg.max' ι) eq ε (Q.κ k) (Q.bn k) α 0 (fun m => Q.v k (p.1 m)) p.2 < Tn (Agg.max' ι) eq ε (fun m => Q.v k (p.1 m))} ⊆
        {p | p.1 ∈ N ∪ {w | ∃ i ∉ D, √(Q.n k) * avg (fun j => Q.v k (w j)) i ≤ 0}} := by
      intro p hp
      by_contra hcon
      simp only [Set.mem_setOf_eq, Set.mem_union, hN, not_or, not_not, not_exists, not_and, not_le] at hcon
      have hT : Tn (Agg.max' ι) eq ε (fun m => Q.v k (p.1 m)) ≤ 0 := by
        refine Stat_le.2 ⟨le_rfl, fun i _ => ?_⟩
        rw [tm_div _ _ (by linarith [cv_nonneg (fun m => Q.v k (p.1 m)) i])]
        refine (div_eq_zero_iff.2 (Or.inl ?_)).le
        have hnn : 0 ≤ √(Q.n k) * avg (fun m => Q.v k (p.1 m)) i := by
          by_cases hi : i ∈ D
          · rw [hcon.1 i hi]; exact mul_nonneg (Real.sqrt_nonneg _) (Q.mean_nonneg k i)
          · exact (hcon.2 i hi).le
        unfold tm; split_ifs with he
        · have hi : i ∈ D := by by_contra h; exact Q.not_eq h he
          rw [hcon.1 i hi, Q.mean_eq k i he]; simp
        · rw [min_eq_right hnn]; simp
      have hcr : 0 ≤ crit (Agg.max' ι) eq ε (Q.κ k) (Q.bn k) α 0 (fun m => Q.v k (p.1 m)) p.2 := by
        unfold crit
        rw [add_zero, add_zero]
        exact quant_nonneg _ (by linarith) fun b => Stat_nonneg _ _ _
      have hp' : crit (Agg.max' ι) eq ε (Q.κ k) (Q.bn k) α 0 (fun m => Q.v k (p.1 m)) p.2
        < Tn (Agg.max' ι) eq ε (fun m => Q.v k (p.1 m)) := hp
      linarith
    have := unif_prob (Q.n0 k)
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := Q.PP_fst k _
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 0 + ρ := add_le_add hN0.le h2
      _ ≤ α + ρ := by linarith

end Sq
end EntryGame.P34
