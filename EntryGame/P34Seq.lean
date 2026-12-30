import EntryGame.P34Boot

/-! Limits along a sequence of distributions: the statistic and the bootstrap quantile. -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Agg ι} {eq : ι → Prop} [DecidablePred eq]
variable {𝓦 : Type*} [MeasurableSpace 𝓦]

/-- Bound for a section, off an exceptional set that need not be measurable -/
lemma prod_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (P : Measure A) (Q : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set (A × B)} (hE : MeasurableSet E)
    (G : Set A) {c : ℝ} (hc : 0 ≤ c) (h : ∀ w ∉ G, Q.real (Prod.mk w ⁻¹' E) ≤ c) :
    (P.prod Q).real E ≤ c + P.real G := by
  have key : (P.prod Q) E ≤ ENNReal.ofReal c + P G := by
    rw [Measure.prod_apply hE]
    calc ∫⁻ w, Q (Prod.mk w ⁻¹' E) ∂P
        ≤ ∫⁻ w, (ENNReal.ofReal c + (toMeasurable P G).indicator 1 w) ∂P := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ toMeasurable P G
          · simp only [Set.indicator_of_mem hw, Pi.one_apply]
            exact prob_le_one.trans le_add_self
          · simp only [Set.indicator_of_notMem hw, add_zero]
            have := h w fun hg => hw (subset_toMeasurable P G hg)
            rw [Measure.real] at this
            exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).2 this
      _ = ENNReal.ofReal c + P G := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_indicator_one (measurableSet_toMeasurable P G), measure_toMeasurable]
          simp
  have := ENNReal.toReal_mono (by finiteness) key
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal hc] at this

lemma Stat_meas {X : Type*} [MeasurableSpace X] (D : Finset ι) (m s : X → ι → ℝ)
    (hm : ∀ i, Measurable fun x => m x i) (hs : ∀ i, Measurable fun x => s x i) :
    Measurable fun x => Stat Φ eq D (m x) (s x) := by
  refine Φ.cont.measurable.comp (measurable_pi_iff.2 fun i => ?_)
  split_ifs
  · exact (tm_cont i).measurable.comp ((hm i).div (hs i).sqrt)
  · exact measurable_const

lemma avg_meas {v : 𝓦 → ι → ℝ} (hv : Measurable v) {n m : ℕ} (β : Fin m → Fin n) (i : ι) :
    Measurable fun w : Fin n → 𝓦 => avg ((fun k => v (w k)) ∘ β) i := by
  unfold avg
  have : ∀ k : Fin m, Measurable fun w : Fin n → 𝓦 => v (w (β k)) i := fun k =>
    (measurable_pi_apply i).comp (hv.comp (measurable_pi_apply _))
  simp only [Function.comp_apply]
  fun_prop

lemma cv_meas {v : 𝓦 → ι → ℝ} (hv : Measurable v) {n m : ℕ} (β : Fin m → Fin n) (i j : ι) :
    Measurable fun w : Fin n → 𝓦 => cv ((fun k => v (w k)) ∘ β) i j := by
  unfold cv
  have h : ∀ (k : Fin m) (i : ι), Measurable fun w : Fin n → 𝓦 => v (w (β k)) i := fun k i =>
    (measurable_pi_apply i).comp (hv.comp (measurable_pi_apply _))
  have := avg_meas hv β
  simp only [Function.comp_apply] at this ⊢
  exact (Finset.measurable_fun_sum _ fun k _ => ((h k i).sub (this i)).mul ((h k j).sub (this j))).const_mul _

lemma Tb_meas {v : 𝓦 → ι → ℝ} (hv : Measurable v) (ε κ bn : ℝ) {n : ℕ} (β : Fin n → Fin n) :
    Measurable fun w : Fin n → 𝓦 => Tb Φ eq ε κ bn (fun k => v (w k)) β := by
  have h1 : ∀ i, Measurable fun w : Fin n → 𝓦 => avg (fun k => v (w k)) i := avg_meas hv id
  have h2 : ∀ i, Measurable fun w : Fin n → 𝓦 => cv (fun k => v (w k)) i i := fun i => cv_meas hv id i i
  refine Stat_meas univ _ _ (fun i => ?_) fun i => (cv_meas hv β i i).add_const _
  refine (((avg_meas hv β i).sub (h1 i)).const_mul _).add ?_
  unfold phi
  split_ifs
  · exact measurable_const
  · have hs := ((h2 i).add_const ε).sqrt
    exact Measurable.ite (measurableSet_lt measurable_const ((((h1 i).const_mul _).const_mul _).div hs))
      (hs.mul_const _) measurable_const

/-- The probability space: the sample, and the indices of the `B` bootstrap samples given the sample -/
noncomputable abbrev PP (F : Measure 𝓦) (n B : ℕ) :
    Measure ((Fin n → 𝓦) × (Fin B → Fin n → Fin n)) :=
  (Measure.pi fun _ : Fin n => F).prod (Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin n => unif n)

lemma prop_set_meas {v : 𝓦 → ι → ℝ} (hv : Measurable v) (ε κ bn x l : ℝ) (n B : ℕ) :
    MeasurableSet {p : (Fin n → 𝓦) × (Fin B → Fin n → Fin n) |
      l ≤ prop (fun b => Tb Φ eq ε κ bn (fun k => v (p.1 k)) (p.2 b)) x} := by
  refine measurableSet_le measurable_const ?_
  refine measurable_from_prod_countable_left fun β => ?_
  unfold prop
  refine (Finset.measurable_fun_sum _ fun b _ => ?_).const_mul _
  exact Measurable.ite (measurableSet_le (Tb_meas hv ε κ bn (β b)) measurable_const)
    measurable_const measurable_const

/-- Chebyshev for one component of `√n (V̄ - μ)` -/
lemma tail (F : Measure 𝓦) [IsProbabilityMeasure F] {v : 𝓦 → ι → ℝ} (hv : Measurable v) {M : ℝ}
    (hb : ∀ x i, |v x i| ≤ M) {n : ℕ} (hn : n ≠ 0) (i : ι) {d : ℝ} (hd : 0 < d) :
    (Measure.pi fun _ : Fin n => F).real {w | d ≤ |Zs F v w i|} ≤ M ^ 2 / d ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h := lln F (f := fun x => v x i) ((measurable_pi_apply i).comp hv) (fun x => hb x i) hn
    (δ := d / √n) (by positivity)
  have e : (n : ℝ) * (d / √n) ^ 2 = d ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn'.le]; field_simp
  rw [e] at h
  refine (measureReal_mono ?_).trans h
  intro w hw
  simp only [Set.mem_setOf_eq, Zs, abs_mul, abs_of_pos hs] at hw ⊢
  rw [div_le_iff₀' hs]; exact hw

/-- A sequence of distributions, sample sizes and tuning constants as in the proof, after taking
subsequences: covariances converge to `S`, `√n μ_i` is bounded for `i ∈ D` and diverges otherwise. -/
structure Sq (eq : ι → Prop) (𝓦 : Type*) [MeasurableSpace 𝓦] (D : Finset ι) (S : Matrix ι ι ℝ) (M : ℝ) where
  F : ℕ → Measure 𝓦
  prob : ∀ k, IsProbabilityMeasure (F k)
  v : ℕ → 𝓦 → ι → ℝ
  meas : ∀ k, Measurable (v k)
  bdd : ∀ k x i, |v k x i| ≤ M
  n : ℕ → ℕ
  n0 : ∀ k, n k ≠ 0
  nlim : Tendsto n atTop atTop
  B : ℕ → ℕ
  Blim : Tendsto B atTop atTop
  κ : ℕ → ℝ
  κlim : Tendsto κ atTop atTop
  bn : ℕ → ℝ
  mean_eq : ∀ k i, eq i → ∫ x, v k x i ∂(F k) = 0
  mean_nonneg : ∀ k i, 0 ≤ ∫ x, v k x i ∂(F k)
  cov : ∀ i j, Tendsto (fun k => pcv (F k) (v k) i j) atTop (𝓝 (S i j))
  fin : ∀ i ∈ D, ∃ h : ℝ, ∀ᶠ k in atTop, √(n k) * ∫ x, v k x i ∂(F k) ≤ h
  inf : ∀ i ∉ D, Tendsto (fun k => √(n k) * ∫ x, v k x i ∂(F k)) atTop atTop

namespace Sq
variable {D : Finset ι} {S : Matrix ι ι ℝ} {M : ℝ} (Q : Sq eq 𝓦 D S M)
instance (k : ℕ) : IsProbabilityMeasure (Q.F k) := Q.prob k

/-- Probability of the sample -/
noncomputable abbrev P (k : ℕ) : Measure (Fin (Q.n k) → 𝓦) := Measure.pi fun _ => Q.F k

include Q

lemma psd (hM : 0 ≤ M) : S.PosSemidef := (clt_array Q.F Q.v Q.meas hM Q.bdd Q.n0 Q.nlim Q.cov).1

lemma not_eq {i : ι} (hi : i ∉ D) : ¬ eq i := fun h => by
  have := Q.inf i hi
  simp only [Q.mean_eq _ i h, mul_zero] at this
  exact not_tendsto_const_atTop _ _ this

lemma diverge_tail (i : ι) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, (Q.P k).real {w | d k ≤ |Zs (Q.F k) (Q.v k) w i|} ≤ ρ := by
  have h1 : Tendsto (fun k => M ^ 2 / d k ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hd)
  filter_upwards [h1.eventually_le_const hρ, hd.eventually_gt_atTop 0] with k h2 h3
  exact (tail (Q.F k) (Q.meas k) (Q.bdd k) (Q.n0 k) i h3).trans h2

/-- Moments with `h = ∞` are positive with probability approaching one -/
lemma inf_pos {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ k in atTop,
    (Q.P k).real {w | ∃ i ∉ D, √(Q.n k) * avg (fun j => Q.v k (w j)) i ≤ 0} ≤ ρ := by
  have hc : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have h : ∀ᶠ k in atTop, ∀ i, i ∉ D → (Q.P k).real
      {w | √(Q.n k) * ∫ x, Q.v k x i ∂(Q.F k) ≤ |Zs (Q.F k) (Q.v k) w i|} ≤ ρ / (Fintype.card ι + 1) := by
    rw [eventually_all]; intro i
    by_cases hi : i ∈ D
    · exact Eventually.of_forall fun _ h => absurd hi h
    · filter_upwards [Q.diverge_tail i (Q.inf i hi) (div_pos hρ hc)] with k hk _ using hk
  filter_upwards [h] with k hk
  have hsub : {w : Fin (Q.n k) → 𝓦 | ∃ i ∉ D, √(Q.n k) * avg (fun j => Q.v k (w j)) i ≤ 0} ⊆
      ⋃ i, {w | i ∉ D ∧ √(Q.n k) * ∫ x, Q.v k x i ∂(Q.F k) ≤ |Zs (Q.F k) (Q.v k) w i|} := by
    rintro w ⟨i, hi, hw⟩
    refine Set.mem_iUnion.2 ⟨i, hi, ?_⟩
    simp only [Zs, mul_sub]
    refine le_trans ?_ (neg_le_abs _)
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ ∑ i, _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, ρ / (Fintype.card ι + 1) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ D
        · simp only [hi, not_true, false_and, Set.setOf_false, measureReal_empty]; positivity
        · simpa [hi] using hk i hi
    _ ≤ ρ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith

/-- Sample covariances are close to `S` -/
lemma cov_close (hM : 0 ≤ M) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) : ∀ᶠ k in atTop,
    (Q.P k).real {w | ∃ i j, δ < |cv (fun m => Q.v k (w m)) i j - S i j|} ≤ ρ := by
  obtain ⟨N, -, hN⟩ := cov_lln (ι := ι) hM (half_pos hδ) hρ
  have h1 : ∀ᶠ k in atTop, ∀ i j, |pcv (Q.F k) (Q.v k) i j - S i j| < δ / 2 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    exact (Metric.tendsto_nhds.1 (Q.cov i j)) _ (half_pos hδ)
  filter_upwards [h1, Q.nlim.eventually_ge_atTop N] with k hk hk2
  refine (measureReal_mono ?_).trans (hN _ hk2 𝓦 (Q.F k) (Q.v k) (Q.meas k) (Q.bdd k))
  rintro w ⟨i, j, hw⟩
  refine ⟨i, j, ?_⟩
  have := abs_sub_le (cv (fun m => Q.v k (w m)) i j) (pcv (Q.F k) (Q.v k) i j) (S i j)
  linarith [hk i j]

/-- The statistic: `limsup P(T_n > y) ≤ P(T⁰ ≥ y/r)` for every `r > 1`. -/
theorem stat_upper (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 1 < r) (y : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, (Q.P k).real {w | y < Tn Φ eq ε (fun m => Q.v k (w m))}
      ≤ (multivariateGaussian 0 S).real {z | y / r ≤ T0 Φ eq D S ε z} + ρ := by
  have hS := Q.psd hM
  have hSi : ∀ i, 0 ≤ S i i := fun i => hS.diag_nonneg
  set δ := (r - 1) * ε / r with hδdef
  have hr0 : 0 < r := by linarith
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) hε) hr0
  have hC : IsClosed {z | y / r ≤ T0 Φ eq D S ε z} := isClosed_le continuous_const (T0_cont D S ε)
  have c := (clt_array Q.F Q.v Q.meas hM Q.bdd Q.n0 Q.nlim Q.cov).2 _ hC (ρ / 3) (by positivity)
  filter_upwards [c, Q.cov_close hM hδ (show 0 < ρ / 3 by positivity),
    Q.inf_pos (show 0 < ρ / 3 by positivity)] with k h1 h2 h3
  have hsub : {w : Fin (Q.n k) → 𝓦 | y < Tn Φ eq ε (fun m => Q.v k (w m))} ⊆
      ({w | Zs (Q.F k) (Q.v k) w ∈ {z | y / r ≤ T0 Φ eq D S ε z}} ∪
        {w | ∃ i j, δ < |cv (fun m => Q.v k (w m)) i j - S i j|}) ∪
        {w | ∃ i ∉ D, √(Q.n k) * avg (fun j => Q.v k (w j)) i ≤ 0} := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_le, not_lt, not_and] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have e : ∀ i, √(Q.n k) * avg (fun m => Q.v k (w m)) i
        = Zs (Q.F k) (Q.v k) w i + √(Q.n k) * ∫ x, Q.v k x i ∂(Q.F k) := fun i => by
      simp only [Zs]; ring
    have u := upper (Φ := Φ) (eq := eq) (D := D) (z := fun i => Zs (Q.F k) (Q.v k) w i)
      (m := fun i => √(Q.n k) * ∫ x, Q.v k x i ∂(Q.F k)) (s := fun i => S i i + ε)
      (s' := fun i => cv (fun m => Q.v k (w m)) i i + ε) hr0
      (fun i => mul_nonneg (Real.sqrt_nonneg _) (Q.mean_nonneg k i))
      (fun i hi => by simp [Q.mean_eq k i hi])
      (fun i hi => ⟨Q.not_eq hi, by rw [← e]; exact (c3 i hi).le⟩)
      (fun i => by linarith [hSi i]) (fun i => by linarith [cv_nonneg (fun m => Q.v k (w m)) i])
      (fun i => by
        have g := (abs_le.1 (c2 i i)).1
        have g0 := hSi i
        have e1 : r * δ = (r - 1) * ε := by rw [hδdef]; field_simp
        have g1 : r * (S i i - δ) ≤ r * cv (fun m => Q.v k (w m)) i i :=
          mul_le_mul_of_nonneg_left (by linarith) hr0.le
        nlinarith [mul_nonneg (show 0 ≤ r - 1 by linarith) g0])
    have hT : Tn Φ eq ε (fun m => Q.v k (w m)) ≤ r * T0 Φ eq D S ε (Zs (Q.F k) (Q.v k) w) := by
      unfold Tn T0; simp only [e]; exact u
    rw [lt_div_iff₀ hr0] at c1
    have hw' : y < Tn Φ eq ε (fun m => Q.v k (w m)) := hw
    nlinarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add_left (measureReal_union_le _ _) _
    _ ≤ (((multivariateGaussian 0 S).real {z | y / r ≤ T0 Φ eq D S ε z} + ρ / 3) + ρ / 3) + ρ / 3 :=
        add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- `φ = 0` with probability approaching one when `h < ∞` -/
lemma phi_fin {ε : ℝ} (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ k in atTop,
    (Q.P k).real {w | ∃ i ∈ D, phi eq ε (Q.κ k) (Q.bn k) (fun m => Q.v k (w m)) i ≠ 0} ≤ ρ := by
  have hc : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hse : 0 < √ε := Real.sqrt_pos.2 hε
  have h : ∀ᶠ k in atTop, ∀ i, i ∈ D → (Q.P k).real
      {w | phi eq ε (Q.κ k) (Q.bn k) (fun m => Q.v k (w m)) i ≠ 0} ≤ ρ / (Fintype.card ι + 1) := by
    rw [eventually_all]; intro i
    by_cases hi : i ∈ D
    · obtain ⟨h, hh⟩ := Q.fin i hi
      have hd : Tendsto (fun k => Q.κ k * √ε - h) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (Q.κlim.atTop_mul_const hse)
      filter_upwards [Q.diverge_tail i hd (div_pos hρ hc), hh, Q.κlim.eventually_gt_atTop 0]
        with k h1 h2 h3 _
      refine (measureReal_mono ?_).trans h1
      intro w hw
      by_contra hcon
      refine hw (phi_zero hε h3 (cv_nonneg _ _) ?_)
      have : |Zs (Q.F k) (Q.v k) w i| < Q.κ k * √ε - h := not_le.1 hcon
      have g := (le_abs_self _).trans_lt this
      simp only [Zs, mul_sub] at g
      linarith
    · exact Eventually.of_forall fun _ h => absurd h hi
  filter_upwards [h] with k hk
  have hsub : {w : Fin (Q.n k) → 𝓦 | ∃ i ∈ D, phi eq ε (Q.κ k) (Q.bn k) (fun m => Q.v k (w m)) i ≠ 0} ⊆
      ⋃ i, {w | i ∈ D ∧ phi eq ε (Q.κ k) (Q.bn k) (fun m => Q.v k (w m)) i ≠ 0} := by
    rintro w ⟨i, hi, hw⟩
    exact Set.mem_iUnion.2 ⟨i, hi, hw⟩
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ ∑ i, _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, ρ / (Fintype.card ι + 1) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ D
        · simpa [hi] using hk i hi
        · simp only [hi, false_and, Set.setOf_false, measureReal_empty]; positivity
    _ ≤ ρ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith

/-- The bootstrap: if `P(T⁰ ≤ r x) < l` with `r > 1`, the proportion of the `T_n^{*b}` that do not
exceed `x` is below `l` with probability approaching one. -/
theorem boot_prop (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) {x r l : ℝ} (hr : 1 < r)
    (hH : (multivariateGaussian 0 S).real {z | T0 Φ eq D S ε z ≤ r * x} < l) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, (PP (Q.F k) (Q.n k) (Q.B k)).real
      {p | l ≤ prop (fun b => Tb Φ eq ε (Q.κ k) (Q.bn k) (fun m => Q.v k (p.1 m)) (p.2 b)) x} ≤ ρ := by
  obtain ⟨p, hp, ν, hν, N, hN⟩ := boot_cdf hM (fun i => (Q.psd hM).diag_nonneg) D hε hr hH
  have hB : Tendsto (fun k => 1 / ((Q.B k : ℝ) * (l - p) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp Q.Blim).atTop_mul_const
      (pow_pos (sub_pos.2 hp) 2))
  filter_upwards [Q.cov_close hM hν (show 0 < ρ / 3 by positivity),
    Q.phi_fin hε (show 0 < ρ / 3 by positivity), Q.nlim.eventually_ge_atTop N,
    Q.Blim.eventually_gt_atTop 0, hB.eventually_le_const (show 0 < ρ / 3 by positivity)]
    with k h1 h2 h3 h4 h5
  have := unif_prob (Q.n0 k)
  refine (prod_bound _ _ (prop_set_meas (Q.meas k) ε (Q.κ k) (Q.bn k) x l (Q.n k) (Q.B k))
    ({w | ∃ i j, ν < |cv (fun m => Q.v k (w m)) i j - S i j|} ∪
      {w | ∃ i ∈ D, phi eq ε (Q.κ k) (Q.bn k) (fun m => Q.v k (w m)) i ≠ 0})
    (c := ρ / 3) (by positivity) fun w hw => ?_).trans ?_
  · simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_lt, not_and, not_not] at hw
    have b := hN (Q.n k) h3 (Q.n0 k) (fun m => Q.v k (w m)) (fun m i => Q.bdd k _ i) hw.1
      (Q.κ k) (Q.bn k) hw.2
    exact (draws (Q.n0 k) _ hp b h4.ne').trans h5
  · have := measureReal_union_le (μ := Q.P k)
      {w | ∃ i j, ν < |cv (fun m => Q.v k (w m)) i j - S i j|}
      {w | ∃ i ∈ D, phi eq ε (Q.κ k) (Q.bn k) (fun m => Q.v k (w m)) i ≠ 0}
    linarith

/-- An event that involves the sample only -/
lemma PP_fst (k : ℕ) (A : Set (Fin (Q.n k) → 𝓦)) :
    (PP (Q.F k) (Q.n k) (Q.B k)).real {p | p.1 ∈ A} ≤ (Q.P k).real A := by
  have := unif_prob (Q.n0 k)
  have h : (PP (Q.F k) (Q.n k) (Q.B k)) {p | p.1 ∈ A} ≤ (Q.P k) A := by
    have : {p : (Fin (Q.n k) → 𝓦) × (Fin (Q.B k) → Fin (Q.n k) → Fin (Q.n k)) | p.1 ∈ A}
        = A ×ˢ Set.univ := by ext; simp
    rw [this, Measure.prod_prod]; simp
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

end Sq
end EntryGame.P34
