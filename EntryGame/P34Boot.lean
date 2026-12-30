import EntryGame.P34Clt
import Mathlib.Probability.UniformOn

/-! The bootstrap: limit of the conditional distribution, uniformly over data sets whose sample
covariance matrix is close to `S`, and the proportion of the `B` statistics. -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Agg ι} {eq : ι → Prop} [DecidablePred eq]

/-- Uniform distribution on the observations -/
noncomputable abbrev unif (n : ℕ) : Measure (Fin n) := uniformOn Set.univ

lemma unif_prob {n : ℕ} (hn : n ≠ 0) : IsProbabilityMeasure (unif n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  infer_instance

lemma integral_unif {n : ℕ} (hn : n ≠ 0) (f : Fin n → ℝ) :
    ∫ k, f k ∂(unif n) = (n : ℝ)⁻¹ * ∑ k, f k := by
  haveI := unif_prob hn
  rw [integral_fintype Integrable.of_finite, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Measure.real, uniformOn_univ, Measure.count_singleton]; simp

lemma pcv_unif {n : ℕ} (hn : n ≠ 0) (a : Fin n → ι → ℝ) (i j : ι) : pcv (unif n) a i j = cv a i j := by
  rw [pcv, integral_unif hn, integral_unif hn, integral_unif hn, cv_eq hn]; rfl

lemma Zs_unif {n : ℕ} (hn : n ≠ 0) (a : Fin n → ι → ℝ) (β : Fin n → Fin n) (i : ι) :
    Zs (unif n) a β i = √n * (avg (a ∘ β) i - avg a i) := by
  simp only [Zs, integral_unif hn]; rfl

/-- The conditional central limit theorem, uniformly over the data -/
theorem boot_clt {M : ℝ} (hM : 0 ≤ M) (S : Matrix ι ι ℝ) {C : Set (EuclideanSpace ℝ ι)}
    (hC : IsClosed C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν > 0, ∃ N : ℕ, ∀ n ≥ N, n ≠ 0 → ∀ a : Fin n → ι → ℝ, (∀ k i, |a k i| ≤ M) →
      (∀ i j, |cv a i j - S i j| ≤ ν) →
      (Measure.pi fun _ : Fin n => unif n).real {β | Zs (unif n) a β ∈ C}
        ≤ (multivariateGaussian 0 S).real C + δ := by
  by_contra hcon
  push Not at hcon
  choose n hnm hn0 a ha hcv hbad using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (by positivity) m
  haveI : ∀ m, IsProbabilityMeasure (unif (n m)) := fun m => unif_prob (hn0 m)
  have hlim : ∀ i j, Tendsto (fun m => pcv (unif (n m)) (a m) i j) atTop (𝓝 (S i j)) := fun i j => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [pcv_unif (hn0 m)]; exact hcv m i j
  obtain ⟨_, h⟩ := clt_array (𝓧 := fun m => Fin (n m)) (fun m => unif (n m)) a
    (fun m => measurable_of_finite _) hM ha hn0 (tendsto_atTop_mono hnm tendsto_id) hlim
  obtain ⟨m, hm⟩ := (h C hC δ hδ).exists
  exact absurd hm (not_le.2 (hbad m))

lemma tm_cont (i : ι) : Continuous (tm eq i) := by
  unfold tm; split_ifs <;> fun_prop

lemma Stat_cont {X : Type*} [TopologicalSpace X] (D : Finset ι) (m : X → ι → ℝ) (s : ι → ℝ)
    (hm : ∀ i, Continuous fun x => m x i) : Continuous fun x => Stat Φ eq D (m x) s := by
  refine Φ.cont.comp (continuous_pi fun i => ?_)
  split_ifs
  · exact (tm_cont i).comp ((hm i).div_const _)
  · exact continuous_const

/-- The variable `T⁰` -/
noncomputable def T0 (Φ : Agg ι) (eq : ι → Prop) [DecidablePred eq] (D : Finset ι) (S : Matrix ι ι ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ ι) : ℝ := Stat Φ eq D (fun i => z i) fun i => S i i + ε

lemma T0_cont (D : Finset ι) (S : Matrix ι ι ℝ) (ε : ℝ) : Continuous (T0 Φ eq D S ε) :=
  Stat_cont D (fun z : EuclideanSpace ℝ ι => fun i => z i) _ fun i => by fun_prop

/-- Conditional probability that the bootstrap statistic does not exceed `x` -/
theorem boot_cdf {M : ℝ} (hM : 0 ≤ M) {S : Matrix ι ι ℝ} (hS : ∀ i, 0 ≤ S i i) (D : Finset ι)
    {ε : ℝ} (hε : 0 < ε) {x r l : ℝ} (hr : 1 < r)
    (hH : (multivariateGaussian 0 S).real {z | T0 Φ eq D S ε z ≤ r * x} < l) :
    ∃ p < l, ∃ ν > 0, ∃ N : ℕ, ∀ n ≥ N, n ≠ 0 → ∀ a : Fin n → ι → ℝ, (∀ k i, |a k i| ≤ M) →
      (∀ i j, |cv a i j - S i j| ≤ ν) → ∀ κ bn : ℝ, (∀ i ∈ D, phi eq ε κ bn a i = 0) →
      (Measure.pi fun _ : Fin n => unif n).real {β | Tb Φ eq ε κ bn a β ≤ x} ≤ p := by
  set H := (multivariateGaussian 0 S).real {z | T0 Φ eq D S ε z ≤ r * x} with hHdef
  set d := (l - H) / 3 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set e := (r - 1) * ε / 2 with he
  have he0 : 0 < e := by rw [he]; have : 0 < r - 1 := by linarith
                         positivity
  have hC : IsClosed {z | T0 Φ eq D S ε z ≤ r * x} := isClosed_le (T0_cont D S ε) continuous_const
  obtain ⟨ν, hν, N1, h1⟩ := boot_clt hM S hC hd0
  obtain ⟨N2, -, h2⟩ := cov_lln (ι := ι) hM he0 hd0
  refine ⟨H + 2 * d, by rw [hd]; linarith, min ν e, lt_min hν he0, max N1 N2, ?_⟩
  intro n hn hn0 a ha hcv κ bn hphi
  haveI := unif_prob hn0
  have k1 := h1 n (le_trans (le_max_left _ _) hn) hn0 a ha fun i j => (hcv i j).trans (min_le_left _ _)
  have k2 := h2 n (le_trans (le_max_right _ _) hn) (Fin n) (unif n) a (measurable_of_finite _) ha
  have hsub : {β | Tb Φ eq ε κ bn a β ≤ x} ⊆ {β | Zs (unif n) a β ∈ {z | T0 Φ eq D S ε z ≤ r * x}} ∪
      {β | ∃ i j, e ≤ |cv (fun k => a (β k)) i j - pcv (unif n) a i j|} := by
    intro β hβ
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_le] at hc
    refine absurd ?_ (not_le.2 hc.1)
    have hl := lower (Φ := Φ) (eq := eq) (D := D) (z := fun i => √n * (avg (a ∘ β) i - avg a i))
      (p := phi eq ε κ bn a) (s := fun i => S i i + ε) (s' := fun i => cv (a ∘ β) i i + ε) (r := r)
      (by linarith) hphi (fun i => by linarith [hS i])
      (fun i => by linarith [cv_nonneg (a ∘ β) i]) (fun i => by
        have g1 := hc.2 i i
        rw [pcv_unif hn0] at g1
        have g2 := (hcv i i).trans (min_le_right _ _)
        have g3 := (abs_lt.1 g1).2
        have g4 := (abs_le.1 g2).2
        have g5 : cv (a ∘ β) i i ≤ S i i + 2 * e := by
          have : cv (a ∘ β) i i = cv (fun k => a (β k)) i i := rfl
          rw [this]; linarith
        have g6 : 0 ≤ (r - 1) * S i i := mul_nonneg (by linarith) (hS i)
        have : 2 * e = (r - 1) * ε := by rw [he]; ring
        nlinarith)
    have hz : T0 Φ eq D S ε (Zs (unif n) a β) = Stat Φ eq D (fun i => √n * (avg (a ∘ β) i - avg a i))
        fun i => S i i + ε := by
      unfold T0; congr 1; ext i; exact Zs_unif hn0 a β i
    rw [hz]
    exact hl.trans (mul_le_mul_of_nonneg_left hβ (by linarith))
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ (H + d) + d := add_le_add k1 k2
    _ = _ := by ring

/-- The proportion among `B` independent bootstrap samples -/
theorem draws {n : ℕ} (hn : n ≠ 0) (T : (Fin n → Fin n) → ℝ) {x p l : ℝ} (hpl : p < l)
    (hp : (Measure.pi fun _ : Fin n => unif n).real {β | T β ≤ x} ≤ p) {B : ℕ} (hB : B ≠ 0) :
    (Measure.pi fun _ : Fin B => Measure.pi fun _ : Fin n => unif n).real
      {βs | l ≤ prop (fun b => T (βs b)) x} ≤ 1 / (B * (l - p) ^ 2) := by
  haveI := unif_prob hn
  have h := lln (Measure.pi fun _ : Fin n => unif n) (f := fun β => if T β ≤ x then (1 : ℝ) else 0)
    (measurable_of_finite _) (K := 1) (fun β => by split_ifs <;> simp) hB (sub_pos.2 hpl)
  rw [one_pow] at h
  refine (measureReal_mono ?_).trans h
  intro βs hβ
  have hm : ∫ β, (if T β ≤ x then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Fin n => unif n)
      = (Measure.pi fun _ : Fin n => unif n).real {β | T β ≤ x} := by
    have : (fun β => if T β ≤ x then (1 : ℝ) else 0) = Set.indicator {β | T β ≤ x} 1 := by
      ext β; simp [Set.indicator_apply]
    rw [this, integral_indicator_one (Set.toFinite _).measurableSet]
  simp only [Set.mem_setOf_eq, hm]
  refine le_trans ?_ (le_abs_self _)
  have : l ≤ (B : ℝ)⁻¹ * ∑ b, if T (βs b) ≤ x then (1 : ℝ) else 0 := hβ
  linarith

end EntryGame.P34
