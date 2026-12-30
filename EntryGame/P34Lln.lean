import EntryGame.P34Core
import Mathlib.MeasureTheory.Integral.Pi

/-! Law of large numbers for bounded iid rows, with an explicit bound that does not depend on the
distribution (Chebyshev). Used for the sample, for the bootstrap samples and for the `B` draws. -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {𝓦 : Type*} [MeasurableSpace 𝓦]

lemma integrable_bdd {F : Measure 𝓦} [IsFiniteMeasure F] {f : 𝓦 → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ w, |f w| ≤ K) : Integrable f F :=
  Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun w => by simpa using hK w)

lemma memLp_bdd {F : Measure 𝓦} [IsFiniteMeasure F] {f : 𝓦 → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ w, |f w| ≤ K) : MemLp f 2 F :=
  MemLp.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun w => by simpa using hK w)

theorem lln (F : Measure 𝓦) [IsProbabilityMeasure F] {f : 𝓦 → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ w, |f w| ≤ K) {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => F).real
      {w | δ ≤ |(n : ℝ)⁻¹ * ∑ k, f (w k) - ∫ x, f x ∂F|} ≤ K ^ 2 / (n * δ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set P := Measure.pi fun _ : Fin n => F
  set X : (Fin n → 𝓦) → ℝ := ∑ k, fun w => f (w k) with hX
  have hmem : MemLp X 2 P := by
    refine memLp_finsetSum' _ fun k _ => ?_
    exact memLp_bdd (hf.comp (measurable_pi_apply k)) fun w => hK _
  have hmean : ∫ w, X w ∂P = n * ∫ x, f x ∂F := by
    have e : ∀ k : Fin n, ∫ w, f (w k) ∂P = ∫ x, f x ∂F := fun k => by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin n => F) k).map_eq]
      rw [integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable]
    simp only [hX, Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ =>
      (show Integrable (fun w : Fin n → 𝓦 => f (w k)) P from
        integrable_bdd (hf.comp (measurable_pi_apply k)) fun w => hK _)]
    simp [e]
  have hvar : variance X P ≤ n * K ^ 2 := by
    rw [hX, variance_sum_pi fun _ => memLp_bdd hf hK]
    have : variance f F ≤ K ^ 2 := by
      refine (variance_le_sq_of_bounded (a := -K) (b := K)
        (ae_of_all _ fun w => abs_le.1 (hK w)) hf.aemeasurable).trans (le_of_eq (by ring))
    simpa using mul_le_mul_of_nonneg_left this hn'.le
  have hset : {w : Fin n → 𝓦 | δ ≤ |(n : ℝ)⁻¹ * ∑ k, f (w k) - ∫ x, f x ∂F|}
      = {w | n * δ ≤ |X w - ∫ w, X w ∂P|} := by
    ext w
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hmean]
    simp only [hX, Finset.sum_apply]
    have : (∑ k, f (w k)) - n * ∫ x, f x ∂F
        = n * ((n : ℝ)⁻¹ * ∑ k, f (w k) - ∫ x, f x ∂F) := by field_simp
    rw [this, abs_mul, abs_of_pos hn', mul_le_mul_iff_right₀ hn']
  rw [hset, Measure.real]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((meas_ge_le_variance_div_sq hmem (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (n * K ^ 2) * (n * δ ^ 2) := by gcongr
    _ = _ := by ring

variable {ι : Type*} [Fintype ι]

/-- Population covariance of the components of `v` -/
noncomputable def pcv (F : Measure 𝓦) (v : 𝓦 → ι → ℝ) (i j : ι) : ℝ :=
  ∫ x, v x i * v x j ∂F - (∫ x, v x i ∂F) * ∫ x, v x j ∂F

/-- The sample covariances are uniformly consistent -/
theorem cov_lln.{u} {M : ℝ} (hM : 0 ≤ M) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ n ≥ N, ∀ (𝓦 : Type u) [MeasurableSpace 𝓦] (F : Measure 𝓦) [IsProbabilityMeasure F] (v : 𝓦 → ι → ℝ),
      Measurable v → (∀ x i, |v x i| ≤ M) →
      (Measure.pi fun _ : Fin n => F).real
        {w | ∃ i j, δ ≤ |cv (fun k => v (w k)) i j - pcv F v i j|} ≤ ρ := by
  classical
  set d : ℝ := δ / (2 * (1 + 2 * M)) with hd
  have hd0 : 0 < d := by positivity
  set c : ℝ := (Fintype.card ι : ℝ) with hc
  set A : ℝ := c * c * (M ^ 2) ^ 2 / d ^ 2 + c * M ^ 2 / d ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (A / ρ)
  refine ⟨N + 1, by omega, fun n hn 𝓦 _ F _ v hv hb => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set P := Measure.pi fun _ : Fin n => F
  have hvi : ∀ i, Measurable fun x => v x i := fun i => (measurable_pi_apply i).comp hv
  let S1 : ι × ι → Set (Fin n → 𝓦) := fun p =>
    {w | d ≤ |(n : ℝ)⁻¹ * ∑ k, v (w k) p.1 * v (w k) p.2 - ∫ x, v x p.1 * v x p.2 ∂F|}
  let S2 : ι → Set (Fin n → 𝓦) := fun i =>
    {w | d ≤ |(n : ℝ)⁻¹ * ∑ k, v (w k) i - ∫ x, v x i ∂F|}
  have h1 : ∀ p, P.real (S1 p) ≤ (M ^ 2) ^ 2 / (n * d ^ 2) := fun p =>
    lln F (f := fun x => v x p.1 * v x p.2) ((hvi _).mul (hvi _))
      (fun x => by rw [abs_mul, sq]; exact mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) hM) hn0 hd0
  have h2 : ∀ i, P.real (S2 i) ≤ M ^ 2 / (n * d ^ 2) := fun i =>
    lln F (hvi i) (fun x => hb x i) hn0 hd0
  have hsub : {w | ∃ i j, δ ≤ |cv (fun k => v (w k)) i j - pcv F v i j|} ⊆
      (⋃ p, S1 p) ∪ ⋃ i, S2 i := by
    rintro w ⟨i, j, hw⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, S1, S2, Set.mem_setOf_eq, not_le] at hc
    have a1 := hc.1 (i, j)
    have a2 := hc.2 i
    have a3 := hc.2 j
    have b1 : |avg (fun k => v (w k)) j| ≤ M := by
      unfold avg
      rw [abs_mul, abs_of_pos (inv_pos.2 hnpos), inv_mul_le_iff₀ hnpos]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hb _ _).trans (by simp))
    have b2 : |∫ x, v x i ∂F| ≤ M := by
      have := norm_integral_le_of_norm_le_const (μ := F) (f := fun x => v x i) (C := M)
        (ae_of_all _ fun x => by simpa using hb x i)
      simpa using this
    rw [cv_eq hn0] at hw
    have e : (n : ℝ)⁻¹ * ∑ k, v (w k) i * v (w k) j
          - avg (fun k => v (w k)) i * avg (fun k => v (w k)) j - pcv F v i j
        = ((n : ℝ)⁻¹ * ∑ k, v (w k) i * v (w k) j - ∫ x, v x i * v x j ∂F)
          - (avg (fun k => v (w k)) i - ∫ x, v x i ∂F) * avg (fun k => v (w k)) j
          - (∫ x, v x i ∂F) * (avg (fun k => v (w k)) j - ∫ x, v x j ∂F) := by
      unfold pcv; ring
    rw [e] at hw
    have c1 := abs_sub (((n : ℝ)⁻¹ * ∑ k, v (w k) i * v (w k) j - ∫ x, v x i * v x j ∂F)
          - (avg (fun k => v (w k)) i - ∫ x, v x i ∂F) * avg (fun k => v (w k)) j)
          ((∫ x, v x i ∂F) * (avg (fun k => v (w k)) j - ∫ x, v x j ∂F))
    have c2 := abs_sub ((n : ℝ)⁻¹ * ∑ k, v (w k) i * v (w k) j - ∫ x, v x i * v x j ∂F)
          ((avg (fun k => v (w k)) i - ∫ x, v x i ∂F) * avg (fun k => v (w k)) j)
    rw [abs_mul] at c1 c2
    have d1 : |avg (fun k => v (w k)) i - ∫ x, v x i ∂F| * |avg (fun k => v (w k)) j| ≤ d * M :=
      mul_le_mul a2.le b1 (abs_nonneg _) hd0.le
    have d2 : |∫ x, v x i ∂F| * |avg (fun k => v (w k)) j - ∫ x, v x j ∂F| ≤ M * d :=
      mul_le_mul b2 a3.le (abs_nonneg _) hM
    have : d * (1 + 2 * M) = δ / 2 := by rw [hd]; field_simp
    nlinarith
  calc P.real _ ≤ P.real ((⋃ p, S1 p) ∪ ⋃ i, S2 i) := measureReal_mono hsub
    _ ≤ P.real (⋃ p, S1 p) + P.real (⋃ i, S2 i) := measureReal_union_le _ _
    _ ≤ ∑ p, P.real (S1 p) + ∑ i, P.real (S2 i) :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _p : ι × ι, (M ^ 2) ^ 2 / (n * d ^ 2) + ∑ _i : ι, M ^ 2 / (n * d ^ 2) :=
        add_le_add (sum_le_sum fun p _ => h1 p) (sum_le_sum fun i _ => h2 i)
    _ = A / n := by
        simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, A, hc]
        field_simp
    _ ≤ ρ := by
        rw [div_le_iff₀ hnpos, ← div_le_iff₀' hρ]
        exact hN.le.trans (by exact_mod_cast (by omega : N ≤ n))

end EntryGame.P34
