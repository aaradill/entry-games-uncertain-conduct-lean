import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Hilbert-space facts behind the sharpness results. No weak topology: minimal-norm points only. -/

open Filter Topology
open scoped InnerProductSpace

namespace EntryGame

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A decreasing sequence of nonempty closed convex bounded sets has a common point. -/
theorem nested_nonempty (C : ℕ → Set H) (hanti : Antitone C) (hne : ∀ n, (C n).Nonempty)
    (hcl : ∀ n, IsClosed (C n)) (hcv : ∀ n, Convex ℝ (C n)) {R : ℝ} (hb : ∀ x ∈ C 0, ‖x‖ ≤ R) :
    ∃ x, ∀ n, x ∈ C n := by
  have ex : ∀ n, ∃ v ∈ C n, ∀ w ∈ C n, ‖v‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by
    intro n
    obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex (hne n) (hcl n).isComplete (hcv n) (0 : H)
    refine ⟨v, hv, fun w hw => ?_⟩
    have := (norm_eq_iInf_iff_real_inner_le_zero (hcv n) hv).1 hmin w hw
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this
    linarith
  choose x hx hmin using ex
  have key : ∀ n m, n ≤ m → ‖x m - x n‖ ^ 2 ≤ ‖x m‖ ^ 2 - ‖x n‖ ^ 2 := by
    intro n m h
    have := hmin n (x m) (hanti h (hx m))
    rw [norm_sub_sq_real, real_inner_comm]
    linarith
  have mono : Monotone fun n => ‖x n‖ ^ 2 := by
    intro n m h
    have := key n m h
    have := sq_nonneg ‖x m - x n‖
    simp only; linarith
  have bdd : BddAbove (Set.range fun n => ‖x n‖ ^ 2) := by
    refine ⟨R ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := hb (x n) (hanti (Nat.zero_le n) (hx n))
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have lim := tendsto_atTop_ciSup mono bdd
  have cau : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro e he
    have he2 : 0 < e ^ 2 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 lim) (e ^ 2) he2
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := le_ciSup bdd n
    have h3 := key N n hn
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
    linarith [h1.1]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨y, fun n => (hcl n).mem_of_tendsto hy ?_⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hanti hm (hx m)

/-- The image of a closed convex bounded set under a continuous linear map contains its closure points. -/
theorem attain (T : H →L[ℝ] F) {C : Set H} (hcl : IsClosed C) (hcv : Convex ℝ C) {R : ℝ}
    (hb : ∀ x ∈ C, ‖x‖ ≤ R) {q : F} (hq : q ∈ closure (T '' C)) : ∃ w ∈ C, T w = q := by
  let D : ℕ → Set H := fun n => C ∩ T ⁻¹' Metric.closedBall q (1 / ((n : ℝ) + 1))
  have h := nested_nonempty D ?_ ?_ ?_ ?_ (R := R) (fun x hx => hb x hx.1)
  · obtain ⟨x, hx⟩ := h
    refine ⟨x, (hx 0).1, ?_⟩
    have l : ∀ n : ℕ, dist (T x) q ≤ 1 / ((n : ℝ) + 1) := fun n => (hx n).2
    have : dist (T x) q ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat l
    exact dist_le_zero.1 this
  · intro n m h
    refine Set.inter_subset_inter_right _ (Set.preimage_mono (Metric.closedBall_subset_closedBall ?_))
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · intro n
    obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hq (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨w, hw, by rw [Set.mem_preimage, Metric.mem_closedBall, dist_comm]; exact hd.le⟩
  · intro n
    exact hcl.inter (Metric.isClosed_closedBall.preimage T.continuous)
  · intro n
    exact hcv.inter ((convex_closedBall q _).linear_preimage T.toLinearMap)

/-- Support-function criterion: if in every direction `r` some point of `C` does at least as well as `q`,
then `q` is attained by one point of `C`, the same for all directions. -/
theorem support_core (A : F →L[ℝ] H) {C : Set H} (hcl : IsClosed C) (hcv : Convex ℝ C)
    (hne : C.Nonempty) {R : ℝ} (hb : ∀ x ∈ C, ‖x‖ ≤ R) (q : F)
    (h : ∀ r, ∃ w ∈ C, ⟪q, r⟫_ℝ ≤ ⟪w, A r⟫_ℝ) : ∃ w ∈ C, ∀ r, ⟪q, r⟫_ℝ = ⟪w, A r⟫_ℝ := by
  let T := ContinuousLinearMap.adjoint A
  have hT : ∀ w r, ⟪T w, r⟫_ℝ = ⟪w, A r⟫_ℝ := fun w r => ContinuousLinearMap.adjoint_inner_left A r w
  have hcv' : Convex ℝ (closure (T '' C)) := (hcv.linear_image T.toLinearMap).closure
  have hq : q ∈ closure (T '' C) := by
    obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex (hne.image T).closure
      isClosed_closure.isComplete hcv' q
    have hi := (norm_eq_iInf_iff_real_inner_le_zero hcv' hv).1 hmin
    obtain ⟨w, hw, hle⟩ := h (q - v)
    have h1 := hi (T w) (subset_closure ⟨w, hw, rfl⟩)
    rw [← hT] at hle
    rw [inner_sub_right, real_inner_comm, real_inner_comm v] at h1
    have h2 : ⟪q - v, q - v⟫_ℝ ≤ 0 := by
      rw [inner_sub_left]; linarith
    rw [real_inner_self_eq_norm_sq] at h2
    have h3 : q - v = 0 := by
      rw [← norm_eq_zero]; nlinarith [norm_nonneg (q - v)]
    rw [sub_eq_zero.1 h3]; exact hv
  obtain ⟨w, hw, hwq⟩ := attain T hcl hcv hb hq
  exact ⟨w, hw, fun r => by rw [← hwq, hT]⟩

end EntryGame
