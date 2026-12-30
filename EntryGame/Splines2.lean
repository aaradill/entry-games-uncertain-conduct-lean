import EntryGame.Splines
import Mathlib.Order.Monotone.Union

/-! Quadratic B-splines on `[0,1]` with any number `K ≥ 3` of terms and any interior knots.

The knots are `t 0 = t 1 = t 2 = 0 < t 3 < ... < t (K-1) < t K = t (K+1) = t (K+2) = 1`, numbered from 0, and
the B-splines are those of the Cox–de Boor recursion `bs` (degree 2). At `u = 1` each B-spline takes its limit
from the left, so that the last one equals one there. The coefficients `b 0, ..., b (K-1)` are numbered from 0.
We prove: the B-splines are nonnegative and add up to one on `[0,1]`; `h_b(0) = b 0` and `h_b(1) = b (K-1)`;
and `h_b` is nondecreasing on `[0,1]` if and only if the coefficients are nondecreasing, and nonincreasing if
and only if they are nonincreasing. On each interval between consecutive knots only three B-splines are not
zero, and they are given there in closed form; no other result on splines is used. -/

open Set Finset

namespace EntryGame

/-- The knots of the quadratic B-splines with `K` terms. -/
structure QKnots (K : ℕ) where
  t : ℕ → ℝ
  hK : 3 ≤ K
  z0 : t 0 = 0
  z1 : t 1 = 0
  z2 : t 2 = 0
  o0 : t K = 1
  o1 : t (K + 1) = 1
  o2 : t (K + 2) = 1
  inc : ∀ i, 2 ≤ i → i < K → t i < t (i + 1)

namespace QKnots
variable {K : ℕ} (q : QKnots K)

/-- The B-spline of index `i` on `[0,1]`, with its limit from the left at `u = 1` -/
noncomputable def QB (i : ℕ) (u : ℝ) : ℝ := if u < 1 then bs q.t 2 i u else if i + 1 = K then 1 else 0

/-- `h_b(u) = ∑_k b_k B_k(u)` -/
noncomputable def hq (b : ℕ → ℝ) (u : ℝ) : ℝ := ∑ i ∈ range K, b i * q.QB i u

lemma step (i : ℕ) (hi : i < K + 2) : q.t i ≤ q.t (i + 1) := by
  rcases lt_or_ge i 2 with h | h
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [q.z0, q.z1]
    · rw [q.z1, q.z2]
  · rcases lt_or_ge i K with h' | h'
    · exact (q.inc i h h').le
    · rcases Nat.eq_or_lt_of_le h' with e | e
      · rw [← e, q.o0, q.o1]
      · have e1 : i = K + 1 := by omega
        rw [e1, q.o1, q.o2]

lemma mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ K + 2) : q.t a ≤ q.t b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (q.step n (by omega))

lemma pos_h {m : ℕ} (hm : m + 3 ≤ K) : 0 < q.t (m + 3) - q.t (m + 2) :=
  sub_pos.2 (q.inc (m + 2) (by omega) (by omega))

lemma pos_A {m : ℕ} (hm : m + 3 ≤ K) : 0 < q.t (m + 3) - q.t (m + 1) := by
  have := q.mono (show m + 1 ≤ m + 2 by omega) (by omega); have := q.pos_h hm; linarith

lemma pos_C {m : ℕ} (hm : m + 3 ≤ K) : 0 < q.t (m + 4) - q.t (m + 2) := by
  have := q.mono (show m + 3 ≤ m + 4 by omega) (by omega); have := q.pos_h hm; linarith

/-! ### The three B-splines that are not zero on `[t (m+2), t (m+3))` -/

noncomputable def L0 (m : ℕ) (u : ℝ) : ℝ :=
  (q.t (m + 3) - u) / (q.t (m + 3) - q.t (m + 1)) * ((q.t (m + 3) - u) / (q.t (m + 3) - q.t (m + 2)))

noncomputable def L1 (m : ℕ) (u : ℝ) : ℝ :=
  (u - q.t (m + 1)) / (q.t (m + 3) - q.t (m + 1)) * ((q.t (m + 3) - u) / (q.t (m + 3) - q.t (m + 2))) +
  (q.t (m + 4) - u) / (q.t (m + 4) - q.t (m + 2)) * ((u - q.t (m + 2)) / (q.t (m + 3) - q.t (m + 2)))

noncomputable def L2 (m : ℕ) (u : ℝ) : ℝ :=
  (u - q.t (m + 2)) / (q.t (m + 4) - q.t (m + 2)) * ((u - q.t (m + 2)) / (q.t (m + 3) - q.t (m + 2)))

/-- `h_b` on the piece `[t (m+2), t (m+3)]` -/
noncomputable def Qp (m : ℕ) (b : ℕ → ℝ) (u : ℝ) : ℝ :=
  b m * q.L0 m u + b (m + 1) * q.L1 m u + b (m + 2) * q.L2 m u

lemma bs2_expand (i : ℕ) (u : ℝ) : bs q.t 2 i u =
    (u - q.t i) / (q.t (i + 2) - q.t i) * ((u - q.t i) / (q.t (i + 1) - q.t i) * bs q.t 0 i u +
      (q.t (i + 2) - u) / (q.t (i + 2) - q.t (i + 1)) * bs q.t 0 (i + 1) u) +
    (q.t (i + 3) - u) / (q.t (i + 3) - q.t (i + 1)) * ((u - q.t (i + 1)) / (q.t (i + 2) - q.t (i + 1)) *
      bs q.t 0 (i + 1) u + (q.t (i + 3) - u) / (q.t (i + 3) - q.t (i + 2)) * bs q.t 0 (i + 2) u) := rfl

lemma delta {m : ℕ} (hm : m + 3 ≤ K) {u : ℝ} (hu : q.t (m + 2) ≤ u) (hu' : u < q.t (m + 3)) {p : ℕ}
    (hp : p ≤ K + 1) : bs q.t 0 p u = if p = m + 2 then 1 else 0 := by
  simp only [bs]
  by_cases e : p = m + 2
  · subst e
    have hu'' : u < q.t (m + 2 + 1) := hu'
    simp [hu, hu'']
  · rw [if_neg e, if_neg]
    rintro ⟨a, c⟩
    rcases lt_or_gt_of_ne e with l | l
    · have := q.mono (show p + 1 ≤ m + 2 by omega) (by omega); linarith
    · have := q.mono (show m + 3 ≤ p by omega) (by omega); linarith

lemma bs2_local {m : ℕ} (hm : m + 3 ≤ K) {u : ℝ} (hu : q.t (m + 2) ≤ u) (hu' : u < q.t (m + 3))
    {i : ℕ} (hi : i < K) : bs q.t 2 i u = (if i = m then q.L0 m u else 0) +
      (if i = m + 1 then q.L1 m u else 0) + (if i = m + 2 then q.L2 m u else 0) := by
  rw [bs2_expand, q.delta hm hu hu' (p := i) (by omega), q.delta hm hu hu' (p := i + 1) (by omega),
    q.delta hm hu hu' (p := i + 2) (by omega)]
  rcases (show i = m ∨ i = m + 1 ∨ i = m + 2 ∨ (i ≠ m ∧ i ≠ m + 1 ∧ i ≠ m + 2) by omega) with
    h | h | h | ⟨h1, h2, h3⟩
  · subst h
    have a1 : ¬ (i = i + 2) := by omega
    have a2 : ¬ (i + 1 = i + 2) := by omega
    have a3 : ¬ (i = i + 1) := by omega
    simp only [a1, a2, a3, if_true, if_false, L0]
    ring
  · subst h
    have a1 : ¬ (m + 1 = m + 2) := by omega
    have a2 : ¬ (m + 1 + 2 = m + 2) := by omega
    have a3 : ¬ (m + 1 = m) := by omega
    simp only [a1, a2, a3, if_true, if_false, L1, show m + 1 + 1 = m + 2 from rfl,
      show m + 1 + 2 = m + 3 from rfl, show m + 1 + 3 = m + 4 from rfl]
    ring
  · subst h
    have a1 : ¬ (m + 2 + 1 = m + 2) := by omega
    have a2 : ¬ (m + 2 + 2 = m + 2) := by omega
    have a3 : ¬ (m + 2 = m) := by omega
    have a4 : ¬ (m + 2 = m + 1) := by omega
    simp only [a1, a2, a3, a4, if_true, if_false, L2, show m + 2 + 1 = m + 3 from rfl,
      show m + 2 + 2 = m + 4 from rfl]
    ring
  · have e1 : ¬ (i + 1 = m + 2) := by omega
    have e2 : ¬ (i + 2 = m + 2) := by omega
    simp only [h1, h2, h3, e1, e2, if_false]
    ring

lemma sum_local {m : ℕ} (hm : m + 3 ≤ K) {u : ℝ} (hu : q.t (m + 2) ≤ u) (hu' : u < q.t (m + 3))
    (f : ℕ → ℝ) : ∑ i ∈ range K, f i * bs q.t 2 i u =
      f m * q.L0 m u + f (m + 1) * q.L1 m u + f (m + 2) * q.L2 m u := by
  have e : ∀ i ∈ range K, f i * bs q.t 2 i u = (if i = m then f i * q.L0 m u else 0) +
      (if i = m + 1 then f i * q.L1 m u else 0) + (if i = m + 2 then f i * q.L2 m u else 0) := by
    intro i hi
    rw [q.bs2_local hm hu hu' (Finset.mem_range.1 hi)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [Finset.mem_range, show m < K by omega, show m + 1 < K by omega, show m + 2 < K by omega]

lemma L_nonneg {m : ℕ} (hm : m + 3 ≤ K) {u : ℝ} (hu : q.t (m + 2) ≤ u) (hu' : u ≤ q.t (m + 3)) :
    0 ≤ q.L0 m u ∧ 0 ≤ q.L1 m u ∧ 0 ≤ q.L2 m u := by
  have hA := q.pos_A hm; have hh := q.pos_h hm; have hC := q.pos_C hm
  have t12 := q.mono (show m + 1 ≤ m + 2 by omega) (by omega)
  have t34 := q.mono (show m + 3 ≤ m + 4 by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact mul_nonneg (div_nonneg (by linarith) hA.le) (div_nonneg (by linarith) hh.le)
  · exact add_nonneg (mul_nonneg (div_nonneg (by linarith) hA.le) (div_nonneg (by linarith) hh.le))
      (mul_nonneg (div_nonneg (by linarith) hC.le) (div_nonneg (by linarith) hh.le))
  · exact mul_nonneg (div_nonneg (by linarith) hC.le) (div_nonneg (by linarith) hh.le)

lemma L_sum {m : ℕ} (hm : m + 3 ≤ K) (u : ℝ) : q.L0 m u + q.L1 m u + q.L2 m u = 1 := by
  have hA := (q.pos_A hm).ne'; have hh := (q.pos_h hm).ne'; have hC := (q.pos_C hm).ne'
  unfold L0 L1 L2
  field_simp
  ring

/-- Every `u ∈ [0,1)` lies in one of the intervals `[t (m+2), t (m+3))`. -/
lemma locate {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    ∃ m, m + 3 ≤ K ∧ q.t (m + 2) ≤ u ∧ u < q.t (m + 3) := by
  classical
  have hK := q.hK
  have last : u < q.t (K - 3 + 3) := by rw [show K - 3 + 3 = K by omega, q.o0]; exact h1
  have ex : ∃ m, u < q.t (m + 3) := ⟨K - 3, last⟩
  refine ⟨Nat.find ex, ?_, ?_, Nat.find_spec ex⟩
  · have := Nat.find_min' ex last
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find ex) with e | e
    · rw [e]; simpa [q.z2] using h0
    · have := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
      replace this := not_lt.1 this
      rwa [show Nat.find ex - 1 + 3 = Nat.find ex + 2 by omega] at this

lemma hq_one (b : ℕ → ℝ) : q.hq b 1 = b (K - 1) := by
  have hK := q.hK
  unfold hq QB
  simp only [lt_irrefl, if_false]
  rw [Finset.sum_eq_single (K - 1)]
  · rw [if_pos (by omega), mul_one]
  · intro i _ hi
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma hq_half_open {m : ℕ} (hm : m + 3 ≤ K) (b : ℕ → ℝ) {u : ℝ} (hu : q.t (m + 2) ≤ u)
    (hu' : u < q.t (m + 3)) : q.hq b u = q.Qp m b u := by
  have h1 : u < 1 := lt_of_lt_of_le hu' (by rw [← q.o0]; exact q.mono hm (by omega))
  unfold hq Qp
  simp only [QB, h1, if_true]
  exact q.sum_local hm hu hu' b

lemma Qp_cont {m : ℕ} (hm : m + 4 ≤ K) (b : ℕ → ℝ) :
    q.Qp (m + 1) b (q.t (m + 3)) = q.Qp m b (q.t (m + 3)) := by
  have hA := (q.pos_A (m := m) (by omega)).ne'; have hh := (q.pos_h (m := m) (by omega)).ne'
  have hC := (q.pos_C (m := m) (by omega)).ne'
  have hA' := (q.pos_A (m := m + 1) (by omega)).ne'; have hh' := (q.pos_h (m := m + 1) (by omega)).ne'
  have hC' := (q.pos_C (m := m + 1) (by omega)).ne'
  simp only [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl,
    show m + 1 + 3 = m + 4 from rfl, show m + 1 + 4 = m + 5 from rfl] at hA' hh' hC'
  unfold Qp L0 L1 L2
  simp only [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl,
    show m + 1 + 3 = m + 4 from rfl, show m + 1 + 4 = m + 5 from rfl]
  field_simp
  ring

lemma Qp_last {m : ℕ} (hm : m + 3 = K) (b : ℕ → ℝ) : q.Qp m b (q.t (m + 3)) = b (m + 2) := by
  have hh := (q.pos_h (m := m) (by omega)).ne'
  have e3 : q.t (m + 3) = 1 := by rw [hm, q.o0]
  have e4 : q.t (m + 4) = 1 := by rw [show m + 4 = K + 1 by omega, q.o1]
  rw [e3] at hh
  unfold Qp L0 L1 L2
  rw [e3, e4]
  have : (1 : ℝ) - q.t (m + 2) ≠ 0 := hh
  field_simp
  ring

/-- `h_b` on each closed piece `[t (m+2), t (m+3)]`. -/
lemma hq_piece {m : ℕ} (hm : m + 3 ≤ K) (b : ℕ → ℝ) {u : ℝ} (hu : q.t (m + 2) ≤ u)
    (hu' : u ≤ q.t (m + 3)) : q.hq b u = q.Qp m b u := by
  rcases lt_or_eq_of_le hu' with l | e
  · exact q.hq_half_open hm b hu l
  · subst e
    rcases lt_or_eq_of_le hm with l | e
    · have hinc := q.inc (m + 3) (by omega) (by omega)
      rw [q.hq_half_open (m := m + 1) (by omega) b le_rfl hinc]
      exact q.Qp_cont (by omega) b
    · rw [Qp_last q e b, show q.t (m + 3) = 1 by rw [e, q.o0], hq_one, show K - 1 = m + 2 by omega]

/-! ### Part (i) -/

theorem QB_nonneg {i : ℕ} (hi : i < K) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ q.QB i u := by
  unfold QB
  split_ifs with h1 h2
  · obtain ⟨m, hm, a, c⟩ := q.locate hu.1 h1
    rw [q.bs2_local hm a c hi]
    obtain ⟨n0, n1, n2⟩ := q.L_nonneg hm a c.le
    split_ifs <;> linarith
  · exact zero_le_one
  · exact le_rfl

theorem QB_sum {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ∑ i ∈ range K, q.QB i u = 1 := by
  have e : ∑ i ∈ range K, q.QB i u = q.hq (fun _ => 1) u := by
    unfold hq; simp
  rw [e]
  rcases lt_or_eq_of_le hu.2 with h1 | h1
  · obtain ⟨m, hm, a, c⟩ := q.locate hu.1 h1
    rw [q.hq_half_open hm _ a c]
    unfold Qp
    simp only [one_mul]
    exact q.L_sum hm u
  · rw [h1, hq_one]

/-- `b ∈ [0,1]^K` gives `0 ≤ h_b ≤ 1` on `[0,1]`. -/
theorem hq_mem {b : ℕ → ℝ} (hb : ∀ i < K, b i ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    q.hq b u ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hb i (Finset.mem_range.1 hi)).1 (q.QB_nonneg (Finset.mem_range.1 hi) hu)
  · rw [← q.QB_sum hu]
    exact Finset.sum_le_sum fun i hi => mul_le_of_le_one_left (q.QB_nonneg (Finset.mem_range.1 hi) hu)
      (hb i (Finset.mem_range.1 hi)).2

theorem hq_ends (b : ℕ → ℝ) : q.hq b 0 = b 0 ∧ q.hq b 1 = b (K - 1) := by
  refine ⟨?_, q.hq_one b⟩
  have hK := q.hK
  have hA := (q.pos_A (m := 0) (by omega)).ne'; have hh := (q.pos_h (m := 0) (by omega)).ne'
  have hC := (q.pos_C (m := 0) (by omega)).ne'
  have t3 := (q.pos_h (m := 0) (by omega))
  rw [q.hq_piece (m := 0) (by omega) b (by simp [q.z2]) (by simp [q.z2] at t3 ⊢; linarith)]
  unfold Qp L0 L1 L2
  simp only [zero_add, q.z1, q.z2, sub_zero] at hA hh hC ⊢
  field_simp
  ring

/-! ### Part (ii) -/

lemma Qp_diff {m : ℕ} (hm : m + 3 ≤ K) (b : ℕ → ℝ) (s v : ℝ) : q.Qp m b v - q.Qp m b s =
    (v - s) * (2 * (b (m + 1) - b m) * (q.t (m + 3) - (s + v) / 2) /
        ((q.t (m + 3) - q.t (m + 1)) * (q.t (m + 3) - q.t (m + 2))) +
      2 * (b (m + 2) - b (m + 1)) * ((s + v) / 2 - q.t (m + 2)) /
        ((q.t (m + 4) - q.t (m + 2)) * (q.t (m + 3) - q.t (m + 2)))) := by
  have hA := (q.pos_A hm).ne'; have hh := (q.pos_h hm).ne'; have hC := (q.pos_C hm).ne'
  unfold Qp L0 L1 L2
  field_simp
  ring

lemma piece_mono {m : ℕ} (hm : m + 3 ≤ K) {b : ℕ → ℝ} (h1 : b m ≤ b (m + 1)) (h2 : b (m + 1) ≤ b (m + 2)) :
    MonotoneOn (q.hq b) (Icc (q.t (m + 2)) (q.t (m + 3))) := by
  intro s hs v hv hsv
  rw [q.hq_piece hm b hs.1 hs.2, q.hq_piece hm b hv.1 hv.2]
  have hA := q.pos_A hm; have hh := q.pos_h hm; have hC := q.pos_C hm
  have d := q.Qp_diff hm b s v
  have : 0 ≤ (v - s) * (2 * (b (m + 1) - b m) * (q.t (m + 3) - (s + v) / 2) /
        ((q.t (m + 3) - q.t (m + 1)) * (q.t (m + 3) - q.t (m + 2))) +
      2 * (b (m + 2) - b (m + 1)) * ((s + v) / 2 - q.t (m + 2)) /
        ((q.t (m + 4) - q.t (m + 2)) * (q.t (m + 3) - q.t (m + 2)))) := by
    refine mul_nonneg (by linarith) (add_nonneg (div_nonneg ?_ (mul_pos hA hh).le)
      (div_nonneg ?_ (mul_pos hC hh).le))
    · exact mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith [hv.2, hs.2])
    · exact mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith [hv.1, hs.1])
  linarith

lemma mono_upto {b : ℕ → ℝ} (hb : ∀ i, i + 1 < K → b i ≤ b (i + 1)) :
    ∀ m, m + 3 ≤ K → MonotoneOn (q.hq b) (Icc 0 (q.t (m + 3))) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have := q.piece_mono hm (hb 0 (by omega)) (hb 1 (by omega))
    simpa [q.z2] using this
  | succ m ih =>
    intro hm
    have h0 := ih (by omega)
    have hp := q.piece_mono (m := m + 1) hm (hb (m + 1) (by omega)) (hb (m + 2) (by omega))
    simp only [show m + 1 + 2 = m + 3 from rfl, show m + 1 + 3 = m + 4 from rfl] at hp ⊢
    have a : (0 : ℝ) ≤ q.t (m + 3) := by rw [← q.z0]; exact q.mono (by omega) (by omega)
    have c : q.t (m + 3) ≤ q.t (m + 4) := q.mono (by omega) (by omega)
    rw [← Icc_union_Icc_eq_Icc a c]
    exact MonotoneOn.union_right h0 hp (isGreatest_Icc a) (isLeast_Icc c)

lemma hq_neg (b : ℕ → ℝ) (u : ℝ) : q.hq (fun i => -b i) u = -q.hq b u := by
  unfold hq; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Part (ii).** `h_b` is nondecreasing on `[0,1]` if and only if `b 0 ≤ b 1 ≤ ... ≤ b (K-1)`. -/
theorem hq_mono_iff (b : ℕ → ℝ) :
    MonotoneOn (q.hq b) (Icc 0 1) ↔ ∀ i, i + 1 < K → b i ≤ b (i + 1) := by
  have hK := q.hK
  constructor
  · intro h i hi
    rcases (show i + 3 ≤ K ∨ i + 2 = K by omega) with c | c
    · -- left end of the piece of index `i`
      have hA := q.pos_A c; have hh := q.pos_h c; have hC := q.pos_C c
      have s0 : (0 : ℝ) ≤ q.t (i + 2) := by rw [← q.z0]; exact q.mono (by omega) (by omega)
      have s1 : q.t (i + 3) ≤ 1 := by rw [← q.o0]; exact q.mono c (by omega)
      have key := intercept_nonneg (A := 2 * (b (i + 1) - b i) / (q.t (i + 3) - q.t (i + 1)))
        (c := -(b (i + 1) - b i) / ((q.t (i + 3) - q.t (i + 1)) * (q.t (i + 3) - q.t (i + 2))) +
          (b (i + 2) - b (i + 1)) / ((q.t (i + 4) - q.t (i + 2)) * (q.t (i + 3) - q.t (i + 2)))) hh
        fun e e0 e1 => by
          have k := h ⟨s0, by linarith⟩ ⟨by linarith, by linarith⟩ (show q.t (i + 2) ≤ q.t (i + 2) + e by linarith)
          rw [q.hq_piece c b le_rfl (by linarith), q.hq_piece c b (by linarith) (by linarith)] at k
          have d := q.Qp_diff c b (q.t (i + 2)) (q.t (i + 2) + e)
          have ha := hA.ne'; have hb' := hh.ne'; have hc := hC.ne'
          have : q.Qp i b (q.t (i + 2) + e) - q.Qp i b (q.t (i + 2)) =
              (2 * (b (i + 1) - b i) / (q.t (i + 3) - q.t (i + 1)) +
                (-(b (i + 1) - b i) / ((q.t (i + 3) - q.t (i + 1)) * (q.t (i + 3) - q.t (i + 2))) +
                  (b (i + 2) - b (i + 1)) / ((q.t (i + 4) - q.t (i + 2)) * (q.t (i + 3) - q.t (i + 2)))) *
                e) * e := by
            rw [d]; field_simp; ring
          linarith
      by_contra hc
      replace hc := not_le.1 hc
      have : 2 * (b (i + 1) - b i) / (q.t (i + 3) - q.t (i + 1)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hA
      linarith
    · -- right end of the last piece, of index `m = i - 1`
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have c' : m + 3 ≤ K := by omega
      have hA := q.pos_A c'; have hh := q.pos_h c'; have hC := q.pos_C c'
      have s0 : (0 : ℝ) ≤ q.t (m + 2) := by rw [← q.z0]; exact q.mono (by omega) (by omega)
      have s1 : q.t (m + 3) ≤ 1 := by rw [← q.o0]; exact q.mono c' (by omega)
      have key := intercept_nonneg (A := 2 * (b (m + 2) - b (m + 1)) / (q.t (m + 4) - q.t (m + 2)))
        (c := (b (m + 1) - b m) / ((q.t (m + 3) - q.t (m + 1)) * (q.t (m + 3) - q.t (m + 2))) -
          (b (m + 2) - b (m + 1)) / ((q.t (m + 4) - q.t (m + 2)) * (q.t (m + 3) - q.t (m + 2)))) hh
        fun e e0 e1 => by
          have k := h ⟨by linarith, by linarith⟩ ⟨by linarith, s1⟩
            (show q.t (m + 3) - e ≤ q.t (m + 3) by linarith)
          rw [q.hq_piece c' b (by linarith) (by linarith), q.hq_piece c' b (by linarith) le_rfl] at k
          have d := q.Qp_diff c' b (q.t (m + 3) - e) (q.t (m + 3))
          have ha := hA.ne'; have hb' := hh.ne'; have hc := hC.ne'
          have : q.Qp m b (q.t (m + 3)) - q.Qp m b (q.t (m + 3) - e) =
              (2 * (b (m + 2) - b (m + 1)) / (q.t (m + 4) - q.t (m + 2)) +
                ((b (m + 1) - b m) / ((q.t (m + 3) - q.t (m + 1)) * (q.t (m + 3) - q.t (m + 2))) -
                  (b (m + 2) - b (m + 1)) / ((q.t (m + 4) - q.t (m + 2)) * (q.t (m + 3) - q.t (m + 2)))) *
                e) * e := by
            rw [d]; field_simp; ring
          linarith
      by_contra hc
      replace hc := not_le.1 hc
      have : 2 * (b (m + 2) - b (m + 1)) / (q.t (m + 4) - q.t (m + 2)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hC
      linarith
  · intro hb
    have := q.mono_upto hb (K - 3) (by omega)
    rwa [show K - 3 + 3 = K by omega, q.o0] at this

/-- **Part (ii).** `h_b` is nonincreasing on `[0,1]` if and only if `b 0 ≥ b 1 ≥ ... ≥ b (K-1)`. -/
theorem hq_anti_iff (b : ℕ → ℝ) :
    AntitoneOn (q.hq b) (Icc 0 1) ↔ ∀ i, i + 1 < K → b (i + 1) ≤ b i := by
  have e : AntitoneOn (q.hq b) (Icc 0 1) ↔ MonotoneOn (q.hq fun i => -b i) (Icc 0 1) := by
    constructor
    · intro h s hs v hv hsv
      rw [q.hq_neg, q.hq_neg]; exact neg_le_neg (h hs hv hsv)
    · intro h s hs v hv hsv
      have := h hs hv hsv
      rw [q.hq_neg, q.hq_neg] at this; exact neg_le_neg_iff.1 this
  rw [e, q.hq_mono_iff]
  exact forall_congr' fun i => imp_congr_right fun _ => neg_le_neg_iff

end QKnots

end EntryGame
