import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Flexible specification of `π`: quadratic B-splines with `K = 3` and `K = 5`, and the constants `M/16` and `M/72`
of Schoenberg's approximation. No result on splines is assumed. -/

open Set
namespace EntryGame

/-! ### The B-splines -/

/-- B-splines of degree `d` (order `d+1`) by the Cox–de Boor recursion, with the convention `0/0 = 0`. -/
noncomputable def bs (t : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, u => if t i ≤ u ∧ u < t (i + 1) then 1 else 0
  | d + 1, i, u => (u - t i) / (t (i + d + 1) - t i) * bs t d i u
      + (t (i + d + 2) - u) / (t (i + d + 2) - t (i + 1)) * bs t d (i + 1) u

/-- Knots for `K = 3`: no interior knot. Positions are numbered from 0. -/
noncomputable def kn3 (i : ℕ) : ℝ := if i ≤ 2 then 0 else 1
/-- Knots for `K = 5`: interior knots `1/3` and `2/3`. -/
noncomputable def kn5 (i : ℕ) : ℝ := if i ≤ 2 then 0 else if i = 3 then 1 / 3 else if i = 4 then 2 / 3 else 1

/-- The three quadratic B-splines for `K = 3`,. -/
def B3 (k : Fin 3) (u : ℝ) : ℝ := ![(1 - u) ^ 2, 2 * u * (1 - u), u ^ 2] k

/-- The five quadratic B-splines for `K = 5`, piece by piece. -/
noncomputable def B5 (k : Fin 5) (u : ℝ) : ℝ :=
  if u ≤ 1 / 3 then
    ![(1 - 3 * u) ^ 2, 6 * u - 27 / 2 * u ^ 2, 9 / 2 * u ^ 2, 0, 0] k
  else if u ≤ 2 / 3 then
    ![0, (2 - 3 * u) ^ 2 / 2, -9 * u ^ 2 + 9 * u - 3 / 2, (3 * u - 1) ^ 2 / 2, 0] k
  else
    ![0, 0, 9 / 2 * (1 - u) ^ 2, 6 * (1 - u) - 27 / 2 * (1 - u) ^ 2, (3 * u - 2) ^ 2] k

theorem bs3_eq (k : Fin 3) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : bs kn3 2 k u = B3 k u := by
  fin_cases k <;> simp [bs, kn3, B3, h0, h1, not_lt.2 h0] <;> ring

theorem bs5_eq (k : Fin 5) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : bs kn5 2 k u = B5 k u := by
  rcases lt_or_ge u (1 / 3) with a | a
  · have b : ¬ (1 / 3 ≤ u) := not_le.2 a
    have c : ¬ (2 / 3 ≤ u) := by linarith
    simp only [B5, a.le, ite_true]
    fin_cases k <;> simp only [bs, kn5] <;> norm_num [h0, a, b, c, not_lt.2 h0] <;> ring
  · rcases lt_or_ge u (2 / 3) with b | b
    · have c : ¬ (2 / 3 ≤ u) := not_le.2 b
      have d : ¬ (u < 1 / 3) := not_lt.2 a
      have v : B5 k u = ![0, (2 - 3 * u) ^ 2 / 2, -9 * u ^ 2 + 9 * u - 3 / 2, (3 * u - 1) ^ 2 / 2, 0] k := by
        rcases eq_or_lt_of_le a with e | e
        · rw [← e]; fin_cases k <;> simp [B5] <;> norm_num
        · simp only [B5, not_le.2 e, b.le, ite_true, ite_false]
      rw [v]
      fin_cases k <;> simp only [bs, kn5] <;> norm_num [h0, a, b, c, d, not_lt.2 h0] <;> ring
    · have d : ¬ (u < 1 / 3) := by linarith
      have e : ¬ (u < 2 / 3) := not_lt.2 b
      have v : B5 k u = ![0, 0, 9 / 2 * (1 - u) ^ 2, 6 * (1 - u) - 27 / 2 * (1 - u) ^ 2, (3 * u - 2) ^ 2] k := by
        rcases eq_or_lt_of_le b with f | f
        · rw [← f]; fin_cases k <;> simp [B5] <;> norm_num
        · have : ¬ u ≤ 1 / 3 := by linarith
          simp only [B5, this, not_le.2 f, ite_false]
      rw [v]
      fin_cases k <;> simp only [bs, kn5] <;> norm_num [h0, h1, a, b, d, e, not_lt.2 h0] <;> ring

/-! ### Part (i) -/

theorem B3_nonneg (k) {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) : 0 ≤ B3 k u := by
  obtain ⟨a, b⟩ := h
  fin_cases k
  · exact sq_nonneg _
  · change 0 ≤ 2 * u * (1 - u); exact mul_nonneg (by linarith) (by linarith)
  · exact sq_nonneg _

theorem B3_sum (u : ℝ) : ∑ k, B3 k u = 1 := by
  rw [Fin.sum_univ_three]; change (1 - u) ^ 2 + 2 * u * (1 - u) + u ^ 2 = 1; ring

theorem B5_nonneg (k) {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) : 0 ≤ B5 k u := by
  obtain ⟨a, b⟩ := h
  unfold B5
  split_ifs with c d
  · fin_cases k
    · exact sq_nonneg _
    · change 0 ≤ 6 * u - 27 / 2 * u ^ 2; nlinarith
    · change 0 ≤ 9 / 2 * u ^ 2; positivity
    · exact le_rfl
    · exact le_rfl
  · rw [not_le] at c
    fin_cases k
    · exact le_rfl
    · change 0 ≤ (2 - 3 * u) ^ 2 / 2; positivity
    · change 0 ≤ -9 * u ^ 2 + 9 * u - 3 / 2; nlinarith
    · change 0 ≤ (3 * u - 1) ^ 2 / 2; positivity
    · exact le_rfl
  · rw [not_le] at d
    fin_cases k
    · exact le_rfl
    · exact le_rfl
    · change 0 ≤ 9 / 2 * (1 - u) ^ 2; positivity
    · change 0 ≤ 6 * (1 - u) - 27 / 2 * (1 - u) ^ 2; nlinarith
    · exact sq_nonneg _

theorem B5_sum (u : ℝ) : ∑ k, B5 k u = 1 := by
  rw [Fin.sum_univ_five]
  unfold B5
  split_ifs
  · change (1 - 3 * u) ^ 2 + (6 * u - 27 / 2 * u ^ 2) + 9 / 2 * u ^ 2 + 0 + 0 = 1; ring
  · change 0 + (2 - 3 * u) ^ 2 / 2 + (-9 * u ^ 2 + 9 * u - 3 / 2) + (3 * u - 1) ^ 2 / 2 + 0 = 1; ring
  · change 0 + 0 + 9 / 2 * (1 - u) ^ 2 + (6 * (1 - u) - 27 / 2 * (1 - u) ^ 2) + (3 * u - 2) ^ 2 = 1; ring

/-- The specification `h_b`. -/
noncomputable def h3 (b : Fin 3 → ℝ) (u : ℝ) : ℝ := ∑ k, b k * B3 k u
noncomputable def h5 (b : Fin 5 → ℝ) (u : ℝ) : ℝ := ∑ k, b k * B5 k u

theorem wavg {n : ℕ} {B b : Fin n → ℝ} (B0 : ∀ k, 0 ≤ B k) (B1 : ∑ k, B k = 1) (b0 : ∀ k, 0 ≤ b k)
    (b1 : ∀ k, b k ≤ 1) : 0 ≤ ∑ k, b k * B k ∧ ∑ k, b k * B k ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (b0 k) (B0 k), ?_⟩
  rw [← B1]; exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_left (B0 k) (b1 k)

theorem h3_mem {b : Fin 3 → ℝ} (b0 : ∀ k, 0 ≤ b k) (b1 : ∀ k, b k ≤ 1) {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ h3 b u ∧ h3 b u ≤ 1 := wavg (fun k => B3_nonneg k h) (B3_sum u) b0 b1
theorem h5_mem {b : Fin 5 → ℝ} (b0 : ∀ k, 0 ≤ b k) (b1 : ∀ k, b k ≤ 1) {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ h5 b u ∧ h5 b u ≤ 1 := wavg (fun k => B5_nonneg k h) (B5_sum u) b0 b1

theorem h3_expand (b : Fin 3 → ℝ) (u : ℝ) : h3 b u = b 0 * (1 - u) ^ 2 + b 1 * (2 * u * (1 - u)) + b 2 * u ^ 2 := by
  rw [h3, Fin.sum_univ_three]; rfl

theorem h5_1 (b : Fin 5 → ℝ) {u : ℝ} (h : u ≤ 1 / 3) :
    h5 b u = b 0 * (1 - 3 * u) ^ 2 + b 1 * (6 * u - 27 / 2 * u ^ 2) + b 2 * (9 / 2 * u ^ 2) := by
  simp only [h5, B5, Fin.sum_univ_five, h, ite_true]
  change b 0 * (1 - 3 * u) ^ 2 + b 1 * (6 * u - 27 / 2 * u ^ 2) + b 2 * (9 / 2 * u ^ 2) + b 3 * 0 + b 4 * 0 = _
  ring
theorem h5_2 (b : Fin 5 → ℝ) {u : ℝ} (h : 1 / 3 ≤ u) (h' : u ≤ 2 / 3) :
    h5 b u = b 1 * ((2 - 3 * u) ^ 2 / 2) + b 2 * (-9 * u ^ 2 + 9 * u - 3 / 2) + b 3 * ((3 * u - 1) ^ 2 / 2) := by
  rcases eq_or_lt_of_le h with e | e
  · rw [h5_1 b e.symm.le, ← e]; ring
  · simp only [h5, B5, Fin.sum_univ_five, not_le.2 e, h', ite_true, ite_false]
    change b 0 * 0 + b 1 * ((2 - 3 * u) ^ 2 / 2) + b 2 * (-9 * u ^ 2 + 9 * u - 3 / 2)
      + b 3 * ((3 * u - 1) ^ 2 / 2) + b 4 * 0 = _
    ring
theorem h5_3 (b : Fin 5 → ℝ) {u : ℝ} (h : 2 / 3 ≤ u) :
    h5 b u = b 2 * (9 / 2 * (1 - u) ^ 2) + b 3 * (6 * (1 - u) - 27 / 2 * (1 - u) ^ 2) + b 4 * (3 * u - 2) ^ 2 := by
  rcases eq_or_lt_of_le h with e | e
  · rw [h5_2 b (by linarith) e.symm.le, ← e]; ring
  · have : ¬ u ≤ 1 / 3 := by linarith
    simp only [h5, B5, Fin.sum_univ_five, not_le.2 e, this, ite_false]
    change b 0 * 0 + b 1 * 0 + b 2 * (9 / 2 * (1 - u) ^ 2) + b 3 * (6 * (1 - u) - 27 / 2 * (1 - u) ^ 2)
      + b 4 * (3 * u - 2) ^ 2 = _
    ring

theorem h3_ends (b : Fin 3 → ℝ) : h3 b 0 = b 0 ∧ h3 b 1 = b 2 := by
  rw [h3_expand, h3_expand]; constructor <;> ring
theorem h5_ends (b : Fin 5 → ℝ) : h5 b 0 = b 0 ∧ h5 b 1 = b 4 := by
  rw [h5_1 b (by norm_num), h5_3 b (by norm_num)]; constructor <;> ring

/-! ### Part (ii) -/

/-- If `(A + c e) e ≥ 0` for all small `e > 0`, then `A ≥ 0`. -/
theorem intercept_nonneg {A c d : ℝ} (hd : 0 < d) (h : ∀ e, 0 < e → e ≤ d → 0 ≤ (A + c * e) * e) : 0 ≤ A := by
  by_contra hA
  rw [not_le] at hA
  have hc : 0 < |c| + 1 := by positivity
  let e := min d (-A / (2 * (|c| + 1)))
  have e0 : 0 < e := lt_min hd (div_pos (by linarith) (by linarith))
  have h1 : 0 ≤ A + c * e := nonneg_of_mul_nonneg_left (h e e0 (min_le_left _ _)) e0
  have h2 : e * (2 * (|c| + 1)) ≤ -A := by
    rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
  have h3 : c * e ≤ |c| * e := mul_le_mul_of_nonneg_right (le_abs_self c) e0.le
  nlinarith

/-- Part (ii), `K = 3`. -/
theorem h3_mono_iff (b : Fin 3 → ℝ) : MonotoneOn (h3 b) (Icc 0 1) ↔ b 0 ≤ b 1 ∧ b 1 ≤ b 2 := by
  constructor
  · intro h
    constructor
    · have := intercept_nonneg (A := 2 * (b 1 - b 0)) (c := b 0 - 2 * b 1 + b 2) one_pos fun e e0 e1 => by
        have k := h (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) ⟨e0.le, e1⟩ e0.le
        rw [h3_expand, h3_expand] at k
        linarith
      linarith
    · have := intercept_nonneg (A := 2 * (b 2 - b 1)) (c := -(b 0 - 2 * b 1 + b 2)) one_pos fun e e0 e1 => by
        have k := h (⟨by linarith, by linarith⟩ : (1 - e) ∈ Icc (0 : ℝ) 1) ⟨zero_le_one, le_rfl⟩ (by linarith)
        rw [h3_expand, h3_expand] at k
        linarith
      linarith
  · rintro ⟨p, q⟩ s ⟨s0, s1⟩ t ⟨t0, t1⟩ hst
    rw [h3_expand, h3_expand]
    have : 0 ≤ (t - s) * ((b 1 - b 0) * (2 - (s + t)) + (b 2 - b 1) * (s + t)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith)))
    linarith

/-- Part (ii), `K = 5`. -/
theorem h5_mono_iff (b : Fin 5 → ℝ) : MonotoneOn (h5 b) (Icc 0 1) ↔
    b 0 ≤ b 1 ∧ b 1 ≤ b 2 ∧ b 2 ≤ b 3 ∧ b 3 ≤ b 4 := by
  constructor
  · intro h
    have d : (0 : ℝ) < 1 / 3 := by norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := intercept_nonneg (A := 6 * (b 1 - b 0)) (c := 9 * b 0 - 27 / 2 * b 1 + 9 / 2 * b 2) d fun e e0 e1 => by
        have k := h (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) ⟨e0.le, by linarith⟩ e0.le
        rw [h5_1 b (by norm_num), h5_1 b e1] at k
        linarith
      linarith
    · have := intercept_nonneg (A := 3 * (b 2 - b 1)) (c := -(9 * b 0 - 27 / 2 * b 1 + 9 / 2 * b 2)) d
        fun e e0 e1 => by
          have k := h (⟨by linarith, by linarith⟩ : (1 / 3 - e) ∈ Icc (0 : ℝ) 1) ⟨by norm_num, by norm_num⟩
            (by linarith : 1 / 3 - e ≤ 1 / 3)
          rw [h5_1 b (by linarith), h5_1 b le_rfl] at k
          linarith
      linarith
    · have := intercept_nonneg (A := 3 * (b 3 - b 2)) (c := -(9 / 2 * b 1 - 9 * b 2 + 9 / 2 * b 3)) d
        fun e e0 e1 => by
          have k := h (⟨by linarith, by linarith⟩ : (2 / 3 - e) ∈ Icc (0 : ℝ) 1) ⟨by norm_num, by norm_num⟩
            (by linarith : 2 / 3 - e ≤ 2 / 3)
          rw [h5_2 b (by linarith) (by linarith), h5_2 b (by norm_num) le_rfl] at k
          linarith
      linarith
    · have := intercept_nonneg (A := 6 * (b 4 - b 3)) (c := -(9 / 2 * b 2 - 27 / 2 * b 3 + 9 * b 4)) d
        fun e e0 e1 => by
          have k := h (⟨by linarith, by linarith⟩ : (1 - e) ∈ Icc (0 : ℝ) 1) ⟨zero_le_one, le_rfl⟩ (by linarith)
          rw [h5_3 b (by linarith), h5_3 b (by norm_num)] at k
          linarith
      linarith
  · rintro ⟨p1, p2, p3, p4⟩
    have m1 : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 / 3 → h5 b s ≤ h5 b t := by
      intro s t s0 st t1
      rw [h5_1 b (st.trans t1), h5_1 b t1]
      have : 0 ≤ (t - s) * ((b 1 - b 0) * (6 - 9 * (s + t)) + (b 2 - b 1) * (9 / 2 * (s + t))) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith)))
      linarith
    have m2 : ∀ s t, 1 / 3 ≤ s → s ≤ t → t ≤ 2 / 3 → h5 b s ≤ h5 b t := by
      intro s t s0 st t1
      rw [h5_2 b s0 (st.trans t1), h5_2 b (s0.trans st) t1]
      have : 0 ≤ (t - s) * ((b 2 - b 1) * (6 - 9 / 2 * (s + t)) + (b 3 - b 2) * (9 / 2 * (s + t) - 3)) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith)))
      linarith
    have m3 : ∀ s t, 2 / 3 ≤ s → s ≤ t → t ≤ 1 → h5 b s ≤ h5 b t := by
      intro s t s0 st t1
      rw [h5_3 b s0, h5_3 b (s0.trans st)]
      have : 0 ≤ (t - s) * ((b 3 - b 2) * (9 - 9 / 2 * (s + t)) + (b 4 - b 3) * (9 * (s + t) - 12)) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith)))
      linarith
    rintro s ⟨s0, s1⟩ t ⟨t0, t1⟩ hst
    rcases le_total t (1 / 3) with a | a
    · exact m1 s t s0 hst a
    · rcases le_total s (1 / 3) with c | c
      · have e1 := m1 s (1 / 3) s0 c le_rfl
        rcases le_total t (2 / 3) with d | d
        · exact e1.trans (m2 _ t le_rfl a d)
        · exact (e1.trans (m2 _ (2 / 3) le_rfl (by norm_num) le_rfl)).trans (m3 _ t le_rfl d t1)
      · rcases le_total t (2 / 3) with d | d
        · exact m2 s t c hst d
        · rcases le_total s (2 / 3) with f | f
          · exact (m2 s (2 / 3) c f le_rfl).trans (m3 _ t le_rfl d t1)
          · exact m3 s t f hst t1

theorem h3_neg (b : Fin 3 → ℝ) (u) : h3 (fun k => -b k) u = -h3 b u := by
  simp [h3, Finset.sum_neg_distrib]
theorem h5_neg (b : Fin 5 → ℝ) (u) : h5 (fun k => -b k) u = -h5 b u := by
  simp [h5, Finset.sum_neg_distrib]

/-- Part (ii), nonincreasing. -/
theorem h3_anti_iff (b : Fin 3 → ℝ) : AntitoneOn (h3 b) (Icc 0 1) ↔ b 1 ≤ b 0 ∧ b 2 ≤ b 1 := by
  have e : AntitoneOn (h3 b) (Icc 0 1) ↔ MonotoneOn (h3 fun k => -b k) (Icc 0 1) := by
    constructor
    · intro h s hs t ht hst; have := h hs ht hst; rw [h3_neg, h3_neg]; linarith
    · intro h s hs t ht hst; have := h hs ht hst; rw [h3_neg, h3_neg] at this; linarith
  rw [e, h3_mono_iff]; simp only [neg_le_neg_iff]
theorem h5_anti_iff (b : Fin 5 → ℝ) : AntitoneOn (h5 b) (Icc 0 1) ↔
    b 1 ≤ b 0 ∧ b 2 ≤ b 1 ∧ b 3 ≤ b 2 ∧ b 4 ≤ b 3 := by
  have e : AntitoneOn (h5 b) (Icc 0 1) ↔ MonotoneOn (h5 fun k => -b k) (Icc 0 1) := by
    constructor
    · intro h s hs t ht hst; have := h hs ht hst; rw [h5_neg, h5_neg]; linarith
    · intro h s hs t ht hst; have := h hs ht hst; rw [h5_neg, h5_neg] at this; linarith
  rw [e, h5_mono_iff]; simp only [neg_le_neg_iff]

/-! ### Part (iii) -/

/-- A constant is a member of both families with equal coefficients. -/
theorem const_mem (c u : ℝ) : h3 (fun _ => c) u = c ∧ h5 (fun _ => c) u = c := by
  constructor
  · simp only [h3, ← Finset.mul_sum, B3_sum, mul_one]
  · simp only [h5, ← Finset.mul_sum, B5_sum, mul_one]

/-- Coefficients for `K = 5` of a function in the family with `K = 3`. -/
noncomputable def up (b : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![b 0, 2 / 3 * b 0 + 1 / 3 * b 1, 2 / 9 * b 0 + 5 / 9 * b 1 + 2 / 9 * b 2, 1 / 3 * b 1 + 2 / 3 * b 2, b 2]

theorem h3_eq_h5 (b : Fin 3 → ℝ) (u : ℝ) : h3 b u = h5 (up b) u := by
  rw [h3_expand]
  rcases le_total u (1 / 3) with a | a
  · rw [h5_1 _ a]
    change _ = b 0 * (1 - 3 * u) ^ 2 + (2 / 3 * b 0 + 1 / 3 * b 1) * (6 * u - 27 / 2 * u ^ 2)
      + (2 / 9 * b 0 + 5 / 9 * b 1 + 2 / 9 * b 2) * (9 / 2 * u ^ 2)
    ring
  · rcases le_total u (2 / 3) with c | c
    · rw [h5_2 _ a c]
      change _ = (2 / 3 * b 0 + 1 / 3 * b 1) * ((2 - 3 * u) ^ 2 / 2)
        + (2 / 9 * b 0 + 5 / 9 * b 1 + 2 / 9 * b 2) * (-9 * u ^ 2 + 9 * u - 3 / 2)
        + (1 / 3 * b 1 + 2 / 3 * b 2) * ((3 * u - 1) ^ 2 / 2)
      ring
    · rw [h5_3 _ c]
      change _ = (2 / 9 * b 0 + 5 / 9 * b 1 + 2 / 9 * b 2) * (9 / 2 * (1 - u) ^ 2)
        + (1 / 3 * b 1 + 2 / 3 * b 2) * (6 * (1 - u) - 27 / 2 * (1 - u) ^ 2) + b 2 * (3 * u - 2) ^ 2
      ring

/-- The new coefficients stay in `[0,1]` and keep the order. -/
theorem up_props (b : Fin 3 → ℝ) :
    ((∀ k, 0 ≤ b k ∧ b k ≤ 1) → ∀ k, 0 ≤ up b k ∧ up b k ≤ 1) ∧
    (b 0 ≤ b 1 ∧ b 1 ≤ b 2 → up b 0 ≤ up b 1 ∧ up b 1 ≤ up b 2 ∧ up b 2 ≤ up b 3 ∧ up b 3 ≤ up b 4) ∧
    (b 1 ≤ b 0 ∧ b 2 ≤ b 1 → up b 1 ≤ up b 0 ∧ up b 2 ≤ up b 1 ∧ up b 3 ≤ up b 2 ∧ up b 4 ≤ up b 3) := by
  have e0 : up b 0 = b 0 := rfl
  have e1 : up b 1 = 2 / 3 * b 0 + 1 / 3 * b 1 := rfl
  have e2 : up b 2 = 2 / 9 * b 0 + 5 / 9 * b 1 + 2 / 9 * b 2 := rfl
  have e3 : up b 3 = 1 / 3 * b 1 + 2 / 3 * b 2 := rfl
  have e4 : up b 4 = b 2 := rfl
  refine ⟨fun h k => ?_, ?_, ?_⟩
  · obtain ⟨a0, a1⟩ := h 0; obtain ⟨c0, c1⟩ := h 1; obtain ⟨d0, d1⟩ := h 2
    fin_cases k
    · exact ⟨a0, a1⟩
    · change 0 ≤ up b 1 ∧ up b 1 ≤ 1; rw [e1]; constructor <;> linarith
    · change 0 ≤ up b 2 ∧ up b 2 ≤ 1; rw [e2]; constructor <;> linarith
    · change 0 ≤ up b 3 ∧ up b 3 ≤ 1; rw [e3]; constructor <;> linarith
    · exact ⟨d0, d1⟩
  · rintro ⟨p, q⟩; rw [e0, e1, e2, e3, e4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨p, q⟩; rw [e0, e1, e2, e3, e4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Schoenberg's approximation: the constants of the footnote -/

/-- Second-order bound when the derivative is Lipschitz with constant `M`. -/
theorem taylor2 {f g : ℝ → ℝ} {M : ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ M * |x - y|) {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : |f t - f x - g x * (t - x)| ≤ M / 2 * (t - x) ^ 2 := by
  have cont : ContinuousOn f (Icc 0 1) := fun y hy => (hf y hy).continuousWithinAt
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g y) y := fun y hy =>
    (hf y ⟨hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have main : ∀ s : ℝ, (s = 1 ∨ s = -1) → s * (f t - f x - g x * (t - x)) ≤ M / 2 * (t - x) ^ 2 := by
    intro s hs
    let F : ℝ → ℝ := fun y => s * (f y - g x * y) - M / 2 * (y - x) ^ 2
    have dF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (s * (g y - g x) - M * (y - x)) y := by
      intro y hy
      have h1 : HasDerivAt (fun y => s * (f y - g x * y)) (s * (g y - g x)) y :=
        (((hd y hy).sub ((hasDerivAt_id' y).const_mul (g x))).const_mul s).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y => M / 2 * (y - x) ^ 2) (M * (y - x)) y :=
        ((((hasDerivAt_id' y).sub_const x).pow 2).const_mul (M / 2)).congr_deriv (by norm_num; ring)
      exact h1.sub h2
    have cF : ContinuousOn F (Icc 0 1) :=
      (continuousOn_const.mul (cont.sub (continuousOn_const.mul continuousOn_id))).sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
    have goalF : F t ≤ F x → s * (f t - f x - g x * (t - x)) ≤ M / 2 * (t - x) ^ 2 := by
      intro h; simp only [F, sub_self] at h; linarith
    apply goalF
    rcases le_total x t with h | h
    · have sub : Icc x t ⊆ Icc 0 1 := Icc_subset_Icc hx.1 ht.2
      have sub' : interior (Icc x t) ⊆ Ioo 0 1 := by
        rw [interior_Icc]; exact Ioo_subset_Ioo hx.1 ht.2
      refine antitoneOn_of_deriv_nonpos (convex_Icc x t) (cF.mono sub)
        (fun y hy => (dF y (sub' hy)).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
      rw [(dF y (sub' hy)).deriv]
      have k := hg y (sub (interior_subset hy)) x hx
      have l : x ≤ y := (interior_subset hy).1
      rw [abs_of_nonneg (by linarith : 0 ≤ y - x)] at k
      have k' := abs_le.1 k
      rcases hs with rfl | rfl <;> linarith [k'.1, k'.2]
    · have sub : Icc t x ⊆ Icc 0 1 := Icc_subset_Icc ht.1 hx.2
      have sub' : interior (Icc t x) ⊆ Ioo 0 1 := by
        rw [interior_Icc]; exact Ioo_subset_Ioo ht.1 hx.2
      refine monotoneOn_of_deriv_nonneg (convex_Icc t x) (cF.mono sub)
        (fun y hy => (dF y (sub' hy)).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
      rw [(dF y (sub' hy)).deriv]
      have k := hg y (sub (interior_subset hy)) x hx
      have l : y ≤ x := (interior_subset hy).2
      rw [abs_of_nonpos (by linarith : y - x ≤ 0)] at k
      have k' := abs_le.1 k
      rcases hs with rfl | rfl <;> linarith [k'.1, k'.2]
  rw [abs_le]
  constructor
  · have := main (-1) (Or.inr rfl); linarith
  · have := main 1 (Or.inl rfl); linarith

/-- Error of an approximation `∑ f(τ_k) B_k(x)` by nonnegative weights that reproduce linear functions. -/
theorem approx_error {n : ℕ} {f g : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ M * |x - y|) (tau : Fin n → ℝ)
    (ht : ∀ k, tau k ∈ Icc (0 : ℝ) 1) {B : Fin n → ℝ} (B0 : ∀ k, 0 ≤ B k) (B1 : ∑ k, B k = 1) {x V : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (lin : ∑ k, tau k * B k = x) (var : ∑ k, (tau k - x) ^ 2 * B k ≤ V) (hM : 0 ≤ M) :
    |∑ k, f (tau k) * B k - f x| ≤ M / 2 * V := by
  have e : ∑ k, f (tau k) * B k - f x = ∑ k, (f (tau k) - f x - g x * (tau k - x)) * B k := by
    have : ∀ k, (f (tau k) - f x - g x * (tau k - x)) * B k
        = f (tau k) * B k - f x * B k - g x * (tau k * B k) + g x * x * B k := fun k => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, B1, lin]; ring
  rw [e]
  calc _ ≤ ∑ k, |(f (tau k) - f x - g x * (tau k - x)) * B k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, M / 2 * ((tau k - x) ^ 2 * B k) := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (B0 k), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (taylor2 hf hg hx (ht k)) (B0 k)
    _ = M / 2 * ∑ k, (tau k - x) ^ 2 * B k := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left var (by linarith)

/-- Averages of consecutive knots. -/
noncomputable def tau3 : Fin 3 → ℝ := ![0, 1 / 2, 1]
noncomputable def tau5 : Fin 5 → ℝ := ![0, 1 / 6, 1 / 2, 5 / 6, 1]

theorem tau3_avg (k : Fin 3) : tau3 k = (kn3 (k + 1) + kn3 (k + 2)) / 2 := by
  fin_cases k <;> norm_num [tau3, kn3]
theorem tau5_avg (k : Fin 5) : tau5 k = (kn5 (k + 1) + kn5 (k + 2)) / 2 := by
  fin_cases k <;> norm_num [tau5, kn5]

theorem tau3_mem (k : Fin 3) : tau3 k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> norm_num [tau3]
theorem tau5_mem (k : Fin 5) : tau5 k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> norm_num [tau5]

/-- The constant `M/16` for `K = 3`. -/
theorem schoenberg3 {f g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ M * |x - y|) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |h3 (fun k => f (tau3 k)) x - f x| ≤ M / 16 := by
  have l : ∑ k, tau3 k * B3 k x = x := by
    rw [Fin.sum_univ_three]
    change 0 * (1 - x) ^ 2 + 1 / 2 * (2 * x * (1 - x)) + 1 * x ^ 2 = x; ring
  have v : ∑ k, (tau3 k - x) ^ 2 * B3 k x ≤ 1 / 8 := by
    rw [Fin.sum_univ_three]
    change (0 - x) ^ 2 * (1 - x) ^ 2 + (1 / 2 - x) ^ 2 * (2 * x * (1 - x)) + (1 - x) ^ 2 * x ^ 2 ≤ 1 / 8
    linarith [sq_nonneg (x - 1 / 2)]
  calc _ ≤ M / 2 * (1 / 8) := approx_error hf hg tau3 tau3_mem (fun k => B3_nonneg k hx) (B3_sum x) hx l v hM
    _ = M / 16 := by ring

/-- The constant `M/72` for `K = 5`. -/
theorem schoenberg5 {f g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ M * |x - y|) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |h5 (fun k => f (tau5 k)) x - f x| ≤ M / 72 := by
  have l : ∑ k, tau5 k * B5 k x = x := by
    change h5 tau5 x = x
    rcases le_total x (1 / 3) with a | a
    · rw [h5_1 _ a]
      change 0 * (1 - 3 * x) ^ 2 + 1 / 6 * (6 * x - 27 / 2 * x ^ 2) + 1 / 2 * (9 / 2 * x ^ 2) = x; ring
    · rcases le_total x (2 / 3) with c | c
      · rw [h5_2 _ a c]
        change 1 / 6 * ((2 - 3 * x) ^ 2 / 2) + 1 / 2 * (-9 * x ^ 2 + 9 * x - 3 / 2)
          + 5 / 6 * ((3 * x - 1) ^ 2 / 2) = x
        ring
      · rw [h5_3 _ c]
        change 1 / 2 * (9 / 2 * (1 - x) ^ 2) + 5 / 6 * (6 * (1 - x) - 27 / 2 * (1 - x) ^ 2)
          + 1 * (3 * x - 2) ^ 2 = x
        ring
  have v : ∑ k, (tau5 k - x) ^ 2 * B5 k x ≤ 1 / 36 := by
    change h5 (fun k => (tau5 k - x) ^ 2) x ≤ 1 / 36
    rcases le_total x (1 / 3) with a | a
    · rw [h5_1 _ a]
      change (0 - x) ^ 2 * (1 - 3 * x) ^ 2 + (1 / 6 - x) ^ 2 * (6 * x - 27 / 2 * x ^ 2)
        + (1 / 2 - x) ^ 2 * (9 / 2 * x ^ 2) ≤ 1 / 36
      linarith [sq_nonneg (x - 1 / 3)]
    · rcases le_total x (2 / 3) with c | c
      · rw [h5_2 _ a c]
        change (1 / 6 - x) ^ 2 * ((2 - 3 * x) ^ 2 / 2) + (1 / 2 - x) ^ 2 * (-9 * x ^ 2 + 9 * x - 3 / 2)
          + (5 / 6 - x) ^ 2 * ((3 * x - 1) ^ 2 / 2) ≤ 1 / 36
        exact le_of_eq (by ring)
      · rw [h5_3 _ c]
        change (1 / 2 - x) ^ 2 * (9 / 2 * (1 - x) ^ 2) + (5 / 6 - x) ^ 2 * (6 * (1 - x) - 27 / 2 * (1 - x) ^ 2)
          + (1 - x) ^ 2 * (3 * x - 2) ^ 2 ≤ 1 / 36
        linarith [sq_nonneg (x - 2 / 3)]
  calc _ ≤ M / 2 * (1 / 36) := approx_error hf hg tau5 tau5_mem (fun k => B5_nonneg k hx) (B5_sum x) hx l v hM
    _ = M / 72 := by ring

/-- The approximation is monotone whenever the function is. -/
theorem schoenberg_shape {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) :
    MonotoneOn (h3 fun k => f (tau3 k)) (Icc 0 1) ∧ MonotoneOn (h5 fun k => f (tau5 k)) (Icc 0 1) := by
  rw [h3_mono_iff, h5_mono_iff]
  refine ⟨⟨hf (tau3_mem _) (tau3_mem _) ?_, hf (tau3_mem _) (tau3_mem _) ?_⟩,
    hf (tau5_mem _) (tau5_mem _) ?_, hf (tau5_mem _) (tau5_mem _) ?_, hf (tau5_mem _) (tau5_mem _) ?_,
    hf (tau5_mem _) (tau5_mem _) ?_⟩ <;> norm_num [tau3, tau5]

end EntryGame
