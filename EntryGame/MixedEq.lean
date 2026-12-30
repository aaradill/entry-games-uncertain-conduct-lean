import EntryGame.Game
import Mathlib.Tactic.FieldSimp

/-! Nash equilibria of the two-by-two game when mixed strategies are allowed . -/

namespace EntryGame
variable {a1 a2 d1 d2 : ℝ}

/-- Expected payoff of entering with probability `q` when the rival enters with probability `r`. -/
def epay (a d q r : ℝ) : ℝ := q * (a - d * r)

/-- `epay` is the expectation of the payoff of the game under independent randomization. -/
theorem epay_eq (a d q r : ℝ) : epay a d q r =
    q * r * pay a d true true + q * (1 - r) * pay a d true false +
    (1 - q) * r * pay a d false true + (1 - q) * (1 - r) * pay a d false false := by
  simp [epay, pay]; ring

/-- Nash equilibrium in mixed strategies: entry probabilities in `[0,1]`, each a best response. -/
def IsNE (a1 a2 d1 d2 q1 q2 : ℝ) : Prop :=
  (0 ≤ q1 ∧ q1 ≤ 1) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧
  (∀ q, 0 ≤ q → q ≤ 1 → epay a1 d1 q q2 ≤ epay a1 d1 q1 q2) ∧
  (∀ q, 0 ≤ q → q ≤ 1 → epay a2 d2 q q1 ≤ epay a2 d2 q2 q1)

/-- Best responses: enter for sure if the net payoff is positive, stay out if it is negative. -/
theorem best_response {q g : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (∀ p, 0 ≤ p → p ≤ 1 → p * g ≤ q * g) ↔ (0 < g → q = 1) ∧ (g < 0 → q = 0) := by
  constructor
  · intro h
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have := h 1 zero_le_one le_rfl
      nlinarith
    · have := h 0 le_rfl zero_le_one
      nlinarith
  · rintro ⟨p1, p2⟩ p hp0 hp1
    rcases lt_trichotomy g 0 with hg | hg | hg
    · rw [p2 hg]; nlinarith
    · simp [hg]
    · rw [p1 hg]; nlinarith

theorem ne_iff {q1 q2 : ℝ} : IsNE a1 a2 d1 d2 q1 q2 ↔ (0 ≤ q1 ∧ q1 ≤ 1) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧
    ((0 < a1 - d1 * q2 → q1 = 1) ∧ (a1 - d1 * q2 < 0 → q1 = 0)) ∧
    ((0 < a2 - d2 * q1 → q2 = 1) ∧ (a2 - d2 * q1 < 0 → q2 = 0)) := by
  unfold IsNE epay
  constructor
  · rintro ⟨p, q, r, s⟩; exact ⟨p, q, (best_response p.1 p.2).1 r, (best_response q.1 q.2).1 s⟩
  · rintro ⟨p, q, r, s⟩; exact ⟨p, q, (best_response p.1 p.2).2 r, (best_response q.1 q.2).2 s⟩

/-- In the region of multiplicity, off ties, there are exactly three equilibria: the two pure ones and the
one in which each player enters with the probability that makes the other indifferent. -/
theorem ne_multiple (h1 : 0 < a1) (h1' : a1 < d1) (h2 : 0 < a2) (h2' : a2 < d2) {q1 q2 : ℝ} :
    IsNE a1 a2 d1 d2 q1 q2 ↔
      (q1 = 1 ∧ q2 = 0) ∨ (q1 = 0 ∧ q2 = 1) ∨ (q1 = a2 / d2 ∧ q2 = a1 / d1) := by
  have e1 : 0 < d1 := by linarith
  have e2 : 0 < d2 := by linarith
  rw [ne_iff]
  constructor
  · rintro ⟨-, -, ⟨r1, r2⟩, s1, s2⟩
    rcases lt_trichotomy (a1 - d1 * q2) 0 with g | g | g
    · have hq := r2 g
      right; left; exact ⟨hq, s1 (by rw [hq]; linarith)⟩
    · have hq2 : q2 = a1 / d1 := by rw [eq_div_iff e1.ne']; linarith
      have p0 : 0 < q2 := by rw [hq2]; exact div_pos h1 e1
      have p1 : q2 < 1 := by rw [hq2, div_lt_one e1]; exact h1'
      have : a2 - d2 * q1 = 0 := by
        rcases lt_trichotomy (a2 - d2 * q1) 0 with k | k | k
        · have := s2 k; linarith
        · exact k
        · have := s1 k; linarith
      right; right; exact ⟨by rw [eq_div_iff e2.ne']; linarith, hq2⟩
    · have hq := r1 g
      left; exact ⟨hq, s2 (by rw [hq]; linarith)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by norm_num, by norm_num, ⟨fun _ => rfl, fun h => ?_⟩, fun h => ?_, fun _ => rfl⟩ <;> linarith
    · refine ⟨by norm_num, by norm_num, ⟨fun h => ?_, fun _ => rfl⟩, fun _ => rfl, fun h => ?_⟩ <;> linarith
    · have k1 : d1 * (a1 / d1) = a1 := by field_simp
      have k2 : d2 * (a2 / d2) = a2 := by field_simp
      refine ⟨⟨(div_pos h2 e2).le, ((div_lt_one e2).2 h2').le⟩,
        ⟨(div_pos h1 e1).le, ((div_lt_one e1).2 h1').le⟩, ?_, ?_⟩
      · rw [k1]; constructor <;> intro h <;> linarith
      · rw [k2]; constructor <;> intro h <;> linarith

/-- Outside that region, off ties, every equilibrium is pure, so it is the unique PSNE. -/
theorem ne_pure (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (t1 : a1 ≠ 0) (t2 : a2 ≠ 0) (s1 : a1 ≠ d1) (s2 : a2 ≠ d2)
    (hM : ¬ (0 < a1 ∧ a1 < d1 ∧ 0 < a2 ∧ a2 < d2)) {q1 q2 : ℝ} (h : IsNE a1 a2 d1 d2 q1 q2) :
    (q1 = 0 ∨ q1 = 1) ∧ (q2 = 0 ∨ q2 = 1) := by
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨r1, r2⟩, s3, s4⟩ := ne_iff.1 h
  -- player `p` has a dominant action when its payoff lies outside `(0, d)`
  have dom : ∀ {a d q r : ℝ}, 0 ≤ d → 0 ≤ r → r ≤ 1 → a ≠ 0 → a ≠ d → ¬ (0 < a ∧ a < d) →
      (0 < a - d * r → q = 1) → (a - d * r < 0 → q = 0) → q = 0 ∨ q = 1 := by
    intro a d q r hd hr hr' ha had hn k1 k2
    rcases lt_or_gt_of_ne ha with c | c
    · left; exact k2 (by nlinarith)
    · right
      have : d < a := lt_of_le_of_ne (by by_contra n; exact hn ⟨c, by linarith⟩) (Ne.symm had)
      exact k1 (by nlinarith)
  -- with a pure rival action, the payoff is not zero off ties
  have resp : ∀ {a d q r : ℝ}, a ≠ 0 → a ≠ d → (r = 0 ∨ r = 1) →
      (0 < a - d * r → q = 1) → (a - d * r < 0 → q = 0) → q = 0 ∨ q = 1 := by
    intro a d q r ha had hr k1 k2
    have : a - d * r ≠ 0 := by
      rcases hr with rfl | rfl
      · simpa using ha
      · simpa [sub_eq_zero] using had
    rcases lt_or_gt_of_ne this with c | c
    · left; exact k2 c
    · right; exact k1 c
  by_cases c : 0 < a1 ∧ a1 < d1
  · have p2 := dom h2 b1 b2 t2 s2 (fun k => hM ⟨c.1, c.2, k.1, k.2⟩) s3 s4
    exact ⟨resp t1 s1 p2 r1 r2, p2⟩
  · have p1 := dom h1 b3 b4 t1 s1 c r1 r2
    exact ⟨p1, resp t2 s2 p1 s3 s4⟩

/-- Pure equilibria in the mixed extension are the PSNE of the game. -/
theorem ne_pure_iff_psne (y : Bool × Bool) :
    IsNE a1 a2 d1 d2 (if y.1 then 1 else 0) (if y.2 then 1 else 0) ↔
      IsPSNE (u1 a1 d1) (u2 a2 d2) y := by
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := d1) (e2 := d2)
  rw [ne_iff]
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp [p00, p10, p01, p11]

/-- In the region of multiplicity the mixed equilibrium puts positive probability on every outcome. -/
theorem msne_positive (h1 : 0 < a1) (h1' : a1 < d1) (h2 : 0 < a2) (h2' : a2 < d2) (y : Bool × Bool) :
    0 < (if y.1 then a2 / d2 else 1 - a2 / d2) * (if y.2 then a1 / d1 else 1 - a1 / d1) := by
  have e1 : 0 < d1 := by linarith
  have e2 : 0 < d2 := by linarith
  have k1 := div_pos h1 e1
  have k2 := div_pos h2 e2
  have k3 := (div_lt_one e1).2 h1'
  have k4 := (div_lt_one e2).2 h2'
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp <;> apply mul_pos <;> linarith

end EntryGame
