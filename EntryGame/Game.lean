import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! The two-by-two entry game: JPM as Nash play with pooled effects.
`true` = enter, `false` = stay out. `a p` is the payoff from entering alone, `d p ≥ 0` the rival's effect. -/

namespace EntryGame

/-- Own payoff from own action `y`, rival action `z`. -/
def pay (a d : ℝ) (y z : Bool) : ℝ := if y then (if z then a - d else a) else 0

def u1 (a1 d1 : ℝ) (y : Bool × Bool) : ℝ := pay a1 d1 y.1 y.2
def u2 (a2 d2 : ℝ) (y : Bool × Bool) : ℝ := pay a2 d2 y.2 y.1

/-- Pure-strategy Nash equilibrium of the game with payoff functions `v1`, `v2`. -/
def IsPSNE (v1 v2 : Bool × Bool → ℝ) (y : Bool × Bool) : Prop :=
  (∀ z, v1 (z, y.2) ≤ v1 y) ∧ (∀ z, v2 (y.1, z) ≤ v2 y)

/-- Joint payoff. -/
def W (a1 a2 d1 d2 : ℝ) (y : Bool × Bool) : ℝ := u1 a1 d1 y + u2 a2 d2 y

/-- `y` maximizes the joint payoff over the four outcomes. -/
def IsJPM (a1 a2 d1 d2 : ℝ) (y : Bool × Bool) : Prop := ∀ z, W a1 a2 d1 d2 z ≤ W a1 a2 d1 d2 y

variable {a1 a2 d1 d2 : ℝ}

/-- The four values of the joint payoff stated in the paper. -/
theorem W_values : W a1 a2 d1 d2 (false, false) = 0 ∧ W a1 a2 d1 d2 (true, false) = a1 ∧
    W a1 a2 d1 d2 (false, true) = a2 ∧ W a1 a2 d1 d2 (true, true) = a1 + a2 - (d1 + d2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [W, u1, u2, pay]; ring

/-- Weighted objective `u_p + w u_{-p}`: each unilateral change of action is worth the same as in the
game with effects `d_p + w d_{-p}`. `w = 1` gives `D` for both players, `w = 0` the original game. -/
theorem weighted_gain (w : ℝ) (y : Bool × Bool) (z : Bool) :
    ((u1 a1 d1 (z, y.2) + w * u2 a2 d2 (z, y.2)) - (u1 a1 d1 y + w * u2 a2 d2 y)
        = u1 a1 (d1 + w * d2) (z, y.2) - u1 a1 (d1 + w * d2) y) ∧
    ((u2 a2 d2 (y.1, z) + w * u1 a1 d1 (y.1, z)) - (u2 a2 d2 y + w * u1 a1 d1 y)
        = u2 a2 (d2 + w * d1) (y.1, z) - u2 a2 (d2 + w * d1) y) := by
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> cases z <;> constructor <;> simp [u1, u2, pay] <;> ring

/-- Same equilibria in the profit-weight game and in the game with effects `d_p + w d_{-p}`. -/
theorem weighted_psne_iff (w : ℝ) (y : Bool × Bool) :
    IsPSNE (fun y => u1 a1 d1 y + w * u2 a2 d2 y) (fun y => u2 a2 d2 y + w * u1 a1 d1 y) y ↔
      IsPSNE (u1 a1 (d1 + w * d2)) (u2 a2 (d2 + w * d1)) y := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have := (weighted_gain (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2) w y z).1
      have h := h1 z; simp only at h; linarith
    · have := (weighted_gain (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2) w y z).2
      have h := h2 z; simp only at h; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have := (weighted_gain (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2) w y z).1
      have h := h1 z; simp only; linarith
    · have := (weighted_gain (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2) w y z).2
      have h := h2 z; simp only; linarith

/-- Part (i), same best responses: when both players receive the joint payoff, every unilateral change of
action is worth the same as in the game with both effects equal to `D`. -/
theorem pooled_gain (y : Bool × Bool) (z : Bool) :
    (W a1 a2 d1 d2 (z, y.2) - W a1 a2 d1 d2 y
        = u1 a1 (d1 + d2) (z, y.2) - u1 a1 (d1 + d2) y) ∧
    (W a1 a2 d1 d2 (y.1, z) - W a1 a2 d1 d2 y
        = u2 a2 (d1 + d2) (y.1, z) - u2 a2 (d1 + d2) y) := by
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> cases z <;> constructor <;> simp [W, u1, u2, pay] <;> ring

/-- Part (i), same equilibria. -/
theorem pooled_psne_iff (y : Bool × Bool) :
    IsPSNE (W a1 a2 d1 d2) (W a1 a2 d1 d2) y ↔ IsPSNE (u1 a1 (d1 + d2)) (u2 a2 (d1 + d2)) y := by
  have g := pooled_gain (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2) y
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun z => ?_, fun z => ?_⟩
  · linarith [(g z).1, h1 z]
  · linarith [(g z).2, h2 z]
  · linarith [(g z).1, h1 z]
  · linarith [(g z).2, h2 z]

/-- Part (i): every JPM outcome is a PSNE of the pooled game. No sign condition and no tie-breaking. -/
theorem jpm_isPSNE_pooled {y : Bool × Bool} (h : IsJPM a1 a2 d1 d2 y) :
    IsPSNE (u1 a1 (d1 + d2)) (u2 a2 (d1 + d2)) y :=
  (pooled_psne_iff y).1 ⟨fun z => h (z, y.2), fun z => h (y.1, z)⟩

/-- The region of payoffs in which each outcome is an equilibrium, ties included. -/
theorem psne_iff {e1 e2 : ℝ} :
    (IsPSNE (u1 a1 e1) (u2 a2 e2) (false, false) ↔ a1 ≤ 0 ∧ a2 ≤ 0) ∧
    (IsPSNE (u1 a1 e1) (u2 a2 e2) (true, false) ↔ 0 ≤ a1 ∧ a2 ≤ e2) ∧
    (IsPSNE (u1 a1 e1) (u2 a2 e2) (false, true) ↔ a1 ≤ e1 ∧ 0 ≤ a2) ∧
    (IsPSNE (u1 a1 e1) (u2 a2 e2) (true, true) ↔ e1 ≤ a1 ∧ e2 ≤ a2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [IsPSNE, u1, u2, pay]

/-- The region of payoffs in which each outcome maximizes the joint payoff, ties included. -/
theorem jpm_iff (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) :
    (IsJPM a1 a2 d1 d2 (false, false) ↔ a1 ≤ 0 ∧ a2 ≤ 0) ∧
    (IsJPM a1 a2 d1 d2 (true, false) ↔ 0 ≤ a1 ∧ a2 ≤ a1 ∧ a2 ≤ d1 + d2) ∧
    (IsJPM a1 a2 d1 d2 (false, true) ↔ 0 ≤ a2 ∧ a1 ≤ a2 ∧ a1 ≤ d1 + d2) ∧
    (IsJPM a1 a2 d1 d2 (true, true) ↔ d1 + d2 ≤ a1 ∧ d1 + d2 ≤ a2) := by
  obtain ⟨w00, w10, w01, w11⟩ := W_values (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2)
  have key : ∀ y, IsJPM a1 a2 d1 d2 y ↔ 0 ≤ W a1 a2 d1 d2 y ∧ a1 ≤ W a1 a2 d1 d2 y ∧
      a2 ≤ W a1 a2 d1 d2 y ∧ a1 + a2 - (d1 + d2) ≤ W a1 a2 d1 d2 y := by
    intro y
    constructor
    · intro h
      have := h (false, false); have := h (true, false)
      have := h (false, true); have := h (true, true)
      rw [w00] at *; rw [w10] at *; rw [w01] at *; rw [w11] at *
      exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    · rintro ⟨q0, q1, q2, q3⟩ ⟨z1, z2⟩
      cases z1 <;> cases z2
      · rw [w00]; exact q0
      · rw [w01]; exact q2
      · rw [w10]; exact q1
      · rw [w11]; exact q3
  rw [key, key, key, key, w00, w10, w01, w11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor
  · rintro ⟨_, b, c, _⟩; exact ⟨b, c⟩
  · rintro ⟨b, c⟩; exact ⟨le_rfl, b, c, by linarith⟩
  · rintro ⟨b, _, c, e⟩; exact ⟨b, c, by linarith⟩
  · rintro ⟨b, c, e⟩; exact ⟨b, le_rfl, c, by linarith⟩
  · rintro ⟨b, c, _, e⟩; exact ⟨b, c, by linarith⟩
  · rintro ⟨b, c, e⟩; exact ⟨b, c, le_rfl, by linarith⟩
  · rintro ⟨_, b, c, _⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨b, c⟩; exact ⟨by linarith, by linarith, by linarith, le_rfl⟩

/-- Off ties, both models predict `(0,0)` exactly when both payoffs from entering alone are negative. -/
theorem no_entry_common (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (t1 : a1 ≠ 0) (t2 : a2 ≠ 0) {y : Bool × Bool}
    (hy : IsJPM a1 a2 d1 d2 y ∨ IsPSNE (u1 a1 d1) (u2 a2 d2) y) :
    y = (false, false) ↔ a1 < 0 ∧ a2 < 0 := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := d1) (e2 := d2)
  constructor
  · rintro rfl
    rw [j00, p00, or_self] at hy
    exact ⟨lt_of_le_of_ne hy.1 t1, lt_of_le_of_ne hy.2 t2⟩
  · rintro ⟨n1, n2⟩
    obtain ⟨y1, y2⟩ := y
    cases y1 <;> cases y2
    · rfl
    · rw [j01, p01] at hy; rcases hy with h | h <;> linarith [h.1, h.2]
    · rw [j10, p10] at hy; rcases hy with h | h <;> linarith [h.1, h.2]
    · rw [j11, p11] at hy; rcases hy with h | h <;> linarith [h.1, h.2]

/-- Part (i): off ties, the equilibria of a game with effects `e1`, `e2` in its region of multiplicity
are exactly `(1,0)` and `(0,1)`. -/
theorem psne_multiple {e1 e2 : ℝ} (h1 : 0 < a1) (h1' : a1 < e1) (h2 : 0 < a2) (h2' : a2 < e2)
    (y : Bool × Bool) :
    IsPSNE (u1 a1 e1) (u2 a2 e2) y ↔ y = (true, false) ∨ y = (false, true) := by
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := e1) (e2 := e2)
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · rw [p00]; simp; intro h; linarith
  · rw [p01]; simp; exact ⟨h1'.le, h2.le⟩
  · rw [p10]; simp; exact ⟨h1.le, h2'.le⟩
  · rw [p11]; simp; intro h; linarith

/-- Outside its region of multiplicity, off ties, a game with nonnegative effects has one equilibrium. -/
theorem psne_unique {e1 e2 : ℝ} (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (t1 : a1 ≠ 0) (t2 : a2 ≠ 0)
    (t1' : a1 ≠ e1) (t2' : a2 ≠ e2) (hM : ¬ (0 < a1 ∧ a1 < e1 ∧ 0 < a2 ∧ a2 < e2)) :
    ∃! y, IsPSNE (u1 a1 e1) (u2 a2 e2) y := by
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := e1) (e2 := e2)
  have fin : ∀ y0, IsPSNE (u1 a1 e1) (u2 a2 e2) y0 →
      (∀ y, IsPSNE (u1 a1 e1) (u2 a2 e2) y → y = y0) → ∃! y, IsPSNE (u1 a1 e1) (u2 a2 e2) y :=
    fun y0 h h' => ⟨y0, h, h'⟩
  rcases lt_or_gt_of_ne t1 with s1 | s1 <;> rcases lt_or_gt_of_ne t2 with s2 | s2 <;>
  rcases lt_or_gt_of_ne t1' with s3 | s3 <;> rcases lt_or_gt_of_ne t2' with s4 | s4 <;>
  first
  | (exfalso; apply hM; refine ⟨?_, ?_, ?_, ?_⟩ <;> assumption)
  | (exfalso; linarith)
  | (refine fin (false, false) (p00.2 ⟨by linarith, by linarith⟩) ?_
     rintro ⟨y1, y2⟩ h; cases y1 <;> cases y2 <;>
      first | rfl | (have := p01.1 h; exfalso; linarith) | (have := p10.1 h; exfalso; linarith)
            | (have := p11.1 h; exfalso; linarith))
  | (refine fin (true, false) (p10.2 ⟨by linarith, by linarith⟩) ?_
     rintro ⟨y1, y2⟩ h; cases y1 <;> cases y2 <;>
      first | rfl | (have := p00.1 h; exfalso; linarith) | (have := p01.1 h; exfalso; linarith)
            | (have := p11.1 h; exfalso; linarith))
  | (refine fin (false, true) (p01.2 ⟨by linarith, by linarith⟩) ?_
     rintro ⟨y1, y2⟩ h; cases y1 <;> cases y2 <;>
      first | rfl | (have := p00.1 h; exfalso; linarith) | (have := p10.1 h; exfalso; linarith)
            | (have := p11.1 h; exfalso; linarith))
  | (refine fin (true, true) (p11.2 ⟨by linarith, by linarith⟩) ?_
     rintro ⟨y1, y2⟩ h; cases y1 <;> cases y2 <;>
      first | rfl | (have := p00.1 h; exfalso; linarith) | (have := p01.1 h; exfalso; linarith)
            | (have := p10.1 h; exfalso; linarith))

/-- Part (i): in the region of multiplicity of the pooled game, off the tie `a1 = a2`, the JPM outcome is
the equilibrium in which the player with the larger `a` enters. -/
theorem jpm_multiple (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (h1 : 0 < a1) (h1' : a1 < d1 + d2) (h2 : 0 < a2)
    (h2' : a2 < d1 + d2) (t : a1 ≠ a2) (y : Bool × Bool) :
    IsJPM a1 a2 d1 d2 y ↔ y = if a2 < a1 then (true, false) else (false, true) := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) hd1 hd2
  obtain ⟨y1, y2⟩ := y
  rcases lt_or_gt_of_ne t with s | s
  · rw [ite_eq_right (not_lt.2 s.le)]
    cases y1 <;> cases y2
    · rw [j00]; simp; intro h; linarith
    · rw [j01]; simp; exact ⟨h2.le, s.le, h1'.le⟩
    · rw [j10]; simp; intro _ h; linarith
    · rw [j11]; simp; intro h; linarith
  · rw [ite_eq_left s]
    cases y1 <;> cases y2
    · rw [j00]; simp; intro h; linarith
    · rw [j01]; simp; intro _ h; linarith
    · rw [j10]; simp; exact ⟨h1.le, s.le, h2'.le⟩
    · rw [j11]; simp; intro h; linarith

/-- The same equilibrium is the one with the larger joint payoff among all equilibria of the pooled game. -/
theorem jpm_largest {y z : Bool × Bool} (h : IsJPM a1 a2 d1 d2 y)
    (_hz : IsPSNE (u1 a1 (d1 + d2)) (u2 a2 (d1 + d2)) z) : W a1 a2 d1 d2 z ≤ W a1 a2 d1 d2 y := h z

/-- Part (ii), market by market. `coop` is the event that conduct is JPM. If the outcome is a JPM outcome when
`coop` holds and a PSNE of the original game otherwise (any equilibrium selection), then it is always a PSNE of
the game with effects `(D, D)` when `coop` holds and `(d1, d2)` otherwise, and when `coop` holds it has the
largest joint payoff among the equilibria of that game. -/
theorem mixture_representation (coop : Prop) [Decidable coop] {y : Bool × Bool}
    (hJ : coop → IsJPM a1 a2 d1 d2 y) (hN : ¬ coop → IsPSNE (u1 a1 d1) (u2 a2 d2) y) :
    IsPSNE (u1 a1 (if coop then d1 + d2 else d1)) (u2 a2 (if coop then d1 + d2 else d2)) y ∧
    (coop → ∀ z, IsPSNE (u1 a1 (d1 + d2)) (u2 a2 (d1 + d2)) z → W a1 a2 d1 d2 z ≤ W a1 a2 d1 d2 y) := by
  by_cases h : coop
  · simp only [h, ite_true]
    exact ⟨jpm_isPSNE_pooled (hJ h), fun _ z _ => hJ h z⟩
  · simp only [h, ite_false]
    exact ⟨hN h, fun h' => h'.elim⟩

end EntryGame
