import EntryGame.Game
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic

/-! Counterfactual payoffs: gains from JPM and from deviating, sustainability, transfers. -/

namespace EntryGame
variable {a1 a2 d1 d2 : ℝ}

/-- Decomposition of the joint payoff under JPM. Ties included. -/
theorem jc_decomp (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) {y : Bool × Bool} (hy : IsJPM a1 a2 d1 d2 y) :
    W a1 a2 d1 d2 y = max 0 (max a1 a2) + max (min a1 a2 - (d1 + d2)) 0 := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨w00, w10, w01, w11⟩ := W_values (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2)
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · obtain ⟨p, q⟩ := j00.1 hy
    rw [w00, max_eq_left (max_le p q), max_eq_right]; · ring
    linarith [min_le_left a1 a2]
  · obtain ⟨p, q, r⟩ := j01.1 hy
    rw [w01, max_eq_right q, max_eq_right p, min_eq_left q, max_eq_right (by linarith)]; ring
  · obtain ⟨p, q, r⟩ := j10.1 hy
    rw [w10, max_eq_left q, max_eq_right p, min_eq_right q, max_eq_right (by linarith)]; ring
  · obtain ⟨p, q⟩ := j11.1 hy
    have hm : d1 + d2 ≤ min a1 a2 := le_min p q
    have e1 : max 0 (max a1 a2) = max a1 a2 := max_eq_right (le_trans (by linarith) (le_max_left a1 a2))
    have e2 : max (min a1 a2 - (d1 + d2)) 0 = min a1 a2 - (d1 + d2) := max_eq_left (by linarith)
    rw [w11, e1, e2]
    linarith [min_add_max a1 a2]

/-- A JPM outcome exists. -/
theorem jpm_exists (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) : ∃ y, IsJPM a1 a2 d1 d2 y := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  by_cases p : a1 ≤ 0 ∧ a2 ≤ 0
  · exact ⟨_, j00.2 p⟩
  by_cases q : d1 + d2 ≤ a1 ∧ d1 + d2 ≤ a2
  · exact ⟨_, j11.2 q⟩
  rcases le_total a1 a2 with r | r
  · refine ⟨_, j01.2 ⟨?_, r, ?_⟩⟩
    · by_contra c; exact p ⟨by linarith, by linarith⟩
    · by_contra c; exact q ⟨by linarith, by linarith⟩
  · refine ⟨_, j10.2 ⟨?_, r, ?_⟩⟩
    · by_contra c; exact p ⟨by linarith, by linarith⟩
    · by_contra c; exact q ⟨by linarith, by linarith⟩

/-- The JPM outcome is unique off ties. -/
theorem jpm_unique (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (t1 : a1 ≠ 0) (t2 : a2 ≠ 0) (t : a1 ≠ a2)
    (s1 : a1 ≠ d1 + d2) (s2 : a2 ≠ d1 + d2) : ∃! y, IsJPM a1 a2 d1 d2 y := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨y, hy⟩ := jpm_exists (a1 := a1) (a2 := a2) h1 h2
  refine ⟨y, hy, ?_⟩
  have c : ∀ u v : ℝ, u ≠ v → u ≤ v → v ≤ u → False := fun u v n p q => n (le_antisymm p q)
  intro z hz
  obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;>
    simp only [j00, j10, j01, j11] at hy hz <;>
    first
    | rfl
    | exact (c _ _ t (by linarith) (by linarith)).elim
    | exact (c _ _ t1 (by linarith) (by linarith)).elim
    | exact (c _ _ t2 (by linarith) (by linarith)).elim
    | exact (c _ _ s1 (by linarith) (by linarith)).elim
    | exact (c _ _ s2 (by linarith) (by linarith)).elim

/-- Every player earns a nonnegative payoff in every PSNE, so the joint payoff is nonnegative. -/
theorem psne_nonneg {y : Bool × Bool} (hy : IsPSNE (u1 a1 d1) (u2 a2 d2) y) :
    0 ≤ u1 a1 d1 y ∧ 0 ≤ u2 a2 d2 y ∧ 0 ≤ W a1 a2 d1 d2 y := by
  have p := hy.1 false; have q := hy.2 false
  simp only [u1, u2, pay, Bool.false_eq_true, ite_false] at p q
  have p' : 0 ≤ u1 a1 d1 y := by simpa [u1, pay] using p
  have q' : 0 ≤ u2 a2 d2 y := by simpa [u2, pay] using q
  exact ⟨p', q', add_nonneg p' q'⟩

/-- In the region of multiple equilibria the lowest and highest joint payoffs among the PSNE are
`min a1 a2` and `max a1 a2`. -/
theorem psne_joint_range (h1 : 0 < a1) (h1' : a1 < d1) (h2 : 0 < a2) (h2' : a2 < d2) :
    (∀ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y →
      min a1 a2 ≤ W a1 a2 d1 d2 y ∧ W a1 a2 d1 d2 y ≤ max a1 a2) ∧
    (∃ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y ∧ W a1 a2 d1 d2 y = min a1 a2) ∧
    (∃ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y ∧ W a1 a2 d1 d2 y = max a1 a2) := by
  obtain ⟨w00, w10, w01, w11⟩ := W_values (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2)
  have m := psne_multiple h1 h1' h2 h2'
  have e1 := (m (true, false)).2 (Or.inl rfl)
  have e2 := (m (false, true)).2 (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases (m y).1 hy with rfl | rfl
    · rw [w10]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    · rw [w01]; exact ⟨min_le_right _ _, le_max_right _ _⟩
  · rcases le_total a1 a2 with r | r
    · exact ⟨_, e1, by rw [w10, min_eq_left r]⟩
    · exact ⟨_, e2, by rw [w01, min_eq_right r]⟩
  · rcases le_total a1 a2 with r | r
    · exact ⟨_, e2, by rw [w01, max_eq_right r]⟩
    · exact ⟨_, e1, by rw [w10, max_eq_left r]⟩

/-- With no strategic interaction the JPM outcome is a PSNE, so the gain from JPM is zero. -/
theorem jpm_psne_of_zero {y : Bool × Bool} (hy : IsJPM a1 a2 0 0 y) : IsPSNE (u1 a1 0) (u2 a2 0) y := by
  simpa using jpm_isPSNE_pooled hy

/-- Percentage gain: it falls with the noncooperative joint payoff, so over `[lo, hi]` it ranges between
the two endpoints in the bounds on the percentage gain, and the lower one is nonnegative when `hi ≤ wc`. -/
theorem gain_bounds {wc lo hi x : ℝ} (hl : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (hc : hi ≤ wc) :
    0 ≤ (wc - hi) / hi ∧ (wc - hi) / hi ≤ (wc - x) / x ∧ (wc - x) / x ≤ (wc - lo) / lo := by
  have hx : 0 < x := by linarith
  have hh : 0 < hi := by linarith
  refine ⟨div_nonneg (by linarith) hh.le, ?_, ?_⟩
  · rw [div_le_div_iff₀ hh hx]; nlinarith
  · rw [div_le_div_iff₀ hx hl]; nlinarith

/-- Payoff from the best response to the rival's action. -/
def dev1 (a1 d1 : ℝ) (y : Bool × Bool) : ℝ := max (a1 - if y.2 then d1 else 0) 0
def dev2 (a2 d2 : ℝ) (y : Bool × Bool) : ℝ := max (a2 - if y.1 then d2 else 0) 0

/-- `dev1`, `dev2` are the largest payoffs attainable by a unilateral change of action. -/
theorem dev_isMax (y : Bool × Bool) :
    ((∀ z, u1 a1 d1 (z, y.2) ≤ dev1 a1 d1 y) ∧ ∃ z, u1 a1 d1 (z, y.2) = dev1 a1 d1 y) ∧
    ((∀ z, u2 a2 d2 (y.1, z) ≤ dev2 a2 d2 y) ∧ ∃ z, u2 a2 d2 (y.1, z) = dev2 a2 d2 y) := by
  have gen : ∀ (a d : ℝ) (r : Bool), (∀ z, pay a d z r ≤ max (a - if r then d else 0) 0) ∧
      ∃ z, pay a d z r = max (a - if r then d else 0) 0 := by
    intro a d r
    have hv : pay a d true r = a - if r then d else 0 := by cases r <;> simp [pay]
    have h0 : pay a d false r = 0 := by simp [pay]
    refine ⟨?_, ?_⟩
    · intro z; cases z
      · rw [h0]; exact le_max_right _ _
      · rw [hv]; exact le_max_left _ _
    · rcases le_total (a - if r then d else 0) 0 with h | h
      · exact ⟨false, by rw [h0, max_eq_right h]⟩
      · exact ⟨true, by rw [hv, max_eq_left h]⟩
  exact ⟨gen a1 d1 y.2, gen a2 d2 y.1⟩

/-- At a JPM outcome, the gain from deviating comes only from market division.
Ties included. Also, no player earns a negative payoff under JPM. -/
theorem dev_gain (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) {y : Bool × Bool} (hy : IsJPM a1 a2 d1 d2 y) :
    (dev1 a1 d1 y - u1 a1 d1 y = if y = (false, true) then max (a1 - d1) 0 else 0) ∧
    (dev2 a2 d2 y - u2 a2 d2 y = if y = (true, false) then max (a2 - d2) 0 else 0) ∧
    0 ≤ u1 a1 d1 y ∧ 0 ≤ u2 a2 d2 y := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp only [j00, j10, j01, j11] at hy <;>
    simp [dev1, dev2, u1, u2, pay]
  · obtain ⟨q1, q2⟩ := hy; first | exact ⟨q1, q2⟩ | skip
  · obtain ⟨q1, q2, q3⟩ := hy; exact ⟨by rw [max_eq_left q1, sub_self], q1⟩
  · obtain ⟨q1, q2, q3⟩ := hy; exact ⟨by rw [max_eq_left q1, sub_self], q1⟩
  · obtain ⟨q1, q2⟩ := hy; have k1 : 0 ≤ a1 - d1 := by linarith
    have k2 : 0 ≤ a2 - d2 := by linarith
    refine ⟨by rw [max_eq_left k1]; ring, by rw [max_eq_left k2]; ring, ?_, ?_⟩ <;> linarith

/-! ### Sustainability under reversion to a PSNE -/

/-- Present value, with discount rate `φ`, of `now` today and `later` in every later period. -/
noncomputable def pv (φ now later : ℝ) : ℝ := now + ∑' t : ℕ, φ ^ (t + 1) * later

theorem pv_eq {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) (now later : ℝ) :
    pv φ now later = now + φ * later / (1 - φ) := by
  unfold pv
  have : (fun t : ℕ => φ ^ (t + 1) * later) = fun t : ℕ => φ ^ t * (φ * later) := by
    funext t; ring
  rw [this, tsum_mul_right, tsum_geometric_of_lt_one h0.le h1]
  ring

/-- The incentive constraint, in the linear form of the paper. -/
theorem sustain_iff {φ uc dv ne : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    pv φ dv ne ≤ pv φ uc uc ↔ dv - uc ≤ φ * (dv - ne) := by
  have hp : 0 < 1 - φ := by linarith
  rw [pv_eq h0 h1, pv_eq h0 h1]
  have e1 : dv + φ * ne / (1 - φ) = (dv * (1 - φ) + φ * ne) / (1 - φ) := by field_simp
  have e2 : uc + φ * uc / (1 - φ) = (uc * (1 - φ) + φ * uc) / (1 - φ) := by field_simp
  rw [e1, e2, div_le_div_iff_of_pos_right hp]
  constructor <;> intro h <;> nlinarith

/-- Critical discount factor: a tempted player for whom the punishment is not attractive. -/
theorem crit_iff {φ uc dv ne : ℝ} (h0 : 0 < φ) (h1 : φ < 1) (ht : uc < dv) (hr : ne ≤ uc) :
    (pv φ dv ne ≤ pv φ uc uc ↔ (dv - uc) / (dv - ne) ≤ φ) ∧
    0 < (dv - uc) / (dv - ne) ∧ (dv - uc) / (dv - ne) ≤ 1 := by
  have hp : 0 < dv - ne := by linarith
  refine ⟨?_, div_pos (by linarith) hp, ?_⟩
  · rw [sustain_iff h0 h1, div_le_iff₀ hp]
  · rw [div_le_one hp]; linarith

/-- Second case: a tempted player for whom JPM is worse than the punishment never complies. -/
theorem crit_never {φ uc dv ne : ℝ} (h0 : 0 < φ) (h1 : φ < 1) (ht : uc < dv) (hr : uc < ne) :
    ¬ pv φ dv ne ≤ pv φ uc uc := by
  rw [sustain_iff h0 h1]
  intro h
  rcases le_total dv ne with q | q
  · nlinarith
  · nlinarith

/-- Not tempted and the punishment is not attractive: complies for every discount rate. -/
theorem crit_always {φ uc dv ne : ℝ} (h0 : 0 < φ) (h1 : φ < 1) (ht : dv ≤ uc) (hr : ne ≤ uc) :
    pv φ dv ne ≤ pv φ uc uc := by
  rw [sustain_iff h0 h1]
  nlinarith

/-- Pooled critical discount factor: it lies in `[0,1]`, and a lower punishment payoff lowers it. -/
theorem pooled_crit {uc dv ne ne' : ℝ} (ht : uc ≤ dv) (hr : ne ≤ uc) (hn : ne < dv) (hl : ne' ≤ ne) :
    0 ≤ (dv - uc) / (dv - ne) ∧ (dv - uc) / (dv - ne) ≤ 1 ∧
    (dv - uc) / (dv - ne') ≤ (dv - uc) / (dv - ne) := by
  have hp : 0 < dv - ne := by linarith
  refine ⟨div_nonneg (by linarith) hp.le, by rw [div_le_one hp]; linarith, ?_⟩
  exact div_le_div_of_nonneg_left (by linarith) hp (by linarith)

/-- Remark on transfers, first claim, player 1. If player 1 gains by deviating from JPM, JPM prescribes
`(0,1)` and `a1 > d1`; then player 1 enters in every PSNE, where it earns at least the gain from deviating,
which is more than its payoff of zero under JPM. -/
theorem tempted1 (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) {y : Bool × Bool} (hy : IsJPM a1 a2 d1 d2 y)
    (ht : u1 a1 d1 y < dev1 a1 d1 y) :
    y = (false, true) ∧ d1 < a1 ∧ u1 a1 d1 y = 0 ∧
    ∀ z, IsPSNE (u1 a1 d1) (u2 a2 d2) z → z.1 = true ∧ a1 - d1 ≤ u1 a1 d1 z ∧ u1 a1 d1 y < u1 a1 d1 z := by
  have g := (dev_gain h1 h2 hy).1
  by_cases c : y = (false, true)
  · rw [ite_eq_left c] at g
    have hd : d1 < a1 := by
      by_contra n
      rw [max_eq_right (by linarith)] at g; linarith
    have hz : u1 a1 d1 y = 0 := by rw [c]; simp [u1, pay]
    refine ⟨c, hd, hz, ?_⟩
    rintro ⟨z1, z2⟩ ⟨n1, -⟩
    have := n1 true
    cases z1 <;> cases z2 <;> simp [u1, pay] at this ⊢ <;>
      first
      | (exfalso; linarith)
      | (refine ⟨by linarith, ?_⟩; rw [c]; simp; linarith)
      | (rw [c]; simp; linarith)
  · rw [ite_eq_right c] at g; linarith

/-- The same for player 2. -/
theorem tempted2 (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) {y : Bool × Bool} (hy : IsJPM a1 a2 d1 d2 y)
    (ht : u2 a2 d2 y < dev2 a2 d2 y) :
    y = (true, false) ∧ d2 < a2 ∧ u2 a2 d2 y = 0 ∧
    ∀ z, IsPSNE (u1 a1 d1) (u2 a2 d2) z → z.2 = true ∧ a2 - d2 ≤ u2 a2 d2 z ∧ u2 a2 d2 y < u2 a2 d2 z := by
  have g := (dev_gain h1 h2 hy).2.1
  by_cases c : y = (true, false)
  · rw [ite_eq_left c] at g
    have hd : d2 < a2 := by
      by_contra n
      rw [max_eq_right (by linarith)] at g; linarith
    have hz : u2 a2 d2 y = 0 := by rw [c]; simp [u2, pay]
    refine ⟨c, hd, hz, ?_⟩
    rintro ⟨z1, z2⟩ ⟨-, n2⟩
    have := n2 true
    cases z1 <;> cases z2 <;> simp [u2, pay] at this ⊢ <;>
      first
      | (exfalso; linarith)
      | (refine ⟨by linarith, ?_⟩; rw [c]; simp; linarith)
      | (rw [c]; simp; linarith)
  · rw [ite_eq_right c] at g; linarith

/-- "Whatever the discount factor": no discount rate sustains JPM for a tempted player. -/
theorem tempted_never (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) {y z : Bool × Bool} (hy : IsJPM a1 a2 d1 d2 y)
    (hz : IsPSNE (u1 a1 d1) (u2 a2 d2) z) {φ : ℝ} (h0 : 0 < φ) (hφ : φ < 1) :
    (u1 a1 d1 y < dev1 a1 d1 y →
      ¬ pv φ (dev1 a1 d1 y) (u1 a1 d1 z) ≤ pv φ (u1 a1 d1 y) (u1 a1 d1 y)) ∧
    (u2 a2 d2 y < dev2 a2 d2 y →
      ¬ pv φ (dev2 a2 d2 y) (u2 a2 d2 z) ≤ pv φ (u2 a2 d2 y) (u2 a2 d2 y)) :=
  ⟨fun ht => crit_never h0 hφ ht ((tempted1 h1 h2 hy ht).2.2.2 z hz).2.2,
   fun ht => crit_never h0 hφ ht ((tempted2 h1 h2 hy ht).2.2.2 z hz).2.2⟩

/-- If no player is tempted, the JPM outcome is itself a PSNE. -/
theorem untempted_psne {y : Bool × Bool} (t1 : dev1 a1 d1 y ≤ u1 a1 d1 y)
    (t2 : dev2 a2 d2 y ≤ u2 a2 d2 y) : IsPSNE (u1 a1 d1) (u2 a2 d2) y :=
  ⟨fun z => ((dev_isMax (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2) y).1.1 z).trans t1,
   fun z => ((dev_isMax (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2) y).2.1 z).trans t2⟩

/-- If no player is tempted and player 1 prefers the punishment, JPM keeps player 1 out of a market in the
region of multiple equilibria and the punishment is the PSNE in which it enters. -/
theorem favored1 (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) {y z : Bool × Bool} (hy : IsJPM a1 a2 d1 d2 y)
    (t1 : dev1 a1 d1 y ≤ u1 a1 d1 y)
    (hz : IsPSNE (u1 a1 d1) (u2 a2 d2) z) (hf : u1 a1 d1 y < u1 a1 d1 z) :
    y = (false, true) ∧ z = (true, false) ∧ 0 < a1 ∧ a1 ≤ d1 ∧ 0 ≤ a2 ∧ a2 ≤ d2 := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := d1) (e2 := d2)
  obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;>
    simp only [j00, j10, j01, j11] at hy <;> simp only [p00, p10, p01, p11] at hz <;>
    simp [u1, pay, dev1] at hf t1 <;>
    first
    | (exfalso; linarith)
    | exact ⟨rfl, rfl, hf, by linarith, hy.1, hz.2⟩

/-- Such a player loses `d - a` today and gains `a` in every later period: it complies if and only if
`φ ≤ (d - a)/d`. -/
theorem favored_crit {a d φ : ℝ} (_ha : 0 ≤ a) (had : a < d) (hd : 0 < d) (h0 : 0 < φ) (h1 : φ < 1) :
    pv φ (a - d) a ≤ pv φ 0 0 ↔ φ ≤ (d - a) / d := by
  rw [sustain_iff h0 h1, le_div_iff₀ hd]
  constructor <;> intro h <;> linarith

/-! ### Transfers -/

/-- The excluded player, with payoff `a - d > 0` from entering, receives `T` in each period of compliance. -/
theorem excluded_complies {a d ne T φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    pv φ (a - d) ne ≤ pv φ T T ↔ (1 - φ) * (a - d) + φ * ne ≤ T := by
  rw [sustain_iff h0 h1]
  constructor <;> intro h <;> linarith

/-- The rival earns `b` as the only entrant and pays `T`; withholding the payment yields `b` today. -/
theorem rival_complies {b ne T φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    pv φ b ne ≤ pv φ (b - T) (b - T) ↔ T ≤ φ * (b - ne) := by
  rw [sustain_iff h0 h1]
  constructor <;> intro h <;> linarith

/-- Transfers: a transfer that makes both comply exists if and only if `φ ≥ φᵀ`. Here `g = a - d > 0` is
the gain from deviating, `jc` the joint payoff under JPM and `n1 + n2 ≤ jc` the one in the PSNE. -/
theorem transfer_iff {g jc n1 n2 φ : ℝ} (hg : 0 < g) (hn : 0 ≤ n1) (hj : n1 + n2 ≤ jc)
    (h0 : 0 < φ) (h1 : φ < 1) :
    ((∃ T, 0 ≤ T ∧ pv φ g n1 ≤ pv φ T T ∧ pv φ jc n2 ≤ pv φ (jc - T) (jc - T)) ↔
      g / (g + jc - (n1 + n2)) ≤ φ) ∧
    0 < g / (g + jc - (n1 + n2)) ∧ g / (g + jc - (n1 + n2)) ≤ 1 := by
  have hp : 0 < g + jc - (n1 + n2) := by linarith
  refine ⟨?_, div_pos hg hp, by rw [div_le_one hp]; linarith⟩
  have e := fun T => excluded_complies (a := g) (d := 0) (ne := n1) (T := T) h0 h1
  simp only [sub_zero] at e
  simp only [e, rival_complies h0 h1]
  rw [div_le_iff₀ hp]
  constructor
  · rintro ⟨T, -, p, q⟩; nlinarith
  · intro h
    refine ⟨(1 - φ) * g + φ * n1, ?_, le_rfl, by nlinarith⟩
    have : 0 ≤ (1 - φ) * g := mul_nonneg (by linarith) hg.le
    have : 0 ≤ φ * n1 := mul_nonneg h0.le hn
    linarith

/-- The two closed forms of `φᵀ` when JPM prescribes `(1,0)` and player 2 is tempted: they equal that cutoff
at the unique PSNE, `(1,1)` if `a1 > d1` and `(0,1)` if `0 ≤ a1 < d1`, and lie in `(0,1]`. -/
theorem phiT_forms (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (hy : IsJPM a1 a2 d1 d2 (true, false)) (ht : d2 < a2) :
    (d1 < a1 → (∀ z, IsPSNE (u1 a1 d1) (u2 a2 d2) z ↔ z = (true, true)) ∧
      (a2 - d2) / (a2 - d2 + W a1 a2 d1 d2 (true, false) - W a1 a2 d1 d2 (true, true)) = (a2 - d2) / d1 ∧
      0 < (a2 - d2) / d1 ∧ (a2 - d2) / d1 ≤ 1) ∧
    (a1 < d1 → (∀ z, IsPSNE (u1 a1 d1) (u2 a2 d2) z ↔ z = (false, true)) ∧
      (a2 - d2) / (a2 - d2 + W a1 a2 d1 d2 (true, false) - W a1 a2 d1 d2 (false, true))
        = (a2 - d2) / (a1 - d2) ∧
      0 < (a2 - d2) / (a1 - d2) ∧ (a2 - d2) / (a1 - d2) ≤ 1) := by
  obtain ⟨-, j10, -, -⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := d1) (e2 := d2)
  obtain ⟨w00, w10, w01, w11⟩ := W_values (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2)
  obtain ⟨q1, q2, q3⟩ := j10.1 hy
  constructor
  · intro c
    have hd : 0 < d1 := by linarith
    refine ⟨?_, ?_, div_pos (by linarith) hd, by rw [div_le_one hd]; linarith⟩
    · rintro ⟨z1, z2⟩
      cases z1 <;> cases z2
      · rw [p00]; simp; intro h; linarith
      · rw [p01]; simp; intro h; linarith
      · rw [p10]; simp; intro h; linarith
      · rw [p11]; simp; exact ⟨c.le, ht.le⟩
    · rw [w10, w11]; congr 1; ring
  · intro c
    have hd : 0 < a1 - d2 := by linarith
    refine ⟨?_, ?_, div_pos (by linarith) hd, by rw [div_le_one hd]; linarith⟩
    · rintro ⟨z1, z2⟩
      cases z1 <;> cases z2
      · rw [p00]; simp; intro h; linarith
      · rw [p01]; simp; exact ⟨c.le, by linarith⟩
      · rw [p10]; simp; intro h; linarith
      · rw [p11]; simp; intro h; linarith
    · rw [w10, w01]; congr 1; ring

/-! ### Remark on profit weights: Pareto efficiency and the correlated equilibrium -/

/-- Off ties, no other outcome gives both players at least their payoffs in a PSNE. -/
theorem psne_pareto (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (t1 : a1 ≠ 0) (t2 : a2 ≠ 0) (s1 : a1 ≠ d1) (s2 : a2 ≠ d2)
    {y z : Bool × Bool} (hy : IsPSNE (u1 a1 d1) (u2 a2 d2) y) (hz : z ≠ y) :
    ¬ (u1 a1 d1 y ≤ u1 a1 d1 z ∧ u2 a2 d2 y ≤ u2 a2 d2 z) := by
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := d1) (e2 := d2)
  have c : ∀ u v : ℝ, u ≠ v → u ≤ v → v ≤ u → False := fun u v n p q => n (le_antisymm p q)
  rintro ⟨g1, g2⟩
  obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;>
    simp only [p00, p10, p01, p11] at hy <;> simp [u1, u2, pay] at g1 g2 hz <;>
    first
    | exact c _ _ t1 (by linarith) (by linarith)
    | exact c _ _ t2 (by linarith) (by linarith)
    | exact c _ _ s1 (by linarith) (by linarith)
    | exact c _ _ s2 (by linarith) (by linarith)

/-- Correlated equilibrium: no player gains by changing its action after any recommendation. -/
def IsCorrEq (v1 v2 : Bool × Bool → ℝ) (m : Bool × Bool → ℝ) : Prop :=
  (∀ s z : Bool, ∑ r : Bool, m (s, r) * (v1 (z, r) - v1 (s, r)) ≤ 0) ∧
  (∀ s z : Bool, ∑ r : Bool, m (r, s) * (v2 (r, z) - v2 (r, s)) ≤ 0)

/-- Recommending `(0,0)`, `(1,0)`, `(0,1)` with probability 1/3 each is a correlated equilibrium, for
nonnegative payoffs from entering alone, if and only if `a_p ≤ d_p / 2` for both players. -/
theorem corr_third (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) :
    IsCorrEq (u1 a1 d1) (u2 a2 d2) (fun y => if y = (true, true) then 0 else 1 / 3) ↔
      a1 ≤ d1 / 2 ∧ a2 ≤ d2 / 2 := by
  simp only [IsCorrEq, Bool.forall_bool, Fintype.sum_bool, u1, u2, pay]
  norm_num
  constructor
  · rintro ⟨⟨p, -⟩, q, -⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨p, q⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end EntryGame
