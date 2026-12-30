import EntryGame.Game

/-! The regions of payoffs in the paper, and their relation to optimal joint play and equilibrium. -/

namespace EntryGame

/-- JPM regions, as listed in the paper. -/
def RJ : Bool × Bool → ℝ → ℝ → ℝ → ℝ → Prop
  | (false, false), a1, a2, _, _ => a1 ≤ 0 ∧ a2 ≤ 0
  | (true, true), a1, a2, d1, d2 => d1 + d2 < a1 ∧ d1 + d2 < a2
  | (true, false), a1, a2, d1, d2 => max 0 a2 < a1 ∧ a2 < d1 + d2
  | (false, true), a1, a2, d1, d2 => max 0 a1 < a2 ∧ a1 < d1 + d2

/-- Regions in which an outcome is the unique PSNE, as listed in the paper. -/
def RU : Bool × Bool → ℝ → ℝ → ℝ → ℝ → Prop
  | (false, false), a1, a2, _, _ => a1 < 0 ∧ a2 < 0
  | (true, true), a1, a2, d1, d2 => d1 < a1 ∧ d2 < a2
  | (true, false), a1, a2, d1, d2 => (0 < a1 ∧ a2 < 0) ∨ (d1 < a1 ∧ 0 ≤ a2 ∧ a2 < d2)
  | (false, true), a1, a2, d1, d2 => (0 < a2 ∧ a1 < 0) ∨ (d2 < a2 ∧ 0 ≤ a1 ∧ a1 < d1)

/-- Region of multiple equilibria. -/
def RM (a1 a2 d1 d2 : ℝ) : Prop := 0 ≤ a1 ∧ a1 < d1 ∧ 0 ≤ a2 ∧ a2 < d2

/-- No ties. -/
def NT (a1 a2 d1 d2 : ℝ) : Prop :=
  a1 ≠ 0 ∧ a2 ≠ 0 ∧ a1 ≠ a2 ∧ a1 ≠ d1 ∧ a2 ≠ d2 ∧ a1 ≠ d1 + d2 ∧ a2 ≠ d1 + d2

variable {a1 a2 d1 d2 : ℝ}

theorem jpm_region (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (n : NT a1 a2 d1 d2) (y : Bool × Bool) :
    IsJPM a1 a2 d1 d2 y ↔ RJ y a1 a2 d1 d2 := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := n
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp only [RJ, max_lt_iff]
  · exact j00
  · rw [j01]
    exact ⟨fun ⟨p, q, r⟩ => ⟨⟨lt_of_le_of_ne p n2.symm, lt_of_le_of_ne q n3⟩, lt_of_le_of_ne r n6⟩,
      fun ⟨⟨p, q⟩, r⟩ => ⟨p.le, q.le, r.le⟩⟩
  · rw [j10]
    exact ⟨fun ⟨p, q, r⟩ => ⟨⟨lt_of_le_of_ne p n1.symm, lt_of_le_of_ne q n3.symm⟩, lt_of_le_of_ne r n7⟩,
      fun ⟨⟨p, q⟩, r⟩ => ⟨p.le, q.le, r.le⟩⟩
  · rw [j11]
    exact ⟨fun ⟨p, q⟩ => ⟨lt_of_le_of_ne p n6.symm, lt_of_le_of_ne q n7.symm⟩, fun ⟨p, q⟩ => ⟨p.le, q.le⟩⟩

theorem psne_region (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (n : NT a1 a2 d1 d2) (y : Bool × Bool) :
    IsPSNE (u1 a1 d1) (u2 a2 d2) y ↔
      RU y a1 a2 d1 d2 ∨ (RM a1 a2 d1 d2 ∧ (y = (true, false) ∨ y = (false, true))) := by
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := d1) (e2 := d2)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := n
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp only [RU, RM]
  · rw [p00]; simp
    exact ⟨fun ⟨p, q⟩ => ⟨lt_of_le_of_ne p n1, lt_of_le_of_ne q n2⟩, fun ⟨p, q⟩ => ⟨p.le, q.le⟩⟩
  · rw [p01]; simp
    constructor
    · rintro ⟨p, q⟩
      have q' := lt_of_le_of_ne q n2.symm
      have p' := lt_of_le_of_ne p n4
      rcases lt_or_gt_of_ne n1 with s | s
      · left; left; exact ⟨q', s⟩
      · rcases lt_or_gt_of_ne n5 with r | r
        · right; exact ⟨s.le, p', q, r⟩
        · left; right; exact ⟨r, s.le, p'⟩
    · rintro ((⟨p, q⟩ | ⟨p, q, r⟩) | ⟨p, q, r, s⟩) <;> constructor <;> linarith
  · rw [p10]; simp
    constructor
    · rintro ⟨p, q⟩
      have p' := lt_of_le_of_ne p n1.symm
      have q' := lt_of_le_of_ne q n5
      rcases lt_or_gt_of_ne n2 with s | s
      · left; left; exact ⟨p', s⟩
      · rcases lt_or_gt_of_ne n4 with r | r
        · right; exact ⟨p, r, s.le, q'⟩
        · left; right; exact ⟨r, s.le, q'⟩
    · rintro ((⟨p, q⟩ | ⟨p, q, r⟩) | ⟨p, q, r, s⟩) <;> constructor <;> linarith
  · rw [p11]; simp
    exact ⟨fun ⟨p, q⟩ => ⟨lt_of_le_of_ne p n4.symm, lt_of_le_of_ne q n5.symm⟩, fun ⟨p, q⟩ => ⟨p.le, q.le⟩⟩

/-- The unique-equilibrium regions are disjoint from each other and from the region of multiplicity. -/
theorem ru_excl (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) {y z : Bool × Bool} (hy : RU y a1 a2 d1 d2) :
    (RU z a1 a2 d1 d2 → z = y) ∧ ¬ RM a1 a2 d1 d2 := by
  obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  refine ⟨fun hz => ?_, fun hm => ?_⟩
  · cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> simp only [RU] at hy hz <;>
      first
      | rfl
      | (exfalso
         first
         | linarith [hy.1, hy.2, hz.1, hz.2]
         | (rcases hy with hy | hy <;> linarith [hy.1, hy.2, hz.1, hz.2])
         | (rcases hy with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩ <;> linarith [hz.1, hz.2])
         | (rcases hz with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩ <;> linarith [hy.1, hy.2])
         | (rcases hy with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩ <;> rcases hz with ⟨s1, s2⟩ | ⟨s1, s2, s3⟩ <;> linarith))
  · obtain ⟨m1, m2, m3, m4⟩ := hm
    cases y1 <;> cases y2 <;> simp only [RU] at hy
    · linarith [hy.1]
    · rcases hy with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩ <;> linarith
    · rcases hy with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩ <;> linarith
    · linarith [hy.1]

end EntryGame
