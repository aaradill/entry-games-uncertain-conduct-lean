import EntryGame.Final
import EntryGame.MixedEq

/-! Mixed strategies: the sharp identified set, the one with a given `π`, and the one with selection
that does not depend on `n`. Behavioral and equilibrium selection are independent of `ε` given `(x,n)`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Filter
open scoped ENNReal
namespace EntryGame
variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- Distribution of the outcome under each of the three equilibria in the region of multiplicity:
`(1,0)`, `(0,1)`, and the mixed one, in which player 1 enters with probability `a₂/Δ₂` and player 2 with
probability `a₁/Δ₁` (the three equilibria found in `ne_multiple`). -/
noncomputable def sig (E : Env X N) (l : Fin 3) (y : Bool × Bool) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  ![if y = (true, false) then 1 else 0, if y = (false, true) then 1 else 0,
    (if y.1 then (E.t2 w.1.1 - w.2.2) / E.D2 w.1 else 1 - (E.t2 w.1.1 - w.2.2) / E.D2 w.1) *
    (if y.2 then (E.t1 w.1.1 - w.2.1) / E.D1 w.1 else 1 - (E.t1 w.1.1 - w.2.1) / E.D1 w.1)] l

theorem meas_sig (E : Env X N) (l y) : Measurable (sig E l y) := by
  fin_cases l
  · exact measurable_const
  · exact measurable_const
  · have b : Measurable fun w : (X × N) × (ℝ × ℝ) => (E.t2 w.1.1 - w.2.2) / E.D2 w.1 := E.ma2.div E.md2
    have a : Measurable fun w : (X × N) × (ℝ × ℝ) => (E.t1 w.1.1 - w.2.1) / E.D1 w.1 := E.ma1.div E.md1
    obtain ⟨y1, y2⟩ := y
    cases y1 <;> cases y2
    exacts [(measurable_const.sub b).mul (measurable_const.sub a), (measurable_const.sub b).mul a,
      b.mul (measurable_const.sub a), b.mul a]

theorem sig_sum (E : Env X N) (l w) : ∑ y, sig E l y w = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  fin_cases l
  · simp [sig]
  · simp [sig]
  · simp [sig]; ring

theorem sig_nonneg (E : Env X N) (l y) {w} (h : w ∈ E.ev RM) : 0 ≤ sig E l y w := by
  obtain ⟨q1, q2, q3, q4⟩ := id h
  have e1 : 0 < E.D1 w.1 := lt_of_le_of_lt q1 q2
  have e2 : 0 < E.D2 w.1 := lt_of_le_of_lt q3 q4
  fin_cases l
  · change 0 ≤ if y = (true, false) then (1 : ℝ) else 0; split_ifs <;> norm_num
  · change 0 ≤ if y = (false, true) then (1 : ℝ) else 0; split_ifs <;> norm_num
  · have k1 := div_nonneg q1 e1.le
    have k2 := div_nonneg q3 e2.le
    have k3 := (div_lt_one e1).2 q2
    have k4 := (div_lt_one e2).2 q4
    change 0 ≤ (if y.1 then _ else _) * (if y.2 then _ else _)
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith

theorem sig_le (E : Env X N) (l y) {w} (h : w ∈ E.ev RM) : sig E l y w ≤ 1 := by
  rw [← sig_sum E l w]
  exact Finset.single_le_sum (fun i _ => sig_nonneg E l i h) (Finset.mem_univ y)

/-- Selection mechanisms with mixed strategies: `pi` is the probability of JPM and `om l` that of equilibrium
`l` given Nash play; both depend on `(x,n)` only. `r l` is the distribution of the outcome when equilibrium `l`
is selected: the one above in the region of multiplicity, and a PSNE outside it. -/
structure MMech (E : Env X N) where
  pi : X × N → ℝ
  om : Fin 3 → X × N → ℝ
  rC : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ
  r : Fin 3 → Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ
  mpi : Measurable pi
  pi0 : ∀ z, 0 ≤ pi z
  pi1 : ∀ z, pi z ≤ 1
  mom : ∀ l, Measurable (om l)
  om0 : ∀ l z, 0 ≤ om l z
  om1 : ∀ z, ∑ l, om l z = 1
  mC : ∀ y, Measurable (rC y)
  C0 : ∀ y w, 0 ≤ rC y w
  C1 : ∀ w, ∑ y, rC y w = 1
  Cs : ∀ y w, w ∉ E.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y) → rC y w = 0
  mr : ∀ l y, Measurable (r l y)
  r0 : ∀ l y w, 0 ≤ r l y w
  r1 : ∀ l w, ∑ y, r l y w = 1
  rM : ∀ l y w, w ∈ E.ev RM → r l y w = sig E l y w
  rU : ∀ l y w, w ∉ E.ev RM → w ∉ E.ev (fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) y) → r l y w = 0

/-- Probability of `y` given `(x,n)`. -/
noncomputable def MMech.cond {E : Env X N} (m : MMech E) (F : Measure (ℝ × ℝ)) (y : Bool × Bool)
    (z : X × N) : ℝ := ∫ e, (m.pi z * m.rC y (z, e) + (1 - m.pi z) * ∑ l, m.om l z * m.r l y (z, e)) ∂F
noncomputable def MMech.gen {E : Env X N} (m : MMech E) (F : Measure (ℝ × ℝ)) (κ : Measure N)
    (y : Bool × Bool) (x : X) : ℝ := ∫ n, m.cond F y (x, n) ∂κ

/-- The prediction of Nash play when equilibrium `l` is selected. -/
noncomputable def pM (E : Env X N) (F : Measure (ℝ × ℝ)) (l : Fin 3) (y : Bool × Bool) (z : X × N) : ℝ :=
  E.pr F (RU y) z + ∫ e, (E.ev RM).indicator (sig E l y) (z, e) ∂F

section
variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

theorem is_bdd (l y) (w : (X × N) × (ℝ × ℝ)) : 0 ≤ (E.ev RM).indicator (sig E l y) w ∧
    (E.ev RM).indicator (sig E l y) w ≤ 1 := by
  by_cases h : w ∈ E.ev RM
  · rw [Set.indicator_of_mem h]; exact ⟨sig_nonneg E l y h, sig_le E l y h⟩
  · rw [Set.indicator_of_notMem h]; norm_num

theorem is_int (l y) (z : X × N) : Integrable (fun e => (E.ev RM).indicator (sig E l y) (z, e)) F :=
  integrable_of_bdd (((meas_sig E l y).indicator E.meas_RM).comp measurable_prodMk_left) 1 fun e => by
    change |(E.ev RM).indicator (sig E l y) (z, e)| ≤ 1
    rw [abs_of_nonneg (is_bdd l y _).1]; exact (is_bdd l y _).2

theorem meas_pM (l y) : Measurable (pM E F l y) :=
  (E.meas_pr (E.meas_RU y)).add
    ((meas_sig E l y).indicator E.meas_RM).stronglyMeasurable.integral_prod_right'.measurable

theorem pM_bdd (l y z) : |pM E F l y z| ≤ 2 := by
  have a := E.pr_nonneg F (RU y) z; have b := pr_le_one (E := E) (F := F) (R := RU y) z
  have c : 0 ≤ ∫ e, (E.ev RM).indicator (sig E l y) (z, e) ∂F := integral_nonneg fun e => (is_bdd l y _).1
  have d : ∫ e, (E.ev RM).indicator (sig E l y) (z, e) ∂F ≤ 1 := by
    have := integral_mono (is_int (E := E) (F := F) l y z) (integrable_const (1 : ℝ)) fun e => (is_bdd (E := E) l y (z, e)).2
    simpa using this
  unfold pM; rw [abs_of_nonneg (by linarith)]; linarith

/-- The first two vertices are the two PSNE configurations of the pure-strategy model. -/
theorem pM_pure (y z) : pM E F 0 y z = pN1 E F y z ∧ pM E F 1 y z = pN2 E F y z := by
  have k : ∀ y0 : Bool × Bool, ∫ e, (E.ev RM).indicator (fun _ => if y = y0 then (1 : ℝ) else 0) (z, e) ∂F
      = if y = y0 then E.pr F RM z else 0 := by
    intro y0
    split_ifs
    · exact int_ind E.meas_RM z
    · simp
  exact ⟨by rw [pM, pN1, ← k]; rfl, by rw [pM, pN2, ← k]; rfl⟩

theorem MMech.C_le (m : MMech E) (y w) : m.rC y w ≤ 1 := by
  rw [← m.C1 w]; exact Finset.single_le_sum (fun i _ => m.C0 i w) (Finset.mem_univ y)
theorem MMech.r_le (m : MMech E) (l y w) : m.r l y w ≤ 1 := by
  rw [← m.r1 l w]; exact Finset.single_le_sum (fun i _ => m.r0 l i w) (Finset.mem_univ y)

theorem MMech.int_rC (hF : NoTies F) (m : MMech E) (y : Bool × Bool) (z : X × N) :
    ∫ e, m.rC y (z, e) ∂F = pC E F y z := by
  rw [pC, Env.pr, ← int_ind (E.meas_RJ y)]
  refine integral_congr_ae ?_
  filter_upwards [E.nt_ae hF z] with e n
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := id n
  obtain ⟨y0, hy0, hu⟩ := jpm_unique (E.h1 z) (E.h2 z) n1 n2 n3 n6 n7
  rw [sum_supp_one (m.C1 (z, e)) (y0 := y0) fun y' h => m.Cs y' (z, e) fun h' => h (hu y' h')]
  have i := jpm_region (E.h1 z) (E.h2 z) n y
  by_cases h : y = y0
  · have : (z, e) ∈ E.ev (RJ y) := i.1 (h ▸ hy0)
    simp [h ▸ this, h]
  · have : (z, e) ∉ E.ev (RJ y) := fun h' => h (hu y (i.2 h'))
    simp [this, h]

theorem MMech.int_r (hF : NoTies F) (m : MMech E) (l) (y : Bool × Bool) (z : X × N) :
    ∫ e, m.r l y (z, e) ∂F = pM E F l y z := by
  have ptw : ∀ᵐ e ∂F, m.r l y (z, e) = (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e) +
      (E.ev RM).indicator (sig E l y) (z, e) := by
    filter_upwards [E.nt_ae hF z] with e n
    have reg := psne_region (E.h1 z) (E.h2 z) n
    by_cases hM : (z, e) ∈ E.ev RM
    · have hU : (z, e) ∉ E.ev (RU y) := fun h => (ru_excl (z := y) (E.h1 z) (E.h2 z) h).2 hM
      rw [Set.indicator_of_notMem hU, zero_add, Set.indicator_of_mem hM, m.rM l y _ hM]
    · rw [Set.indicator_of_notMem hM, add_zero]
      obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := n
      obtain ⟨y0, hy0, hu⟩ := psne_unique (E.h1 z) (E.h2 z) n1 n2 n4 n5
        fun h => hM ⟨h.1.le, h.2.1, h.2.2.1.le, h.2.2.2⟩
      rw [sum_supp_one (m.r1 l (z, e)) (y0 := y0) fun y' h => m.rU l y' (z, e) hM fun h' => h (hu y' h')]
      have i : (z, e) ∈ E.ev (RU y) ↔ y = y0 :=
        ⟨fun h => hu y ((reg y).2 (Or.inl h)), fun h => by
          subst h; exact ((reg _).1 hy0).resolve_right fun h => hM h.1⟩
      by_cases h : y = y0
      · rw [Set.indicator_of_mem (i.2 h), ite_eq_left h]
      · rw [Set.indicator_of_notMem (fun h' => h (i.1 h')), ite_eq_right h]
  have iU : Integrable (fun e => (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e)) F :=
    integrable_of_bdd ((measurable_const.indicator (E.meas_RU y)).comp measurable_prodMk_left) 1 fun e => by
      simp only [Set.indicator]; split_ifs <;> simp
  rw [integral_congr_ae ptw, integral_add iU (is_int l y z), int_ind (E.meas_RU y)]; rfl

theorem MMech.cond_eq (hF : NoTies F) (m : MMech E) (y : Bool × Bool) (z : X × N) :
    m.cond F y z = m.pi z * pC E F y z + (1 - m.pi z) * ∑ l, m.om l z * pM E F l y z := by
  have iC : Integrable (fun e => m.rC y (z, e)) F :=
    integrable_of_bdd ((m.mC y).comp measurable_prodMk_left) 1 fun e => by
      change |m.rC y (z, e)| ≤ 1
      rw [abs_of_nonneg (m.C0 _ _)]; exact m.C_le _ _
  have ir : ∀ l, Integrable (fun e => m.om l z * m.r l y (z, e)) F := fun l =>
    (integrable_of_bdd ((m.mr l y).comp measurable_prodMk_left) 1 fun e => by
      change |m.r l y (z, e)| ≤ 1
      rw [abs_of_nonneg (m.r0 _ _ _)]; exact m.r_le _ _ _).const_mul _
  unfold MMech.cond
  rw [integral_add (iC.const_mul _) ((integrable_finsetSum _ fun l _ => ir l).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun l _ => ir l, m.int_rC hF]
  simp only [integral_const_mul, m.int_r hF]

/-- Every pair of measurable weights is generated. -/
theorem exists_mmech (hF : NoTies F) (pi : X × N → ℝ) (om : Fin 3 → X × N → ℝ) (mp : Measurable pi)
    (mo : ∀ l, Measurable (om l)) (p0 : ∀ z, 0 ≤ pi z) (p1 : ∀ z, pi z ≤ 1) (o0 : ∀ l z, 0 ≤ om l z)
    (o1 : ∀ z, ∑ l, om l z = 1) : ∃ m : MMech E, m.pi = pi ∧ m.om = om := by
  classical
  obtain ⟨sC, c1, c2, c3, c4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y) E.meas_jpm
    (fun w => jpm_exists (E.h1 w.1) (E.h2 w.1))
  obtain ⟨sN, n1, n2, n3, n4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => E.ev fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) y) E.meas_psne
    (fun w => psne_exists (E.h1 w.1) (E.h2 w.1))
  exact ⟨{ pi := pi, om := om, rC := sC
           r := fun l y => (E.ev RM).piecewise (sig E l y) (sN y)
           mpi := mp, pi0 := p0, pi1 := p1, mom := mo, om0 := o0, om1 := o1
           mC := c1, C0 := c2, C1 := c3, Cs := c4
           mr := fun l y => (meas_sig E l y).piecewise E.meas_RM (n1 y)
           r0 := fun l y w => by
             by_cases h : w ∈ E.ev RM
             · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact sig_nonneg E l y h
             · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact n2 y w
           r1 := fun l w => by
             by_cases h : w ∈ E.ev RM
             · simp only [Set.piecewise_eq_of_mem _ _ _ h]; exact sig_sum E l w
             · simp only [Set.piecewise_eq_of_notMem _ _ _ h]; exact n3 w
           rM := fun l y w h => Set.piecewise_eq_of_mem _ _ _ h
           rU := fun l y w h h' => by rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact n4 y w h' }, rfl, rfl⟩

/-- `u'p` with all four outcomes. -/
def dot4 (u p : Bool × Bool → ℝ) : ℝ := ∑ y, u y * p y

theorem max4_greatest (a : Fin 4 → ℝ) : IsGreatest {v | ∃ k, v = a k} (max (a 0) (max (a 1) (max (a 2) (a 3)))) := by
  constructor
  · rcases max_choice (a 0) (max (a 1) (max (a 2) (a 3))) with h | h
    · exact ⟨0, h⟩
    · rcases max_choice (a 1) (max (a 2) (a 3)) with h' | h'
      · exact ⟨1, h.trans h'⟩
      · rcases max_choice (a 2) (a 3) with h'' | h''
        exacts [⟨2, (h.trans h').trans h''⟩, ⟨3, (h.trans h').trans h''⟩]
  · rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem max3_greatest (a : Fin 3 → ℝ) : IsGreatest {v | ∃ k, v = a k} (max (a 0) (max (a 1) (a 2))) := by
  constructor
  · rcases max_choice (a 0) (max (a 1) (a 2)) with h | h
    · exact ⟨0, h⟩
    · rcases max_choice (a 1) (a 2) with h' | h'
      exacts [⟨1, h.trans h'⟩, ⟨2, h.trans h'⟩]
  · rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

/-- **The sharp identified set with mixed strategies.** -/
theorem mixed_sharp_set (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ m : MMech E, ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) ↔
      ∀ᵐ x ∂μ, ∀ u, dot4 u (fun y => Q y x) ≤ ∫ n, max (dot4 u fun y => pC E F y (x, n))
        (max (dot4 u fun y => pM E F 0 y (x, n)) (max (dot4 u fun y => pM E F 1 y (x, n))
          (dot4 u fun y => pM E F 2 y (x, n)))) ∂κ := by
  classical
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  let p : Fin 4 → Bool × Bool → X × N → ℝ := fun k j => ![pC E F j, pM E F 0 j, pM E F 1 j, pM E F 2 j] k
  have core := selection_core (μ := μ) (κ := κ) p
    (fun k j => by fin_cases k; exacts [meas_pC E F _, meas_pM _ _, meas_pM _ _, meas_pM _ _]) (B := 2)
    (fun k j z => by fin_cases k; exacts [pC_bdd _ z, pM_bdd _ _ z, pM_bdd _ _ z, pM_bdd _ _ z])
    (fun _ => Set.univ) (fun _ => MeasurableSet.univ) (fun _ => ⟨0, trivial⟩) Q mQ (B' := 1)
    (fun j x => by rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _)
    (fun u z => max (dot4 u fun y => pC E F y z) (max (dot4 u fun y => pM E F 0 y z)
      (max (dot4 u fun y => pM E F 1 y z) (dot4 u fun y => pM E F 2 y z))))
    (fun u z => by
      have e : {v | ∃ k, z ∈ (Set.univ : Set (X × N)) ∧ v = ∑ j, u j * p k j z}
          = {v | ∃ k, v = ∑ j, u j * p k j z} := by ext v; simp
      rw [e]; exact max4_greatest fun k => ∑ j, u j * p k j z)
  refine Iff.trans ?_ core
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun k => ![m.pi, fun z => (1 - m.pi z) * m.om 0 z, fun z => (1 - m.pi z) * m.om 1 z,
      fun z => (1 - m.pi z) * m.om 2 z] k, ⟨fun k => ?_, fun k z => ?_, fun z => ?_, fun k z h => absurd trivial h⟩, ?_⟩
    · have q := fun l => (measurable_const.sub m.mpi : Measurable fun z => 1 - m.pi z).mul (m.mom l)
      fin_cases k; exacts [m.mpi, q 0, q 1, q 2]
    · have q := fun l => mul_nonneg (by linarith [m.pi1 z] : 0 ≤ 1 - m.pi z) (m.om0 l z)
      fin_cases k; exacts [m.pi0 z, q 0, q 1, q 2]
    · have := m.om1 z
      rw [Fin.sum_univ_three] at this
      rw [Fin.sum_univ_four]
      change m.pi z + (1 - m.pi z) * m.om 0 z + (1 - m.pi z) * m.om 1 z + (1 - m.pi z) * m.om 2 z = 1
      linear_combination (1 - m.pi z) * this
    · filter_upwards [hm] with x hx j
      rw [hx, MMech.gen]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      simp only [m.cond_eq hF, Fin.sum_univ_four, Fin.sum_univ_three]
      change _ = m.pi (x, n) * pC E F j (x, n) + (1 - m.pi (x, n)) * m.om 0 (x, n) * pM E F 0 j (x, n)
        + (1 - m.pi (x, n)) * m.om 1 (x, n) * pM E F 1 j (x, n)
        + (1 - m.pi (x, n)) * m.om 2 (x, n) * pM E F 2 j (x, n)
      ring
  · rintro ⟨w, hw, hwe⟩
    have s4 : ∀ z, w 0 z + w 1 z + w 2 z + w 3 z = 1 := fun z => by
      have := hw.sum_one z; rwa [Fin.sum_univ_four] at this
    have hn := hw.nonneg
    let A : Set (X × N) := {z | 0 < 1 - w 0 z}
    have mA : MeasurableSet A := measurableSet_lt measurable_const (measurable_const.sub (hw.meas 0))
    let om : Fin 3 → X × N → ℝ := fun l => A.piecewise (fun z => w l.succ z / (1 - w 0 z)) fun _ => 1 / 3
    have oz : ∀ l z, (1 - w 0 z) * om l z = w l.succ z := by
      intro l z
      by_cases h : z ∈ A
      · simp only [om, Set.piecewise_eq_of_mem _ _ _ h]; exact mul_div_cancel₀ _ (ne_of_gt h)
      · have h' : 1 - w 0 z ≤ 0 := not_lt.1 h
        have := s4 z; have := hn 1 z; have := hn 2 z; have := hn 3 z; have := hw.le_one 0 z
        have e : 1 - w 0 z = 0 := by linarith
        rw [e, zero_mul]
        fin_cases l
        · change 0 = w 1 z; linarith
        · change 0 = w 2 z; linarith
        · change 0 = w 3 z; linarith
    obtain ⟨m, hmp, hmo⟩ := exists_mmech (E := E) hF (w 0) om (hw.meas 0)
      (fun l => ((hw.meas _).div (measurable_const.sub (hw.meas 0))).piecewise mA measurable_const)
      (hw.nonneg 0) (hw.le_one 0)
      (fun l z => by
        by_cases h : z ∈ A
        · simp only [om, Set.piecewise_eq_of_mem _ _ _ h]; exact div_nonneg (hn _ _) (le_of_lt h)
        · simp only [om, Set.piecewise_eq_of_notMem _ _ _ h]; norm_num)
      (fun z => by
        by_cases h : z ∈ A
        · simp only [om, Set.piecewise_eq_of_mem _ _ _ h, ← Finset.sum_div]
          rw [div_eq_one_iff_eq (ne_of_gt h), Fin.sum_univ_three]
          change w 1 z + w 2 z + w 3 z = _
          linarith [s4 z]
        · simp only [om, Set.piecewise_eq_of_notMem _ _ _ h]; simp)
    refine ⟨m, ?_⟩
    filter_upwards [hwe] with x hx y
    rw [hx y, MMech.gen]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    simp only [m.cond_eq hF, Fin.sum_univ_four, Fin.sum_univ_three, hmp, hmo]
    change w 0 (x, n) * pC E F y (x, n) + w 1 (x, n) * pM E F 0 y (x, n) + w 2 (x, n) * pM E F 1 y (x, n)
      + w 3 (x, n) * pM E F 2 y (x, n) = _
    have e0 : (1 - w 0 (x, n)) * om 0 (x, n) = w 1 (x, n) := oz 0 _
    have e1 : (1 - w 0 (x, n)) * om 1 (x, n) = w 2 (x, n) := oz 1 _
    have e2 : (1 - w 0 (x, n)) * om 2 (x, n) = w 3 (x, n) := oz 2 _
    rw [← e0, ← e1, ← e2]; ring

/-- **Mixed strategies with a given `π`**: `pi` is a given function of `(x,n)`. -/
theorem mixed_param_set (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) (pi : X × N → ℝ) (mp : Measurable pi)
    (p0 : ∀ z, 0 ≤ pi z) (p1 : ∀ z, pi z ≤ 1) :
    (∃ m : MMech E, m.pi = pi ∧ ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) ↔
      ∀ᵐ x ∂μ, ∀ u, dot4 u (fun y => Q y x) ≤ ∫ n, (pi (x, n) * (dot4 u fun y => pC E F y (x, n)) +
        (1 - pi (x, n)) * max (dot4 u fun y => pM E F 0 y (x, n)) (max (dot4 u fun y => pM E F 1 y (x, n))
          (dot4 u fun y => pM E F 2 y (x, n)))) ∂κ := by
  classical
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  let p : Fin 3 → Bool × Bool → X × N → ℝ := fun k j z => pi z * pC E F j z + (1 - pi z) * pM E F k j z
  have split : ∀ (u : Bool × Bool → ℝ) k z, ∑ j, u j * p k j z =
      pi z * (dot4 u fun y => pC E F y z) + (1 - pi z) * (dot4 u fun y => pM E F k y z) := by
    intro u k z
    simp only [p, dot4, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have core := selection_core (μ := μ) (κ := κ) p
    (fun k j => (mp.mul (meas_pC E F j)).add ((measurable_const.sub mp).mul (meas_pM k j))) (B := 2)
    (fun k j z => by
      have a := abs_le.1 (pC_bdd (E := E) (F := F) j z); have b := abs_le.1 (pM_bdd (E := E) (F := F) k j z)
      have c := p0 z; have d := p1 z
      rw [abs_le]; constructor <;> simp only [p] <;> nlinarith)
    (fun _ => Set.univ) (fun _ => MeasurableSet.univ) (fun _ => ⟨0, trivial⟩) Q mQ (B' := 1)
    (fun j x => by rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _)
    (fun u z => pi z * (dot4 u fun y => pC E F y z) + (1 - pi z) * max (dot4 u fun y => pM E F 0 y z)
      (max (dot4 u fun y => pM E F 1 y z) (dot4 u fun y => pM E F 2 y z)))
    (fun u z => by
      obtain ⟨⟨k, hk⟩, hm⟩ := max3_greatest fun k => dot4 u fun y => pM E F k y z
      constructor
      · exact ⟨k, trivial, by rw [split]; rw [show max _ _ = _ from hk]⟩
      · rintro _ ⟨k, -, rfl⟩
        rw [split]
        have : (1 - pi z) * (dot4 u fun y => pM E F k y z) ≤ (1 - pi z) * max (dot4 u fun y => pM E F 0 y z)
            (max (dot4 u fun y => pM E F 1 y z) (dot4 u fun y => pM E F 2 y z)) :=
          mul_le_mul_of_nonneg_left (hm ⟨k, rfl⟩) (sub_nonneg.2 (p1 z))
        linarith)
  refine Iff.trans ?_ core
  constructor
  · rintro ⟨m, rfl, hm⟩
    refine ⟨m.om, ⟨m.mom, m.om0, m.om1, fun k z h => absurd trivial h⟩, ?_⟩
    filter_upwards [hm] with x hx j
    rw [hx, MMech.gen]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    simp only [m.cond_eq hF, p, Fin.sum_univ_three]
    have := m.om1 (x, n); rw [Fin.sum_univ_three] at this
    linear_combination (-(m.pi (x, n) * pC E F j (x, n))) * this
  · rintro ⟨w, hw, hwe⟩
    obtain ⟨m, hmp, hmo⟩ := exists_mmech (E := E) hF pi w mp hw.meas p0 p1 hw.nonneg hw.sum_one
    refine ⟨m, hmp, ?_⟩
    filter_upwards [hwe] with x hx y
    rw [hx y, MMech.gen]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    simp only [m.cond_eq hF, p, Fin.sum_univ_three, hmp, hmo]
    have := hw.sum_one (x, n); rw [Fin.sum_univ_three] at this
    linear_combination (pi (x, n) * pC E F y (x, n)) * this

/-- The four integrated predictions. -/
noncomputable def pbar (E : Env X N) (F : Measure (ℝ × ℝ)) (κ : Measure N) (k : Fin 4) (y : Bool × Bool)
    (x : X) : ℝ := ∫ n, ![pC E F y, pM E F 0 y, pM E F 1 y, pM E F 2 y] k (x, n) ∂κ

/-- **Mixed strategies, selection that does not depend on `n`.** The distribution must lie, for
almost every `x`, in the convex hull of the four integrated predictions, and this is sufficient. -/
theorem mixed_no_nu (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ m : MMech E, (∀ x n n', m.pi (x, n) = m.pi (x, n') ∧ ∀ l, m.om l (x, n) = m.om l (x, n')) ∧
      ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) ↔
      ∀ᵐ x ∂μ, ∃ c : Fin 4 → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k = 1 ∧ ∀ y, Q y x = ∑ k, c k * pbar E F κ k y x := by
  classical
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  have mv : ∀ k y, Measurable (![pC E F y, pM E F 0 y, pM E F 1 y, pM E F 2 y] k) := fun k y => by
    fin_cases k; exacts [meas_pC E F _, meas_pM _ _, meas_pM _ _, meas_pM _ _]
  have bv : ∀ k y z, |![pC E F y, pM E F 0 y, pM E F 1 y, pM E F 2 y] k z| ≤ 2 := fun k y z => by
    fin_cases k; exacts [pC_bdd _ z, pM_bdd _ _ z, pM_bdd _ _ z, pM_bdd _ _ z]
  have iv : ∀ k y x, Integrable (fun n => ![pC E F y, pM E F 0 y, pM E F 1 y, pM E F 2 y] k (x, n)) κ :=
    fun k y x => integrable_of_bdd ((mv k y).comp measurable_prodMk_left) 2 fun n => bv k y _
  have mpb : ∀ k y, Measurable (pbar E F κ k y) := fun k y =>
    (mv k y).stronglyMeasurable.integral_prod_right'.measurable
  have bpb : ∀ k y x, |pbar E F κ k y x| ≤ 2 := fun k y x => by
    have := norm_integral_le_of_norm_le_const (μ := κ) (C := 2)
      (Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact bv k y (x, n))
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
    exact this
  constructor
  · rintro ⟨m, hc, hm⟩
    obtain ⟨n0⟩ : Nonempty N := by
      by_contra h; rw [not_nonempty_iff] at h
      have : κ = 0 := Measure.eq_zero_of_isEmpty κ
      exact IsProbabilityMeasure.ne_zero κ this
    filter_upwards [hm] with x hx
    let a := m.pi (x, n0)
    let b := fun l => m.om l (x, n0)
    have a0 : 0 ≤ 1 - a := by linarith [m.pi1 (x, n0)]
    have bs : b 0 + b 1 + b 2 = 1 := by have := m.om1 (x, n0); rwa [Fin.sum_univ_three] at this
    refine ⟨![a, (1 - a) * b 0, (1 - a) * b 1, (1 - a) * b 2], fun k => ?_, ?_, fun y => ?_⟩
    · fin_cases k
      exacts [m.pi0 _, mul_nonneg a0 (m.om0 _ _), mul_nonneg a0 (m.om0 _ _), mul_nonneg a0 (m.om0 _ _)]
    · rw [Fin.sum_univ_four]
      change a + (1 - a) * b 0 + (1 - a) * b 1 + (1 - a) * b 2 = 1
      linear_combination (1 - a) * bs
    · rw [hx, MMech.gen]
      have e : ∀ k (c : ℝ), c * pbar E F κ k y x =
          ∫ n, c * ![pC E F y, pM E F 0 y, pM E F 1 y, pM E F 2 y] k (x, n) ∂κ := fun k c =>
        (integral_const_mul _ _).symm
      simp only [e]
      rw [← integral_finsetSum _ fun k _ => (iv k y x).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      simp only [m.cond_eq hF, Fin.sum_univ_four, Fin.sum_univ_three, (hc x n n0).1, (hc x n n0).2]
      change _ = a * pC E F y (x, n) + (1 - a) * b 0 * pM E F 0 y (x, n) + (1 - a) * b 1 * pM E F 1 y (x, n)
        + (1 - a) * b 2 * pM E F 2 y (x, n)
      simp only [a, b]; ring
  · intro h
    -- measurable weights in `x`, from the general result with a one-point latent variable
    have core := selection_core (μ := μ) (κ := (Measure.dirac () : Measure Unit))
      (fun k y (z : X × Unit) => pbar E F κ k y z.1) (fun k y => (mpb k y).comp measurable_fst) (B := 2)
      (fun k y z => bpb k y z.1) (fun _ => Set.univ) (fun _ => MeasurableSet.univ) (fun _ => ⟨0, trivial⟩)
      Q mQ (B' := 1) (fun j x => by rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _)
      (fun u z => max (∑ j, u j * pbar E F κ 0 j z.1) (max (∑ j, u j * pbar E F κ 1 j z.1)
        (max (∑ j, u j * pbar E F κ 2 j z.1) (∑ j, u j * pbar E F κ 3 j z.1))))
      (fun u z => by
        have := max4_greatest fun k => ∑ j, u j * pbar E F κ k j z.1
        simpa using this)
    obtain ⟨w, hw, hwe⟩ := core.2 (by
      filter_upwards [h] with x hx u
      obtain ⟨c, c0, c1, hc⟩ := hx
      rw [integral_dirac]
      obtain ⟨-, hm⟩ := max4_greatest fun k => ∑ j, u j * pbar E F κ k j x
      calc ∑ j, u j * Q j x = ∑ k, c k * ∑ j, u j * pbar E F κ k j x := by
            simp only [hc, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ k, c k * _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hm ⟨k, rfl⟩) (c0 k)
        _ = _ := by rw [← Finset.sum_mul, c1, one_mul])
    have sec : Measurable fun x : X => (x, ()) := measurable_id.prodMk measurable_const
    let v : Fin 4 → X → ℝ := fun k x => w k (x, ())
    have mv' : ∀ k, Measurable (v k) := fun k => (hw.meas k).comp sec
    have v0 : ∀ k x, 0 ≤ v k x := fun k x => hw.nonneg k _
    have s4 : ∀ x, v 0 x + v 1 x + v 2 x + v 3 x = 1 := fun x => by
      have := hw.sum_one (x, ()); rwa [Fin.sum_univ_four] at this
    let A : Set X := {x | 0 < 1 - v 0 x}
    have mA : MeasurableSet A := measurableSet_lt measurable_const (measurable_const.sub (mv' 0))
    let om : Fin 3 → X → ℝ := fun l => A.piecewise (fun z => v l.succ z / (1 - v 0 z)) fun _ => 1 / 3
    have oz : ∀ l z, (1 - v 0 z) * om l z = v l.succ z := by
      intro l z
      by_cases h : z ∈ A
      · simp only [om, Set.piecewise_eq_of_mem _ _ _ h]; exact mul_div_cancel₀ _ (ne_of_gt h)
      · have h' : 1 - v 0 z ≤ 0 := not_lt.1 h
        have := s4 z; have := v0 1 z; have := v0 2 z; have := v0 3 z
        have e : 1 - v 0 z = 0 := by linarith
        rw [e, zero_mul]
        fin_cases l
        · change 0 = v 1 z; linarith
        · change 0 = v 2 z; linarith
        · change 0 = v 3 z; linarith
    obtain ⟨m, hmp, hmo⟩ := exists_mmech (E := E) hF (fun z => v 0 z.1) (fun l z => om l z.1)
      ((mv' 0).comp measurable_fst)
      (fun l => (((mv' _).div (measurable_const.sub (mv' 0))).piecewise mA measurable_const).comp measurable_fst)
      (fun z => v0 0 _) (fun z => by linarith [s4 z.1, v0 1 z.1, v0 2 z.1, v0 3 z.1])
      (fun l z => by
        by_cases h : z.1 ∈ A
        · simp only [om, Set.piecewise_eq_of_mem _ _ _ h]; exact div_nonneg (v0 _ _) (le_of_lt h)
        · simp only [om, Set.piecewise_eq_of_notMem _ _ _ h]; norm_num)
      (fun z => by
        by_cases h : z.1 ∈ A
        · simp only [om, Set.piecewise_eq_of_mem _ _ _ h, ← Finset.sum_div]
          rw [div_eq_one_iff_eq (ne_of_gt h), Fin.sum_univ_three]
          change v 1 z.1 + v 2 z.1 + v 3 z.1 = _
          linarith [s4 z.1]
        · simp only [om, Set.piecewise_eq_of_notMem _ _ _ h]; simp)
    refine ⟨m, fun x n n' => ⟨by rw [hmp], fun l => by rw [hmo]⟩, ?_⟩
    filter_upwards [hwe] with x hx y
    rw [hx y, integral_dirac, MMech.gen]
    have e : ∀ k (c : ℝ), c * pbar E F κ k y x =
        ∫ n, c * ![pC E F y, pM E F 0 y, pM E F 1 y, pM E F 2 y] k (x, n) ∂κ := fun k c =>
      (integral_const_mul _ _).symm
    simp only [e]
    rw [← integral_finsetSum _ fun k _ => (iv k y x).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    simp only [m.cond_eq hF, Fin.sum_univ_four, Fin.sum_univ_three, hmp, hmo]
    change v 0 x * pC E F y (x, n) + v 1 x * pM E F 0 y (x, n) + v 2 x * pM E F 1 y (x, n)
      + v 3 x * pM E F 2 y (x, n) = _
    have e0 : (1 - v 0 x) * om 0 x = v 1 x := oz 0 _
    have e1 : (1 - v 0 x) * om 1 x = v 2 x := oz 1 _
    have e2 : (1 - v 0 x) * om 2 x = v 3 x := oz 2 _
    rw [← e0, ← e1, ← e2]; ring

/-- Directions of length one are enough: both sides of the inequalities are positively homogeneous in `u`. -/
theorem unit_directions {J : Type*} [Fintype J] (f g : (J → ℝ) → ℝ)
    (hf : ∀ c u, 0 ≤ c → f (c • u) = c * f u) (hg : ∀ c u, 0 ≤ c → g (c • u) = c * g u) :
    (∀ u, f u ≤ g u) ↔ ∀ u, ∑ j, u j ^ 2 = 1 → f u ≤ g u := by
  refine ⟨fun h u _ => h u, fun h u => ?_⟩
  by_cases z : ∑ j, u j ^ 2 = 0
  · have : u = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j)).1 z j (Finset.mem_univ j)
      simpa using this
    have e1 := hf 0 u le_rfl; have e2 := hg 0 u le_rfl
    rw [zero_smul, zero_mul] at e1 e2
    rw [this, e1, e2]
  · have p : 0 < ∑ j, u j ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm z)
    let s := Real.sqrt (∑ j, u j ^ 2)
    have hs : 0 < s := Real.sqrt_pos.2 p
    have k := h (s⁻¹ • u) (by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt p.le]; exact inv_mul_cancel₀ z)
    rw [hf _ _ (inv_pos.2 hs).le, hg _ _ (inv_pos.2 hs).le] at k
    exact le_of_mul_le_mul_left k (inv_pos.2 hs)

end
end EntryGame
