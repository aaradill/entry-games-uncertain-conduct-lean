import EntryGame.Model

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

/-! Sharp identified sets with pure strategies: unrestricted `π`, the parametric-π
characterization and the bounds based on the number of entrants.
Each statement is for one arbitrary parameter value, with the conditions on the distribution of `ε` at that value. -/

open MeasureTheory Filter
open scoped ENNReal

namespace EntryGame

/-- Evaluates the two PSNE vertices at a given outcome. -/
macro "vx" : tactic => `(tactic| (simp only [pN1, pN2, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq, and_true, true_and, and_false, false_and, and_self, ite_true, ite_false, add_zero]; try ring))

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- The three outcomes other than `(0,0)`, in the order of the paper. -/
def yo : Fin 3 → Bool × Bool := ![(true, false), (false, true), (true, true)]

/-- `u'p` for the vector of the probabilities of `(1,0)`, `(0,1)` and `(1,1)`. -/
def dot (u : Fin 3 → ℝ) (p : Bool × Bool → ℝ) : ℝ := ∑ j, u j * p (yo j)

theorem sum_yo (p : Bool × Bool → ℝ) : ∑ y, p y = p (false, false) + ∑ j, p (yo j) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_three, yo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  ring

section
variable (E : Env X N) (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]

theorem meas_pC (y) : Measurable (pC E F y) := E.meas_pr (E.meas_RJ y)
theorem meas_pN1 (y) : Measurable (pN1 E F y) := by
  unfold pN1
  split_ifs
  · exact (E.meas_pr (E.meas_RU y)).add (E.meas_pr E.meas_RM)
  · exact (E.meas_pr (E.meas_RU y)).add measurable_const
theorem meas_pN2 (y) : Measurable (pN2 E F y) := by
  unfold pN2
  split_ifs
  · exact (E.meas_pr (E.meas_RU y)).add (E.meas_pr E.meas_RM)
  · exact (E.meas_pr (E.meas_RU y)).add measurable_const

theorem cond_bdd {E : Env X N} (m : Mech E) (y : Bool × Bool) (z : X × N) :
    0 ≤ m.cond F y z ∧ m.cond F y z ≤ 1 := by
  have o : ∀ w, 0 ≤ m.out y w ∧ m.out y w ≤ 1 := by
    intro w
    have a := m.pi0 w.1; have b := m.pi1 w.1
    have c := m.C0 y w; have d := m.N0 y w; have e := m.C_le y w; have f := m.N_le y w
    unfold Mech.out
    constructor
    · have := mul_nonneg a c; have := mul_nonneg (sub_nonneg.2 b) d; linarith
    · nlinarith [mul_nonneg a (sub_nonneg.2 e), mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 f)]
  have mo : Measurable fun e => m.out y (z, e) := by
    have : Measurable (m.out y) := ((m.mpi.comp measurable_fst).mul (m.mC y)).add
      ((measurable_const.sub (m.mpi.comp measurable_fst)).mul (m.mN y))
    exact this.comp measurable_prodMk_left
  have i : Integrable (fun e => m.out y (z, e)) F := integrable_of_bdd mo 1 fun e => by
    rw [abs_of_nonneg (o _).1]; exact (o _).2
  refine ⟨integral_nonneg fun e => (o _).1, ?_⟩
  have := integral_mono i (integrable_const (1 : ℝ)) fun e => (o (z, e)).2
  simpa [Mech.cond] using this

theorem cond_sum {E : Env X N} (m : Mech E) (z : X × N) : ∑ y, m.cond F y z = 1 := by
  have mo : ∀ y, Measurable fun e => m.out y (z, e) := by
    intro y
    have : Measurable (m.out y) := ((m.mpi.comp measurable_fst).mul (m.mC y)).add
      ((measurable_const.sub (m.mpi.comp measurable_fst)).mul (m.mN y))
    exact this.comp measurable_prodMk_left
  have i : ∀ y, Integrable (fun e => m.out y (z, e)) F := by
    intro y
    refine integrable_of_bdd (mo y) 2 fun e => ?_
    have a := m.pi0 z; have b := m.pi1 z
    have c := m.C0 y (z, e); have d := m.N0 y (z, e)
    have e' := m.C_le y (z, e); have f := m.N_le y (z, e)
    simp only [Mech.out]
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg a c, mul_nonneg (sub_nonneg.2 b) d]
  simp only [Mech.cond]
  rw [← integral_finsetSum _ fun y _ => i y]
  have : ∀ e, ∑ y, m.out y (z, e) = 1 := by
    intro e
    simp only [Mech.out, Finset.sum_add_distrib, ← Finset.mul_sum, m.C1, m.N1]; ring
  simp [this]

/-- All three vertices give `(0,0)` the same probability, `P0`, which does not depend on `n`. -/
theorem vertex_00 {E : Env X N} {F : Measure (ℝ × ℝ)} (hF : NoTies F) (x : X) (n : N) :
    pC E F (false, false) (x, n) = P0 E F x ∧ pN1 E F (false, false) (x, n) = P0 E F x ∧
    pN2 E F (false, false) (x, n) = P0 E F x := by
  have u : E.pr F (RU (false, false)) (x, n) = P0 E F x := by
    unfold Env.pr P0 Env.ev
    congr 1; ext e
    simp only [RU, Set.mem_setOf_eq, sub_neg]
  refine ⟨?_, by simp [pN1, u], by simp [pN2, u]⟩
  rw [← u, pC, Env.pr, Env.pr]
  refine measureReal_congr ?_
  filter_upwards [E.nt_ae hF (x, n)] with e h
  change (_ ≤ _ ∧ _ ≤ _) ↔ (_ < _ ∧ _ < _)
  exact ⟨fun ⟨p, q⟩ => ⟨lt_of_le_of_ne p h.1, lt_of_le_of_ne q h.2.1⟩, fun ⟨p, q⟩ => ⟨p.le, q.le⟩⟩

end

variable {E : Env X N} {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F]
  {μ : Measure X} {κ : Measure N} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

theorem pr_le_one {R} (z : X × N) : E.pr F R z ≤ 1 := by
  unfold Env.pr; exact measureReal_le_one

theorem pC_bdd (y z) : |pC E F y z| ≤ 2 := by
  have a := E.pr_nonneg F (RJ y) z; have b := pr_le_one (E := E) (F := F) (R := RJ y) z
  rw [pC, abs_of_nonneg a]; linarith
theorem pN1_bdd (y z) : |pN1 E F y z| ≤ 2 := by
  have a := E.pr_nonneg F (RU y) z; have b := pr_le_one (E := E) (F := F) (R := RU y) z
  have c := E.pr_nonneg F RM z; have d := pr_le_one (E := E) (F := F) (R := RM) z
  unfold pN1; split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
theorem pN2_bdd (y z) : |pN2 E F y z| ≤ 2 := by
  have a := E.pr_nonneg F (RU y) z; have b := pr_le_one (E := E) (F := F) (R := RU y) z
  have c := E.pr_nonneg F RM z; have d := pr_le_one (E := E) (F := F) (R := RM) z
  unfold pN2; split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith

theorem gen_00 (hF : NoTies F) (m : Mech E) (x : X) : m.gen F κ (false, false) x = P0 E F x := by
  unfold Mech.gen
  have : ∀ n, m.cond F (false, false) (x, n) = P0 E F x := by
    intro n
    obtain ⟨a, b, c⟩ := vertex_00 (E := E) hF x n
    rw [m.cond_eq hF, a, b, c]; ring
  simp [this]

theorem cond_meas (hF : NoTies F) (m : Mech E) (y : Bool × Bool) : Measurable (m.cond F y) := by
  have mI := m.mI (F := F)
  have mo : Measurable (m.om F) := mI.div (E.meas_pr E.meas_RM)
  have : m.cond F y = fun z => m.pi z * pC E F y z +
      (1 - m.pi z) * (m.om F z * pN1 E F y z + (1 - m.om F z) * pN2 E F y z) :=
    funext fun z => m.cond_eq hF y z
  rw [this]
  exact (m.mpi.mul (meas_pC E F y)).add ((measurable_const.sub m.mpi).mul
    ((mo.mul (meas_pN1 E F y)).add ((measurable_const.sub mo).mul (meas_pN2 E F y))))

theorem cond_int (hF : NoTies F) (m : Mech E) (y : Bool × Bool) (x : X) :
    Integrable (fun n => m.cond F y (x, n)) κ :=
  integrable_of_bdd ((cond_meas hF m y).comp measurable_prodMk_left) 1 fun n => by
    rw [abs_of_nonneg (cond_bdd F m y _).1]; exact (cond_bdd F m y _).2

theorem gen_sum (hF : NoTies F) (m : Mech E) (x : X) : ∑ y, m.gen F κ y x = 1 := by
  unfold Mech.gen
  rw [← integral_finsetSum _ fun y _ => cond_int hF m y x]
  simp [cond_sum]

/-- **The sharp identified set.** `Q y x` is the probability of `y` given the observables in
the data. Selection mechanisms that satisfy Assumption B1, with `π` and the selection among equilibria
measurable jointly in `(x,n)`, generate `Q` at this parameter value if and only if, a.s., the probability of
`(0,0)` is `P0` and the support-function inequality holds in every direction. -/
theorem sharp_set (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ m : Mech E, ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) ↔
      ∀ᵐ x ∂μ, Q (false, false) x = P0 E F x ∧ ∀ u : Fin 3 → ℝ, dot u (fun y => Q y x) ≤
        ∫ n, max (dot u fun y => pC E F y (x, n)) (max (dot u fun y => pN1 E F y (x, n))
          (dot u fun y => pN2 E F y (x, n))) ∂κ := by
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  let p : Fin 3 → Fin 3 → X × N → ℝ := fun k j => ![pC E F (yo j), pN1 E F (yo j), pN2 E F (yo j)] k
  have mp : ∀ k j, Measurable (p k j) := by
    intro k j; fin_cases k
    exacts [meas_pC E F _, meas_pN1 E F _, meas_pN2 E F _]
  have bp : ∀ k j z, |p k j z| ≤ 2 := by
    intro k j z; fin_cases k
    exacts [pC_bdd _ z, pN1_bdd _ z, pN2_bdd _ z]
  have core := selection_core (μ := μ) (κ := κ) p mp bp (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (fun _ => ⟨0, trivial⟩) (fun j => Q (yo j)) (fun j => mQ _) (B' := 1)
    (fun j x => by rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _)
    (fun u z => max (dot u fun y => pC E F y z) (max (dot u fun y => pN1 E F y z) (dot u fun y => pN2 E F y z)))
    (by
      intro u z
      constructor
      · rcases max_choice (dot u fun y => pC E F y z)
          (max (dot u fun y => pN1 E F y z) (dot u fun y => pN2 E F y z)) with h | h
        · exact ⟨0, trivial, h⟩
        · rcases max_choice (dot u fun y => pN1 E F y z) (dot u fun y => pN2 E F y z) with h' | h'
          · exact ⟨1, trivial, h.trans h'⟩
          · exact ⟨2, trivial, h.trans h'⟩
      · rintro _ ⟨k, -, rfl⟩
        fin_cases k
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _))
  constructor
  · rintro ⟨m, hm⟩
    have a1 : ∀ᵐ x ∂μ, Q (false, false) x = P0 E F x := by
      filter_upwards [hm] with x hx; rw [hx, gen_00 hF]
    have mo : Measurable (m.om F) := m.mI.div (E.meas_pr E.meas_RM)
    have a2 := core.1 ⟨fun k => ![m.pi, fun z => (1 - m.pi z) * m.om F z,
        fun z => (1 - m.pi z) * (1 - m.om F z)] k, ?_, ?_⟩
    · filter_upwards [a1, a2] with x h1 h2 using ⟨h1, h2⟩
    · refine ⟨fun k => ?_, fun k z => ?_, fun z => ?_, fun k z h => absurd trivial h⟩
      · fin_cases k
        exacts [m.mpi, (measurable_const.sub m.mpi).mul mo,
          (measurable_const.sub m.mpi).mul (measurable_const.sub mo)]
      · have a := m.pi0 z; have b := m.pi1 z; obtain ⟨c, d, -⟩ := m.om_bdd (F := F) z
        fin_cases k
        exacts [a, mul_nonneg (by linarith) c, mul_nonneg (by linarith) (by linarith)]
      · simp [Fin.sum_univ_three]; ring
    · filter_upwards [hm] with x hx j
      rw [hx, Mech.gen]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      simp only [m.cond_eq hF, p, Fin.sum_univ_three]
      simp; ring
  · intro h
    obtain ⟨w, hw, hwe⟩ := core.2 (h.mono fun x hx => hx.2)
    have s3 : ∀ z, w 0 z + w 1 z + w 2 z = 1 := fun z => by
      have := hw.sum_one z; rwa [Fin.sum_univ_three] at this
    let om : X × N → ℝ := fun z => w 1 z / (1 - w 0 z)
    have k0 : ∀ z, 0 ≤ 1 - w 0 z := fun z => by linarith [hw.le_one 0 z]
    have e1 : ∀ z, (1 - w 0 z) * om z = w 1 z := by
      intro z
      by_cases c : 1 - w 0 z = 0
      · have := hw.nonneg 1 z; have := hw.nonneg 2 z; have := s3 z
        rw [c, zero_mul]; linarith
      · exact mul_div_cancel₀ _ c
    obtain ⟨m, -, hm⟩ := exists_mech (E := E) hF (w 0) om (hw.meas 0)
      ((hw.meas 1).div (measurable_const.sub (hw.meas 0))) (hw.nonneg 0) (hw.le_one 0)
      (fun z => div_nonneg (hw.nonneg 1 z) (k0 z))
      (fun z => div_le_one_of_le₀ (by linarith [s3 z, hw.nonneg 2 z]) (k0 z))
    refine ⟨m, ?_⟩
    filter_upwards [h, hwe] with x h1 h2 y
    have c3 : ∀ j, Q (yo j) x = m.gen F κ (yo j) x := by
      intro j
      rw [h2 j, Mech.gen]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      simp only [hm, p, Fin.sum_univ_three]
      have q1 := e1 (x, n); have q2 := s3 (x, n)
      simp
      linear_combination (pN2 E F (yo j) (x, n) - pN1 E F (yo j) (x, n)) * q1 + pN2 E F (yo j) (x, n) * q2
    obtain ⟨y1, y2⟩ := y
    cases y1 <;> cases y2
    · rw [h1.1, gen_00 hF]
    · exact c3 1
    · exact c3 0
    · exact c3 2

/-- The bounds on the probability that both enter: JPM gives less, for every `(x,n)`. -/
theorem F2_le (z : X × N) : pC E F (true, true) z ≤ E.pr F (RU (true, true)) z := by
  refine measureReal_mono ?_
  intro e he
  obtain ⟨a, b⟩ := he
  have := E.h1 z; have := E.h2 z
  exact ⟨lt_of_le_of_lt (by change E.D1 z ≤ E.D1 z + E.D2 z; linarith) a,
    lt_of_le_of_lt (by change E.D2 z ≤ E.D1 z + E.D2 z; linarith) b⟩

/-- A point of an interval as a convex combination with a measurable weight. -/
theorem interp {lo hi q : X → ℝ} (ml : Measurable lo) (mh : Measurable hi) (mq : Measurable q) :
    ∃ s : X → ℝ, Measurable s ∧ (∀ x, 0 ≤ s x) ∧ (∀ x, s x ≤ 1) ∧
      ∀ x, lo x ≤ q x → q x ≤ hi x → q x = lo x + s x * (hi x - lo x) := by
  refine ⟨fun x => max 0 (min 1 ((q x - lo x) / (hi x - lo x))),
    measurable_const.max (measurable_const.min ((mq.sub ml).div (mh.sub ml))),
    fun x => le_max_left _ _, fun x => max_le zero_le_one (min_le_left _ _), fun x h1 h2 => ?_⟩
  have a : 0 ≤ (q x - lo x) / (hi x - lo x) := div_nonneg (by linarith) (by linarith)
  have b : (q x - lo x) / (hi x - lo x) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  simp only [min_eq_right b, max_eq_right a]
  by_cases c : hi x - lo x = 0
  · rw [c, mul_zero]; linarith
  · rw [div_mul_cancel₀ _ c]; ring

/-- **Characterization with a given `π`.** With a given function `π(x,n)` and unrestricted equilibrium
selection, the two equalities and the two inequalities are necessary and sufficient. -/
theorem param_pi_set (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q1 : ∀ x, ∑ y, Q y x = 1) (pi : X × N → ℝ) (mp : Measurable pi) (p0 : ∀ z, 0 ≤ pi z)
    (p1 : ∀ z, pi z ≤ 1) :
    (∃ m : Mech E, m.pi = pi ∧ ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) ↔
      ∀ᵐ x ∂μ, Q (false, false) x = P0 E F x ∧
        Q (true, true) x = ∫ n, (pi (x, n) * pC E F (true, true) (x, n)
          + (1 - pi (x, n)) * E.pr F (RU (true, true)) (x, n)) ∂κ ∧
        ∫ n, (pi (x, n) * pC E F (true, false) (x, n)
          + (1 - pi (x, n)) * E.pr F (RU (true, false)) (x, n)) ∂κ ≤ Q (true, false) x ∧
        Q (true, false) x ≤ ∫ n, (pi (x, n) * pC E F (true, false) (x, n)
          + (1 - pi (x, n)) * (E.pr F (RU (true, false)) (x, n) + E.pr F RM (x, n))) ∂κ := by
  have mk : ∀ R, MeasurableSet (E.ev R) → ∀ y, Measurable fun z =>
      pi z * pC E F y z + (1 - pi z) * E.pr F R z := fun R hR y =>
    (mp.mul (meas_pC E F y)).add ((measurable_const.sub mp).mul (E.meas_pr hR))
  have bk : ∀ R y z, |pi z * pC E F y z + (1 - pi z) * E.pr F R z| ≤ 1 := by
    intro R y z
    have a := p0 z; have b := p1 z
    have c := E.pr_nonneg F (RJ y) z; have d := pr_le_one (E := E) (F := F) (R := RJ y) z
    have e := E.pr_nonneg F R z; have f := pr_le_one (E := E) (F := F) (R := R) z
    unfold pC
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg a c, mul_nonneg (sub_nonneg.2 b) e,
      mul_nonneg a (sub_nonneg.2 d), mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 f)]
  have mlo := mk _ (E.meas_RU (true, false)) (true, false)
  have mM : Measurable fun z => (1 - pi z) * E.pr F RM z :=
    (measurable_const.sub mp).mul (E.meas_pr E.meas_RM)
  have bM : ∀ z, 0 ≤ (1 - pi z) * E.pr F RM z ∧ (1 - pi z) * E.pr F RM z ≤ 1 := fun z => by
    have a := p0 z; have b := p1 z
    have e := E.pr_nonneg F RM z; have f := pr_le_one (E := E) (F := F) (R := RM) z
    exact ⟨mul_nonneg (by linarith) e, by nlinarith⟩
  have ilo : ∀ x, Integrable (fun n => pi (x, n) * pC E F (true, false) (x, n)
      + (1 - pi (x, n)) * E.pr F (RU (true, false)) (x, n)) κ := fun x =>
    integrable_of_bdd (mlo.comp measurable_prodMk_left) 1 fun n => bk _ _ _
  have iM : ∀ x, Integrable (fun n => (1 - pi (x, n)) * E.pr F RM (x, n)) κ := fun x =>
    integrable_of_bdd (mM.comp measurable_prodMk_left) 1 fun n => by
      rw [abs_of_nonneg (bM _).1]; exact (bM _).2
  have hi_eq : ∀ x, ∫ n, (pi (x, n) * pC E F (true, false) (x, n)
          + (1 - pi (x, n)) * (E.pr F (RU (true, false)) (x, n) + E.pr F RM (x, n))) ∂κ
        = (∫ n, (pi (x, n) * pC E F (true, false) (x, n)
          + (1 - pi (x, n)) * E.pr F (RU (true, false)) (x, n)) ∂κ)
          + ∫ n, (1 - pi (x, n)) * E.pr F RM (x, n) ∂κ := by
    intro x
    rw [← integral_add (ilo x) (iM x)]
    exact integral_congr_ae (Eventually.of_forall fun n => by ring)
  constructor
  · rintro ⟨m, rfl, hm⟩
    filter_upwards [hm] with x hx
    have o := fun n => m.om_bdd (F := F) (x, n)
    have c10 : ∀ n, m.cond F (true, false) (x, n) = (m.pi (x, n) * pC E F (true, false) (x, n)
        + (1 - m.pi (x, n)) * E.pr F (RU (true, false)) (x, n))
        + m.om F (x, n) * ((1 - m.pi (x, n)) * E.pr F RM (x, n)) := by
      intro n; rw [m.cond_eq hF]; vx
    refine ⟨by rw [hx, gen_00 hF], ?_, ?_, ?_⟩
    · rw [hx, Mech.gen]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      simp only [m.cond_eq hF]; vx
    · rw [hx, Mech.gen]
      refine integral_mono (ilo x) (cond_int hF m _ x) fun n => ?_
      simp only [c10]
      have := mul_nonneg (o n).1 (bM (x, n)).1; linarith
    · rw [hx, Mech.gen, hi_eq, ← integral_add (ilo x) (iM x)]
      refine integral_mono (cond_int hF m _ x) ((ilo x).add (iM x)) fun n => ?_
      simp only [c10]
      have := mul_le_mul_of_nonneg_right (o n).2.1 (bM (x, n)).1; linarith
  · intro h
    obtain ⟨s, ms, s0, s1, hs⟩ := interp
      (lo := fun x => ∫ n, (pi (x, n) * pC E F (true, false) (x, n)
          + (1 - pi (x, n)) * E.pr F (RU (true, false)) (x, n)) ∂κ)
      (hi := fun x => (∫ n, (pi (x, n) * pC E F (true, false) (x, n)
          + (1 - pi (x, n)) * E.pr F (RU (true, false)) (x, n)) ∂κ)
          + ∫ n, (1 - pi (x, n)) * E.pr F RM (x, n) ∂κ)
      (q := Q (true, false))
      mlo.stronglyMeasurable.integral_prod_right'.measurable
      (mlo.stronglyMeasurable.integral_prod_right'.measurable.add
        mM.stronglyMeasurable.integral_prod_right'.measurable) (mQ _)
    obtain ⟨m, hmp, hm⟩ := exists_mech (E := E) hF pi (fun z => s z.1) mp (ms.comp measurable_fst) p0 p1
      (fun z => s0 _) (fun z => s1 _)
    refine ⟨m, hmp, ?_⟩
    filter_upwards [h] with x hx
    obtain ⟨h00, h11, hl, hh⟩ := hx
    rw [hi_eq] at hh
    have g00 : Q (false, false) x = m.gen F κ (false, false) x := by rw [h00, gen_00 hF]
    have g11 : Q (true, true) x = m.gen F κ (true, true) x := by
      rw [h11, Mech.gen]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      simp only [hm]; vx
    have g10 : Q (true, false) x = m.gen F κ (true, false) x := by
      rw [hs x hl hh, Mech.gen]
      simp only [add_sub_cancel_left]
      rw [← integral_const_mul, ← integral_add (ilo x) ((iM x).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      simp only [hm]; vx
    have t1 := Q1 x
    have t2 := gen_sum (κ := κ) hF m x
    rw [Fintype.sum_prod_type] at t1 t2
    simp only [Fintype.sum_bool] at t1 t2
    rintro ⟨y1, y2⟩
    cases y1 <;> cases y2
    exacts [g00, by linarith, g10, g11]

/-- **Number of entrants.** Based only on whether neither, one or both
players enter, the equality for `(0,0)` and the two bounds on `(1,1)` are necessary and sufficient. -/
theorem entrants_set (hF : NoTies F) (Q0 Q2 : X → ℝ) (mQ2 : Measurable Q2) :
    (∃ m : Mech E, ∀ᵐ x ∂μ, Q0 x = m.gen F κ (false, false) x ∧ Q2 x = m.gen F κ (true, true) x) ↔
      ∀ᵐ x ∂μ, Q0 x = P0 E F x ∧ ∫ n, pC E F (true, true) (x, n) ∂κ ≤ Q2 x ∧
        Q2 x ≤ ∫ n, E.pr F (RU (true, true)) (x, n) ∂κ := by
  have mC := meas_pC E F (true, true)
  have mN := E.meas_pr (F := F) (E.meas_RU (true, true))
  have iC : ∀ x, Integrable (fun n => pC E F (true, true) (x, n)) κ := fun x =>
    integrable_of_bdd (mC.comp measurable_prodMk_left) 2 fun n => pC_bdd _ _
  have iN : ∀ x, Integrable (fun n => E.pr F (RU (true, true)) (x, n)) κ := fun x =>
    integrable_of_bdd (mN.comp measurable_prodMk_left) 1 fun n => by
      rw [abs_of_nonneg (E.pr_nonneg _ _ _)]; exact pr_le_one _
  constructor
  · rintro ⟨m, hm⟩
    filter_upwards [hm] with x hx
    have c : ∀ n, m.cond F (true, true) (x, n) = m.pi (x, n) * pC E F (true, true) (x, n)
        + (1 - m.pi (x, n)) * E.pr F (RU (true, true)) (x, n) := by
      intro n; rw [m.cond_eq hF]; vx
    refine ⟨by rw [hx.1, gen_00 hF], ?_, ?_⟩
    · rw [hx.2, Mech.gen]
      refine integral_mono (iC x) (cond_int hF m _ x) fun n => ?_
      simp only [c]
      nlinarith [F2_le (E := E) (F := F) (x, n), m.pi0 (x, n), m.pi1 (x, n)]
    · rw [hx.2, Mech.gen]
      refine integral_mono (cond_int hF m _ x) (iN x) fun n => ?_
      simp only [c]
      nlinarith [F2_le (E := E) (F := F) (x, n), m.pi0 (x, n), m.pi1 (x, n)]
  · intro h
    obtain ⟨s, ms, s0, s1, hs⟩ := interp (lo := fun x => ∫ n, pC E F (true, true) (x, n) ∂κ)
      (hi := fun x => ∫ n, E.pr F (RU (true, true)) (x, n) ∂κ) (q := Q2)
      mC.stronglyMeasurable.integral_prod_right'.measurable
      mN.stronglyMeasurable.integral_prod_right'.measurable mQ2
    obtain ⟨m, -, hm⟩ := exists_mech (E := E) hF (fun z => 1 - s z.1) (fun _ => 0)
      (measurable_const.sub (ms.comp measurable_fst)) measurable_const
      (fun z => by linarith [s1 z.1]) (fun z => by linarith [s0 z.1]) (fun _ => le_rfl) (fun _ => zero_le_one)
    refine ⟨m, ?_⟩
    filter_upwards [h] with x hx
    refine ⟨by rw [hx.1, gen_00 hF], ?_⟩
    have iD : Integrable (fun n => s x * (E.pr F (RU (true, true)) (x, n) - pC E F (true, true) (x, n))) κ :=
      ((iN x).sub (iC x)).const_mul _
    rw [hs x hx.2.1 hx.2.2, Mech.gen, ← integral_sub (iN x) (iC x), ← integral_const_mul,
      ← integral_add (iC x) iD]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    simp only [hm]; vx

end EntryGame
