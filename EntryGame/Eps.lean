import EntryGame.Final

/-! The identified set when selection may depend on `ε`: behavioral selection and equilibrium selection.
Proved directly; Artstein's theorem is not used. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Filter
open scoped ENNReal
namespace EntryGame
variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- The event that `y` is a prediction: the JPM outcome or a PSNE. -/
def CI (E : Env X N) (y : Bool × Bool) : Set ((X × N) × (ℝ × ℝ)) :=
  E.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y) ∪ E.ev (fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) y)

/-- The event that `y` is the only prediction. -/
def CL (E : Env X N) (y : Bool × Bool) : Set ((X × N) × (ℝ × ℝ)) :=
  CI E y ∩ ⋂ y', {w | y' ≠ y → w ∉ CI E y'}

theorem meas_CI (E : Env X N) (y) : MeasurableSet (CI E y) := (E.meas_jpm y).union (E.meas_psne y)
theorem meas_CL (E : Env X N) (y) : MeasurableSet (CL E y) := by
  refine (meas_CI E y).inter (MeasurableSet.iInter fun y' => ?_)
  by_cases h : y' = y
  · simp [h]
  · have : {w | y' ≠ y → w ∉ CI E y'} = (CI E y')ᶜ := by ext w; simp [h]
    rw [this]; exact (meas_CI E y').compl

/-- `U_y`: the probability that the model can predict `y`. -/
noncomputable def Uy (E : Env X N) (F : Measure (ℝ × ℝ)) (y : Bool × Bool) (z : X × N) : ℝ := F.real {e | (z, e) ∈ CI E y}
/-- `L_y`: the probability that the model predicts `y` uniquely. -/
noncomputable def Ly (E : Env X N) (F : Measure (ℝ × ℝ)) (y : Bool × Bool) (z : X × N) : ℝ := F.real {e | (z, e) ∈ CL E y}

/-- Selection mechanisms under the assumption that selection may depend on `ε`: `pi` may depend on `(x,n,e)`. -/
structure EMech (E : Env X N) where
  pi : (X × N) × (ℝ × ℝ) → ℝ
  rC : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ
  rN : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ
  mpi : Measurable pi
  pi0 : ∀ z, 0 ≤ pi z
  pi1 : ∀ z, pi z ≤ 1
  mC : ∀ y, Measurable (rC y)
  mN : ∀ y, Measurable (rN y)
  C0 : ∀ y w, 0 ≤ rC y w
  N0 : ∀ y w, 0 ≤ rN y w
  C1 : ∀ w, ∑ y, rC y w = 1
  N1 : ∀ w, ∑ y, rN y w = 1
  Cs : ∀ y w, w ∉ E.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y) → rC y w = 0
  Ns : ∀ y w, w ∉ E.ev (fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) y) → rN y w = 0

def EMech.out {E : Env X N} (m : EMech E) (y : Bool × Bool) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  m.pi w * m.rC y w + (1 - m.pi w) * m.rN y w

noncomputable def EMech.gen {E : Env X N} (m : EMech E) (F : Measure (ℝ × ℝ)) (κ : Measure N)
    (y : Bool × Bool) (x : X) : ℝ := ∫ n, ∫ e, m.out y ((x, n), e) ∂F ∂κ

/-- Assumption B1 is a special case. -/
def Mech.toE {E : Env X N} (m : Mech E) : EMech E :=
  { pi := fun w => m.pi w.1, rC := m.rC, rN := m.rN, mpi := m.mpi.comp measurable_fst
    pi0 := fun _ => m.pi0 _, pi1 := fun _ => m.pi1 _, mC := m.mC, mN := m.mN, C0 := m.C0, N0 := m.N0
    C1 := m.C1, N1 := m.N1, Cs := m.Cs, Ns := m.Ns }

theorem Mech.toE_gen {E : Env X N} (m : Mech E) (F : Measure (ℝ × ℝ)) (κ : Measure N) (y x) :
    m.toE.gen F κ y x = m.gen F κ y x := rfl

theorem EMech.meas_out {E : Env X N} (m : EMech E) (y) : Measurable (m.out y) :=
  (m.mpi.mul (m.mC y)).add ((measurable_const.sub m.mpi).mul (m.mN y))
theorem EMech.out0 {E : Env X N} (m : EMech E) (y w) : 0 ≤ m.out y w :=
  add_nonneg (mul_nonneg (m.pi0 _) (m.C0 _ _)) (mul_nonneg (by linarith [m.pi1 w]) (m.N0 _ _))
theorem EMech.out_sum {E : Env X N} (m : EMech E) (w) : ∑ y, m.out y w = 1 := by
  simp only [EMech.out, Finset.sum_add_distrib, ← Finset.mul_sum, m.C1, m.N1]; ring
theorem EMech.out_le {E : Env X N} (m : EMech E) (y w) : m.out y w ≤ 1 := by
  rw [← m.out_sum w]; exact Finset.single_le_sum (fun i _ => m.out0 i w) (Finset.mem_univ y)
theorem EMech.out_supp {E : Env X N} (m : EMech E) (y w) (h : w ∉ CI E y) : m.out y w = 0 := by
  rw [EMech.out, m.Cs y w fun h' => h (Or.inl h'), m.Ns y w fun h' => h (Or.inr h')]; ring

def ph (z : X × (N × (ℝ × ℝ))) : (X × N) × (ℝ × ℝ) := ((z.1, z.2.1), z.2.2)
def ps (w : (X × N) × (ℝ × ℝ)) : X × (N × (ℝ × ℝ)) := (w.1.1, (w.1.2, w.2))
theorem mph : Measurable (ph : X × (N × (ℝ × ℝ)) → _) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
theorem mps : Measurable (ps : (X × N) × (ℝ × ℝ) → _) :=
  (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

section
variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

theorem EMech.gen_eq (m : EMech E) (y x) : m.gen F κ y x = ∫ c, m.out y (ph (x, c)) ∂(κ.prod F) := by
  have i : Integrable (fun c : N × (ℝ × ℝ) => m.out y (ph (x, c))) (κ.prod F) :=
    integrable_of_bdd (((m.meas_out y).comp mph).comp measurable_prodMk_left) 1 fun c => by
      change |m.out y (ph (x, c))| ≤ 1
      rw [abs_of_nonneg (m.out0 _ _)]; exact m.out_le _ _
  rw [integral_prod _ i]; rfl

/-- The mechanisms generate exactly the distributions of the measurable selections of the set of predictions. -/
theorem emech_of_weight {w : Bool × Bool → X × (N × (ℝ × ℝ)) → ℝ}
    (hw : IsWeight (fun y => ph ⁻¹' CI E y) w) : ∃ m : EMech E, ∀ y c, m.out y (ph c) = w y c := by
  classical
  obtain ⟨sC, c1, c2, c3, c4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y) E.meas_jpm
    (fun w => jpm_exists (E.h1 w.1) (E.h2 w.1))
  obtain ⟨sN, n1, n2, n3, n4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => E.ev fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) y) E.meas_psne
    (fun w => psne_exists (E.h1 w.1) (E.h2 w.1))
  let J : Bool × Bool → Set ((X × N) × (ℝ × ℝ)) := fun y => E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y
  let V : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun y c => w y (ps c)
  have mV : ∀ y, Measurable (V y) := fun y => (hw.meas y).comp mps
  let A : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun y => (J y).indicator (V y)
  let B : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun y => (J y)ᶜ.indicator (V y)
  have mA : ∀ y, Measurable (A y) := fun y => (mV y).indicator (E.meas_jpm y)
  have mB : ∀ y, Measurable (B y) := fun y => (mV y).indicator (E.meas_jpm y).compl
  have A0 : ∀ y c, 0 ≤ A y c := fun y c => Set.indicator_nonneg (fun _ _ => hw.nonneg _ _) c
  have B0 : ∀ y c, 0 ≤ B y c := fun y c => Set.indicator_nonneg (fun _ _ => hw.nonneg _ _) c
  have AB : ∀ y c, A y c + B y c = V y c := fun y c => by
    by_cases h : c ∈ J y <;> simp [A, B, h]
  let p : (X × N) × (ℝ × ℝ) → ℝ := fun c => ∑ y, A y c
  have mp : Measurable p := Finset.measurable_sum _ fun y _ => mA y
  have pB : ∀ c, 1 - p c = ∑ y, B y c := fun c => by
    have := hw.sum_one (ps c)
    rw [← this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by
      have h := AB y c; change _ = w y (ps c) at h; linarith
  have p0 : ∀ c, 0 ≤ p c := fun c => Finset.sum_nonneg fun y _ => A0 y c
  have q0 : ∀ c, 0 ≤ 1 - p c := fun c => by rw [pB]; exact Finset.sum_nonneg fun y _ => B0 y c
  have mG : MeasurableSet {c | 0 < p c} := measurableSet_lt measurable_const mp
  have mH : MeasurableSet {c | 0 < 1 - p c} := measurableSet_lt measurable_const (measurable_const.sub mp)
  let m : EMech E :=
    { pi := p
      rC := fun y => {c | 0 < p c}.piecewise (fun c => A y c / p c) (sC y)
      rN := fun y => {c | 0 < 1 - p c}.piecewise (fun c => B y c / (1 - p c)) (sN y)
      mpi := mp, pi0 := p0, pi1 := fun c => by linarith [q0 c]
      mC := fun y => ((mA y).div mp).piecewise mG (c1 y)
      mN := fun y => ((mB y).div (measurable_const.sub mp)).piecewise mH (n1 y)
      C0 := fun y c => by
        by_cases h : c ∈ {c | 0 < p c}
        · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact div_nonneg (A0 _ _) (p0 _)
        · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact c2 _ _
      N0 := fun y c => by
        by_cases h : c ∈ {c | 0 < 1 - p c}
        · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact div_nonneg (B0 _ _) (q0 _)
        · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact n2 _ _
      C1 := fun c => by
        by_cases h : c ∈ {c | 0 < p c}
        · simp only [Set.piecewise_eq_of_mem _ _ _ h, ← Finset.sum_div]; exact div_self (ne_of_gt h)
        · simp only [Set.piecewise_eq_of_notMem _ _ _ h]; exact c3 c
      N1 := fun c => by
        by_cases h : c ∈ {c | 0 < 1 - p c}
        · simp only [Set.piecewise_eq_of_mem _ _ _ h, ← Finset.sum_div, ← pB]; exact div_self (ne_of_gt h)
        · simp only [Set.piecewise_eq_of_notMem _ _ _ h]; exact n3 c
      Cs := fun y c hc => by
        by_cases h : c ∈ {c | 0 < p c}
        · rw [Set.piecewise_eq_of_mem _ _ _ h]
          rw [show A y c = 0 from Set.indicator_of_notMem (show c ∉ J y from hc) _, zero_div]
        · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact c4 y c hc
      Ns := fun y c hc => by
        by_cases h : c ∈ {c | 0 < 1 - p c}
        · rw [Set.piecewise_eq_of_mem _ _ _ h]
          have : B y c = 0 := by
            by_cases k : c ∈ J y
            · exact Set.indicator_of_notMem (fun h' : c ∈ (J y)ᶜ => h' k) _
            · rw [show B y c = V y c from Set.indicator_of_mem (show c ∈ (J y)ᶜ from k) _]
              exact hw.supp y (ps c) fun h' => h'.elim k hc
          rw [this, zero_div]
        · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact n4 y c hc }
  refine ⟨m, fun y c => ?_⟩
  have e1 : p (ph c) * m.rC y (ph c) = A y (ph c) := by
    change p (ph c) * ({c | 0 < p c}.piecewise (fun c => A y c / p c) (sC y)) (ph c) = _
    by_cases h : ph c ∈ {c | 0 < p c}
    · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact mul_div_cancel₀ _ (ne_of_gt h)
    · have z : p (ph c) = 0 := le_antisymm (not_lt.1 h) (p0 _)
      rw [z, zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => A0 y (ph c)).1 z y (Finset.mem_univ y)).symm
  have e2 : (1 - p (ph c)) * m.rN y (ph c) = B y (ph c) := by
    change (1 - p (ph c)) * ({c | 0 < 1 - p c}.piecewise (fun c => B y c / (1 - p c)) (sN y)) (ph c) = _
    by_cases h : ph c ∈ {c | 0 < 1 - p c}
    · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact mul_div_cancel₀ _ (ne_of_gt h)
    · have z : 1 - p (ph c) = 0 := le_antisymm (not_lt.1 h) (q0 _)
      rw [z, zero_mul]
      rw [pB] at z
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => B0 y (ph c)).1 z y (Finset.mem_univ y)).symm
  change p (ph c) * m.rC y (ph c) + (1 - p (ph c)) * m.rN y (ph c) = _
  rw [e1, e2, AB]; rfl

/-- Off ties: `(0,0)` is a prediction only when it is the only one, and that happens when both payoffs are
negative. -/
theorem pred_00 {a1 a2 d1 d2 : ℝ} (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (n : NT a1 a2 d1 d2) {y : Bool × Bool}
    (hy : IsJPM a1 a2 d1 d2 y ∨ IsPSNE (u1 a1 d1) (u2 a2 d2) y) :
    y = (false, false) ↔ RU (false, false) a1 a2 d1 d2 := no_entry_common h1 h2 n.1 n.2.1 hy

/-- Off ties the set of predictions never has three elements. -/
theorem pred_not_three {a1 a2 d1 d2 : ℝ} (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (n : NT a1 a2 d1 d2)
    (h : ∀ y, y ≠ (false, false) → IsJPM a1 a2 d1 d2 y ∨ IsPSNE (u1 a1 d1) (u2 a2 d2) y) : False := by
  have jr := jpm_region h1 h2 n
  have pr := psne_region h1 h2 n
  have k1 := h (true, true) (by decide)
  have k2 := h (true, false) (by decide)
  have k3 := h (false, true) (by decide)
  have both : RU (true, true) a1 a2 d1 d2 := by
    rcases k1 with k | k
    · obtain ⟨p, q⟩ := (jr _).1 k
      exact ⟨by linarith, by linarith⟩
    · rcases (pr _).1 k with k | ⟨-, k⟩
      · exact k
      · rcases k with k | k <;> exact absurd k (by decide)
  have no : ∀ y, y ≠ (true, true) → ¬ IsPSNE (u1 a1 d1) (u2 a2 d2) y := by
    intro y hy hp
    rcases (pr _).1 hp with k | ⟨k, -⟩
    · exact hy ((ru_excl h1 h2 both).1 k)
    · exact (ru_excl (z := y) h1 h2 both).2 k
  obtain ⟨-, r⟩ := (jr _).1 (k2.resolve_right (no _ (by decide)))
  obtain ⟨q, -⟩ := (jr _).1 (k3.resolve_right (no _ (by decide)))
  obtain ⟨q', -⟩ := (jr _).1 (k2.resolve_right (no _ (by decide)))
  rw [max_lt_iff] at q q'
  linarith [q.2, q'.2]

theorem sum_four {a b c : Bool × Bool} (ha : a ≠ (false, false)) (hb : b ≠ (false, false))
    (hc : c ≠ (false, false)) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : Bool × Bool → ℝ) :
    ∑ y, f y = f (false, false) + f a + f b + f c := by
  have : (Finset.univ : Finset (Bool × Bool)) = {(false, false), a, b, c} := by
    revert a b c; decide
  rw [this, Finset.sum_insert (by simp [ha.symm, hb.symm, hc.symm]), Finset.sum_insert (by simp [ab, ac]),
    Finset.sum_insert (by simp [bc]), Finset.sum_singleton]
  ring

theorem cover : ∀ y1 y2 y3 : Bool × Bool, y1 ≠ (false, false) → y2 ≠ (false, false) → y3 ≠ (false, false) →
    y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 → ∀ y : Bool × Bool, y = (false, false) ∨ y = y1 ∨ y = y2 ∨ y = y3 := by
  decide

/-- For a given `x`: the support-function inequalities in every direction are equivalent to one equality and
six inequalities. -/
theorem eps_reduce (hF : NoTies F) (x : X) (q : Bool × Bool → ℝ) (q1 : ∑ y, q y = 1)
    (M : (Bool × Bool → ℝ) → N × (ℝ × ℝ) → ℝ)
    (hM : ∀ u c, IsGreatest {v | ∃ y, ph (x, c) ∈ CI E y ∧ v = u y} (M u c)) :
    (∀ u : Bool × Bool → ℝ, ∑ y, u y * q y ≤ ∫ c, M u c ∂(κ.prod F)) ↔
      q (false, false) = P0 E F x ∧ ∀ y, y ≠ (false, false) →
        ∫ n, Ly E F y (x, n) ∂κ ≤ q y ∧ q y ≤ ∫ n, Uy E F y (x, n) ∂κ := by
  classical
  let ρ := κ.prod F
  have mx : Measurable fun c : N × (ℝ × ℝ) => ph (x, c) := mph.comp measurable_prodMk_left
  let a : Bool × Bool → Set (N × (ℝ × ℝ)) := fun y => (fun c => ph (x, c)) ⁻¹' CI E y
  let b : Bool × Bool → Set (N × (ℝ × ℝ)) := fun y => (fun c => ph (x, c)) ⁻¹' CL E y
  have ma : ∀ y, MeasurableSet (a y) := fun y => mx (meas_CI E y)
  have mb : ∀ y, MeasurableSet (b y) := fun y => mx (meas_CL E y)
  have pr_real : ∀ S : Set ((X × N) × (ℝ × ℝ)), MeasurableSet S →
      ρ.real ((fun c => ph (x, c)) ⁻¹' S) = ∫ n, F.real {e | ((x, n), e) ∈ S} ∂κ := by
    intro S hS
    have i : Integrable (((fun c => ph (x, c)) ⁻¹' S).indicator fun _ => (1 : ℝ)) ρ :=
      (integrable_const 1).indicator (mx hS)
    have e1 := integral_indicator_const (μ := ρ) (1 : ℝ) (mx hS)
    rw [smul_eq_mul, mul_one] at e1
    rw [← e1, integral_prod _ i]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    simp only
    rw [← int_ind hS (x, n)]
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    simp [Set.indicator, ph]
  have nt : ∀ᵐ c ∂ρ, NT (E.t1 x - c.2.1) (E.t2 x - c.2.2) (E.D1 (x, c.1)) (E.D2 (x, c.1)) := by
    have mNT : MeasurableSet {c : N × (ℝ × ℝ) |
        NT (E.t1 x - c.2.1) (E.t2 x - c.2.2) (E.D1 (x, c.1)) (E.D2 (x, c.1))} := by
      have k1 : Measurable fun c : N × (ℝ × ℝ) => E.t1 x - c.2.1 := E.ma1.comp mx
      have k2 : Measurable fun c : N × (ℝ × ℝ) => E.t2 x - c.2.2 := E.ma2.comp mx
      have k3 : Measurable fun c : N × (ℝ × ℝ) => E.D1 (x, c.1) := E.md1.comp mx
      have k4 : Measurable fun c : N × (ℝ × ℝ) => E.D2 (x, c.1) := E.md2.comp mx
      have o : Measurable fun _ : N × (ℝ × ℝ) => (0 : ℝ) := measurable_const
      exact (measurableSet_eq_fun k1 o).compl.inter ((measurableSet_eq_fun k2 o).compl.inter
        ((measurableSet_eq_fun k1 k2).compl.inter ((measurableSet_eq_fun k1 k3).compl.inter
        ((measurableSet_eq_fun k2 k4).compl.inter ((measurableSet_eq_fun k1 (k3.add k4)).compl.inter
        (measurableSet_eq_fun k2 (k3.add k4)).compl)))))
    exact (Measure.ae_prod_iff_ae_ae (p := fun c : N × (ℝ × ℝ) =>
      NT (E.t1 x - c.2.1) (E.t2 x - c.2.2) (E.D1 (x, c.1)) (E.D2 (x, c.1))) mNT).2
      (Eventually.of_forall fun n => E.nt_ae hF (x, n))
  -- a.s., `(0,0)` is a prediction only when it is the only one
  have z00 : ∀ᵐ c ∂ρ, c ∈ a (false, false) → ∀ y, y ≠ (false, false) → c ∉ a y := by
    filter_upwards [nt] with c h h0 y hy hy'
    have k := (pred_00 (E.h1 (x, c.1)) (E.h2 (x, c.1)) h h0).1 rfl
    exact hy ((pred_00 (E.h1 (x, c.1)) (E.h2 (x, c.1)) h hy').2 k)
  have r00 : ρ.real (a (false, false)) = P0 E F x := by
    have e1 : ρ.real (a (false, false)) = ρ.real ((fun c => ph (x, c)) ⁻¹' E.ev (RU (false, false))) := by
      refine measureReal_congr ?_
      filter_upwards [nt] with c h
      constructor
      · intro k; exact (pred_00 (E.h1 (x, c.1)) (E.h2 (x, c.1)) h k).1 rfl
      · intro k; exact Or.inr ((psne_region (E.h1 (x, c.1)) (E.h2 (x, c.1)) h _).2 (Or.inl k))
    rw [e1, pr_real _ (E.meas_RU _)]
    have : ∀ n : N, F.real {e | ((x, n), e) ∈ E.ev (RU (false, false))} = P0 E F x := by
      intro n; unfold P0; congr 1; ext e
      change (_ < _ ∧ _ < _) ↔ _
      simp only [sub_neg, Set.mem_setOf_eq]
    simp [this]
  have ba : ∀ y, b y ⊆ a y := fun y c hc => hc.1
  have b00 : ρ.real (b (false, false)) = P0 E F x := by
    rw [← r00]
    refine measureReal_congr ?_
    filter_upwards [z00] with c h
    exact ⟨fun k => ba _ k, fun k => ⟨k, Set.mem_iInter.2 fun y hy => h k y hy⟩⟩
  have ind : ∀ S, MeasurableSet S → ∫ c, S.indicator (fun _ => (1 : ℝ)) c ∂ρ = ρ.real S := by
    intro S hS; rw [integral_indicator_const _ hS]; simp
  have hU : ∀ y, ∫ n, Uy E F y (x, n) ∂κ = ρ.real (a y) := fun y => (pr_real _ (meas_CI E y)).symm
  have hL : ∀ y, ∫ n, Ly E F y (x, n) ∂κ = ρ.real (b y) := fun y => (pr_real _ (meas_CL E y)).symm
  constructor
  · intro h
    have up : ∀ y, q y ≤ ρ.real (a y) := by
      intro y
      have h' := h fun y' => if y' = y then 1 else 0
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
      refine h'.trans (le_of_eq ?_)
      rw [← ind _ (ma y)]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      obtain ⟨⟨y', k1, k2⟩, k3⟩ := hM (fun y' => if y' = y then (1 : ℝ) else 0) c
      by_cases k : c ∈ a y
      · have := k3 ⟨y, k, rfl⟩
        simp only [ite_true] at this
        simp only [Set.indicator_of_mem k]
        refine le_antisymm ?_ this
        rw [k2]; split_ifs <;> norm_num
      · simp only [Set.indicator_of_notMem k]
        rw [k2, ite_eq_right]; rintro rfl; exact k k1
    have lo : ∀ y, ρ.real (b y) ≤ q y := by
      intro y
      have h' := h fun y' => if y' = y then -1 else 0
      simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
      have e : ∫ c, M (fun y' => if y' = y then (-1 : ℝ) else 0) c ∂ρ = - ρ.real (b y) := by
        rw [← ind _ (mb y), ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun c => ?_)
        obtain ⟨⟨y', k1, k2⟩, k3⟩ := hM (fun y' => if y' = y then (-1 : ℝ) else 0) c
        by_cases k : c ∈ b y
        · simp only [Set.indicator_of_mem k]
          have : y' = y := by
            by_contra hne; exact (Set.mem_iInter.1 k.2 y') hne k1
          rw [k2, ite_eq_left this]
        · simp only [Set.indicator_of_notMem k, neg_zero]
          refine le_antisymm ?_ ?_
          · rw [k2]; split_ifs <;> norm_num
          · by_cases hy : c ∈ a y
            · have : ∃ y'', y'' ≠ y ∧ c ∈ a y'' := by
                by_contra hn; push Not at hn
                exact k ⟨hy, Set.mem_iInter.2 fun y'' hne => hn y'' hne⟩
              obtain ⟨y'', g1, g2⟩ := this
              have := k3 ⟨y'', g2, rfl⟩
              simpa [g1] using this
            · have hne : y' ≠ y := by rintro rfl; exact hy k1
              rw [k2, ite_eq_right hne]
      rw [e] at h'; linarith
    refine ⟨le_antisymm (by rw [← r00]; exact up _) (by rw [← b00]; exact lo _), fun y _ => ?_⟩
    rw [hU, hL]; exact ⟨lo y, up y⟩
  · rintro ⟨h0, hb⟩ u
    simp only [hU, hL] at hb
    have key : ∀ y1 y2 y3 : Bool × Bool, y1 ≠ (false, false) → y2 ≠ (false, false) → y3 ≠ (false, false) →
        y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 → u y2 ≤ u y1 → u y3 ≤ u y2 →
        ∑ y, u y * q y ≤ ∫ c, M u c ∂ρ := by
      intro y1 y2 y3 k1 k2 k3 k12 k13 k23 g1 g2
      have all : ∀ y : Bool × Bool, y = (false, false) ∨ y = y1 ∨ y = y2 ∨ y = y3 := 
        cover y1 y2 y3 k1 k2 k3 k12 k13 k23
      let I : Set (N × (ℝ × ℝ)) → N × (ℝ × ℝ) → ℝ := fun S => S.indicator fun _ => (1 : ℝ)
      have iI : ∀ S, MeasurableSet S → Integrable (I S) ρ := fun S hS => (integrable_const 1).indicator hS
      have Meq : ∀ᵐ c ∂ρ, M u c = (u (false, false) - u y2) * I (a (false, false)) c + u y2
          - (u y2 - u y3) * I (b y3) c + (u y1 - u y2) * I (a y1) c := by
        filter_upwards [z00] with c h
        obtain ⟨⟨y, p1, p2⟩, p3⟩ := hM u c
        by_cases c0 : c ∈ a (false, false)
        · have n1 : c ∉ a y1 := h c0 _ k1
          have n3 : c ∉ b y3 := fun k => h c0 _ k3 (ba _ k)
          simp only [I, Set.indicator_of_mem c0, Set.indicator_of_notMem n1, Set.indicator_of_notMem n3]
          have : y = (false, false) := by by_contra hne; exact h c0 y hne p1
          rw [p2, this]; ring
        · have hy : y ≠ (false, false) := by rintro rfl; exact c0 p1
          by_cases c1 : c ∈ a y1
          · have n3 : c ∉ b y3 := fun k => (Set.mem_iInter.1 k.2 y1) k13 c1
            simp only [I, Set.indicator_of_notMem c0, Set.indicator_of_mem c1, Set.indicator_of_notMem n3]
            have l := p3 ⟨y1, c1, rfl⟩
            have : u y ≤ u y1 := by rcases all y with r | r | r | r <;> [exact absurd r hy; rw [r]; rw [r]; rw [r]] <;> linarith
            rw [← p2] at this; linarith
          · by_cases c2 : c ∈ a y2
            · have n3 : c ∉ b y3 := fun k => (Set.mem_iInter.1 k.2 y2) k23 c2
              simp only [I, Set.indicator_of_notMem c0, Set.indicator_of_notMem c1, Set.indicator_of_notMem n3]
              have l := p3 ⟨y2, c2, rfl⟩
              have : u y ≤ u y2 := by
                rcases all y with r | r | r | r
                · exact absurd r hy
                · exact absurd (r ▸ p1) c1
                · rw [r]
                · rw [r]; exact g2
              rw [← p2] at this; linarith
            · have y3' : y = y3 := by
                rcases all y with r | r | r | r
                · exact absurd r hy
                · exact absurd (r ▸ p1) c1
                · exact absurd (r ▸ p1) c2
                · exact r
              have c3 : c ∈ b y3 := ⟨y3' ▸ p1, Set.mem_iInter.2 fun y' hne => by
                rcases all y' with r | r | r | r
                · rw [r]; exact c0
                · rw [r]; exact c1
                · rw [r]; exact c2
                · exact absurd r hne⟩
              simp only [I, Set.indicator_of_notMem c0, Set.indicator_of_notMem c1, Set.indicator_of_mem c3]
              rw [p2, y3']; ring
      have i0 := (iI _ (ma (false, false))).const_mul (u (false, false) - u y2)
      have i1 := (iI _ (ma y1)).const_mul (u y1 - u y2)
      have i3 := (iI _ (mb y3)).const_mul (u y2 - u y3)
      have ic : Integrable (fun _ : N × (ℝ × ℝ) => u y2) ρ := integrable_const _
      have j1 : Integrable (fun c => (u (false, false) - u y2) * I (a (false, false)) c + u y2) ρ := i0.add ic
      have j2 : Integrable (fun c => (u (false, false) - u y2) * I (a (false, false)) c + u y2
          - (u y2 - u y3) * I (b y3) c) ρ := j1.sub i3
      rw [integral_congr_ae Meq, integral_add j2 i1, integral_sub j1 i3,
        integral_add i0 ic, integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [I, ind _ (ma _), ind _ (mb _), r00, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [sum_four k1 k2 k3 k12 k13 k23] at q1 ⊢
      have e1 := (hb y1 k1).2
      have e3 := (hb y3 k3).1
      have e2 : q y2 = 1 - P0 E F x - q y1 - q y3 := by rw [← h0]; linarith
      rw [e2, h0]
      nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 e1), mul_nonneg (sub_nonneg.2 g2) (sub_nonneg.2 e3)]
    have A : ((true, false) : Bool × Bool) ≠ (false, false) := by decide
    have B : ((false, true) : Bool × Bool) ≠ (false, false) := by decide
    have C : ((true, true) : Bool × Bool) ≠ (false, false) := by decide
    have AB : ((true, false) : Bool × Bool) ≠ (false, true) := by decide
    have AC : ((true, false) : Bool × Bool) ≠ (true, true) := by decide
    have BC : ((false, true) : Bool × Bool) ≠ (true, true) := by decide
    rcases le_total (u (true, false)) (u (false, true)) with r1 | r1 <;>
    rcases le_total (u (true, false)) (u (true, true)) with r2 | r2 <;>
    rcases le_total (u (false, true)) (u (true, true)) with r3 | r3
    · exact key _ _ _ C B A BC.symm AC.symm AB.symm r3 r1
    · exact key _ _ _ B C A BC AB.symm AC.symm r3 r2
    · exact key _ _ _ C B A BC.symm AC.symm AB.symm r3 r1
    · exact key _ _ _ B A C AB.symm BC AC r1 r2
    · exact key _ _ _ C A B AC.symm BC.symm AB r2 r1
    · exact key _ _ _ B C A BC AB.symm AC.symm r3 r2
    · exact key _ _ _ A C B AC AB BC.symm r2 r3
    · exact key _ _ _ A B C AB AC BC r1 r3

/-- **The identified set when selection may depend on `ε`.** When both selection mechanisms may depend on `ε` in an arbitrary
way, they generate `Q` at this parameter value if and only if, a.s., the probability of `(0,0)` is `P0` and
the other three probabilities lie between `E[L_y]` and `E[U_y]`. -/
theorem eps_sharp_set (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ m : EMech E, ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) ↔
      ∀ᵐ x ∂μ, Q (false, false) x = P0 E F x ∧ ∀ y, y ≠ (false, false) →
        ∫ n, Ly E F y (x, n) ∂κ ≤ Q y x ∧ Q y x ≤ ∫ n, Uy E F y (x, n) ∂κ := by
  classical
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  have ne : ∀ z : X × (N × (ℝ × ℝ)), ∃ y, z ∈ ph ⁻¹' CI E y := fun z => by
    obtain ⟨y, hy⟩ := jpm_exists (a1 := E.t1 z.1 - z.2.2.1) (a2 := E.t2 z.1 - z.2.2.2)
      (E.h1 (z.1, z.2.1)) (E.h2 (z.1, z.2.1))
    exact ⟨y, Or.inl hy⟩
  have fne : ∀ z : X × (N × (ℝ × ℝ)), (Finset.univ.filter fun y => ph z ∈ CI E y).Nonempty := fun z => by
    obtain ⟨y, hy⟩ := ne z; exact ⟨y, by simpa using hy⟩
  let M : (Bool × Bool → ℝ) → X × (N × (ℝ × ℝ)) → ℝ := fun u z =>
    (Finset.univ.filter fun y => ph z ∈ CI E y).sup' (fne z) u
  have hM : ∀ u z, IsGreatest {v | ∃ y, ph z ∈ CI E y ∧ v = u y} (M u z) := by
    intro u z
    constructor
    · obtain ⟨y, hy, e⟩ := Finset.exists_mem_eq_sup' (fne z) u
      exact ⟨y, by simpa using hy, e⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact Finset.le_sup' u (by simpa using hy)
  have core := selection_core (μ := μ) (κ := κ.prod F)
    (fun y j (_ : X × (N × (ℝ × ℝ))) => if y = j then (1 : ℝ) else 0) (fun _ _ => measurable_const) (B := 1)
    (fun y j _ => by split_ifs <;> norm_num) (fun y => ph ⁻¹' CI E y) (fun y => mph (meas_CI E y)) ne Q mQ
    (B' := 1) (fun j x => by rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _) M
    (fun u z => by
      have := hM u z
      simpa using this)
  have red : (∀ᵐ x ∂μ, ∀ u : Bool × Bool → ℝ, ∑ j, u j * Q j x ≤ ∫ c, M u (x, c) ∂(κ.prod F)) ↔
      ∀ᵐ x ∂μ, Q (false, false) x = P0 E F x ∧ ∀ y, y ≠ (false, false) →
        ∫ n, Ly E F y (x, n) ∂κ ≤ Q y x ∧ Q y x ≤ ∫ n, Uy E F y (x, n) ∂κ := by
    refine eventually_congr (Eventually.of_forall fun x => ?_)
    exact eps_reduce hF x (fun y => Q y x) (Q1 x) (fun u c => M u (x, c)) fun u c => hM u (x, c)
  rw [← red, ← core]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun y z => m.out y (ph z), ⟨fun y => (m.meas_out y).comp mph, fun y z => m.out0 _ _,
      fun z => m.out_sum _, fun y z h => m.out_supp y _ h⟩, ?_⟩
    filter_upwards [hm] with x hx j
    rw [hx, m.gen_eq]
    simp
  · rintro ⟨w, hw, hwe⟩
    obtain ⟨m, hm⟩ := emech_of_weight hw
    refine ⟨m, ?_⟩
    filter_upwards [hwe] with x hx y
    rw [hx, m.gen_eq]
    simp [hm]

/-- The identified set under Assumption B1 is contained in this one. -/
theorem sharp_subset_eps {Q : Bool × Bool → X → ℝ} (h : ∃ m : Mech E, ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) :
    ∃ m : EMech E, ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x := by
  obtain ⟨m, hm⟩ := h; exact ⟨m.toE, hm⟩

/-- The bounds for `(1,1)` are those based on the number of entrants. -/
theorem eps_bounds_11 (hF : NoTies F) (z : X × N) :
    Ly E F (true, true) z = pC E F (true, true) z ∧
    Uy E F (true, true) z = E.pr F (RU (true, true)) z := by
  have np : ∀ {a1 a2 d1 d2 : ℝ}, 0 ≤ d1 → 0 ≤ d2 → NT a1 a2 d1 d2 →
      (IsPSNE (u1 a1 d1) (u2 a2 d2) (true, true) ↔ RU (true, true) a1 a2 d1 d2) := by
    intro a1 a2 d1 d2 h1 h2 n
    rw [psne_region h1 h2 n]
    constructor
    · rintro (k | ⟨-, k | k⟩)
      exacts [k, absurd k (by decide), absurd k (by decide)]
    · exact Or.inl
  constructor
  · refine measureReal_congr ?_
    filter_upwards [E.nt_ae hF z] with e n
    have jr := jpm_region (E.h1 z) (E.h2 z) n
    constructor
    · rintro ⟨-, k⟩
      obtain ⟨y, hy⟩ := jpm_exists (a1 := E.t1 z.1 - e.1) (a2 := E.t2 z.1 - e.2) (E.h1 z) (E.h2 z)
      have : y = (true, true) := by
        by_contra hne; exact (Set.mem_iInter.1 k y) hne (Or.inl hy)
      subst this; exact (jr _).1 hy
    · intro k
      refine ⟨Or.inl ((jr _).2 k), Set.mem_iInter.2 fun y hne hy => ?_⟩
      have both : RU (true, true) (E.t1 z.1 - e.1) (E.t2 z.1 - e.2) (E.D1 z) (E.D2 z) := by
        obtain ⟨p, q⟩ := k
        have := E.h1 z; have := E.h2 z
        exact ⟨lt_of_le_of_lt (by change E.D1 z ≤ E.D1 z + E.D2 z; linarith) p,
          lt_of_le_of_lt (by change E.D2 z ≤ E.D1 z + E.D2 z; linarith) q⟩
      rcases hy with hy | hy
      · obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := id n
        obtain ⟨y0, -, hu⟩ := jpm_unique (E.h1 z) (E.h2 z) n1 n2 n3 n6 n7
        exact hne ((hu _ hy).trans (hu _ ((jr (true, true)).2 k)).symm)
      · rcases (psne_region (E.h1 z) (E.h2 z) n y).1 hy with g | ⟨g, -⟩
        · exact hne ((ru_excl (E.h1 z) (E.h2 z) both).1 g)
        · exact (ru_excl (z := y) (E.h1 z) (E.h2 z) both).2 g
  · refine measureReal_congr ?_
    filter_upwards [E.nt_ae hF z] with e n
    constructor
    · rintro (k | k)
      · obtain ⟨p, q⟩ := (jpm_region (E.h1 z) (E.h2 z) n _).1 k
        have := E.h1 z; have := E.h2 z
        exact ⟨by linarith, by linarith⟩
      · exact (np (E.h1 z) (E.h2 z) n).1 k
    · intro k; exact Or.inr ((np (E.h1 z) (E.h2 z) n).2 k)

end
end EntryGame
