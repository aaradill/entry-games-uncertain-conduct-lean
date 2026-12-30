import EntryGame.Core
import EntryGame.Regions
import EntryGame.Gains

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! The global behavioral model with pure strategies and its predictions.
`x` collects the observables `(X,Z)`, `n` is `ν`, and `e = (ε₁, ε₂)`. A parameter value enters only through
`t_p x = X_p'β_p`, `D_p (x,n) = Δ(Z'δ_p + ς ν_p)` and the distribution `F` of `ε`. -/

open MeasureTheory Filter
open scoped ENNReal

namespace EntryGame

/-- The primitives at one parameter value. -/
structure Env (X N : Type*) [MeasurableSpace X] [MeasurableSpace N] where
  t1 : X → ℝ
  t2 : X → ℝ
  D1 : X × N → ℝ
  D2 : X × N → ℝ
  mt1 : Measurable t1
  mt2 : Measurable t2
  mD1 : Measurable D1
  mD2 : Measurable D2
  h1 : ∀ z, 0 ≤ D1 z
  h2 : ∀ z, 0 ≤ D2 z

/-- What is used about the distribution of `ε`: no atoms for each shock and for their difference. -/
structure NoTies (F : Measure (ℝ × ℝ)) : Prop where
  c1 : ∀ c, F {e | e.1 = c} = 0
  c2 : ∀ c, F {e | e.2 = c} = 0
  c3 : ∀ c, F {e | e.2 - e.1 = c} = 0

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

namespace Env
variable (E : Env X N)

/-- The event that the payoffs lie in region `R`, as a set of `((x,n), e)`. -/
def ev (R : ℝ → ℝ → ℝ → ℝ → Prop) : Set ((X × N) × (ℝ × ℝ)) :=
  {w | R (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1)}

/-- Probability of region `R` given `(x,n)`. -/
noncomputable def pr (F : Measure (ℝ × ℝ)) (R : ℝ → ℝ → ℝ → ℝ → Prop) (z : X × N) : ℝ :=
  F.real {e | (z, e) ∈ E.ev R}

theorem ma1 : Measurable fun w : (X × N) × (ℝ × ℝ) => E.t1 w.1.1 - w.2.1 :=
  (E.mt1.comp (measurable_fst.comp measurable_fst)).sub (measurable_fst.comp measurable_snd)
theorem ma2 : Measurable fun w : (X × N) × (ℝ × ℝ) => E.t2 w.1.1 - w.2.2 :=
  (E.mt2.comp (measurable_fst.comp measurable_fst)).sub (measurable_snd.comp measurable_snd)
theorem md1 : Measurable fun w : (X × N) × (ℝ × ℝ) => E.D1 w.1 := E.mD1.comp measurable_fst
theorem md2 : Measurable fun w : (X × N) × (ℝ × ℝ) => E.D2 w.1 := E.mD2.comp measurable_fst

theorem meas_RJ (y : Bool × Bool) : MeasurableSet (E.ev (RJ y)) := by
  have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
  have o : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · exact (measurableSet_le a o).inter (measurableSet_le b o)
  · exact (measurableSet_lt (o.max a) b).inter (measurableSet_lt a (c.add d))
  · exact (measurableSet_lt (o.max b) a).inter (measurableSet_lt b (c.add d))
  · exact (measurableSet_lt (c.add d) a).inter (measurableSet_lt (c.add d) b)

theorem meas_RU (y : Bool × Bool) : MeasurableSet (E.ev (RU y)) := by
  have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
  have o : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · exact (measurableSet_lt a o).inter (measurableSet_lt b o)
  · exact ((measurableSet_lt o b).inter (measurableSet_lt a o)).union
      ((measurableSet_lt d b).inter ((measurableSet_le o a).inter (measurableSet_lt a c)))
  · exact ((measurableSet_lt o a).inter (measurableSet_lt b o)).union
      ((measurableSet_lt c a).inter ((measurableSet_le o b).inter (measurableSet_lt b d)))
  · exact (measurableSet_lt c a).inter (measurableSet_lt d b)

theorem meas_RM : MeasurableSet (E.ev RM) := by
  have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
  have o : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
  exact (measurableSet_le o a).inter ((measurableSet_lt a c).inter ((measurableSet_le o b).inter
    (measurableSet_lt b d)))

theorem meas_psne (y : Bool × Bool) :
    MeasurableSet (E.ev fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) y) := by
  have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
  have o : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp only [Env.ev, psne_iff]
  · exact (measurableSet_le a o).inter (measurableSet_le b o)
  · exact (measurableSet_le a c).inter (measurableSet_le o b)
  · exact (measurableSet_le o a).inter (measurableSet_le b d)
  · exact (measurableSet_le c a).inter (measurableSet_le d b)

theorem meas_jpm (y : Bool × Bool) :
    MeasurableSet (E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y) := by
  have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
  have o : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
  have e : ∀ w : (X × N) × (ℝ × ℝ), _ := fun w =>
    jpm_iff (a1 := E.t1 w.1.1 - w.2.1) (a2 := E.t2 w.1.1 - w.2.2) (E.h1 w.1) (E.h2 w.1)
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · have : E.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (false, false)) = {w | _ ∧ _} :=
      Set.ext fun w => (e w).1
    rw [this]; exact (measurableSet_le a o).inter (measurableSet_le b o)
  · have : E.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (false, true)) = {w | _ ∧ _ ∧ _} :=
      Set.ext fun w => (e w).2.2.1
    rw [this]
    exact (measurableSet_le o b).inter ((measurableSet_le a b).inter (measurableSet_le a (c.add d)))
  · have : E.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (true, false)) = {w | _ ∧ _ ∧ _} :=
      Set.ext fun w => (e w).2.1
    rw [this]
    exact (measurableSet_le o a).inter ((measurableSet_le b a).inter (measurableSet_le b (c.add d)))
  · have : E.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (true, true)) = {w | _ ∧ _} :=
      Set.ext fun w => (e w).2.2.2
    rw [this]; exact (measurableSet_le (c.add d) a).inter (measurableSet_le (c.add d) b)

theorem meas_pr {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F] {R : ℝ → ℝ → ℝ → ℝ → Prop}
    (hR : MeasurableSet (E.ev R)) : Measurable (E.pr F R) :=
  (measurable_measure_prodMk_left hR).ennreal_toReal

theorem pr_nonneg (F : Measure (ℝ × ℝ)) (R : ℝ → ℝ → ℝ → ℝ → Prop) (z : X × N) : 0 ≤ E.pr F R z :=
  measureReal_nonneg

/-- Off a null event there are no ties. -/
theorem nt_ae {F : Measure (ℝ × ℝ)} (hF : NoTies F) (z : X × N) :
    ∀ᵐ e ∂F, NT (E.t1 z.1 - e.1) (E.t2 z.1 - e.2) (E.D1 z) (E.D2 z) := by
  have c1 : ∀ c, ∀ᵐ e ∂F, e.1 ≠ c := fun c => by simpa [ae_iff] using hF.c1 c
  have c2 : ∀ c, ∀ᵐ e ∂F, e.2 ≠ c := fun c => by simpa [ae_iff] using hF.c2 c
  have c3 : ∀ c, ∀ᵐ e ∂F, e.2 - e.1 ≠ c := fun c => by simpa [ae_iff] using hF.c3 c
  filter_upwards [c1 (E.t1 z.1), c2 (E.t2 z.1), c3 (E.t2 z.1 - E.t1 z.1), c1 (E.t1 z.1 - E.D1 z),
    c2 (E.t2 z.1 - E.D2 z), c1 (E.t1 z.1 - (E.D1 z + E.D2 z)), c2 (E.t2 z.1 - (E.D1 z + E.D2 z))]
    with e q1 q2 q3 q4 q5 q6 q7
  exact ⟨fun h => q1 (by linarith), fun h => q2 (by linarith), fun h => q3 (by linarith),
    fun h => q4 (by linarith), fun h => q5 (by linarith), fun h => q6 (by linarith),
    fun h => q7 (by linarith)⟩

end Env

/-- A PSNE always exists. -/
theorem psne_exists {a1 a2 d1 d2 : ℝ} (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) :
    ∃ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y := by
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := d1) (e2 := d2)
  rcases le_total a1 0 with a | a
  · rcases le_total a2 0 with b | b
    · exact ⟨_, p00.2 ⟨a, b⟩⟩
    · exact ⟨_, p01.2 ⟨by linarith, b⟩⟩
  · rcases le_total a2 d2 with b | b
    · exact ⟨_, p10.2 ⟨a, b⟩⟩
    · rcases le_total a1 d1 with c | c
      · exact ⟨_, p01.2 ⟨c, by linarith⟩⟩
      · exact ⟨_, p11.2 ⟨c, b⟩⟩

/-- Selection mechanisms that satisfy Assumption B1. `pi (x,n)` is the probability of JPM, which does not
depend on `e`. Given JPM the outcome maximizes the joint payoff, given PSNE it is an equilibrium, and the
selection among equilibria (and at ties) is unrestricted: it may depend on `(x,n,e)` and be random. -/
structure Mech (E : Env X N) where
  pi : X × N → ℝ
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

/-- Probability of `y` given `(x,n,e)`. -/
def Mech.out {E : Env X N} (m : Mech E) (y : Bool × Bool) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  m.pi w.1 * m.rC y w + (1 - m.pi w.1) * m.rN y w

/-- Probability of `y` given `(x,n)`. -/
noncomputable def Mech.cond {E : Env X N} (m : Mech E) (F : Measure (ℝ × ℝ)) (y : Bool × Bool)
    (z : X × N) : ℝ := ∫ e, m.out y (z, e) ∂F

/-- Probability of `y` given `x`: the distribution of the outcome that the model generates. -/
noncomputable def Mech.gen {E : Env X N} (m : Mech E) (F : Measure (ℝ × ℝ)) (κ : Measure N)
    (y : Bool × Bool) (x : X) : ℝ := ∫ n, m.cond F y (x, n) ∂κ

section Pred
variable (E : Env X N) (F : Measure (ℝ × ℝ))

/-- The probability that neither player enters, `Pr(ε₁ > t₁, ε₂ > t₂)`. -/
noncomputable def P0 (x : X) : ℝ := F.real {e | E.t1 x < e.1 ∧ E.t2 x < e.2}

/-- JPM prediction. -/
noncomputable def pC (y : Bool × Bool) (z : X × N) : ℝ := E.pr F (RJ y) z
/-- Prediction of PSNE when `(1,0)` is selected in the region of multiple equilibria. -/
noncomputable def pN1 (y : Bool × Bool) (z : X × N) : ℝ :=
  E.pr F (RU y) z + if y = (true, false) then E.pr F RM z else 0
/-- Prediction of PSNE when `(0,1)` is selected there. -/
noncomputable def pN2 (y : Bool × Bool) (z : X × N) : ℝ :=
  E.pr F (RU y) z + if y = (false, true) then E.pr F RM z else 0

end Pred

theorem sum_supp_one {r : Bool × Bool → ℝ} (h1 : ∑ y, r y = 1) {y0 : Bool × Bool}
    (hs : ∀ y, y ≠ y0 → r y = 0) (y : Bool × Bool) : r y = if y = y0 then 1 else 0 := by
  rw [Finset.sum_eq_single y0 (fun y _ h => hs y h) (by simp)] at h1
  split_ifs with h
  · rw [h, h1]
  · exact hs y h

section Integrals
variable {E : Env X N} {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F]

theorem Mech.C_le (m : Mech E) (y w) : m.rC y w ≤ 1 := by
  rw [← m.C1 w]; exact Finset.single_le_sum (fun i _ => m.C0 i w) (Finset.mem_univ y)
theorem Mech.N_le (m : Mech E) (y w) : m.rN y w ≤ 1 := by
  rw [← m.N1 w]; exact Finset.single_le_sum (fun i _ => m.N0 i w) (Finset.mem_univ y)

theorem int_ind {S : Set ((X × N) × (ℝ × ℝ))} (hS : MeasurableSet S) (z : X × N) :
    ∫ e, S.indicator (fun _ => (1 : ℝ)) (z, e) ∂F = F.real {e | (z, e) ∈ S} := by
  have : (fun e => S.indicator (fun _ => (1 : ℝ)) (z, e)) = ({e | (z, e) ∈ S}).indicator fun _ => 1 := by
    funext e; simp [Set.indicator]
  rw [this, integral_indicator_const _ (show MeasurableSet {e | (z, e) ∈ S} from measurable_prodMk_left hS)]; simp

/-- Given JPM, the distribution of the outcome is the JPM prediction, whatever happens at ties. -/
theorem int_rC (hF : NoTies F) (m : Mech E) (y : Bool × Bool) (z : X × N) :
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

/-- The probability that `(1,0)` is selected in the region of multiple equilibria. -/
noncomputable def Mech.I (m : Mech E) (F : Measure (ℝ × ℝ)) (z : X × N) : ℝ :=
  ∫ e, (E.ev RM).indicator (m.rN (true, false)) (z, e) ∂F

theorem int_rN (hF : NoTies F) (m : Mech E) (y : Bool × Bool) (z : X × N) :
    ∫ e, m.rN y (z, e) ∂F = E.pr F (RU y) z +
      (if y = (true, false) then m.I F z else if y = (false, true) then E.pr F RM z - m.I F z else 0) := by
  have ptw : ∀ᵐ e ∂F, m.rN y (z, e) = (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e) +
      (if y = (true, false) then (E.ev RM).indicator (m.rN (true, false)) (z, e) else
        if y = (false, true) then (E.ev RM).indicator (fun _ => (1 : ℝ)) (z, e)
          - (E.ev RM).indicator (m.rN (true, false)) (z, e) else 0) := by
    filter_upwards [E.nt_ae hF z] with e n
    have reg := psne_region (E.h1 z) (E.h2 z) n
    by_cases hM : (z, e) ∈ E.ev RM
    · have hU : ∀ y, (z, e) ∉ E.ev (RU y) := fun y h =>
        (ru_excl (z := y) (E.h1 z) (E.h2 z) h).2 hM
      have z0 : ∀ y, y ≠ (true, false) → y ≠ (false, true) → m.rN y (z, e) = 0 := by
        intro y a b
        refine m.Ns y (z, e) fun h => ?_
        rcases (reg y).1 h with h | ⟨-, h⟩
        · exact hU y h
        · exact h.elim a b
      have s := m.N1 (z, e)
      have s' : m.rN (true, false) (z, e) + m.rN (false, true) (z, e) = 1 := by
        rw [← s, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, z0 (true, true) (by decide) (by decide),
          z0 (false, false) (by decide) (by decide)]
        ring
      rw [Set.indicator_of_notMem (hU y), zero_add]
      simp only [Set.indicator_of_mem hM]
      split_ifs with a b
      · rw [a]
      · rw [b]; linarith
      · exact z0 y a b
    · simp only [Set.indicator_of_notMem hM, sub_zero, ite_self, add_zero]
      obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := n
      obtain ⟨y0, hy0, hu⟩ := psne_unique (E.h1 z) (E.h2 z) n1 n2 n4 n5
        fun h => hM ⟨h.1.le, h.2.1, h.2.2.1.le, h.2.2.2⟩
      rw [sum_supp_one (m.N1 (z, e)) (y0 := y0) fun y' h => m.Ns y' (z, e) fun h' => h (hu y' h')]
      have i : ∀ y, (z, e) ∈ E.ev (RU y) ↔ y = y0 := fun y =>
        ⟨fun h => hu y ((reg y).2 (Or.inl h)), fun h => by
          subst h; exact ((reg _).1 hy0).resolve_right fun h => hM h.1⟩
      by_cases h : y = y0
      · rw [Set.indicator_of_mem ((i y).2 h), ite_eq_left h]
      · rw [Set.indicator_of_notMem (fun h' => h ((i y).1 h')), ite_eq_right h]
  have sec : Measurable fun e : ℝ × ℝ => (z, e) := measurable_prodMk_left
  have iU : Integrable (fun e => (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e)) F :=
    integrable_of_bdd ((measurable_const.indicator (E.meas_RU y)).comp sec) 1 fun e => by
      simp only [Set.indicator]; split_ifs <;> simp
  have iM : Integrable (fun e => (E.ev RM).indicator (fun _ => (1 : ℝ)) (z, e)) F :=
    integrable_of_bdd ((measurable_const.indicator E.meas_RM).comp sec) 1 fun e => by
      simp only [Set.indicator]; split_ifs <;> simp
  have iI : Integrable (fun e => (E.ev RM).indicator (m.rN (true, false)) (z, e)) F :=
    integrable_of_bdd (((m.mN _).indicator E.meas_RM).comp sec) 1 fun e => by
      simp only [Set.indicator]; split_ifs
      · rw [abs_of_nonneg (m.N0 _ _)]; exact m.N_le _ _
      · simp
  rw [integral_congr_ae ptw]
  split_ifs
  · rw [integral_add iU iI, int_ind (E.meas_RU y)]; rfl
  · have iMI : Integrable (fun e => (E.ev RM).indicator (fun _ => (1 : ℝ)) (z, e)
        - (E.ev RM).indicator (m.rN (true, false)) (z, e)) F := iM.sub iI
    rw [integral_add iU iMI, integral_sub iM iI, int_ind (E.meas_RU y), int_ind E.meas_RM]; rfl
  · simp only [add_zero]; rw [int_ind (E.meas_RU y)]; rfl

theorem Mech.I_bdd (m : Mech E) (z : X × N) : 0 ≤ m.I F z ∧ m.I F z ≤ E.pr F RM z := by
  have sec : Measurable fun e : ℝ × ℝ => (z, e) := measurable_prodMk_left
  refine ⟨integral_nonneg fun e => Set.indicator_nonneg (fun _ _ => m.N0 _ _) _, ?_⟩
  rw [Env.pr, ← int_ind E.meas_RM]
  refine integral_mono (integrable_of_bdd (((m.mN _).indicator E.meas_RM).comp sec) 1 fun e => ?_)
    (integrable_of_bdd ((measurable_const.indicator E.meas_RM).comp sec) 1 fun e => ?_) fun e => ?_
  · simp only [Set.indicator]; split_ifs
    · rw [abs_of_nonneg (m.N0 _ _)]; exact m.N_le _ _
    · simp
  · simp only [Set.indicator]; split_ifs <;> simp
  · simp only [Set.indicator]; split_ifs
    · exact m.N_le _ _
    · exact le_rfl

theorem Mech.mI (m : Mech E) : Measurable (m.I F) :=
  ((m.mN _).indicator E.meas_RM).stronglyMeasurable.integral_prod_right'.measurable

/-- The probability of selecting `(1,0)` in the region of multiplicity, given that region. -/
noncomputable def Mech.om (m : Mech E) (F : Measure (ℝ × ℝ)) (z : X × N) : ℝ := m.I F z / E.pr F RM z

theorem Mech.om_bdd (m : Mech E) (z : X × N) :
    0 ≤ m.om F z ∧ m.om F z ≤ 1 ∧ m.om F z * E.pr F RM z = m.I F z := by
  obtain ⟨a, b⟩ := m.I_bdd (F := F) z
  have c := E.pr_nonneg F RM z
  refine ⟨div_nonneg a c, div_le_one_of_le₀ b c, ?_⟩
  by_cases h : E.pr F RM z = 0
  · rw [h, mul_zero]; linarith
  · exact div_mul_cancel₀ _ h

theorem Mech.cond_eq' (hF : NoTies F) (m : Mech E) (y : Bool × Bool) (z : X × N) :
    m.cond F y z = m.pi z * pC E F y z + (1 - m.pi z) * (E.pr F (RU y) z +
      (if y = (true, false) then m.I F z else if y = (false, true) then E.pr F RM z - m.I F z else 0)) := by
  have sec : Measurable fun e : ℝ × ℝ => (z, e) := measurable_prodMk_left
  have iC : Integrable (fun e => m.rC y (z, e)) F := integrable_of_bdd ((m.mC y).comp sec) 1 fun e => by
    rw [abs_of_nonneg (m.C0 _ _)]; exact m.C_le _ _
  have iN : Integrable (fun e => m.rN y (z, e)) F := integrable_of_bdd ((m.mN y).comp sec) 1 fun e => by
    rw [abs_of_nonneg (m.N0 _ _)]; exact m.N_le _ _
  simp only [Mech.cond, Mech.out]
  rw [integral_add (iC.const_mul _) (iN.const_mul _), integral_const_mul, integral_const_mul,
    int_rC hF, int_rN hF]

/-- **The set of predictions given `(x,n)`, first half.** Given `(x,n)`, the distribution of the outcome is a convex
combination of the three vertices, with weights that are measurable in `(x,n)`. -/
theorem Mech.cond_eq (hF : NoTies F) (m : Mech E) (y : Bool × Bool) (z : X × N) :
    m.cond F y z = m.pi z * pC E F y z +
      (1 - m.pi z) * (m.om F z * pN1 E F y z + (1 - m.om F z) * pN2 E F y z) := by
  rw [m.cond_eq' hF, pN1, pN2, ← (m.om_bdd (F := F) z).2.2]
  by_cases a : y = (true, false)
  · have b : y ≠ (false, true) := by rw [a]; decide
    simp only [a, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq, and_true, true_and, and_false, false_and, and_self, ite_true, ite_false, add_zero]; ring
  · by_cases b : y = (false, true)
    · simp only [b, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq, and_true, true_and, and_false, false_and, and_self, ite_true, ite_false, add_zero]; ring
    · simp only [a, b, ite_false]; ring

/-- **The set of predictions given `(x,n)`, second half.** Every pair of measurable functions `(π, ω)` with values in
`[0,1]` is generated by selection mechanisms that satisfy Assumption B1. -/
theorem exists_mech (hF : NoTies F) (pi om : X × N → ℝ) (mp : Measurable pi) (mo : Measurable om)
    (p0 : ∀ z, 0 ≤ pi z) (p1 : ∀ z, pi z ≤ 1) (o0 : ∀ z, 0 ≤ om z) (o1 : ∀ z, om z ≤ 1) :
    ∃ m : Mech E, m.pi = pi ∧ ∀ y z, m.cond F y z = pi z * pC E F y z +
      (1 - pi z) * (om z * pN1 E F y z + (1 - om z) * pN2 E F y z) := by
  obtain ⟨sC, c1, c2, c3, c4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 y) E.meas_jpm
    (fun w => jpm_exists (E.h1 w.1) (E.h2 w.1))
  obtain ⟨sN, n1, n2, n3, n4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => E.ev fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) y) E.meas_psne
    (fun w => psne_exists (E.h1 w.1) (E.h2 w.1))
  classical
  let c : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun y w =>
    if y = (true, false) then om w.1 else if y = (false, true) then 1 - om w.1 else 0
  have mc : ∀ y, Measurable (c y) := by
    intro y
    by_cases a : y = (true, false)
    · simp only [c, a, ite_true]; exact mo.comp measurable_fst
    · by_cases b : y = (false, true)
      · simp only [c, b]; simp; exact measurable_const.sub (mo.comp measurable_fst)
      · simp only [c, a, b, ite_false]; exact measurable_const
  let m : Mech E :=
    { pi := pi
      rC := sC
      rN := fun y => (E.ev RM).piecewise (c y) (sN y)
      mpi := mp
      pi0 := p0
      pi1 := p1
      mC := c1
      mN := fun y => (mc y).piecewise E.meas_RM (n1 y)
      C0 := c2
      N0 := by
        intro y w
        by_cases h : w ∈ E.ev RM
        · rw [Set.piecewise_eq_of_mem _ _ _ h]; simp only [c]
          split_ifs
          · exact o0 _
          · linarith [o1 w.1]
          · exact le_rfl
        · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact n2 y w
      C1 := c3
      N1 := by
        intro w
        by_cases h : w ∈ E.ev RM
        · simp only [Set.piecewise_eq_of_mem _ _ _ h, c]
          rw [Fintype.sum_prod_type]; simp
        · simp only [Set.piecewise_eq_of_notMem _ _ _ h]; exact n3 w
      Cs := c4
      Ns := by
        intro y w hw
        by_cases h : w ∈ E.ev RM
        · rw [Set.piecewise_eq_of_mem _ _ _ h]; simp only [c]
          obtain ⟨q1, q2, q3, q4⟩ := id h
          split_ifs with a b
          · exact absurd (show w ∈ E.ev _ from by
              rw [a]; exact psne_iff.2.1.2 ⟨q1, q4.le⟩) hw
          · exact absurd (show w ∈ E.ev _ from by
              rw [b]; exact psne_iff.2.2.1.2 ⟨q2.le, q3⟩) hw
          · rfl
        · rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact n4 y w hw }
  refine ⟨m, rfl, fun y z => ?_⟩
  have hI : m.I F z = om z * E.pr F RM z := by
    rw [Mech.I, Env.pr, ← int_ind E.meas_RM, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    by_cases h : (z, e) ∈ E.ev RM
    · simp only [Set.indicator_of_mem h, m, Set.piecewise_eq_of_mem _ _ _ h, c, ite_true, mul_one]
    · simp only [Set.indicator_of_notMem h, mul_zero]
  rw [m.cond_eq' hF, hI, pN1, pN2]
  change pi z * _ + (1 - pi z) * _ = _
  by_cases a : y = (true, false)
  · simp only [a, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq, and_true, true_and, and_false, false_and, and_self, ite_true, ite_false, add_zero]; ring
  · by_cases b : y = (false, true)
    · simp only [b, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq, and_true, true_and, and_false, false_and, and_self, ite_true, ite_false, add_zero]; ring
    · simp only [a, b, ite_false]; ring

end Integrals

end EntryGame
