import EntryGame.Gains37

/-! The gain from deviating from optimal joint play, for expectations.

At `w = ((x, ν), ε)`, `y^C` is an outcome of optimal joint play, `u_p^C` is player `p`'s payoff under it and
`u_p^dev` the payoff of the best response to the rival's action. With `t_p` and `ε_p` of finite mean and
nonnegative effects: `u_p^C ≥ 0`, both expectations exist, `E[u_p^dev] ≥ E[u_p^C]`, the difference is the
expectation of `[a_p - Δ_p]_+ 1{y_p^C = 0, y_{-p}^C = 1}`, and, if there are no ties, `E[u_p^C] > 0` if and
only if optimal joint play assigns player `p` to the market with positive probability. The selection of the
outcome of optimal joint play at ties is any measurable one; `jsel` is one such selection. -/

set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped ENNReal

namespace EntryGame

/-- An outcome of optimal joint play, chosen by a fixed rule at ties. -/
noncomputable def jsel (a1 a2 d1 d2 : ℝ) : Bool × Bool :=
  if a1 ≤ 0 ∧ a2 ≤ 0 then (false, false) else if d1 + d2 ≤ a1 ∧ d1 + d2 ≤ a2 then (true, true)
  else if a2 ≤ a1 then (true, false) else (false, true)

section given
variable {a1 a2 d1 d2 : ℝ}

lemma jsel_jpm (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) : IsJPM a1 a2 d1 d2 (jsel a1 a2 d1 d2) := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  unfold jsel
  split_ifs with c1 c2 c3
  · exact j00.2 c1
  · exact j11.2 c2
  · refine j10.2 ⟨?_, c3, ?_⟩
    · by_contra h; exact c1 ⟨by linarith, by linarith⟩
    · by_contra h; exact c2 ⟨by linarith, by linarith⟩
  · refine j01.2 ⟨?_, by linarith, ?_⟩
    · by_contra h; exact c1 ⟨by linarith, by linarith⟩
    · by_contra h; exact c2 ⟨by linarith, by linarith⟩

lemma u1_le_abs (h1 : 0 ≤ d1) (y : Bool × Bool) : u1 a1 d1 y ≤ |a1| := by
  have := le_abs_self a1; have := abs_nonneg a1
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp [u1, pay] <;> linarith

lemma u2_le_abs (h2 : 0 ≤ d2) (y : Bool × Bool) : u2 a2 d2 y ≤ |a2| := by
  have := le_abs_self a2; have := abs_nonneg a2
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp [u2, pay] <;> linarith

lemma dev1_bounds (h1 : 0 ≤ d1) (y : Bool × Bool) : 0 ≤ dev1 a1 d1 y ∧ dev1 a1 d1 y ≤ |a1| := by
  have := le_abs_self a1; have := abs_nonneg a1
  refine ⟨le_max_right _ _, max_le ?_ this⟩
  split_ifs <;> linarith

lemma dev2_bounds (h2 : 0 ≤ d2) (y : Bool × Bool) : 0 ≤ dev2 a2 d2 y ∧ dev2 a2 d2 y ≤ |a2| := by
  have := le_abs_self a2; have := abs_nonneg a2
  refine ⟨le_max_right _ _, max_le ?_ this⟩
  split_ifs <;> linarith

lemma u_le_dev (y : Bool × Bool) : u1 a1 d1 y ≤ dev1 a1 d1 y ∧ u2 a2 d2 y ≤ dev2 a2 d2 y := by
  obtain ⟨⟨m1, -⟩, ⟨m2, -⟩⟩ := dev_isMax (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2) y
  exact ⟨m1 y.1, m2 y.2⟩

/-- Under optimal joint play and without ties, player 1 earns a positive payoff exactly when it enters. -/
lemma u1_pos_iff (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (n : NT a1 a2 d1 d2) {y : Bool × Bool}
    (hy : IsJPM a1 a2 d1 d2 y) : 0 < u1 a1 d1 y ↔ y.1 = true := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨n1, -, -, n4, -⟩ := n
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · simp [u1, pay]
  · simp [u1, pay]
  · obtain ⟨p, -, -⟩ := j10.1 hy
    simp only [u1, pay, ite_true, Bool.false_eq_true, ite_false, iff_true]
    exact lt_of_le_of_ne p (Ne.symm n1)
  · obtain ⟨p, -⟩ := j11.1 hy
    simp only [u1, pay, ite_true, iff_true]
    have : d1 ≤ a1 := by linarith
    exact sub_pos.2 (lt_of_le_of_ne this (Ne.symm n4))

/-- The same for player 2. -/
lemma u2_pos_iff (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (n : NT a1 a2 d1 d2) {y : Bool × Bool}
    (hy : IsJPM a1 a2 d1 d2 y) : 0 < u2 a2 d2 y ↔ y.2 = true := by
  obtain ⟨j00, j10, j01, j11⟩ := jpm_iff (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨-, n2, -, -, n5, -⟩ := n
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · simp [u2, pay]
  · obtain ⟨p, -, -⟩ := j01.1 hy
    simp only [u2, pay, ite_true, Bool.false_eq_true, ite_false, iff_true]
    exact lt_of_le_of_ne p (Ne.symm n2)
  · simp [u2, pay]
  · obtain ⟨-, p⟩ := j11.1 hy
    simp only [u2, pay, ite_true, iff_true]
    have : d2 ≤ a2 := by linarith
    exact sub_pos.2 (lt_of_le_of_ne this (Ne.symm n5))

end given

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

namespace Env
variable (E : Env X N)

/-- Player 1's payoff at the outcome `s w` -/
noncomputable def uC1 (s : (X × N) × (ℝ × ℝ) → Bool × Bool) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  u1 (E.t1 w.1.1 - w.2.1) (E.D1 w.1) (s w)
noncomputable def uC2 (s : (X × N) × (ℝ × ℝ) → Bool × Bool) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  u2 (E.t2 w.1.1 - w.2.2) (E.D2 w.1) (s w)
/-- Player 1's payoff from the best response to the rival's action at `s w` -/
noncomputable def ud1 (s : (X × N) × (ℝ × ℝ) → Bool × Bool) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  dev1 (E.t1 w.1.1 - w.2.1) (E.D1 w.1) (s w)
noncomputable def ud2 (s : (X × N) × (ℝ × ℝ) → Bool × Bool) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  dev2 (E.t2 w.1.1 - w.2.2) (E.D2 w.1) (s w)

/-- The selection `jsel` is measurable and is an outcome of optimal joint play everywhere -/
lemma jsel_ok : Measurable (fun w : (X × N) × (ℝ × ℝ) =>
      jsel (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1)) ∧
    ∀ w : (X × N) × (ℝ × ℝ), IsJPM (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1)
      (jsel (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1)) := by
  refine ⟨?_, fun w => jsel_jpm (E.h1 w.1) (E.h2 w.1)⟩
  have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
  have o : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
  unfold jsel
  refine Measurable.ite ((measurableSet_le a o).inter (measurableSet_le b o)) measurable_const
    (Measurable.ite ((measurableSet_le (c.add d) a).inter (measurableSet_le (c.add d) b)) measurable_const
      (Measurable.ite (measurableSet_le b a) measurable_const measurable_const))

lemma meas_bool {Z : Type*} [MeasurableSpace Z] {p : Z → Bool} (hp : Measurable p) {f g : Z → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun z => if p z = true then f z else g z :=
  Measurable.ite (hp (measurableSet_singleton true)) hf hg

lemma meas_u {s : (X × N) × (ℝ × ℝ) → Bool × Bool} (hs : Measurable s) :
    Measurable (E.uC1 s) ∧ Measurable (E.uC2 s) ∧ Measurable (E.ud1 s) ∧ Measurable (E.ud2 s) := by
  have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
  have s1 : Measurable fun w => (s w).1 := measurable_fst.comp hs
  have s2 : Measurable fun w => (s w).2 := measurable_snd.comp hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold uC1 u1 pay
    exact meas_bool s1 (meas_bool s2 (a.sub c) a) measurable_const
  · unfold uC2 u2 pay
    exact meas_bool s2 (meas_bool s1 (b.sub d) b) measurable_const
  · unfold ud1 dev1
    exact ((a.sub (meas_bool s2 c measurable_const)).max measurable_const)
  · unfold ud2 dev2
    exact ((b.sub (meas_bool s1 d measurable_const)).max measurable_const)

section expect
variable {μ' : Measure X} [IsProbabilityMeasure μ'] {κ : Measure N} [IsProbabilityMeasure κ]
  {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F]

/-- **The gain from deviating, for expectations.** For any measurable selection `s` of outcomes of optimal
joint play (almost surely), with `t_p` and `ε_p` of finite mean: `u_p^C ≥ 0` almost surely, `u_p^C` and
`u_p^dev` have finite means, `E[u_p^dev] ≥ E[u_p^C]`, and `E[u_p^dev] - E[u_p^C]` is the expectation of
`[a_p - Δ_p]_+ 1{y_p^C = 0, y_{-p}^C = 1}`. -/
theorem expect_dev (ht1 : Integrable E.t1 μ') (ht2 : Integrable E.t2 μ')
    (he1 : Integrable (fun e : ℝ × ℝ => e.1) F) (he2 : Integrable (fun e : ℝ × ℝ => e.2) F)
    {s : (X × N) × (ℝ × ℝ) → Bool × Bool} (hs : Measurable s)
    (hJ : ∀ᵐ w ∂((μ'.prod κ).prod F),
      IsJPM (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) (s w)) :
    (∀ᵐ w ∂((μ'.prod κ).prod F), 0 ≤ E.uC1 s w ∧ 0 ≤ E.uC2 s w) ∧
    Integrable (E.uC1 s) ((μ'.prod κ).prod F) ∧ Integrable (E.uC2 s) ((μ'.prod κ).prod F) ∧
    Integrable (E.ud1 s) ((μ'.prod κ).prod F) ∧ Integrable (E.ud2 s) ((μ'.prod κ).prod F) ∧
    ∫ w, E.uC1 s w ∂((μ'.prod κ).prod F) ≤ ∫ w, E.ud1 s w ∂((μ'.prod κ).prod F) ∧
    ∫ w, E.uC2 s w ∂((μ'.prod κ).prod F) ≤ ∫ w, E.ud2 s w ∂((μ'.prod κ).prod F) ∧
    ∫ w, E.ud1 s w ∂((μ'.prod κ).prod F) - ∫ w, E.uC1 s w ∂((μ'.prod κ).prod F) =
      ∫ w, (if s w = (false, true) then max (E.t1 w.1.1 - w.2.1 - E.D1 w.1) 0 else 0)
        ∂((μ'.prod κ).prod F) ∧
    ∫ w, E.ud2 s w ∂((μ'.prod κ).prod F) - ∫ w, E.uC2 s w ∂((μ'.prod κ).prod F) =
      ∫ w, (if s w = (true, false) then max (E.t2 w.1.1 - w.2.2 - E.D2 w.1) 0 else 0)
        ∂((μ'.prod κ).prod F) := by
  obtain ⟨i1, i2⟩ := E.int_a (κ := κ) ht1 ht2 he1 he2
  obtain ⟨m1, m2, m3, m4⟩ := E.meas_u hs
  have nn : ∀ᵐ w ∂((μ'.prod κ).prod F), 0 ≤ E.uC1 s w ∧ 0 ≤ E.uC2 s w :=
    hJ.mono fun w hw => ⟨(dev_gain (E.h1 w.1) (E.h2 w.1) hw).2.2.1, (dev_gain (E.h1 w.1) (E.h2 w.1) hw).2.2.2⟩
  have iC1 : Integrable (E.uC1 s) ((μ'.prod κ).prod F) :=
    i1.abs.mono' m1.aestronglyMeasurable (nn.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; exact u1_le_abs (E.h1 w.1) _)
  have iC2 : Integrable (E.uC2 s) ((μ'.prod κ).prod F) :=
    i2.abs.mono' m2.aestronglyMeasurable (nn.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg hw.2]; exact u2_le_abs (E.h2 w.1) _)
  have iD1 : Integrable (E.ud1 s) ((μ'.prod κ).prod F) :=
    i1.abs.mono' m3.aestronglyMeasurable (ae_of_all _ fun w => by
      have := dev1_bounds (a1 := E.t1 w.1.1 - w.2.1) (E.h1 w.1) (s w)
      rw [Real.norm_eq_abs]; exact (abs_of_nonneg this.1).trans_le this.2)
  have iD2 : Integrable (E.ud2 s) ((μ'.prod κ).prod F) :=
    i2.abs.mono' m4.aestronglyMeasurable (ae_of_all _ fun w => by
      have := dev2_bounds (a2 := E.t2 w.1.1 - w.2.2) (E.h2 w.1) (s w)
      rw [Real.norm_eq_abs]; exact (abs_of_nonneg this.1).trans_le this.2)
  refine ⟨nn, iC1, iC2, iD1, iD2, integral_mono iC1 iD1 fun w => (u_le_dev (a1 := E.t1 w.1.1 - w.2.1) (a2 := E.t2 w.1.1 - w.2.2) (d1 := E.D1 w.1) (d2 := E.D2 w.1) (s w)).1,
    integral_mono iC2 iD2 fun w => (u_le_dev (a1 := E.t1 w.1.1 - w.2.1) (a2 := E.t2 w.1.1 - w.2.2) (d1 := E.D1 w.1) (d2 := E.D2 w.1) (s w)).2,
    ?_, ?_⟩
  · rw [← integral_sub iD1 iC1]
    exact integral_congr_ae (hJ.mono fun w hw => (dev_gain (E.h1 w.1) (E.h2 w.1) hw).1)
  · rw [← integral_sub iD2 iC2]
    exact integral_congr_ae (hJ.mono fun w hw => (dev_gain (E.h1 w.1) (E.h2 w.1) hw).2.1)

/-- **The positivity of the denominator.** With `t_p` and `ε_p` of finite mean and a distribution of `ε`
without ties, `E[u_p^C] > 0` if and only if optimal joint play assigns player `p` to the market with positive
probability. -/
theorem expect_uC_pos_iff (hF : NoTies F) (ht1 : Integrable E.t1 μ') (ht2 : Integrable E.t2 μ')
    (he1 : Integrable (fun e : ℝ × ℝ => e.1) F) (he2 : Integrable (fun e : ℝ × ℝ => e.2) F)
    {s : (X × N) × (ℝ × ℝ) → Bool × Bool} (hs : Measurable s)
    (hJ : ∀ᵐ w ∂((μ'.prod κ).prod F),
      IsJPM (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) (s w)) :
    (0 < ∫ w, E.uC1 s w ∂((μ'.prod κ).prod F) ↔ 0 < (μ'.prod κ).prod F {w | (s w).1 = true}) ∧
    (0 < ∫ w, E.uC2 s w ∂((μ'.prod κ).prod F) ↔ 0 < (μ'.prod κ).prod F {w | (s w).2 = true}) := by
  obtain ⟨nn, iC1, iC2, -⟩ := E.expect_dev ht1 ht2 he1 he2 hs hJ
  have mNT : MeasurableSet (E.ev NT) := by
    have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
    have z : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
    exact (measurableSet_eq_fun a z).compl.inter ((measurableSet_eq_fun b z).compl.inter
      ((measurableSet_eq_fun a b).compl.inter ((measurableSet_eq_fun a c).compl.inter
      ((measurableSet_eq_fun b d).compl.inter ((measurableSet_eq_fun a (c.add d)).compl.inter
      (measurableSet_eq_fun b (c.add d)).compl)))))
  have nt : ∀ᵐ w ∂((μ'.prod κ).prod F), w ∈ E.ev NT :=
    (Measure.ae_prod_iff_ae_ae (p := fun w => w ∈ E.ev NT) mNT).2
      (Eventually.of_forall fun z => E.nt_ae hF z)
  constructor
  · rw [integral_pos_iff_support_of_nonneg_ae (nn.mono fun w hw => hw.1) iC1]
    have hae : Function.support (E.uC1 s) =ᵐ[(μ'.prod κ).prod F] {w | (s w).1 = true} := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [nt, hJ, nn] with w hw hj hn
      have hw' : NT (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) := hw
      have key := u1_pos_iff (E.h1 w.1) (E.h2 w.1) hw' hj
      simp only [Function.mem_support]
      rw [← key]
      exact ⟨fun h => lt_of_le_of_ne hn.1 (Ne.symm h), fun h => h.ne'⟩
    rw [measure_congr hae]
  · rw [integral_pos_iff_support_of_nonneg_ae (nn.mono fun w hw => hw.2) iC2]
    have hae : Function.support (E.uC2 s) =ᵐ[(μ'.prod κ).prod F] {w | (s w).2 = true} := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [nt, hJ, nn] with w hw hj hn
      have hw' : NT (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) := hw
      have key := u2_pos_iff (E.h1 w.1) (E.h2 w.1) hw' hj
      simp only [Function.mem_support]
      rw [← key]
      exact ⟨fun h => lt_of_le_of_ne hn.2 (Ne.symm h), fun h => h.ne'⟩
    rw [measure_congr hae]

end expect
end Env

end EntryGame
