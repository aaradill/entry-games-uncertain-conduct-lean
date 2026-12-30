import EntryGame.Final

/-! The expected joint payoffs under optimal joint play and under pure-strategy Nash equilibrium, and the bounds
on the percentage gain from optimal joint play, for expectations and not for given numbers.

The expectations are taken under the distribution `(μ' ⊗ κ) ⊗ F` of `((x, ν), ε)`, where `μ'` is any
distribution of the covariates (for instance, the distribution of the covariates other than one component,
with that component fixed at a value), `κ` is the distribution of `ν` and `F` that of `ε`. The payoff of player
`p` from entering alone is `a_p = t_p(x) - ε_p`, and `t_p` and `ε_p` are assumed to have finite means. -/

set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped ENNReal

namespace EntryGame

/-! ### Joint payoffs for given payoffs -/

/-- The largest of the four values -/
def max4 (f : Bool × Bool → ℝ) : ℝ :=
  max (max (f (false, false)) (f (true, false))) (max (f (false, true)) (f (true, true)))

/-- The smallest of the four values -/
def min4 (f : Bool × Bool → ℝ) : ℝ :=
  min (min (f (false, false)) (f (true, false))) (min (f (false, true)) (f (true, true)))

lemma le_max4 (f : Bool × Bool → ℝ) (y : Bool × Bool) : f y ≤ max4 f := by
  obtain ⟨y1, y2⟩ := y
  unfold max4
  cases y1 <;> cases y2
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_right _ _)

lemma min4_le (f : Bool × Bool → ℝ) (y : Bool × Bool) : min4 f ≤ f y := by
  obtain ⟨y1, y2⟩ := y
  unfold min4
  cases y1 <;> cases y2
  · exact min_le_of_left_le (min_le_left _ _)
  · exact min_le_of_right_le (min_le_left _ _)
  · exact min_le_of_left_le (min_le_right _ _)
  · exact min_le_of_right_le (min_le_right _ _)

lemma max4_mem (f : Bool × Bool → ℝ) : ∃ y, max4 f = f y := by
  unfold max4
  rcases max_choice (max (f (false, false)) (f (true, false))) (max (f (false, true)) (f (true, true)))
    with h | h <;> rw [h]
  · rcases max_choice (f (false, false)) (f (true, false)) with h' | h' <;> rw [h']
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  · rcases max_choice (f (false, true)) (f (true, true)) with h' | h' <;> rw [h']
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

lemma min4_mem (f : Bool × Bool → ℝ) : ∃ y, min4 f = f y := by
  unfold min4
  rcases min_choice (min (f (false, false)) (f (true, false))) (min (f (false, true)) (f (true, true)))
    with h | h <;> rw [h]
  · rcases min_choice (f (false, false)) (f (true, false)) with h' | h' <;> rw [h']
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  · rcases min_choice (f (false, true)) (f (true, true)) with h' | h' <;> rw [h']
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- The joint payoff under optimal joint play: the largest joint payoff over the four outcomes -/
noncomputable def JC (a1 a2 d1 d2 : ℝ) : ℝ := max4 (W a1 a2 d1 d2)

open Classical in
/-- The highest joint payoff among the pure-strategy Nash equilibria -/
noncomputable def JNEhi (a1 a2 d1 d2 : ℝ) : ℝ :=
  max4 fun y => if IsPSNE (u1 a1 d1) (u2 a2 d2) y then W a1 a2 d1 d2 y else 0

open Classical in
/-- The lowest joint payoff among the pure-strategy Nash equilibria -/
noncomputable def JNElo (a1 a2 d1 d2 : ℝ) : ℝ :=
  min4 fun y => if IsPSNE (u1 a1 d1) (u2 a2 d2) y then W a1 a2 d1 d2 y else JC a1 a2 d1 d2

section given
variable {a1 a2 d1 d2 : ℝ}

lemma W_le_abs (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (y : Bool × Bool) : W a1 a2 d1 d2 y ≤ |a1| + |a2| := by
  obtain ⟨w00, w10, w01, w11⟩ := W_values (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2)
  have := le_abs_self a1; have := le_abs_self a2; have := abs_nonneg a1; have := abs_nonneg a2
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · rw [w00]; linarith
  · rw [w01]; linarith
  · rw [w10]; linarith
  · rw [w11]; linarith

/-- `JC` is the joint payoff of the outcomes of optimal joint play. -/
lemma JC_spec : (∀ y, W a1 a2 d1 d2 y ≤ JC a1 a2 d1 d2) ∧
    ∃ y, IsJPM a1 a2 d1 d2 y ∧ JC a1 a2 d1 d2 = W a1 a2 d1 d2 y := by
  refine ⟨fun y => le_max4 _ y, ?_⟩
  obtain ⟨y, hy⟩ := max4_mem (W a1 a2 d1 d2)
  refine ⟨y, ?_, hy⟩
  intro z
  have := le_max4 (W a1 a2 d1 d2) z
  rw [hy] at this
  exact this

lemma JC_bounds (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) : 0 ≤ JC a1 a2 d1 d2 ∧ JC a1 a2 d1 d2 ≤ |a1| + |a2| := by
  refine ⟨?_, ?_⟩
  · have := le_max4 (W a1 a2 d1 d2) (false, false)
    rw [W_values.1] at this
    exact this
  · obtain ⟨y, hy⟩ := max4_mem (W a1 a2 d1 d2)
    unfold JC
    rw [hy]
    exact W_le_abs h1 h2 y

/-- `JNEhi` is the highest joint payoff among the equilibria, and it is attained by one of them. -/
lemma JNEhi_spec (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) :
    (∀ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y → W a1 a2 d1 d2 y ≤ JNEhi a1 a2 d1 d2) ∧
    ∃ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y ∧ JNEhi a1 a2 d1 d2 = W a1 a2 d1 d2 y := by
  classical
  have up : ∀ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y → W a1 a2 d1 d2 y ≤ JNEhi a1 a2 d1 d2 := by
    intro y hy
    have := le_max4 (fun y => if IsPSNE (u1 a1 d1) (u2 a2 d2) y then W a1 a2 d1 d2 y else 0) y
    simpa [JNEhi, hy] using this
  refine ⟨up, ?_⟩
  obtain ⟨y0, hy0⟩ :=
    max4_mem (fun y => if IsPSNE (u1 a1 d1) (u2 a2 d2) y then W a1 a2 d1 d2 y else 0)
  by_cases p : IsPSNE (u1 a1 d1) (u2 a2 d2) y0
  · exact ⟨y0, p, by simpa [JNEhi, p] using hy0⟩
  · obtain ⟨ys, hs⟩ := psne_exists (a1 := a1) (a2 := a2) h1 h2
    have e : JNEhi a1 a2 d1 d2 = 0 := by simpa [JNEhi, p] using hy0
    have k1 := up ys hs
    have k2 := (psne_nonneg hs).2.2
    exact ⟨ys, hs, by linarith⟩

/-- `JNElo` is the lowest joint payoff among the equilibria, and it is attained by one of them. -/
lemma JNElo_spec (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) :
    (∀ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y → JNElo a1 a2 d1 d2 ≤ W a1 a2 d1 d2 y) ∧
    ∃ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y ∧ JNElo a1 a2 d1 d2 = W a1 a2 d1 d2 y := by
  classical
  have dn : ∀ y, IsPSNE (u1 a1 d1) (u2 a2 d2) y → JNElo a1 a2 d1 d2 ≤ W a1 a2 d1 d2 y := by
    intro y hy
    have := min4_le
      (fun y => if IsPSNE (u1 a1 d1) (u2 a2 d2) y then W a1 a2 d1 d2 y else JC a1 a2 d1 d2) y
    simpa [JNElo, hy] using this
  refine ⟨dn, ?_⟩
  obtain ⟨y0, hy0⟩ :=
    min4_mem (fun y => if IsPSNE (u1 a1 d1) (u2 a2 d2) y then W a1 a2 d1 d2 y else JC a1 a2 d1 d2)
  by_cases p : IsPSNE (u1 a1 d1) (u2 a2 d2) y0
  · exact ⟨y0, p, by simpa [JNElo, p] using hy0⟩
  · obtain ⟨ys, hs⟩ := psne_exists (a1 := a1) (a2 := a2) h1 h2
    have e : JNElo a1 a2 d1 d2 = JC a1 a2 d1 d2 := by simpa [JNElo, p] using hy0
    have k1 := dn ys hs
    have k2 := (JC_spec (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2)).1 ys
    exact ⟨ys, hs, by linarith⟩

/-- The order of the joint payoffs: `0 ≤ JNElo ≤ JNEhi ≤ JC ≤ |a1| + |a2|`. -/
lemma J_order (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) :
    0 ≤ JNElo a1 a2 d1 d2 ∧ JNElo a1 a2 d1 d2 ≤ JNEhi a1 a2 d1 d2 ∧
      JNEhi a1 a2 d1 d2 ≤ JC a1 a2 d1 d2 ∧ JC a1 a2 d1 d2 ≤ |a1| + |a2| := by
  obtain ⟨-, yl, hl, el⟩ := JNElo_spec (a1 := a1) (a2 := a2) h1 h2
  obtain ⟨uh, yh, -, eh⟩ := JNEhi_spec (a1 := a1) (a2 := a2) h1 h2
  refine ⟨?_, ?_, ?_, (JC_bounds h1 h2).2⟩
  · rw [el]; exact (psne_nonneg hl).2.2
  · rw [el]; exact uh yl hl
  · rw [eh]; exact JC_spec.1 yh

/-- The lowest joint payoff among the equilibria is positive exactly when entry is profitable for at least one
player, if there are no ties: `a1 ≠ 0`, `a2 ≠ 0` and `a1 ≠ Δ₁`. -/
lemma JNElo_pos_iff (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (n1 : a1 ≠ 0) (n2 : a2 ≠ 0) (n4 : a1 ≠ d1) :
    0 < JNElo a1 a2 d1 d2 ↔ 0 < a1 ∨ 0 < a2 := by
  obtain ⟨p00, p10, p01, p11⟩ := psne_iff (a1 := a1) (a2 := a2) (e1 := d1) (e2 := d2)
  obtain ⟨w00, w10, w01, w11⟩ := W_values (a1 := a1) (a2 := a2) (d1 := d1) (d2 := d2)
  obtain ⟨dn, y, hy, e⟩ := JNElo_spec (a1 := a1) (a2 := a2) h1 h2
  constructor
  · intro hp
    by_contra hc
    push_neg at hc
    have := dn _ (p00.2 hc)
    rw [w00] at this
    linarith
  · intro hp
    rw [e]
    obtain ⟨y1, y2⟩ := y
    cases y1 <;> cases y2
    · have := p00.1 hy
      rcases hp with hp | hp <;> linarith
    · rw [w01]; exact lt_of_le_of_ne (p01.1 hy).2 (Ne.symm n2)
    · rw [w10]; exact lt_of_le_of_ne (p10.1 hy).1 (Ne.symm n1)
    · rw [w11]
      obtain ⟨q1, q2⟩ := p11.1 hy
      have : 0 < a1 - d1 := lt_of_le_of_ne (by linarith) (fun h => n4 (by linarith))
      linarith

/-- Without the condition on ties the lowest joint payoff can be zero although entry is profitable: with
`a1 = 1`, `a2 = 0`, `Δ₁ = 2` and `Δ₂ = 0`, the outcome `(0,1)` is an equilibrium with joint payoff zero. -/
lemma JNElo_tie_example : JNElo 1 0 2 0 = 0 := by
  obtain ⟨dn, y, hy, e⟩ := JNElo_spec (a1 := 1) (a2 := 0) (d1 := 2) (d2 := 0) (by norm_num) le_rfl
  have h01 : IsPSNE (u1 1 2) (u2 0 0) (false, true) :=
    (psne_iff (a1 := 1) (a2 := 0) (e1 := 2) (e2 := 0)).2.2.1.2 ⟨by norm_num, le_rfl⟩
  have k := dn _ h01
  rw [W_values.2.2.1] at k
  have k2 := (J_order (a1 := 1) (a2 := 0) (d1 := 2) (d2 := 0) (by norm_num) le_rfl).1
  linarith

end given

/-! ### Expected joint payoffs -/

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

namespace Env
variable (E : Env X N)

/-- The joint payoff under optimal joint play at `w = ((x, ν), ε)` -/
noncomputable def jc (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  JC (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1)

/-- The highest joint payoff among the equilibria at `w` -/
noncomputable def jhi (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  JNEhi (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1)

/-- The lowest joint payoff among the equilibria at `w` -/
noncomputable def jlo (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  JNElo (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1)

lemma meas_Wy (y : Bool × Bool) : Measurable fun w : (X × N) × (ℝ × ℝ) =>
    W (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) y := by
  have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2
  · simp only [W_values]; exact measurable_const
  · simp only [W_values]; exact b
  · simp only [W_values]; exact a
  · simp only [W_values]; exact (a.add b).sub (c.add d)

lemma meas_jc : Measurable E.jc := by
  unfold jc JC max4
  exact ((E.meas_Wy _).max (E.meas_Wy _)).max ((E.meas_Wy _).max (E.meas_Wy _))

lemma meas_jhi : Measurable E.jhi := by
  classical
  have h : ∀ y, Measurable fun w : (X × N) × (ℝ × ℝ) =>
      if IsPSNE (u1 (E.t1 w.1.1 - w.2.1) (E.D1 w.1)) (u2 (E.t2 w.1.1 - w.2.2) (E.D2 w.1)) y then
        W (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) y else 0 :=
    fun y => Measurable.ite (E.meas_psne y) (E.meas_Wy y) measurable_const
  unfold jhi JNEhi max4
  exact ((h _).max (h _)).max ((h _).max (h _))

lemma meas_jlo : Measurable E.jlo := by
  classical
  have h : ∀ y, Measurable fun w : (X × N) × (ℝ × ℝ) =>
      if IsPSNE (u1 (E.t1 w.1.1 - w.2.1) (E.D1 w.1)) (u2 (E.t2 w.1.1 - w.2.2) (E.D2 w.1)) y then
        W (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) y else E.jc w :=
    fun y => Measurable.ite (E.meas_psne y) (E.meas_Wy y) E.meas_jc
  unfold jlo JNElo min4
  exact ((h _).min (h _)).min ((h _).min (h _))

lemma order (w : (X × N) × (ℝ × ℝ)) :
    0 ≤ E.jlo w ∧ E.jlo w ≤ E.jhi w ∧ E.jhi w ≤ E.jc w ∧
      E.jc w ≤ |E.t1 w.1.1 - w.2.1| + |E.t2 w.1.1 - w.2.2| :=
  J_order (E.h1 w.1) (E.h2 w.1)

section expect
variable {μ' : Measure X} [IsProbabilityMeasure μ'] {κ : Measure N} [IsProbabilityMeasure κ]
  {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F]

lemma int_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure α} {ν : Measure β}
    {g : α → β} (hg : Measurable g) (hmap : ρ.map g = ν) {f : β → ℝ} (hf : Integrable f ν) :
    Integrable (fun a => f (g a)) ρ := by
  subst hmap
  exact (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).1 hf

lemma map_x3 : ((μ'.prod κ).prod F).map (fun w : (X × N) × (ℝ × ℝ) => w.1.1) = μ' := by
  have h2 : (((μ'.prod κ).prod F).map Prod.fst).map Prod.fst =
      ((μ'.prod κ).prod F).map (fun w : (X × N) × (ℝ × ℝ) => w.1.1) :=
    Measure.map_map measurable_fst measurable_fst
  rw [← h2, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

lemma map_e3 : ((μ'.prod κ).prod F).map (fun w : (X × N) × (ℝ × ℝ) => w.2) = F := by
  have h : (fun w : (X × N) × (ℝ × ℝ) => w.2) = Prod.snd := rfl
  rw [h, Measure.map_snd_prod, measure_univ, one_smul]

/-- With `t_p` and `ε_p` of finite mean, the payoffs from entering alone have finite means. -/
lemma int_a (ht1 : Integrable E.t1 μ') (ht2 : Integrable E.t2 μ')
    (he1 : Integrable (fun e : ℝ × ℝ => e.1) F) (he2 : Integrable (fun e : ℝ × ℝ => e.2) F) :
    Integrable (fun w : (X × N) × (ℝ × ℝ) => E.t1 w.1.1 - w.2.1) ((μ'.prod κ).prod F) ∧
    Integrable (fun w : (X × N) × (ℝ × ℝ) => E.t2 w.1.1 - w.2.2) ((μ'.prod κ).prod F) := by
  have hx : Measurable fun w : (X × N) × (ℝ × ℝ) => w.1.1 := measurable_fst.comp measurable_fst
  have he : Measurable fun w : (X × N) × (ℝ × ℝ) => w.2 := measurable_snd
  exact ⟨(int_of_map hx map_x3 ht1).sub (int_of_map he map_e3 he1),
    (int_of_map hx map_x3 ht2).sub (int_of_map he map_e3 he2)⟩

/-- **The expected joint payoffs exist and are ordered.** With `t_p` and `ε_p` of finite mean, the joint payoff
under optimal joint play and the lowest and the highest joint payoff among the equilibria have finite means
under `(μ' ⊗ κ) ⊗ F`, whatever the distribution of the effects, and
`0 ≤ E[lowest] ≤ E[highest] ≤ E[optimal joint play]`. -/
theorem expect_order (ht1 : Integrable E.t1 μ') (ht2 : Integrable E.t2 μ')
    (he1 : Integrable (fun e : ℝ × ℝ => e.1) F) (he2 : Integrable (fun e : ℝ × ℝ => e.2) F) :
    Integrable E.jc ((μ'.prod κ).prod F) ∧ Integrable E.jhi ((μ'.prod κ).prod F) ∧
      Integrable E.jlo ((μ'.prod κ).prod F) ∧
      0 ≤ ∫ w, E.jlo w ∂((μ'.prod κ).prod F) ∧
      ∫ w, E.jlo w ∂((μ'.prod κ).prod F) ≤ ∫ w, E.jhi w ∂((μ'.prod κ).prod F) ∧
      ∫ w, E.jhi w ∂((μ'.prod κ).prod F) ≤ ∫ w, E.jc w ∂((μ'.prod κ).prod F) := by
  obtain ⟨i1, i2⟩ := E.int_a (κ := κ) ht1 ht2 he1 he2
  have g := i1.abs.add i2.abs
  have bd : ∀ (f : (X × N) × (ℝ × ℝ) → ℝ), Measurable f → (∀ w, 0 ≤ f w) →
      (∀ w, f w ≤ |E.t1 w.1.1 - w.2.1| + |E.t2 w.1.1 - w.2.2|) → Integrable f ((μ'.prod κ).prod F) :=
    fun f hf h0 h1 => g.mono' hf.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 w)]; exact h1 w)
  have o := E.order
  have ic := bd E.jc E.meas_jc (fun w => (o w).1.trans ((o w).2.1.trans (o w).2.2.1)) fun w => (o w).2.2.2
  have ih := bd E.jhi E.meas_jhi (fun w => (o w).1.trans (o w).2.1)
    fun w => (o w).2.2.1.trans (o w).2.2.2
  have il := bd E.jlo E.meas_jlo (fun w => (o w).1)
    fun w => (o w).2.1.trans ((o w).2.2.1.trans (o w).2.2.2)
  exact ⟨ic, ih, il, integral_nonneg fun w => (o w).1,
    integral_mono il ih fun w => (o w).2.1, integral_mono ih ic fun w => (o w).2.2.1⟩

/-- **Any selection among the equilibria.** If the joint payoff `J'` lies, almost surely, between the lowest and
the highest joint payoff among the equilibria (as it does for every selection of an equilibrium, which may be
random and depend on `((x, ν), ε)`, with `J'` the expected joint payoff given `((x, ν), ε)`), then its
expectation lies between the two expectations. Both ends are attained, by `J' = jlo` and `J' = jhi`. -/
theorem expect_sel (ht1 : Integrable E.t1 μ') (ht2 : Integrable E.t2 μ')
    (he1 : Integrable (fun e : ℝ × ℝ => e.1) F) (he2 : Integrable (fun e : ℝ × ℝ => e.2) F)
    {J' : (X × N) × (ℝ × ℝ) → ℝ} (hJm : Measurable J')
    (hJ : ∀ᵐ w ∂((μ'.prod κ).prod F), E.jlo w ≤ J' w ∧ J' w ≤ E.jhi w) :
    Integrable J' ((μ'.prod κ).prod F) ∧
      ∫ w, E.jlo w ∂((μ'.prod κ).prod F) ≤ ∫ w, J' w ∂((μ'.prod κ).prod F) ∧
      ∫ w, J' w ∂((μ'.prod κ).prod F) ≤ ∫ w, E.jhi w ∂((μ'.prod κ).prod F) := by
  obtain ⟨-, ih, il, -⟩ := E.expect_order (κ := κ) ht1 ht2 he1 he2
  have o := E.order
  have iJ : Integrable J' ((μ'.prod κ).prod F) :=
    ih.mono' hJm.aestronglyMeasurable (hJ.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((o w).1.trans hw.1)]; exact hw.2)
  exact ⟨iJ, integral_mono_ae il iJ (hJ.mono fun w hw => hw.1),
    integral_mono_ae iJ ih (hJ.mono fun w hw => hw.2)⟩

/-- A selection `s` of an equilibrium in every market (almost surely) gives a joint payoff between the two. -/
lemma sel_between {s : (X × N) × (ℝ × ℝ) → Bool × Bool}
    (hs : ∀ᵐ w ∂((μ'.prod κ).prod F),
      IsPSNE (u1 (E.t1 w.1.1 - w.2.1) (E.D1 w.1)) (u2 (E.t2 w.1.1 - w.2.2) (E.D2 w.1)) (s w)) :
    ∀ᵐ w ∂((μ'.prod κ).prod F),
      E.jlo w ≤ W (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) (s w) ∧
      W (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) (s w) ≤ E.jhi w :=
  hs.mono fun w hw => ⟨(JNElo_spec (E.h1 w.1) (E.h2 w.1)).1 _ hw, (JNEhi_spec (E.h1 w.1) (E.h2 w.1)).1 _ hw⟩

/-- The ends are joint payoffs of equilibria, in every market. -/
lemma ends_attained (w : (X × N) × (ℝ × ℝ)) :
    (∃ y, IsPSNE (u1 (E.t1 w.1.1 - w.2.1) (E.D1 w.1)) (u2 (E.t2 w.1.1 - w.2.2) (E.D2 w.1)) y ∧
      E.jlo w = W (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) y) ∧
    (∃ y, IsPSNE (u1 (E.t1 w.1.1 - w.2.1) (E.D1 w.1)) (u2 (E.t2 w.1.1 - w.2.2) (E.D2 w.1)) y ∧
      E.jhi w = W (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) y) :=
  ⟨(JNElo_spec (E.h1 w.1) (E.h2 w.1)).2, (JNEhi_spec (E.h1 w.1) (E.h2 w.1)).2⟩

/-- **The positivity of the denominators.** With `t_p` and `ε_p` of finite mean and a distribution of `ε`
without ties, the expected lowest joint payoff among the equilibria is positive if and only if entry is
profitable for at least one player with positive probability, i.e. `Pr(a₁ > 0 or a₂ > 0) > 0`. -/
theorem expect_lo_pos_iff (hF : NoTies F) (ht1 : Integrable E.t1 μ') (ht2 : Integrable E.t2 μ')
    (he1 : Integrable (fun e : ℝ × ℝ => e.1) F) (he2 : Integrable (fun e : ℝ × ℝ => e.2) F) :
    0 < ∫ w, E.jlo w ∂((μ'.prod κ).prod F) ↔
      0 < (μ'.prod κ).prod F {w | 0 < E.t1 w.1.1 - w.2.1 ∨ 0 < E.t2 w.1.1 - w.2.2} := by
  obtain ⟨-, -, il, -⟩ := E.expect_order (κ := κ) ht1 ht2 he1 he2
  have o := E.order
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
  have hae : Function.support E.jlo =ᵐ[(μ'.prod κ).prod F]
      {w | 0 < E.t1 w.1.1 - w.2.1 ∨ 0 < E.t2 w.1.1 - w.2.2} := by
    rw [Filter.eventuallyEq_set]
    filter_upwards [nt] with w hw
    have hw' : NT (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) := hw
    obtain ⟨n1, n2, -, n4, -⟩ := hw'
    have key := JNElo_pos_iff (E.h1 w.1) (E.h2 w.1) n1 n2 n4
    have nn := (o w).1
    simp only [Function.mem_support]
    rw [← key]
    exact ⟨fun h => lt_of_le_of_ne nn (Ne.symm h), fun h => h.ne'⟩
  rw [integral_pos_iff_support_of_nonneg (fun w => (o w).1) il, measure_congr hae]

/-- **The bounds on the percentage gain from optimal joint play, for the expectations.** With `t_p` and `ε_p` of
finite mean, a distribution of `ε` without ties, and entry profitable for at least one player with positive
probability: the expected lowest joint payoff among the equilibria is positive, and for every selection among
the equilibria, with expected joint payoff `E[J']`, the percentage gain `(E[J^C] - E[J']) / E[J']` lies between
`(E[J^C] - E[highest]) / E[highest]`, which is nonnegative, and `(E[J^C] - E[lowest]) / E[lowest]`. -/
theorem gain_expect (hF : NoTies F) (ht1 : Integrable E.t1 μ') (ht2 : Integrable E.t2 μ')
    (he1 : Integrable (fun e : ℝ × ℝ => e.1) F) (he2 : Integrable (fun e : ℝ × ℝ => e.2) F)
    (hpos : 0 < (μ'.prod κ).prod F {w | 0 < E.t1 w.1.1 - w.2.1 ∨ 0 < E.t2 w.1.1 - w.2.2})
    {J' : (X × N) × (ℝ × ℝ) → ℝ} (hJm : Measurable J')
    (hJ : ∀ᵐ w ∂((μ'.prod κ).prod F), E.jlo w ≤ J' w ∧ J' w ≤ E.jhi w) :
    0 < ∫ w, E.jlo w ∂((μ'.prod κ).prod F) ∧
    0 ≤ (∫ w, E.jc w ∂((μ'.prod κ).prod F) - ∫ w, E.jhi w ∂((μ'.prod κ).prod F)) /
        ∫ w, E.jhi w ∂((μ'.prod κ).prod F) ∧
    (∫ w, E.jc w ∂((μ'.prod κ).prod F) - ∫ w, E.jhi w ∂((μ'.prod κ).prod F)) /
        ∫ w, E.jhi w ∂((μ'.prod κ).prod F) ≤
      (∫ w, E.jc w ∂((μ'.prod κ).prod F) - ∫ w, J' w ∂((μ'.prod κ).prod F)) /
        ∫ w, J' w ∂((μ'.prod κ).prod F) ∧
    (∫ w, E.jc w ∂((μ'.prod κ).prod F) - ∫ w, J' w ∂((μ'.prod κ).prod F)) /
        ∫ w, J' w ∂((μ'.prod κ).prod F) ≤
      (∫ w, E.jc w ∂((μ'.prod κ).prod F) - ∫ w, E.jlo w ∂((μ'.prod κ).prod F)) /
        ∫ w, E.jlo w ∂((μ'.prod κ).prod F) := by
  obtain ⟨-, -, -, -, -, hhc⟩ := E.expect_order (κ := κ) ht1 ht2 he1 he2
  obtain ⟨-, hl, hh⟩ := E.expect_sel ht1 ht2 he1 he2 hJm hJ
  have hp := (E.expect_lo_pos_iff (κ := κ) hF ht1 ht2 he1 he2).2 hpos
  exact ⟨hp, gain_bounds hp hl hh hhc⟩

end expect
end Env

end EntryGame
