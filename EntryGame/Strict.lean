import EntryGame.Unres
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! "The inclusion is strict in general" (mixed strategies with unrestricted equilibrium selection): an example. One market type,
`t₁ = t₂ = Δ₁ = Δ₂ = 1`, and payoff shocks independent and uniform on `[0,1]`. Then every realization of the shocks
is in the region of multiple equilibria. If selection does not depend on `ε`, `(1,1)` and `(0,0)` have the same
probability. If the mixed equilibrium is selected when `ε₁ + ε₂ ≤ 1`, and `(1,0)` otherwise, they do not. -/

open MeasureTheory Filter
open scoped ENNReal
namespace EntryGame
namespace Ex

noncomputable def U1 : Measure ℝ := volume.restrict (Set.Icc 0 1)
noncomputable def F1 : Measure (ℝ × ℝ) := U1.prod U1

instance : IsProbabilityMeasure U1 := ⟨by simp [U1]⟩
instance : IsProbabilityMeasure F1 := by unfold F1; infer_instance

def E1 : Env Unit Unit where
  t1 := fun _ => 1
  t2 := fun _ => 1
  D1 := fun _ => 1
  D2 := fun _ => 1
  mt1 := measurable_const
  mt2 := measurable_const
  mD1 := measurable_const
  mD2 := measurable_const
  h1 := fun _ => zero_le_one
  h2 := fun _ => zero_le_one

theorem noties : NoTies F1 := by
  refine noTies_of_density ?_
  rw [Measure.volume_eq_prod]
  exact Measure.AbsolutelyContinuous.prod (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem inside : ∀ᵐ e ∂F1, (0 < e.1 ∧ e.1 < 1) ∧ (0 < e.2 ∧ e.2 < 1) := by
  have u : ∀ᵐ t ∂U1, 0 < t ∧ t < 1 := by
    have h1 : ∀ᵐ t ∂U1, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have h2 : ∀ c : ℝ, ∀ᵐ t ∂U1, t ≠ c := fun c => by
      refine ae_restrict_of_ae ?_; simp [ae_iff]
    filter_upwards [h1, h2 0, h2 1] with t a b c
    exact ⟨lt_of_le_of_ne a.1 (Ne.symm b), lt_of_le_of_ne a.2 c⟩
  have a1 : ∀ᵐ e ∂F1, 0 < e.1 ∧ e.1 < 1 := measurePreserving_fst.quasiMeasurePreserving.ae u
  have a2 : ∀ᵐ e ∂F1, 0 < e.2 ∧ e.2 < 1 := measurePreserving_snd.quasiMeasurePreserving.ae u
  filter_upwards [a1, a2] with e h h' using ⟨h, h'⟩

theorem mean_half : ∫ t, t ∂U1 = 1 / 2 := by
  unfold U1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

theorem int1 : Integrable (fun t : ℝ => t) U1 := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))] with t h
  change ‖t‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2

theorem i1 : Integrable (fun e : ℝ × ℝ => e.1) F1 := int1.comp_fst U1
theorem i2 : Integrable (fun e : ℝ × ℝ => e.2) F1 := int1.comp_snd U1

theorem mean_zero : ∫ e, (1 - e.1 - e.2) ∂F1 = 0 := by
  have h1 : ∫ e, e.1 ∂F1 = 1 / 2 := by
    have := integral_fun_fst (μ := U1) (ν := U1) fun t : ℝ => t
    unfold F1; rw [this, mean_half]; simp
  have h2 : ∫ e, e.2 ∂F1 = 1 / 2 := by
    have := integral_fun_snd (μ := U1) (ν := U1) fun t : ℝ => t
    unfold F1; rw [this, mean_half]; simp
  have k : Integrable (fun e : ℝ × ℝ => 1 - e.1) F1 := (integrable_const 1).sub i1
  rw [integral_sub k i2, integral_sub (integrable_const 1) i1, h1, h2]; simp; norm_num

/-- With the shocks inside the unit square, the region of multiplicity has probability one, JPM never prescribes
`(0,0)` or `(1,1)`, and the mixed equilibrium gives `(1,1)` minus `(0,0)` a difference of `1 - ε₁ - ε₂`. -/
theorem facts {e : ℝ × ℝ} (h : (0 < e.1 ∧ e.1 < 1) ∧ (0 < e.2 ∧ e.2 < 1)) :
    ((((), ()), e) ∈ E1.ev RM) ∧
    (((), ()), e) ∉ E1.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (true, true)) ∧
    (((), ()), e) ∉ E1.ev (fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (false, false)) ∧
    sig E1 2 (true, true) (((), ()), e) - sig E1 2 (false, false) (((), ()), e) = 1 - e.1 - e.2 ∧
    (∀ l : Fin 3, l ≠ 2 → sig E1 l (true, true) (((), ()), e) = 0 ∧ sig E1 l (false, false) (((), ()), e) = 0) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  obtain ⟨j00, -, -, j11⟩ := jpm_iff (a1 := 1 - e.1) (a2 := 1 - e.2) (d1 := 1) (d2 := 1) zero_le_one zero_le_one
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 0 ≤ 1 - e.1 ∧ 1 - e.1 < 1 ∧ 0 ≤ 1 - e.2 ∧ 1 - e.2 < 1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro k; have := (j11.1 k).1; linarith
  · intro k; have := (j00.1 k).1; linarith
  · change (1 - e.2) / 1 * ((1 - e.1) / 1) - (1 - (1 - e.2) / 1) * (1 - (1 - e.1) / 1) = _
    ring
  · intro l hl
    fin_cases l
    · simp [sig]
    · simp [sig]
    · exact absurd rfl hl

/-- If selection does not depend on `ε`, `(1,1)` and `(0,0)` have the same probability. -/
theorem equal_if_indep (m : MMech E1) (κ : Measure Unit) [IsProbabilityMeasure κ] (x : Unit) :
    m.gen F1 κ (true, true) x = m.gen F1 κ (false, false) x := by
  unfold MMech.gen
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  have hF := noties
  have ir : ∀ y, Integrable (fun e => m.pi (x, n) * m.rC y ((x, n), e)
      + (1 - m.pi (x, n)) * ∑ l, m.om l (x, n) * m.r l y ((x, n), e)) F1 := by
    intro y
    have a : Integrable (fun e => m.rC y ((x, n), e)) F1 :=
      integrable_of_bdd ((m.mC y).comp measurable_prodMk_left) 1 fun e => by
        change |m.rC y ((x, n), e)| ≤ 1
        rw [abs_of_nonneg (m.C0 _ _)]; exact m.C_le _ _
    have b : ∀ l, Integrable (fun e => m.om l (x, n) * m.r l y ((x, n), e)) F1 := fun l =>
      (integrable_of_bdd ((m.mr l y).comp measurable_prodMk_left) 1 fun e => by
        change |m.r l y ((x, n), e)| ≤ 1
        rw [abs_of_nonneg (m.r0 _ _ _)]; exact m.r_le _ _ _).const_mul _
    exact (a.const_mul _).add ((integrable_finsetSum _ fun l _ => b l).const_mul _)
  have d : m.cond F1 (true, true) (x, n) - m.cond F1 (false, false) (x, n) = 0 := by
    unfold MMech.cond
    rw [← integral_sub (ir _) (ir _)]
    have e : ∫ e, ((m.pi (x, n) * m.rC (true, true) ((x, n), e)
        + (1 - m.pi (x, n)) * ∑ l, m.om l (x, n) * m.r l (true, true) ((x, n), e))
        - (m.pi (x, n) * m.rC (false, false) ((x, n), e)
        + (1 - m.pi (x, n)) * ∑ l, m.om l (x, n) * m.r l (false, false) ((x, n), e))) ∂F1
        = ∫ e, (1 - m.pi (x, n)) * m.om 2 (x, n) * (1 - e.1 - e.2) ∂F1 := by
      refine integral_congr_ae ?_
      filter_upwards [inside] with e h
      obtain ⟨f1, f2, f3, f4, f5⟩ := facts h
      have f1' : ((x, n), e) ∈ E1.ev RM := f1
      have g0 := f5 0 (by decide); have g1 := f5 1 (by decide)
      have c1 : m.rC (true, true) ((x, n), e) = 0 := m.Cs _ _ f2
      have c2 : m.rC (false, false) ((x, n), e) = 0 := m.Cs _ _ f3
      simp only [c1, c2, Fin.sum_univ_three, m.rM _ _ _ f1']
      have g0' : sig E1 0 (true, true) ((x, n), e) = 0 := g0.1
      have g0'' : sig E1 0 (false, false) ((x, n), e) = 0 := g0.2
      have g1' : sig E1 1 (true, true) ((x, n), e) = 0 := g1.1
      have g1'' : sig E1 1 (false, false) ((x, n), e) = 0 := g1.2
      have f4' : sig E1 2 (true, true) ((x, n), e) - sig E1 2 (false, false) ((x, n), e) = 1 - e.1 - e.2 := f4
      rw [g0', g0'', g1', g1'', ← f4']; ring
    rw [e, integral_const_mul, mean_zero, mul_zero]
  linarith

theorem pos_part : 0 < ∫ e, (if e.1 + e.2 ≤ 1 then 1 - e.1 - e.2 else 0) ∂F1 := by
  have mS : MeasurableSet {e : ℝ × ℝ | e.1 + e.2 ≤ 1} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have i : Integrable (fun e : ℝ × ℝ => if e.1 + e.2 ≤ 1 then 1 - e.1 - e.2 else 0) F1 := by
    have : Integrable (fun e : ℝ × ℝ => 1 - e.1 - e.2) F1 := ((integrable_const 1).sub i1).sub i2
    exact this.indicator mS
  rw [integral_pos_iff_support_of_nonneg (fun e => ?_) i]
  · have sub : Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (0 : ℝ) (1 / 4) ⊆
        Function.support fun e : ℝ × ℝ => if e.1 + e.2 ≤ 1 then 1 - e.1 - e.2 else 0 := by
      rintro e ⟨⟨a, b⟩, c, d⟩
      rw [Function.mem_support, ite_eq_left (by linarith)]
      exact ne_of_gt (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono sub)
    unfold F1
    rw [Measure.prod_prod]
    have : 0 < U1 (Set.Icc (0 : ℝ) (1 / 4)) := by
      unfold U1
      rw [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.2 (Set.Icc_subset_Icc le_rfl (by norm_num)), Real.volume_Icc]
      simp
    exact ENNReal.mul_pos this.ne' this.ne'
  · change 0 ≤ if e.1 + e.2 ≤ 1 then 1 - e.1 - e.2 else 0
    split_ifs with h
    · linarith
    · exact le_rfl

/-- **The inclusion is strict in this example**: there is a mechanism with unrestricted equilibrium selection whose
distribution no mechanism with selection independent of `ε` generates. -/
theorem strict (κ μ : Measure Unit) [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] :
    ∃ U : UMech E1, ¬ ∃ m : MMech E1, ∀ᵐ x ∂μ, ∀ y, U.gen F1 κ y x = m.gen F1 κ y x := by
  obtain ⟨m0, hpi, -⟩ := exists_mmech (E := E1) noties (fun _ => 0) (fun _ _ => 1 / 3) measurable_const
    (fun _ => measurable_const) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ _ => by norm_num) (fun _ => by simp)
  have mS : MeasurableSet {w : (Unit × Unit) × (ℝ × ℝ) | w.2.1 + w.2.2 ≤ 1} :=
    measurableSet_le ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)) measurable_const
  let U : UMech E1 :=
    { m := m0
      lam := fun l w => if w.2.1 + w.2.2 ≤ 1 then (if l = 2 then 1 else 0) else (if l = 0 then 1 else 0)
      mlam := fun l => Measurable.ite mS measurable_const measurable_const
      lam0 := fun l w => by split_ifs <;> norm_num
      lam1 := fun w => by split_ifs <;> simp }
  refine ⟨U, ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨x, hx⟩ := hm.exists
  have h := equal_if_indep m κ x
  rw [← hx, ← hx] at h
  have diff : U.gen F1 κ (true, true) x - U.gen F1 κ (false, false) x
      = ∫ e, (if e.1 + e.2 ≤ 1 then 1 - e.1 - e.2 else 0) ∂F1 := by
    have g : ∀ y : Bool × Bool, (y = (true, true) ∨ y = (false, false)) → U.gen F1 κ y x
        = ∫ e, (if e.1 + e.2 ≤ 1 then sig E1 2 y ((x, ()), e) else 0) ∂F1 := by
      intro y hy
      unfold UMech.gen
      have : ∀ n : Unit, ∫ e, (U.m.pi (x, n) * U.m.rC y ((x, n), e)
          + (1 - U.m.pi (x, n)) * ∑ l, U.lam l ((x, n), e) * U.m.r l y ((x, n), e)) ∂F1
          = ∫ e, (if e.1 + e.2 ≤ 1 then sig E1 2 y ((x, ()), e) else 0) ∂F1 := by
        intro n
        refine integral_congr_ae ?_
        filter_upwards [inside] with e he
        obtain ⟨f1, -, -, -, f5⟩ := facts he
        have f1' : ((x, n), e) ∈ E1.ev RM := f1
        have p0 : U.m.pi (x, n) = 0 := by change m0.pi _ = 0; rw [hpi]
        have s0 : sig E1 0 y ((x, n), e) = 0 := by
          rcases hy with rfl | rfl
          exacts [(f5 0 (by decide)).1, (f5 0 (by decide)).2]
        have r : ∀ l, U.m.r l y ((x, n), e) = sig E1 l y ((x, n), e) := fun l => m0.rM l y _ f1'
        simp only [p0, r, Fin.sum_univ_three, s0]
        change 0 * _ + (1 - 0) * ((if e.1 + e.2 ≤ 1 then (if (0 : Fin 3) = 2 then (1 : ℝ) else 0)
            else (if (0 : Fin 3) = 0 then 1 else 0)) * 0
          + (if e.1 + e.2 ≤ 1 then (if (1 : Fin 3) = 2 then (1 : ℝ) else 0)
            else (if (1 : Fin 3) = 0 then 1 else 0)) * _
          + (if e.1 + e.2 ≤ 1 then (if (2 : Fin 3) = 2 then (1 : ℝ) else 0)
            else (if (2 : Fin 3) = 0 then 1 else 0)) * sig E1 2 y ((x, n), e)) = _
        split_ifs <;> simp_all
      simp only [this]; simp
    have is : ∀ y, Integrable (fun e => if e.1 + e.2 ≤ 1 then sig E1 2 y ((x, ()), e) else 0) F1 := by
      intro y
      have mS' : MeasurableSet {e : ℝ × ℝ | e.1 + e.2 ≤ 1} :=
        measurableSet_le (measurable_fst.add measurable_snd) measurable_const
      refine Integrable.of_bound ((Measurable.ite mS' ((meas_sig E1 2 y).comp measurable_prodMk_left)
        measurable_const).aestronglyMeasurable) 1 ?_
      filter_upwards [inside] with e he
      have f1 : ((x, ()), e) ∈ E1.ev RM := (facts he).1
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (sig_nonneg E1 2 y f1)]; exact sig_le E1 2 y f1
      · simp
    rw [g _ (Or.inl rfl), g _ (Or.inr rfl), ← integral_sub (is _) (is _)]
    refine integral_congr_ae ?_
    filter_upwards [inside] with e he
    have f4 : sig E1 2 (true, true) ((x, ()), e) - sig E1 2 (false, false) ((x, ()), e) = 1 - e.1 - e.2 :=
      (facts he).2.2.2.1
    by_cases c : e.1 + e.2 ≤ 1
    · simp only [c, ite_true]; exact f4
    · simp only [c, ite_false, sub_self]
  have p := pos_part
  rw [← diff] at p
  linarith

end Ex
end EntryGame
