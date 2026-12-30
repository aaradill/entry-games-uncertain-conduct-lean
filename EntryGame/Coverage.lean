import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Coverage of the two-step sets by the Bonferroni inequality, for any second-step test. Here the size of the test is the
hypothesis `h2`; for the tests of the paper it is proved in `P35.lean`. The coverage of the first step, `h1`, is a
hypothesis in the paper's statement. -/

open MeasureTheory Filter Topology
namespace EntryGame

/-- If `A n t ∩ B n t ⊆ C n t`, and `A` and `B` have uniform asymptotic probabilities of at least `1 - α₁` and
`1 - α₂`, then `C` has at least `1 - (α₁ + α₂)`. -/
theorem bonferroni_liminf {T : Type*} [Nonempty T] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, T → Measure (Ω n)) [∀ n t, IsProbabilityMeasure (P n t)] (A B C : ∀ n, T → Set (Ω n))
    (mA : ∀ n t, MeasurableSet (A n t)) (hABC : ∀ n t, A n t ∩ B n t ⊆ C n t) {a1 a2 : ℝ}
    (h1 : 1 - a1 ≤ liminf (fun n => ⨅ t, (P n t).real (A n t)) atTop)
    (h2 : 1 - a2 ≤ liminf (fun n => ⨅ t, (P n t).real (B n t)) atTop) :
    1 - (a1 + a2) ≤ liminf (fun n => ⨅ t, (P n t).real (C n t)) atTop := by
  have low : ∀ (S : ∀ n, T → Set (Ω n)) n, BddBelow (Set.range fun t => (P n t).real (S n t)) :=
    fun S n => ⟨0, by rintro _ ⟨t, rfl⟩; exact measureReal_nonneg⟩
  have i0 : ∀ (S : ∀ n, T → Set (Ω n)) n, 0 ≤ ⨅ t, (P n t).real (S n t) :=
    fun S n => le_ciInf fun t => measureReal_nonneg
  have i1 : ∀ (S : ∀ n, T → Set (Ω n)) n, ⨅ t, (P n t).real (S n t) ≤ 1 := fun S n => by
    obtain ⟨t⟩ := ‹Nonempty T›
    exact (ciInf_le (low S n) t).trans measureReal_le_one
  have bb : ∀ S : ∀ n, T → Set (Ω n), IsBoundedUnder (· ≥ ·) atTop fun n => ⨅ t, (P n t).real (S n t) :=
    fun S => isBoundedUnder_of ⟨0, fun n => i0 S n⟩
  have cb : ∀ S : ∀ n, T → Set (Ω n), IsCoboundedUnder (· ≥ ·) atTop fun n => ⨅ t, (P n t).real (S n t) :=
    fun S => (isBoundedUnder_of ⟨1, fun n => i1 S n⟩ :
      IsBoundedUnder (· ≤ ·) atTop fun n => ⨅ t, (P n t).real (S n t)).isCoboundedUnder_ge
  refine le_of_forall_pos_lt_add fun e he => ?_
  have e1 := eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith : 1 - a1 - e / 4 < 1 - a1) h1) (bb A)
  have e2 := eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith : 1 - a2 - e / 4 < 1 - a2) h2) (bb B)
  have key : 1 - (a1 + a2) - e / 2 ≤ liminf (fun n => ⨅ t, (P n t).real (C n t)) atTop := by
    refine le_liminf_of_le (cb C) ?_
    filter_upwards [e1, e2] with n k1 k2
    refine le_ciInf fun t => ?_
    have g1 := k1.trans_le (ciInf_le (low A n) t)
    have g2 := k2.trans_le (ciInf_le (low B n) t)
    have u : (P n t).real (B n t) ≤ (P n t).real (A n t ∩ B n t) + (P n t).real (A n t)ᶜ := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro w hw
      by_cases h : w ∈ A n t
      exacts [Or.inl ⟨h, hw⟩, Or.inr h]
    have c : (P n t).real (A n t)ᶜ = 1 - (P n t).real (A n t) := probReal_compl_eq_one_sub (mA n t)
    have d := measureReal_mono (μ := P n t) (hABC n t)
    linarith
  linarith

/-- **Coverage of the two-step sets**. With a flexible `π`, the second-step parameter is
`(ϑ, h)` in place of `ϑ`. `T` indexes the pairs `(θ, F)` in the class, `g0 t` is the true value of `γ` and `v t`
the second-step parameter. `CSg` is the first-step set, and `Tn ≤ cn` means that the second-step test does not
reject. -/
theorem twostep_coverage {T Γ V : Type*} [Nonempty T] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, T → Measure (Ω n)) [∀ n t, IsProbabilityMeasure (P n t)] (g0 : T → Γ) (v : T → V)
    (CSg : ∀ n, Ω n → Set Γ) (Tn cn : ∀ n, V → Γ → Ω n → ℝ)
    (mA : ∀ n t, MeasurableSet {w | g0 t ∈ CSg n w}) {a1 a2 : ℝ}
    (h1 : 1 - a1 ≤ liminf (fun n => ⨅ t, (P n t).real {w | g0 t ∈ CSg n w}) atTop)
    (h2 : 1 - a2 ≤ liminf (fun n => ⨅ t, (P n t).real {w | Tn n (v t) (g0 t) w ≤ cn n (v t) (g0 t) w}) atTop) :
    1 - (a1 + a2) ≤
      liminf (fun n => ⨅ t, (P n t).real {w | ∃ g ∈ CSg n w, Tn n (v t) g w ≤ cn n (v t) g w}) atTop :=
  bonferroni_liminf P (fun n t => {w | g0 t ∈ CSg n w})
    (fun n t => {w | Tn n (v t) (g0 t) w ≤ cn n (v t) (g0 t) w})
    (fun n t => {w | ∃ g ∈ CSg n w, Tn n (v t) g w ≤ cn n (v t) g w}) mA
    (fun n t w hw => ⟨g0 t, hw.1, hw.2⟩) h1 h2

/-- The same for the set of all the parameters that pass both steps, as in the application. -/
theorem twostep_coverage_joint {T Γ V : Type*} [Nonempty T] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, T → Measure (Ω n)) [∀ n t, IsProbabilityMeasure (P n t)] (g0 : T → Γ) (v : T → V)
    (CSg : ∀ n, Ω n → Set Γ) (Tn cn : ∀ n, V → Γ → Ω n → ℝ)
    (mA : ∀ n t, MeasurableSet {w | g0 t ∈ CSg n w}) {a1 a2 : ℝ}
    (h1 : 1 - a1 ≤ liminf (fun n => ⨅ t, (P n t).real {w | g0 t ∈ CSg n w}) atTop)
    (h2 : 1 - a2 ≤ liminf (fun n => ⨅ t, (P n t).real {w | Tn n (v t) (g0 t) w ≤ cn n (v t) (g0 t) w}) atTop) :
    1 - (a1 + a2) ≤ liminf (fun n => ⨅ t, (P n t).real {w | (g0 t, v t) ∈
      {c : Γ × V | c.1 ∈ CSg n w ∧ Tn n c.2 c.1 w ≤ cn n c.2 c.1 w}}) atTop :=
  bonferroni_liminf P (fun n t => {w | g0 t ∈ CSg n w})
    (fun n t => {w | Tn n (v t) (g0 t) w ≤ cn n (v t) (g0 t) w})
    (fun n t => {w | (g0 t, v t) ∈ {c : Γ × V | c.1 ∈ CSg n w ∧ Tn n c.2 c.1 w ≤ cn n c.2 c.1 w}}) mA
    (fun n t w hw => ⟨hw.1, hw.2⟩) h1 h2

/-- Projection: the intervals for any collection of functionals cover simultaneously whenever the confidence set
covers. -/
theorem projection_covers {Θ I : Type*} {R : I → Type*} (CS : Set Θ) (phi : ∀ i, Θ → R i) {θ : Θ} (h : θ ∈ CS) :
    ∀ i, phi i θ ∈ phi i '' CS := fun i => ⟨θ, h, rfl⟩

end EntryGame
