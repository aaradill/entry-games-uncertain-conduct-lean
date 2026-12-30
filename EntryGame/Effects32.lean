import EntryGame.Final

/-! Optimal joint play as Nash play with a mixture of strategic-interaction effects, for random variables.

A Nash model with a mixture of effects draws a component: with probability `π(x, ν)` given `(x, ν, ε)`, the
pooled component, in which both effects equal `D = Δ₁ + Δ₂`, and otherwise the component with the effects
`(Δ₁, Δ₂)`. Players always play a pure-strategy Nash equilibrium of the game with the effects drawn, and in the
pooled component the equilibrium with the largest joint payoff is selected. We show that the random variables
of our model define such a mixture model, with the same outcome, and conversely, so that the two models
generate the same distributions of the outcome given `(x, ν)`, and hence given `x`. -/

set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped ENNReal

namespace EntryGame

universe w

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- The effects of the two components: `(D, D)` in the pooled component (`c = true`), `(Δ₁, Δ₂)` otherwise. -/
def effMix (c : Bool) (d1 d2 : ℝ) : ℝ × ℝ := if c then (d1 + d2, d1 + d2) else (d1, d2)

lemma Env.mem_ev (E : Env X N) (R : ℝ → ℝ → ℝ → ℝ → Prop) (w : (X × N) × (ℝ × ℝ)) :
    w ∈ E.ev R ↔ R (E.t1 w.1.1 - w.2.1) (E.t2 w.1.1 - w.2.2) (E.D1 w.1) (E.D2 w.1) := Iff.rfl

/-- Random variables of the Nash model with a mixture of effects. `c` is the component drawn (`true` is the
pooled one), `μ` is the distribution of the covariates, `κ` that of `ν`, `F` that of `ε`. -/
structure RVmix (E : Env X N) (F : Measure (ℝ × ℝ)) (μ : Measure X) (κ : Measure N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  x : Ω → X
  n : Ω → N
  e : Ω → ℝ × ℝ
  c : Ω → Bool
  Y : Ω → Bool × Bool
  mx : Measurable x
  mn : Measurable n
  me : Measurable e
  mc : Measurable c
  mY : Measurable Y
  /-- `ν` is independent of the covariates, and `ε` of both. -/
  law : P.map (fun ω => ((x ω, n ω), e ω)) = (μ.prod κ).prod F
  pi : X × N → ℝ
  mpi : Measurable pi
  pi0 : ∀ z, 0 ≤ pi z
  pi1 : ∀ z, pi z ≤ 1
  /-- The pooled component is drawn with probability `π(x, ν)` given `(x, ν, ε)` -/
  draw : ∀ S : Set ((X × N) × (ℝ × ℝ)), MeasurableSet S →
    P.real {ω | c ω = true ∧ ((x ω, n ω), e ω) ∈ S} = ∫ w in S, pi w.1 ∂((μ.prod κ).prod F)
  /-- The outcome is a pure-strategy Nash equilibrium of the game with the effects of the component drawn -/
  nash : ∀ᵐ ω ∂P, ((x ω, n ω), e ω) ∈ E.ev fun a1 a2 d1 d2 =>
    IsPSNE (u1 a1 (effMix (c ω) d1 d2).1) (u2 a2 (effMix (c ω) d1 d2).2) (Y ω)
  /-- In the pooled component, the equilibrium with the largest joint payoff is selected -/
  sel : ∀ᵐ ω ∂P, c ω = true → ((x ω, n ω), e ω) ∈ E.ev fun a1 a2 d1 d2 =>
    ∀ z, IsPSNE (u1 a1 (d1 + d2)) (u2 a2 (d1 + d2)) z → W a1 a2 d1 d2 z ≤ W a1 a2 d1 d2 (Y ω)

variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Our model defines a mixture model on the same probability space: the component drawn is the behavioral
model played, and the outcome is the same. -/
def RV.toMix (v : RV E F μ κ P) : RVmix E F μ κ P where
  x := v.x
  n := v.n
  e := v.e
  c := v.xi
  Y := v.Y
  mx := v.mx
  mn := v.mn
  me := v.me
  mc := v.mxi
  mY := v.mY
  law := v.law
  pi := v.pi
  mpi := v.mpi
  pi0 := v.pi0
  pi1 := v.pi1
  draw := v.B1
  nash := by
    filter_upwards [v.jpm, v.psne] with ω hj hn
    rw [Env.mem_ev] at hj hn ⊢
    cases h : v.xi ω
    · exact hn h
    · exact jpm_isPSNE_pooled (hj h)
  sel := by
    filter_upwards [v.jpm] with ω hj h
    rw [Env.mem_ev] at hj ⊢
    exact fun z _ => hj h z

/-- Conversely, a mixture model defines random variables of our model, with the pooled component as optimal
joint play: the equilibrium of the pooled game with the largest joint payoff maximizes the joint payoff. -/
def RVmix.toRV (m : RVmix E F μ κ P) : RV E F μ κ P where
  x := m.x
  n := m.n
  e := m.e
  xi := m.c
  Y := m.Y
  mx := m.mx
  mn := m.mn
  me := m.me
  mxi := m.mc
  mY := m.mY
  law := m.law
  pi := m.pi
  mpi := m.mpi
  pi0 := m.pi0
  pi1 := m.pi1
  B1 := m.draw
  jpm := by
    filter_upwards [m.sel] with ω hs h
    rw [Env.mem_ev] at hs ⊢
    have hs' := hs h
    obtain ⟨y0, hy0⟩ := jpm_exists (a1 := E.t1 (m.x ω) - (m.e ω).1) (a2 := E.t2 (m.x ω) - (m.e ω).2)
      (E.h1 (m.x ω, m.n ω)) (E.h2 (m.x ω, m.n ω))
    intro z
    exact (hy0 z).trans (hs' y0 (jpm_isPSNE_pooled hy0))
  psne := by
    filter_upwards [m.nash] with ω hn h
    rw [h] at hn
    exact hn

/-- **Our model as a Nash model with a mixture of effects.** For random variables that satisfy the
assumptions of our model, there is a mixture model on the same probability space with the same covariates,
latent variables, shocks and outcome, in which the pooled effects `(D, D)` are drawn with probability
`π(x, ν)` given `(x, ν, ε)`, `π` being the probability of optimal joint play in our model. -/
theorem mixture_of_model (v : RV E F μ κ P) :
    ∃ m : RVmix E F μ κ P, m.x = v.x ∧ m.n = v.n ∧ m.e = v.e ∧ m.Y = v.Y ∧ m.pi = v.pi ∧
      ∀ S : Set ((X × N) × (ℝ × ℝ)), MeasurableSet S →
        P.real {ω | m.c ω = true ∧ ((m.x ω, m.n ω), m.e ω) ∈ S} =
          ∫ w in S, v.pi w.1 ∂((μ.prod κ).prod F) :=
  ⟨v.toMix, rfl, rfl, rfl, rfl, rfl, v.B1⟩

/-- Conversely, every mixture model is a model of ours with the same random variables. -/
theorem model_of_mixture (m : RVmix E F μ κ P) :
    ∃ v : RV E F μ κ P, v.x = m.x ∧ v.n = m.n ∧ v.e = m.e ∧ v.Y = m.Y ∧ v.pi = m.pi ∧ v.xi = m.c :=
  ⟨m.toRV, rfl, rfl, rfl, rfl, rfl, rfl⟩

section dist
variable [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

/-- **The distribution of the outcome given `(x, ν)` in a mixture model**: with some measurable `ω(x, ν)` in
`[0,1]`, it is `π p^C + (1 - π)(ω p₁^NC + (1 - ω) p₂^NC)`, the same mixture of the three vertices as in our
model, with weight `π(x, ν)` on the optimal joint play vertex. -/
theorem mixture_cond [IsProbabilityMeasure P] (hF : NoTies F) (m : RVmix E F μ κ P) :
    ∃ om : X × N → ℝ, Measurable om ∧ (∀ z, 0 ≤ om z ∧ om z ≤ 1) ∧
      ∀ y (S : Set (X × N)), MeasurableSet S →
        P.real {ω | m.Y ω = y ∧ (m.x ω, m.n ω) ∈ S} = ∫ z in S, (m.pi z * pC E F y z +
          (1 - m.pi z) * (om z * pN1 E F y z + (1 - om z) * pN2 E F y z)) ∂(μ.prod κ) := by
  obtain ⟨mech, hpi, hS, -⟩ := (m.toRV).to_mech hF
  have hpi' : mech.pi = m.pi := hpi
  refine ⟨mech.om F, (mech.mI (F := F)).div (E.meas_pr E.meas_RM),
    fun z => ⟨(mech.om_bdd (F := F) z).1, (mech.om_bdd (F := F) z).2.1⟩, fun y S hS' => ?_⟩
  have h := hS y S hS'
  simp only [Mech.cond_eq hF, hpi'] at h
  exact h

/-- **The two models generate the same distributions of the outcome given `(x, ν)`**: a function `Q` is the
distribution of the outcome given `(x, ν)` of some mixture model if and only if it is that of some model of
ours, on a probability space of the same type. -/
theorem mixture_same_cond (Q : Bool × Bool → X × N → ℝ) :
    (∃ (Ω' : Type w) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (m : RVmix E F μ κ P'), ∀ y (S : Set (X × N)), MeasurableSet S →
        P'.real {ω | m.Y ω = y ∧ (m.x ω, m.n ω) ∈ S} = ∫ z in S, Q y z ∂(μ.prod κ)) ↔
    (∃ (Ω' : Type w) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (v : RV E F μ κ P'), ∀ y (S : Set (X × N)), MeasurableSet S →
        P'.real {ω | v.Y ω = y ∧ (v.x ω, v.n ω) ∈ S} = ∫ z in S, Q y z ∂(μ.prod κ)) := by
  constructor
  · rintro ⟨Ω', mΩ, P', hP, m, h⟩
    exact ⟨Ω', mΩ, P', hP, m.toRV, h⟩
  · rintro ⟨Ω', mΩ, P', hP, v, h⟩
    exact ⟨Ω', mΩ, P', hP, v.toMix, h⟩

/-- **The same given `x`.** -/
theorem mixture_same_cond_x (Q : Bool × Bool → X → ℝ) :
    (∃ (Ω' : Type w) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (m : RVmix E F μ κ P'), ∀ y (B : Set X), MeasurableSet B →
        P'.real {ω | m.Y ω = y ∧ m.x ω ∈ B} = ∫ x in B, Q y x ∂μ) ↔
    (∃ (Ω' : Type w) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (v : RV E F μ κ P'), ∀ y (B : Set X), MeasurableSet B →
        P'.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) := by
  constructor
  · rintro ⟨Ω', mΩ, P', hP, m, h⟩
    exact ⟨Ω', mΩ, P', hP, m.toRV, h⟩
  · rintro ⟨Ω', mΩ, P', hP, v, h⟩
    exact ⟨Ω', mΩ, P', hP, v.toMix, h⟩

end dist

end EntryGame
