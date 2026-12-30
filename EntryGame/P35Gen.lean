import EntryGame.P35

/-! Two extensions of the two-step results.
(1) The value of `γ` that the first step covers belongs to the element `(θ,F)` of the class, and need not be a
function of `F`: the same `F` may appear with several values of `γ`.
(2) `η = 0` when the second step has equalities as well as inequalities. -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {J G : Type*} [Fintype J] [Fintype G] [DecidableEq J] [DecidableEq G]
variable {𝓦 : Type*} [MeasurableSpace 𝓦] {Γ V : Type*}

section main
variable {v : Γ × V → 𝓦 → Option J × G → ℝ} {𝓕 : Set ((Γ × V) × Measure 𝓦)} (hne : 𝓕.Nonempty) {M : ℝ}
  (hM : 0 ≤ M) (h𝓕 : Cls (isEq J G) v M 𝓕)
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
  (CSg : ∀ n, (Fin n → 𝓦) → Set Γ) {α1 α2 : ℝ}
  (h1 : 1 - α1 ≤ liminf (fun n => ⨅ p : 𝓕, (Measure.pi fun _ : Fin n => p.1.2).real
    {w | p.1.1.1 ∈ CSg n w}) atTop)
include hne hM h𝓕 hB hε h1

/-- Two-step coverage and the set of values that pass both steps, `γ` not a function of `F` -/
theorem prop35_gen (Φ : Agg (J × G)) {η : ℝ} (hα : α2 < 1) (hη : 0 < η) (hηα : η ≤ α2) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1.2 ∈ CStheta Φ ε α2 η (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) atTop ∧
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1 ∈ CSboth Φ ε α2 η (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) atTop := by
  constructor
  · exact bonf (B := B) hne h𝓕.prob (fun n p => {w | p.1.1 ∈ CSg n w})
      (fun n p => rej Φ (noEq _) ε α2 η (√(0.3 * Real.log n)) (bn n) (ineq (v p.1)) n (B n))
      (fun n p => {q | p.1.2 ∈ CStheta Φ ε α2 η (√(0.3 * Real.log n)) (bn n) v (CSg n) q})
      (fun n p _ q hq hr => ⟨p.1.1, hq, cover_of_not_rej hr⟩) h1
      fun δ hδ => size1 hM h𝓕.ineq hB kappa_lim bn hε hα hη hηα hδ
  · exact bonf (B := B) hne h𝓕.prob (fun n p => {w | p.1.1 ∈ CSg n w})
      (fun n p => rej Φ (noEq _) ε α2 η (√(0.3 * Real.log n)) (bn n) (ineq (v p.1)) n (B n))
      (fun n p => {q | p.1 ∈ CSboth Φ ε α2 η (√(0.3 * Real.log n)) (bn n) v (CSg n) q})
      (fun n p _ q hq hr => ⟨hq, cover_of_not_rej hr⟩) h1
      fun δ hδ => size1 hM h𝓕.ineq hB kappa_lim bn hε hα hη hηα hδ

/-- Both sets with `η = 0`, for `T_n^U` -/
theorem prop35_gen_eta0 (hα0 : 0 < α2) (hα : α2 < 1 / 2) {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, pcv p.2 (ineq (v p.1)) i i = 0 ∨ c ≤ pcv p.2 (ineq (v p.1)) i i) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1.2 ∈ CStheta (KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) atTop ∧
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1 ∈ CSboth (KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) atTop := by
  have hs : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ 𝓕, (PP p.2 n (B n)).real
      (rej (KSU J G) (noEq _) ε α2 0 (√(0.3 * Real.log n)) (bn n) (ineq (v p.1)) n (B n)) ≤ α2 + δ := by
    intro δ hδ
    have := size2 hM h𝓕.ineq hB kappa_lim bn hε hα0 hα hc hvar hδ
    simpa only [rej, Tn, crit, Tb, KSU_max] using this
  constructor
  · exact bonf (B := B) hne h𝓕.prob (fun n p => {w | p.1.1 ∈ CSg n w}) _
      (fun n p => {q | p.1.2 ∈ CStheta (KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n) v (CSg n) q})
      (fun n p _ q hq hr => ⟨p.1.1, hq, cover_of_not_rej hr⟩) h1 hs
  · exact bonf (B := B) hne h𝓕.prob (fun n p => {w | p.1.1 ∈ CSg n w}) _
      (fun n p => {q | p.1 ∈ CSboth (KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n) v (CSg n) q})
      (fun n p _ q hq hr => ⟨hq, cover_of_not_rej hr⟩) h1 hs
end main

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (eq : ι → Prop) [DecidablePred eq]
  {v : Γ × V → 𝓦 → ι → ℝ} {𝓕 : Set ((Γ × V) × Measure 𝓦)} (hne : 𝓕.Nonempty)
  {M : ℝ} (hM : 0 ≤ M) (h𝓕 : Cls eq v M 𝓕)
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
  (CSg : ∀ n, (Fin n → 𝓦) → Set Γ) {α1 α2 : ℝ}
  (h1 : 1 - α1 ≤ liminf (fun n => ⨅ p : 𝓕, (Measure.pi fun _ : Fin n => p.1.2).real
    {w | p.1.1.1 ∈ CSg n w}) atTop)
include hne hM h𝓕 hB hε h1

/-- Second step with equalities and inequalities, `η > 0` -/
theorem twostep_gen (Φ : Agg ι) {η : ℝ} (hα : α2 < 1) (hη : 0 < η) (hηα : η ≤ α2) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1.1 ∈ CSg n q.1 ∧
        q ∈ cover Φ eq ε α2 η (√(0.3 * Real.log n)) (bn n) (v p.1.1) n (B n)}) atTop :=
  bonf (B := B) hne h𝓕.prob (fun n p => {w | p.1.1 ∈ CSg n w})
    (fun n p => rej Φ eq ε α2 η (√(0.3 * Real.log n)) (bn n) (v p.1) n (B n))
    (fun n p => {q | p.1.1 ∈ CSg n q.1 ∧
      q ∈ cover Φ eq ε α2 η (√(0.3 * Real.log n)) (bn n) (v p.1) n (B n)})
    (fun n p _ q hq hr => ⟨hq, cover_of_not_rej hr⟩) h1
    fun δ hδ => size1 hM h𝓕 hB kappa_lim bn hε hα hη hηα hδ

/-- Second step with equalities and inequalities, `η = 0`, for the maximum -/
theorem twostep_gen_eta0 (hα0 : 0 < α2) (hα : α2 < 1 / 2) {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, pcv p.2 (v p.1) i i = 0 ∨ c ≤ pcv p.2 (v p.1) i i) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1.1 ∈ CSg n q.1 ∧
        q ∈ cover (Agg.max' ι) eq ε α2 0 (√(0.3 * Real.log n)) (bn n) (v p.1.1) n (B n)}) atTop :=
  bonf (B := B) hne h𝓕.prob (fun n p => {w | p.1.1 ∈ CSg n w})
    (fun n p => rej (Agg.max' ι) eq ε α2 0 (√(0.3 * Real.log n)) (bn n) (v p.1) n (B n))
    (fun n p => {q | p.1.1 ∈ CSg n q.1 ∧
      q ∈ cover (Agg.max' ι) eq ε α2 0 (√(0.3 * Real.log n)) (bn n) (v p.1) n (B n)})
    (fun n p _ q hq hr => ⟨hq, cover_of_not_rej hr⟩) h1
    fun δ hδ => size2 hM h𝓕 hB kappa_lim bn hε hα0 hα hc hvar hδ
end general

end EntryGame.P34
