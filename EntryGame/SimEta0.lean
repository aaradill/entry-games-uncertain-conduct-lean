import EntryGame.SimMoments

/-! The coverage results with simulated moments and the uniformity constant `η = 0`, under the variance
condition for the simulated moment functions under the distribution of the augmented data. -/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Finset

namespace EntryGame

universe w

variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]
variable {J G : Type*} [Fintype J] [Fintype G] [DecidableEq J] [DecidableEq G]

section cov
variable {Θ : Type*} (κ : Measure N) [IsProbabilityMeasure κ] (Ep : Θ → Env X N)
  (Fe : Θ → Measure (ℝ × ℝ)) (U : Θ → X → J → Fin 3 → ℝ)
  (hUm : ∀ θ j k, Measurable fun x => U θ x j k) (hU1 : ∀ θ x j, ∑ k, U θ x j k ^ 2 = 1)
  (g : Θ → G → X → ℝ) (hgm : ∀ θ c, Measurable (g θ c)) (hg0 : ∀ θ c x, 0 ≤ g θ c x)
  (hg1 : ∀ θ c x, g θ c x ≤ 1) {R : ℕ} (hR : 0 < R)
  {𝓕 : Set (Θ × Measure (((Bool × Bool) × X) × (Fin R → N)))} (hne : 𝓕.Nonempty)
  (h𝓕 : ∀ p ∈ 𝓕, ∃ Fw, GenAt.{w} κ (Ep p.1) (Fe p.1) Fw ∧ p.2 = Fw.prod (Measure.pi fun _ : Fin R => κ))
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop)
include hUm hU1 hgm hg0 hg1 hR hne h𝓕 hB

/-- **One-step coverage with simulated moments and `η = 0`**, for the Kolmogorov-Smirnov statistic, when
`0 < α < 1/2` and every simulated moment function has variance either zero or at least `c > 0` under the
distribution of the augmented data. -/
theorem prop34_sim_eta0 (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, P34.pcv p.2 (momS (Ep p.1) (Fe p.1) R (U p.1) (g p.1)) i i = 0 ∨
      c ≤ P34.pcv p.2 (momS (Ep p.1) (Fe p.1) R (U p.1) (g p.1)) i i) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      (P34.cover (P34.KS3 J G) (P34.isEq J G) ε α 0 (√(0.3 * Real.log n)) (bn n)
        (momS (Ep p.1.1) (Fe p.1.1) R (U p.1.1) (g p.1.1)) n (B n))) atTop :=
  P34.prop34_KS3_eta0 hne (cls_sim κ Ep Fe U hUm hU1 g hgm hg0 hg1 hR h𝓕) hB bn hε hα0 hα hc hvar

end cov

section twostep
variable {Γ V : Type*} (κ : Measure N) [IsProbabilityMeasure κ] (Ep : Γ × V → Env X N)
  (Fe : Γ × V → Measure (ℝ × ℝ)) (U : Γ × V → X → J → Fin 3 → ℝ)
  (hUm : ∀ θ j k, Measurable fun x => U θ x j k) (hU1 : ∀ θ x j, ∑ k, U θ x j k ^ 2 = 1)
  (g : Γ × V → G → X → ℝ) (hgm : ∀ θ c, Measurable (g θ c)) (hg0 : ∀ θ c x, 0 ≤ g θ c x)
  (hg1 : ∀ θ c x, g θ c x ≤ 1) {R : ℕ} (hR : 0 < R)
  {𝓕 : Set ((Γ × V) × Measure (((Bool × Bool) × X) × (Fin R → N)))} (hne : 𝓕.Nonempty)
  (h𝓕 : ∀ p ∈ 𝓕, ∃ Fw, GenAt.{w} κ (Ep p.1) (Fe p.1) Fw ∧ p.2 = Fw.prod (Measure.pi fun _ : Fin R => κ))
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
  (CSg : ∀ n, (Fin n → ((Bool × Bool) × X) × (Fin R → N)) → Set Γ) {α1 α2 : ℝ}
  (h1 : 1 - α1 ≤ liminf (fun n => ⨅ p : 𝓕, (Measure.pi fun _ : Fin n => p.1.2).real
    {w | p.1.1.1 ∈ CSg n w}) atTop)
include hUm hU1 hgm hg0 hg1 hR hne h𝓕 hB hε h1

/-- **Two-step coverage with simulated moments and `η = 0`**, for the maximum statistic of the second step,
when `0 < α2 < 1/2` and every simulated inequality moment has variance either zero or at least `c > 0` under
the distribution of the augmented data. -/
theorem prop35_sim_eta0 (hα0 : 0 < α2) (hα : α2 < 1 / 2) {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, P34.pcv p.2 (P34.ineq (momS (Ep p.1) (Fe p.1) R (U p.1) (g p.1))) i i = 0 ∨
      c ≤ P34.pcv p.2 (P34.ineq (momS (Ep p.1) (Fe p.1) R (U p.1) (g p.1))) i i) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      {q | p.1.1.2 ∈ P34.CStheta (P34.KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n)
        (fun θ => momS (Ep θ) (Fe θ) R (U θ) (g θ)) (CSg n) q}) atTop ∧
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (P34.PP p.1.2 n (B n)).real
      {q | p.1.1 ∈ P34.CSboth (P34.KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n)
        (fun θ => momS (Ep θ) (Fe θ) R (U θ) (g θ)) (CSg n) q}) atTop :=
  P34.prop35_gen_eta0 hne (by norm_num) (cls_sim κ Ep Fe U hUm hU1 g hgm hg0 hg1 hR h𝓕) hB bn hε CSg
    h1 hα0 hα hc hvar

end twostep

end EntryGame
