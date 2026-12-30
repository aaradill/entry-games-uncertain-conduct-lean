import EntryGame.P34Unif

/-! Uniform coverage in the paper's form: `ι = (equality or inequality u ∈ J) × (instrument g ∈ G)`. -/
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {J G : Type*} [Fintype J] [Fintype G] [DecidableEq J] [DecidableEq G]
variable {𝓦 : Type*} [MeasurableSpace 𝓦] {Θ : Type*}

/-- `T_n = max_g S₃(√n m̄_n(g), Σ̄_n(g))`, with `Σ̄_n = Σ̂_n + ε I` -/
theorem Tn_paper [Nonempty G] (ε : ℝ) {n : ℕ} (a : Fin n → Option J × G → ℝ) :
    Tn (KS3 J G) (isEq J G) ε a = univ.sup' univ_nonempty fun g =>
      S3 (fun j => √n * avg a (j, g)) fun j => cv a (j, g) (j, g) + ε := KS3_eq _ _

/-- The bootstrap statistic: `√n(m̄* - m̄) + φ_n` and the bootstrap variances -/
theorem Tb_paper [Nonempty G] (ε κ bn : ℝ) {n : ℕ} (a : Fin n → Option J × G → ℝ) (β : Fin n → Fin n) :
    Tb (KS3 J G) (isEq J G) ε κ bn a β = univ.sup' univ_nonempty fun g =>
      S3 (fun j => √n * (avg (a ∘ β) (j, g) - avg a (j, g)) + phi (isEq J G) ε κ bn a (j, g))
        fun j => cv (a ∘ β) (j, g) (j, g) + ε := KS3_eq _ _

/-- Uniform coverage for `T_n` (Kolmogorov-Smirnov, `S₃`). -/
theorem prop34_KS3 {v : Θ → 𝓦 → Option J × G → ℝ} {𝓕 : Set (Θ × Measure 𝓦)} (hne : 𝓕.Nonempty)
    (h𝓕 : Cls (isEq J G) v 2 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ}
    (hε : 0 < ε) {α η : ℝ} (hα : α < 1) (hη : 0 < η) (hηα : η ≤ α) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      (cover (KS3 J G) (isEq J G) ε α η (√(0.3 * Real.log n)) (bn n) (v p.1.1) n (B n))) atTop :=
  prop34 hne h𝓕 hB bn hε hα hη hηα

/-- Last sentence of the proof: `S₁`, and the Cramér-von Mises statistic with either function -/
theorem prop34_others {v : Θ → 𝓦 → Option J × G → ℝ} {𝓕 : Set (Θ × Measure 𝓦)} (hne : 𝓕.Nonempty)
    (h𝓕 : Cls (isEq J G) v 2 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ}
    (hε : 0 < ε) {α η : ℝ} (hα : α < 1) (hη : 0 < η) (hηα : η ≤ α) (c : G → ℝ) (hc : ∀ g, 0 ≤ c g) :
    ∀ Φ ∈ ({KS1 J G, CvM3 J c hc, CvM1 J c hc} : Set (Agg (Option J × G))),
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      (cover Φ (isEq J G) ε α η (√(0.3 * Real.log n)) (bn n) (v p.1.1) n (B n))) atTop :=
  fun _ _ => prop34 hne h𝓕 hB bn hε hα hη hηα

lemma cover_KS3 (ε α η κ bn : ℝ) (v : 𝓦 → Option J × G → ℝ) (n B : ℕ) :
    cover (KS3 J G) (isEq J G) ε α η κ bn v n B = cover (Agg.max' _) (isEq J G) ε α η κ bn v n B := by
  unfold cover Tn crit Tb; simp only [KS3_max]

/-- The case `η = 0`, for `T_n`. -/
theorem prop34_KS3_eta0 {v : Θ → 𝓦 → Option J × G → ℝ} {𝓕 : Set (Θ × Measure 𝓦)} (hne : 𝓕.Nonempty)
    (h𝓕 : Cls (isEq J G) v 2 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ}
    (hε : 0 < ε) {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, pcv p.2 (v p.1) i i = 0 ∨ c ≤ pcv p.2 (v p.1) i i) :
    1 - α ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      (cover (KS3 J G) (isEq J G) ε α 0 (√(0.3 * Real.log n)) (bn n) (v p.1.1) n (B n))) atTop := by
  simp only [cover_KS3]
  exact prop34_eta0 hne h𝓕 hB bn hε hα0 hα hc hvar

end EntryGame.P34
