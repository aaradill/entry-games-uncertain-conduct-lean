import EntryGame.P34Final

/-! Coverage of the two-step confidence sets, with the size of the second-step test taken from the
proof of uniform coverage and not assumed. The coverage of the first step is a hypothesis, as in the paper. -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset MeasureTheory ProbabilityTheory Filter Topology

section size
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Agg ι} {eq : ι → Prop} [DecidablePred eq]
variable {𝓦 : Type*} [MeasurableSpace 𝓦] {Θ : Type*}

/-- The event that the test rejects, `c_n < T_n` -/
def rej (Φ : Agg ι) (eq : ι → Prop) [DecidablePred eq] (ε α η κ bn : ℝ) (v : 𝓦 → ι → ℝ) (n B : ℕ) :
    Set ((Fin n → 𝓦) × (Fin B → Fin n → Fin n)) :=
  {p | crit Φ eq ε κ bn α η (fun m => v (p.1 m)) p.2 < Tn Φ eq ε (fun m => v (p.1 m))}

lemma cover_of_not_rej {ε α η κ bn : ℝ} {v : 𝓦 → ι → ℝ} {n B : ℕ}
    {q : (Fin n → 𝓦) × (Fin B → Fin n → Fin n)} (h : q ∉ rej Φ eq ε α η κ bn v n B) :
    q ∈ cover Φ eq ε α η κ bn v n B := by
  simpa only [rej, cover, Set.mem_setOf_eq, not_lt] using h

/-- size, uniformly over the class -/
theorem size1 {v : Θ → 𝓦 → ι → ℝ} {M : ℝ} (hM : 0 ≤ M) {𝓕 : Set (Θ × Measure 𝓦)}
    (h𝓕 : Cls eq v M 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α η : ℝ} (hα : α < 1)
    (hη : 0 < η) (hηα : η ≤ α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ 𝓕, (PP p.2 n (B n)).real (rej Φ eq ε α η (κ n) (bn n) (v p.1) n (B n)) ≤ α + δ := by
  by_contra hcon
  push Not at hcon
  choose n hn p hp hbad using fun m : ℕ => hcon (m + 1)
  obtain ⟨D, S, Q, hQ⟩ := extract h𝓕 hB hκ bn
    (fun F v n B κ bn => α + δ < (PP F n B).real (rej Φ eq ε α η κ bn v n B)) n hn p hp hbad
  obtain ⟨k, hk⟩ := (Q.part1 (Φ := Φ) hM hε hα hη hηα hδ).exists
  exact absurd hk (not_le.2 (hQ k))

/-- The same with `η = 0`, for the maximum -/
theorem size2 {v : Θ → 𝓦 → ι → ℝ} {M : ℝ} (hM : 0 ≤ M) {𝓕 : Set (Θ × Measure 𝓦)}
    (h𝓕 : Cls eq v M 𝓕) {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα0 : 0 < α)
    (hα : α < 1 / 2) {c : ℝ} (hc : 0 < c)
    (hvar : ∀ p ∈ 𝓕, ∀ i, pcv p.2 (v p.1) i i = 0 ∨ c ≤ pcv p.2 (v p.1) i i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ 𝓕,
      (PP p.2 n (B n)).real (rej (Agg.max' ι) eq ε α 0 (κ n) (bn n) (v p.1) n (B n)) ≤ α + δ := by
  by_contra hcon
  push Not at hcon
  choose n hn p hp hbad using fun m : ℕ => hcon (m + 1)
  obtain ⟨D, S, Q, hQ⟩ := extract h𝓕 hB hκ bn
    (fun F v n B κ bn => α + δ < (PP F n B).real (rej (Agg.max' ι) eq ε α 0 κ bn v n B) ∧
      ∀ i, pcv F v i i = 0 ∨ c ≤ pcv F v i i) n hn p hp fun m => ⟨hbad m, hvar _ (hp m)⟩
  obtain ⟨k, hk⟩ := (Q.part2 hM hε hα0 hα hc (fun k => (hQ k).2) hδ).exists
  exact absurd hk (not_le.2 (hQ k).1)
end size

section bonf
variable {𝓦 : Type*} [MeasurableSpace 𝓦] {Θ : Type*}

/-- Bonferroni. `A n p w` says that the first step covers, `R n p` is the rejection event of the second
step, and `C n p` contains every point where the first step covers and the second does not reject.
No measurability of the first-step event is needed. -/
theorem bonf {𝓕 : Set (Θ × Measure 𝓦)} (hne : 𝓕.Nonempty) (hprob : ∀ p ∈ 𝓕, IsProbabilityMeasure p.2)
    {B : ℕ → ℕ} (A : ∀ n, Θ × Measure 𝓦 → Set (Fin n → 𝓦))
    (R C : ∀ n, Θ × Measure 𝓦 → Set ((Fin n → 𝓦) × (Fin (B n) → Fin n → Fin n)))
    (hC : ∀ n, ∀ p ∈ 𝓕, ∀ q, q.1 ∈ A n p → q ∉ R n p → q ∈ C n p) {a1 a2 : ℝ}
    (h1 : 1 - a1 ≤ liminf (fun n => ⨅ p : 𝓕, (Measure.pi fun _ : Fin n => p.1.2).real (A n p.1)) atTop)
    (h2 : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ 𝓕, (PP p.2 n (B n)).real (R n p) ≤ a2 + δ) :
    1 - (a1 + a2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real (C n p.1)) atTop := by
  have hle : ∀ᶠ n in atTop, ∀ p ∈ 𝓕, (PP p.2 n (B n)).real (C n p) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn p hp
    have := hprob p hp
    have := unif_prob (n := n) (by omega)
    exact measureReal_le_one
  refine to_liminf (P := fun n p => (PP p.2 n (B n)).real (C n p)) hne
    (fun _ _ _ => measureReal_nonneg) hle fun δ hδ => ?_
  have low : ∀ n, BddBelow (Set.range fun p : 𝓕 => (Measure.pi fun _ : Fin n => p.1.2).real (A n p.1)) :=
    fun n => ⟨0, by rintro _ ⟨t, rfl⟩; exact measureReal_nonneg⟩
  have : Nonempty 𝓕 := hne.to_subtype
  have e1 := eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith : 1 - a1 - δ / 2 < 1 - a1) h1)
    (isBoundedUnder_of ⟨0, fun n => le_ciInf fun t => measureReal_nonneg⟩)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 e1
  obtain ⟨N2, hN2⟩ := h2 (δ / 2) (half_pos hδ)
  refine ⟨max (max N1 N2) 1, fun n hn p hp => ?_⟩
  have n1 : N1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have n2 : N2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have n3 : 1 ≤ n := (le_max_right _ _).trans hn
  have := hprob p hp
  have := unif_prob (n := n) (by omega)
  have g1 := (hN1 n n1).trans_le (ciInf_le (low n) ⟨p, hp⟩)
  have g2 := hN2 n n2 p hp
  have e : (PP p.2 n (B n)).real {q | q.1 ∈ A n p} = (Measure.pi fun _ : Fin n => p.2).real (A n p) := by
    have : {q : (Fin n → 𝓦) × (Fin (B n) → Fin n → Fin n) | q.1 ∈ A n p} = A n p ×ˢ Set.univ := by
      ext; simp
    rw [this, Measure.real, Measure.real, Measure.prod_prod]; simp
  have hsub : {q : (Fin n → 𝓦) × (Fin (B n) → Fin n → Fin n) | q.1 ∈ A n p} ⊆ C n p ∪ R n p := by
    intro q hq
    by_cases h : q ∈ R n p
    · exact Or.inr h
    · exact Or.inl (hC n p hp q hq h)
  have u := (measureReal_mono (μ := PP p.2 n (B n)) hsub).trans (measureReal_union_le _ _)
  rw [e] at u
  simp only at g1
  linarith
end bonf

/-! The paper's form. `v (γ,ϑ)` has the equality (`none`) and the inequalities (`some u`); the second step
uses the inequalities only. -/
variable {J G : Type*} [Fintype J] [Fintype G] [DecidableEq J] [DecidableEq G]
variable {𝓦 : Type*} [MeasurableSpace 𝓦] {Γ V : Type*}

/-- The inequality moments -/
def ineq (v : 𝓦 → Option J × G → ℝ) : 𝓦 → J × G → ℝ := fun x i => v x (some i.1, i.2)

/-- No equality among them -/
abbrev noEq (ι : Type*) : ι → Prop := fun _ => False

/-- Maximum over the instruments of the maximum over the inequalities -/
noncomputable def KSU (J G : Type*) [Fintype J] [Fintype G] : Agg (J × G) :=
  (Agg.max' G).comp' (Agg.max' J) fun _ h => Agg.nonneg _ h

/-- `T_n^U`, from the inequality moments only -/
theorem TnU_paper [Nonempty G] (ε : ℝ) {n : ℕ} (a : Fin n → J × G → ℝ) :
    Tn (KSU J G) (noEq _) ε a = univ.sup' univ_nonempty fun g =>
      (univ : Finset J).fold max 0 fun u => (min (√n * avg a (u, g) / √(cv a (u, g) (u, g) + ε)) 0) ^ 2 := by
  have h0 : ∀ g : G, 0 ≤ (univ : Finset J).fold max 0
      fun u => (min (√n * avg a (u, g) / √(cv a (u, g) (u, g) + ε)) 0) ^ 2 :=
    fun g => (le_fold_max _).2 (Or.inl le_rfl)
  rw [← max_eq h0]
  simp [Tn, Stat, KSU, Agg.comp', Agg.max', tm, noEq]

lemma KSU_max (D : Finset (J × G)) (m s : J × G → ℝ) :
    Stat (KSU J G) (noEq _) D m s = Stat (Agg.max' _) (noEq _) D m s := by
  simp only [Stat, KSU, Agg.comp', Agg.max']
  apply le_antisymm
  · simp only [fold_max_le]
    refine ⟨(le_fold_max _).2 (Or.inl le_rfl), fun g _ => ⟨(le_fold_max _).2 (Or.inl le_rfl), fun j _ => ?_⟩⟩
    exact (le_fold_max _).2 (Or.inr ⟨(j, g), mem_univ _, le_rfl⟩)
  · rw [fold_max_le]
    refine ⟨(le_fold_max _).2 (Or.inl le_rfl), fun i _ => ?_⟩
    refine (le_fold_max _).2 (Or.inr ⟨i.2, mem_univ _, ?_⟩)
    exact (le_fold_max _).2 (Or.inr ⟨i.1, mem_univ _, le_rfl⟩)

lemma Cls.ineq {Θ : Type*} {v : Θ → 𝓦 → Option J × G → ℝ} {M : ℝ} {𝓕 : Set (Θ × Measure 𝓦)}
    (h : Cls (isEq J G) v M 𝓕) : Cls (noEq (J × G)) (fun θ => P34.ineq (v θ)) M 𝓕 where
  prob := h.prob
  meas p hp := measurable_pi_iff.2 fun i => (measurable_pi_apply (some i.1, i.2)).comp (h.meas p hp)
  bdd p hp x i := h.bdd p hp x _
  mean_eq _ _ _ hi := hi.elim
  mean_nonneg p hp i := h.mean_nonneg p hp _

/-- `CS_n^ϑ`: the values of `ϑ` that the second step does not reject for some `γ` in the first-step set -/
def CStheta (Φ : Agg (J × G)) (ε α2 η κ bn : ℝ) (v : Γ × V → 𝓦 → Option J × G → ℝ) {n B : ℕ}
    (CSg : (Fin n → 𝓦) → Set Γ) (q : (Fin n → 𝓦) × (Fin B → Fin n → Fin n)) : Set V :=
  {t | ∃ g ∈ CSg q.1, q ∈ cover Φ (noEq _) ε α2 η κ bn (ineq (v (g, t))) n B}

/-- The values `(γ,ϑ)` that pass both steps -/
def CSboth (Φ : Agg (J × G)) (ε α2 η κ bn : ℝ) (v : Γ × V → 𝓦 → Option J × G → ℝ) {n B : ℕ}
    (CSg : (Fin n → 𝓦) → Set Γ) (q : (Fin n → 𝓦) × (Fin B → Fin n → Fin n)) : Set (Γ × V) :=
  {t | t.1 ∈ CSg q.1 ∧ q ∈ cover Φ (noEq _) ε α2 η κ bn (ineq (v t)) n B}

section main
variable {v : Γ × V → 𝓦 → Option J × G → ℝ} {𝓕 : Set ((Γ × V) × Measure 𝓦)} (hne : 𝓕.Nonempty) {M : ℝ}
  (hM : 0 ≤ M) (h𝓕 : Cls (isEq J G) v M 𝓕) (γ0 : Measure 𝓦 → Γ) (h0 : ∀ p ∈ 𝓕, p.1.1 = γ0 p.2)
  {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
  (CSg : ∀ n, (Fin n → 𝓦) → Set Γ) {α1 α2 : ℝ}
  (h1 : 1 - α1 ≤ liminf (fun n => ⨅ p : 𝓕, (Measure.pi fun _ : Fin n => p.1.2).real
    {w | γ0 p.1.2 ∈ CSg n w}) atTop)
include hne hM h𝓕 h0 hB hε h1

/-- **Two-step coverage** (any of the statistics). -/
theorem prop35 (Φ : Agg (J × G)) {η : ℝ} (hα : α2 < 1) (hη : 0 < η) (hηα : η ≤ α2) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1.2 ∈ CStheta Φ ε α2 η (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) atTop := by
  refine bonf (B := B) hne h𝓕.prob (fun n p => {w | γ0 p.2 ∈ CSg n w})
    (fun n p => rej Φ (noEq _) ε α2 η (√(0.3 * Real.log n)) (bn n) (ineq (v p.1)) n (B n))
    (fun n p => {q | p.1.2 ∈ CStheta Φ ε α2 η (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) ?_ h1
    fun δ hδ => size1 hM h𝓕.ineq hB kappa_lim bn hε hα hη hηα hδ
  intro n p hp q hq hr
  refine ⟨p.1.1, ?_, cover_of_not_rej hr⟩
  rw [h0 p hp]; exact hq

/-- The set of `(γ,ϑ)` that pass both steps -/
theorem prop35_both (Φ : Agg (J × G)) {η : ℝ} (hα : α2 < 1) (hη : 0 < η) (hηα : η ≤ α2) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1 ∈ CSboth Φ ε α2 η (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) atTop := by
  refine bonf (B := B) hne h𝓕.prob (fun n p => {w | γ0 p.2 ∈ CSg n w})
    (fun n p => rej Φ (noEq _) ε α2 η (√(0.3 * Real.log n)) (bn n) (ineq (v p.1)) n (B n))
    (fun n p => {q | p.1 ∈ CSboth Φ ε α2 η (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) ?_ h1
    fun δ hδ => size1 hM h𝓕.ineq hB kappa_lim bn hε hα hη hηα hδ
  intro n p hp q hq hr
  refine ⟨?_, cover_of_not_rej hr⟩
  rw [h0 p hp]; exact hq

/-- Both sets with `η = 0`, for `T_n^U` -/
theorem prop35_eta0 (hα0 : 0 < α2) (hα : α2 < 1 / 2) {c : ℝ} (hc : 0 < c)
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
  · refine bonf (B := B) hne h𝓕.prob (fun n p => {w | γ0 p.2 ∈ CSg n w}) _
      (fun n p => {q | p.1.2 ∈ CStheta (KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) ?_ h1 hs
    intro n p hp q hq hr
    refine ⟨p.1.1, ?_, cover_of_not_rej hr⟩
    rw [h0 p hp]; exact hq
  · refine bonf (B := B) hne h𝓕.prob (fun n p => {w | γ0 p.2 ∈ CSg n w}) _
      (fun n p => {q | p.1 ∈ CSboth (KSU J G) ε α2 0 (√(0.3 * Real.log n)) (bn n) v (CSg n) q}) ?_ h1 hs
    intro n p hp q hq hr
    refine ⟨?_, cover_of_not_rej hr⟩
    rw [h0 p hp]; exact hq
end main

/-! The same for a second step with equalities and inequalities, as with a flexible specification of `π`,
where `V` is the set of pairs `(ϑ,h)`. -/
theorem twostep_general {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Agg ι) (eq : ι → Prop)
    [DecidablePred eq] {v : Γ × V → 𝓦 → ι → ℝ} {𝓕 : Set ((Γ × V) × Measure 𝓦)} (hne : 𝓕.Nonempty)
    {M : ℝ} (hM : 0 ≤ M) (h𝓕 : Cls eq v M 𝓕) (γ0 : Measure 𝓦 → Γ) (h0 : ∀ p ∈ 𝓕, p.1.1 = γ0 p.2)
    {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (bn : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (CSg : ∀ n, (Fin n → 𝓦) → Set Γ) {α1 α2 η : ℝ} (hα : α2 < 1) (hη : 0 < η) (hηα : η ≤ α2)
    (h1 : 1 - α1 ≤ liminf (fun n => ⨅ p : 𝓕, (Measure.pi fun _ : Fin n => p.1.2).real
      {w | γ0 p.1.2 ∈ CSg n w}) atTop) :
    1 - (α1 + α2) ≤ liminf (fun n => ⨅ p : 𝓕, (PP p.1.2 n (B n)).real
      {q | p.1.1 ∈ {t : Γ × V | t.1 ∈ CSg n q.1 ∧
        q ∈ cover Φ eq ε α2 η (√(0.3 * Real.log n)) (bn n) (v t) n (B n)}}) atTop := by
  refine bonf (B := B) hne h𝓕.prob (fun n p => {w | γ0 p.2 ∈ CSg n w})
    (fun n p => rej Φ eq ε α2 η (√(0.3 * Real.log n)) (bn n) (v p.1) n (B n))
    (fun n p => {q | p.1 ∈ {t : Γ × V | t.1 ∈ CSg n q.1 ∧
        q ∈ cover Φ eq ε α2 η (√(0.3 * Real.log n)) (bn n) (v t) n (B n)}}) ?_ h1
    fun δ hδ => size1 hM h𝓕 hB kappa_lim bn hε hα hη hηα hδ
  intro n p hp q hq hr
  refine ⟨?_, cover_of_not_rej hr⟩
  rw [h0 p hp]; exact hq

end EntryGame.P34
