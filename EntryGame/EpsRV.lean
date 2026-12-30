import EntryGame.Eps

/-! The assumption that selection may depend on `ε` in terms of random variables. -/

set_option linter.unusedSectionVars false
open MeasureTheory Filter
open scoped ENNReal
namespace EntryGame
variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- Random variables that satisfy the assumptions with selection that may depend on `ε`: no condition on how the selection of
behavior and of equilibria depends on `(x, n, ε)`. -/
structure RVe (E : Env X N) (F : Measure (ℝ × ℝ)) (μ : Measure X) (κ : Measure N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  x : Ω → X
  n : Ω → N
  e : Ω → ℝ × ℝ
  xi : Ω → Bool
  Y : Ω → Bool × Bool
  mx : Measurable x
  mn : Measurable n
  me : Measurable e
  mxi : Measurable xi
  mY : Measurable Y
  law : P.map (fun ω => ((x ω, n ω), e ω)) = (μ.prod κ).prod F
  jpm : ∀ᵐ ω ∂P, xi ω = true →
    ((x ω, n ω), e ω) ∈ E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (Y ω)
  psne : ∀ᵐ ω ∂P, xi ω = false →
    ((x ω, n ω), e ω) ∈ E.ev fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) (Y ω)

theorem EMech.C_le {E : Env X N} (m : EMech E) (y w) : m.rC y w ≤ 1 := by
  rw [← m.C1 w]; exact Finset.single_le_sum (fun i _ => m.C0 i w) (Finset.mem_univ y)
theorem EMech.N_le {E : Env X N} (m : EMech E) (y w) : m.rN y w ≤ 1 := by
  rw [← m.N1 w]; exact Finset.single_le_sum (fun i _ => m.N0 i w) (Finset.mem_univ y)

section
variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

/-- Random variables to mechanisms. -/
theorem RVe.to_emech {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (v : RVe E F μ κ P) : ∃ m : EMech E, ∀ y (B : Set X), MeasurableSet B →
      P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, m.gen F κ y x ∂μ := by
  classical
  let L := (μ.prod κ).prod F
  let W : Ω → (X × N) × (ℝ × ℝ) := fun ω => ((v.x ω, v.n ω), v.e ω)
  have mW : Measurable W := (v.mx.prodMk v.mn).prodMk v.me
  let Q : Bool × Bool → Measure ((X × N) × (ℝ × ℝ)) := fun y => (P.restrict (v.Y ⁻¹' {y})).map W
  have my : ∀ y, MeasurableSet (v.Y ⁻¹' {y}) := fun y => v.mY (measurableSet_singleton _)
  have Qap : ∀ y S, MeasurableSet S → (Q y).real S = P.real (W ⁻¹' S ∩ v.Y ⁻¹' {y}) := by
    intro y S hS
    rw [map_measureReal_apply mW hS, measureReal_restrict_apply (mW hS)]
  have Qac : ∀ y, Q y ≪ L := by
    intro y
    have : L = P.map W := v.law.symm
    rw [this]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map mW
  have : ∀ y, IsFiniteMeasure (Q y) := fun y => by dsimp only [Q]; infer_instance
  let g : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun y w => ((Q y).rnDeriv L w).toReal
  have mg : ∀ y, Measurable (g y) := fun y => (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have g0 : ∀ y w, 0 ≤ g y w := fun y w => ENNReal.toReal_nonneg
  have ig : ∀ y, Integrable (g y) L := fun y => Measure.integrable_toReal_rnDeriv
  have gS : ∀ y S, ∫ w in S, g y w ∂L = (Q y).real S := fun y S =>
    Measure.setIntegral_toReal_rnDeriv (Qac y) S
  have gsum : ∀ᵐ w ∂L, ∑ y, g y w = 1 := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun S _ _ => (integrable_finsetSum _ fun y _ => ig y).integrableOn)
      (fun S _ _ => (integrable_const (1 : ℝ)).integrableOn) ?_
    intro S hS _
    rw [integral_finsetSum _ fun y _ => (ig y).integrableOn]
    simp only [gS, Qap _ _ hS]
    have e1 : ∫ _ in S, (1 : ℝ) ∂L = P.real (W ⁻¹' S) := by
      have : L = P.map W := v.law.symm
      rw [setIntegral_const, smul_eq_mul, mul_one, this, map_measureReal_apply mW hS]
    rw [e1, ← measureReal_biUnion_finset]
    · congr 1; ext ω; simp
    · intro y _ y' _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨-, h⟩ ⟨-, h'⟩
      exact hne (h.symm.trans h')
    · intro y _; exact (mW hS).inter (my y)
  have gsupp : ∀ y, ∀ᵐ w ∂L, w ∉ CI E y → g y w = 0 := by
    intro y
    have z : ∫ w in (CI E y)ᶜ, g y w ∂L = 0 := by
      rw [gS, Qap _ _ (meas_CI E y).compl, measureReal_eq_zero_iff]
      have : ∀ᵐ ω ∂P, ω ∉ W ⁻¹' (CI E y)ᶜ ∩ v.Y ⁻¹' {y} := by
        filter_upwards [v.jpm, v.psne] with ω h1 h2
        rintro ⟨p, r⟩
        refine p ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at r
        subst r
        cases c : v.xi ω
        · exact Or.inr (h2 c)
        · exact Or.inl (h1 c)
      rw [ae_iff] at this; simp only [not_not] at this; exact this
    have := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w => g0 y w)
      (ig y).integrableOn).1 z
    exact (ae_restrict_iff' (meas_CI E y).compl).1 this
  obtain ⟨s, s1, s2, s3, s4, -⟩ := exists_sel (Z := (X × N) × (ℝ × ℝ)) (K := Bool × Bool) (fun _ _ => 0)
    (fun _ => measurable_const) (fun y => CI E y) (meas_CI E)
    (fun w => by obtain ⟨y, hy⟩ := jpm_exists (E.h1 w.1) (E.h2 w.1); exact ⟨y, Or.inl hy⟩)
  let G : Set ((X × N) × (ℝ × ℝ)) := {w | ∑ y, g y w = 1} ∩ ⋂ y, (CI E y ∪ {w | g y w = 0})
  have mG : MeasurableSet G := (measurableSet_eq_fun (Finset.measurable_sum _ fun y _ => mg y) measurable_const).inter
    (MeasurableSet.iInter fun y => (meas_CI E y).union (measurableSet_eq_fun (mg y) measurable_const))
  have Gae : ∀ᵐ w ∂L, w ∈ G := by
    filter_upwards [gsum, ae_all_iff.2 gsupp] with w h1 h2
    exact ⟨h1, Set.mem_iInter.2 fun y => by
      by_cases k : w ∈ CI E y
      exacts [Or.inl k, Or.inr (h2 y k)]⟩
  let r : Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun y => G.piecewise (g y) (s y)
  have hr : IsWeight (fun y => ph ⁻¹' CI E y) fun y c => r y (ph c) := by
    refine ⟨fun y => ((mg y).piecewise mG (s1 y)).comp mph, fun y c => ?_, fun c => ?_, fun y c hc => ?_⟩
    · by_cases h : ph c ∈ G
      · simp only [r, Set.piecewise_eq_of_mem _ _ _ h]; exact g0 _ _
      · simp only [r, Set.piecewise_eq_of_notMem _ _ _ h]; exact s2 _ _
    · by_cases h : ph c ∈ G
      · simp only [r, Set.piecewise_eq_of_mem _ _ _ h]; exact h.1
      · simp only [r, Set.piecewise_eq_of_notMem _ _ _ h]; exact s3 _
    · by_cases h : ph c ∈ G
      · simp only [r, Set.piecewise_eq_of_mem _ _ _ h]; exact (Set.mem_iInter.1 h.2 y).resolve_left hc
      · simp only [r, Set.piecewise_eq_of_notMem _ _ _ h]; exact s4 y _ hc
  obtain ⟨m, hm⟩ := emech_of_weight hr
  refine ⟨m, fun y B hB => ?_⟩
  have oa : ∀ᵐ w ∂L, m.out y w = g y w := by
    filter_upwards [Gae] with w h
    have : m.out y w = r y w := hm y (ps w)
    rw [this]; simp only [r, Set.piecewise_eq_of_mem _ _ _ h]
  have io : Integrable (m.out y) L := (ig y).congr (by filter_upwards [oa] with w h using h.symm)
  have hS : MeasurableSet ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) :=
    (hB.prod MeasurableSet.univ).prod MeasurableSet.univ
  have e : {ω | v.Y ω = y ∧ v.x ω ∈ B} = W ⁻¹' ((B ×ˢ Set.univ) ×ˢ Set.univ) ∩ v.Y ⁻¹' {y} := by
    ext ω; simp [W, and_comm]
  rw [e, ← Qap _ _ hS, ← gS, ← integral_congr_ae (ae_restrict_of_ae oa), setIntegral_prod _ io.integrableOn,
    Measure.restrict_univ, setIntegral_prod]
  · simp only [Measure.restrict_univ]; rfl
  · exact io.integral_prod_left.integrableOn

/-- Mechanisms to random variables. -/
theorem from_emech (m : EMech E) :
    ∃ (P : Measure (((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVe E F μ κ P), ∀ y (B : Set X), MeasurableSet B →
        P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, m.gen F κ y x ∂μ := by
  classical
  let L := (μ.prod κ).prod F
  let f : Bool → Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun b y w =>
    if b then m.pi w * m.rC y w else (1 - m.pi w) * m.rN y w
  have mpw : Measurable fun w : (X × N) × (ℝ × ℝ) => m.pi w := m.mpi
  have mf : ∀ b y, Measurable (f b y) := by
    intro b y; cases b
    · exact (measurable_const.sub mpw).mul (m.mN y)
    · exact mpw.mul (m.mC y)
  have f0 : ∀ b y w, 0 ≤ f b y w := by
    intro b y w; cases b
    · exact mul_nonneg (by linarith [m.pi1 w]) (m.N0 _ _)
    · exact mul_nonneg (m.pi0 _) (m.C0 _ _)
  have f1 : ∀ b y w, f b y w ≤ 1 := by
    intro b y w; cases b
    · exact mul_le_one₀ (by linarith [m.pi0 w]) (m.N0 _ _) (m.N_le _ _)
    · exact mul_le_one₀ (m.pi1 _) (m.C0 _ _) (m.C_le _ _)
  have fi : ∀ b y, Integrable (f b y) L := fun b y => integrable_of_bdd (mf b y) 1 fun w => by
    rw [abs_of_nonneg (f0 _ _ _)]; exact f1 _ _ _
  have fsT : ∀ w, ∑ y, f true y w = m.pi w := fun w => by
    change ∑ y, m.pi w * m.rC y w = _
    rw [← Finset.mul_sum, m.C1, mul_one]
  have fsF : ∀ w, ∑ y, f false y w = 1 - m.pi w := fun w => by
    change ∑ y, (1 - m.pi w) * m.rN y w = _
    rw [← Finset.mul_sum, m.N1, mul_one]
  let ι : Bool × (Bool × Bool) → (X × N) × (ℝ × ℝ) → ((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)) :=
    fun c w => (w, c)
  have mι : ∀ c, Measurable (ι c) := fun c => measurable_prodMk_right
  let P : Measure (((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool))) :=
    ∑ c, (L.withDensity fun w => ENNReal.ofReal (f c.1 c.2 w)).map (ι c)
  have Pap : ∀ S, MeasurableSet S → P S = ENNReal.ofReal (∑ c, ∫ w in ι c ⁻¹' S, f c.1 c.2 w ∂L) := by
    intro S hS
    rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg
      fun c _ => integral_nonneg_of_ae (Eventually.of_forall fun w => f0 _ _ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Measure.map_apply (mι c) hS, withDensity_apply _ (mι c hS),
      ofReal_integral_eq_lintegral_ofReal (fi _ _).integrableOn (Eventually.of_forall fun w => f0 _ _ _)]
  have Pr : ∀ S, MeasurableSet S → P.real S = ∑ c, ∫ w in ι c ⁻¹' S, f c.1 c.2 w ∂L := by
    intro S hS
    rw [Measure.real, Pap S hS, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun c _ => integral_nonneg_of_ae (Eventually.of_forall fun w => f0 _ _ _)
  have tot : ∀ S : Set ((X × N) × (ℝ × ℝ)), MeasurableSet S →
      ∑ c : Bool × (Bool × Bool), ∫ w in S, f c.1 c.2 w ∂L = L.real S := by
    intro S hS
    rw [← integral_finsetSum _ fun c _ => (fi _ _).integrableOn]
    have : ∀ w, ∑ c : Bool × (Bool × Bool), f c.1 c.2 w = 1 := fun w => by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, fsT, fsF]; ring
    simp [this]
  have hP : IsProbabilityMeasure P := ⟨by
    rw [Pap _ MeasurableSet.univ]
    simp only [Set.preimage_univ]
    rw [tot _ MeasurableSet.univ]; simp [L]⟩
  have law : P.map Prod.fst = L := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS, Pap _ (measurable_fst hS)]
    have : ∀ c, ι c ⁻¹' (Prod.fst ⁻¹' S) = S := fun c => rfl
    simp only [this]
    rw [tot S hS, ofReal_measureReal]
  have beh : ∀ (b : Bool) (T : Bool × Bool → Set ((X × N) × (ℝ × ℝ))), (∀ y, MeasurableSet (T y)) →
      (∀ y w, w ∉ T y → f b y w = 0) → ∀ᵐ ω ∂P, ω.2.1 = b → ω.1 ∈ T ω.2.2 := by
    intro b T mT h
    have e : {ω : ((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)) | ¬ (ω.2.1 = b → ω.1 ∈ T ω.2.2)}
        = ⋃ y, (T y)ᶜ ×ˢ {(b, y)} := by
      ext ⟨w, c, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff,
        Prod.mk.injEq]
      constructor
      · intro k; push Not at k; exact ⟨y, k.2, k.1, rfl⟩
      · rintro ⟨y', k1, k2, k3⟩ k; subst k3; exact k1 (k k2)
    rw [ae_iff, e, measure_iUnion_null_iff]
    intro y
    rw [Pap _ ((mT y).compl.prod (measurableSet_singleton _)), ENNReal.ofReal_eq_zero]
    refine le_of_eq (Finset.sum_eq_zero fun c _ => ?_)
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    obtain ⟨k1, k2⟩ := hw
    rw [show c = (b, y) from k2]; exact h y w k1
  let v : RVe E F μ κ P :=
    { x := fun ω => ω.1.1.1, n := fun ω => ω.1.1.2, e := fun ω => ω.1.2, xi := fun ω => ω.2.1
      Y := fun ω => ω.2.2
      mx := measurable_fst.comp (measurable_fst.comp measurable_fst)
      mn := measurable_snd.comp (measurable_fst.comp measurable_fst)
      me := measurable_snd.comp measurable_fst
      mxi := measurable_fst.comp measurable_snd
      mY := measurable_snd.comp measurable_snd
      law := law
      jpm := beh true _ E.meas_jpm fun y w h => by
        change m.pi w * m.rC y w = 0; rw [m.Cs y w h, mul_zero]
      psne := beh false _ E.meas_psne fun y w h => by
        change (1 - m.pi w) * m.rN y w = 0; rw [m.Ns y w h, mul_zero] }
  refine ⟨P, hP, v, fun y B hB => ?_⟩
  have hS : MeasurableSet ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) :=
    (hB.prod MeasurableSet.univ).prod MeasurableSet.univ
  have e : {ω | v.Y ω = y ∧ v.x ω ∈ B} =
      ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) ×ˢ (Prod.snd ⁻¹' {y}) := by
    ext ω; simp [v, and_comm]
  rw [e, Pr _ (hS.prod (measurable_snd (measurableSet_singleton _))), Fintype.sum_prod_type, Fintype.sum_bool]
  have k : ∀ b, ∑ y', ∫ w in ι (b, y') ⁻¹' (((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) ×ˢ
      (Prod.snd ⁻¹' {y})), f b y' w ∂L
      = ∫ w in ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))), f b y w ∂L := by
    intro b
    rw [Finset.sum_eq_single y]
    · congr 2; ext w; simp [ι]
    · intro y' _ hne
      have : ι (b, y') ⁻¹' (((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) ×ˢ
          (Prod.snd ⁻¹' {y})) = ∅ := by ext w; simp [ι, hne]
      rw [this, setIntegral_empty]
    · simp
  rw [k true, k false, ← integral_add (fi _ _).integrableOn (fi _ _).integrableOn]
  change ∫ w in ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))), m.out y w ∂L = _
  have io : Integrable (m.out y) L := (fi true y).add (fi false y)
  rw [setIntegral_prod _ io.integrableOn, Measure.restrict_univ]
  change ∫ z in B ×ˢ Set.univ, (∫ e, m.out y (z, e) ∂F) ∂(μ.prod κ) = _
  rw [setIntegral_prod]
  · simp only [Measure.restrict_univ]; rfl
  · exact io.integral_prod_left.integrableOn

/-- **Observational equivalence under the assumption that selection may depend on `ε`.** -/
theorem eps_obs_equiv (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ (P : Measure (((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVe E F μ κ P), ∀ y (B : Set X), MeasurableSet B →
        P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) ↔
    ∀ᵐ x ∂μ, Q (false, false) x = P0 E F x ∧ ∀ y, y ≠ (false, false) →
        ∫ n, Ly E F y (x, n) ∂κ ≤ Q y x ∧ Q y x ≤ ∫ n, Uy E F y (x, n) ∂κ := by
  rw [← eps_sharp_set (μ := μ) (κ := κ) hF Q mQ Q0 Q1]
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  constructor
  · rintro ⟨P, hP, v, hv⟩
    obtain ⟨m, hm⟩ := v.to_emech
    refine ⟨m, ae_all_iff.2 fun y => ?_⟩
    have ig : Integrable (m.gen F κ y) μ := by
      have i : Integrable (m.out y) ((μ.prod κ).prod F) := integrable_of_bdd (m.meas_out y) 1 fun w => by
        rw [abs_of_nonneg (m.out0 _ _)]; exact m.out_le _ _
      exact i.integral_prod_left.integral_prod_left
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => (integrable_of_bdd (mQ y) 1 fun x => by
        rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _).integrableOn)
      (fun s _ _ => ig.integrableOn) fun s hs _ => ?_
    rw [← hv y s hs, hm y s hs]
  · rintro ⟨m, hm⟩
    obtain ⟨P, hP, v, hv⟩ := from_emech (μ := μ) (κ := κ) (F := F) m
    refine ⟨P, hP, v, fun y B hB => ?_⟩
    rw [hv y B hB]
    exact setIntegral_congr_ae hB (hm.mono fun x hx _ => (hx y).symm)

end
end EntryGame
