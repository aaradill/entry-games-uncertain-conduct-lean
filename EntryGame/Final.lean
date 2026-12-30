import EntryGame.Bridge

/-! The sharp identified set, stated for random variables that satisfy the assumptions of the paper. -/

set_option linter.unusedSectionVars false
open MeasureTheory Filter
open scoped ENNReal
namespace EntryGame
variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]
  {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

theorem gen_int (hF : NoTies F) (m : Mech E) (y : Bool × Bool) : Integrable (m.gen F κ y) μ := by
  have : Integrable (m.cond F y) (μ.prod κ) := integrable_of_bdd (cond_meas hF m y) 1 fun z => by
    rw [abs_of_nonneg (cond_bdd F m y z).1]; exact (cond_bdd F m y z).2
  exact this.integral_prod_left

/-- Necessity, on any probability space. -/
theorem sharp_necessary (hF : NoTies F) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : RV E F μ κ P) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1)
    (hQ : ∀ y (B : Set X), MeasurableSet B → P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) :
    ∀ᵐ x ∂μ, Q (false, false) x = P0 E F x ∧ ∀ u : Fin 3 → ℝ, dot u (fun y => Q y x) ≤
        ∫ n, max (dot u fun y => pC E F y (x, n)) (max (dot u fun y => pN1 E F y (x, n))
          (dot u fun y => pN2 E F y (x, n))) ∂κ := by
  obtain ⟨m, -, -, hm⟩ := v.to_mech hF
  refine (sharp_set hF Q mQ Q0 Q1).1 ⟨m, ae_all_iff.2 fun y => ?_⟩
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => (integrable_of_bdd (mQ y) 1 fun x => by
      rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _).integrableOn)
    (fun s _ _ => (gen_int hF m y).integrableOn) fun s hs _ => ?_
  rw [← hQ y s hs, hm y s hs]

/-- **Observational equivalence.** Random variables that satisfy Assumptions G1, G2 and B1 at this parameter
value and reproduce the distribution `Q` of the outcome given the observables exist if and only if the moment
equality and the support-function inequalities hold a.s. -/
theorem obs_equiv (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ (P : Measure (((X × N) × (ℝ × ℝ)) × (Bool × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RV E F μ κ P), ∀ y (B : Set X), MeasurableSet B →
        P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) ↔
    ∀ᵐ x ∂μ, Q (false, false) x = P0 E F x ∧ ∀ u : Fin 3 → ℝ, dot u (fun y => Q y x) ≤
        ∫ n, max (dot u fun y => pC E F y (x, n)) (max (dot u fun y => pN1 E F y (x, n))
          (dot u fun y => pN2 E F y (x, n))) ∂κ := by
  constructor
  · rintro ⟨P, hP, v, hv⟩
    exact sharp_necessary hF v Q mQ Q0 Q1 hv
  · intro h
    obtain ⟨m, hm⟩ := (sharp_set (μ := μ) (κ := κ) hF Q mQ Q0 Q1).2 h
    obtain ⟨P, hP, v, -, hv⟩ := from_mech (μ := μ) (κ := κ) hF m
    refine ⟨P, hP, v, fun y B hB => ?_⟩
    rw [hv y B hB]
    exact setIntegral_congr_ae hB (hm.mono fun x hx _ => (hx y).symm)

/-- Identified set with `J` directions: any subset of the directions gives an outer set. -/
theorem outer_set {Q : Bool × Bool → X → ℝ} (U : Set (Fin 3 → ℝ)) (x : X) {M : (Fin 3 → ℝ) → ℝ}
    (h : ∀ u, dot u (fun y => Q y x) ≤ M u) : ∀ u ∈ U, dot u (fun y => Q y x) ≤ M u := fun u _ => h u

/-- The condition on `ε` holds when its distribution has a density. -/
theorem noTies_of_density (h : F ≪ (volume : Measure (ℝ × ℝ))) : NoTies F := by
  have line : ∀ g : ℝ × ℝ → ℝ, Measurable g → (∀ c, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), g p ≠ c) →
      ∀ c, F {e | g e = c} = 0 := by
    intro g _ hg c
    refine h ?_
    have := hg c; rw [ae_iff] at this; simpa using this
  have sn : ∀ c : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := fun c => by
    simp [ae_iff]
  refine ⟨line _ measurable_fst fun c => ?_, line _ measurable_snd fun c => ?_,
    line _ (measurable_snd.sub measurable_fst) fun c => ?_⟩
  · rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ c)
      (measurableSet_eq_fun measurable_fst measurable_const).compl).2 ?_
    filter_upwards [sn c] with a ha using Eventually.of_forall fun _ => ha
  · rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.2 ≠ c)
      (measurableSet_eq_fun measurable_snd measurable_const).compl).2 ?_
    exact Eventually.of_forall fun _ => sn c
  · have mdiff : Measurable fun e : ℝ × ℝ => e.2 - e.1 := measurable_snd.sub measurable_fst
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.2 - p.1 ≠ c)
      (measurableSet_eq_fun mdiff measurable_const).compl).2 ?_
    refine Eventually.of_forall fun a => ?_
    filter_upwards [sn (c + a)] with b hb h'
    exact hb (by linarith)

/-- Continuous marginals are not enough: if `ε₂ = ε₁`, with `ε₁` uniform on `[0,1]`, both marginals are free
of atoms and the difference of the two shocks is zero with probability one. -/
theorem marginals_not_enough : ∃ G : Measure (ℝ × ℝ), IsProbabilityMeasure G ∧
    (∀ c, G {e | e.1 = c} = 0) ∧ (∀ c, G {e | e.2 = c} = 0) ∧ G {e | e.2 - e.1 = 0} = 1 := by
  let U : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have md : Measurable fun t : ℝ => (t, t) := measurable_id.prodMk measurable_id
  refine ⟨U.map fun t => (t, t), ⟨by rw [Measure.map_apply md MeasurableSet.univ]; simp⟩, fun c => ?_, fun c => ?_, ?_⟩
  · rw [Measure.map_apply md (measurableSet_eq_fun measurable_fst measurable_const)]
    change U {t | t = c} = 0
    simp
  · rw [Measure.map_apply md (measurableSet_eq_fun measurable_snd measurable_const)]
    change U {t | t = c} = 0
    simp
  · have mdiff : Measurable fun e : ℝ × ℝ => e.2 - e.1 := measurable_snd.sub measurable_fst
    rw [Measure.map_apply md (measurableSet_eq_fun mdiff measurable_const)]
    simp

end EntryGame
