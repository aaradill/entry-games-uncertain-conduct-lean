import EntryGame.MixedRV

/-! Mixed strategies with unrestricted equilibrium selection in terms of random variables. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Filter
open scoped ENNReal
namespace EntryGame
variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- Random variables that satisfy the assumptions with mixed strategies and unrestricted equilibrium selection. `xi = true` is JPM and `lam = l` is
equilibrium `l`. -/
structure RVu (E : Env X N) (F : Measure (ℝ × ℝ)) (μ : Measure X) (κ : Measure N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  x : Ω → X
  n : Ω → N
  e : Ω → ℝ × ℝ
  xi : Ω → Bool
  lam : Ω → Fin 3
  Y : Ω → Bool × Bool
  mx : Measurable x
  mn : Measurable n
  me : Measurable e
  mxi : Measurable xi
  mlam : Measurable lam
  mY : Measurable Y
  law : P.map (fun ω => ((x ω, n ω), e ω)) = (μ.prod κ).prod F
  /-- `c b l (x,n,ε) = Pr(ξ = b, λ = l | x, n, ε)` -/
  c : Bool → Fin 3 → (X × N) × (ℝ × ℝ) → ℝ
  mc : ∀ b l, Measurable (c b l)
  c0 : ∀ b l z, 0 ≤ c b l z
  c1 : ∀ z, ∑ b, ∑ l, c b l z = 1
  /-- `π(x,n) = Pr(ξ = 1 | x, n)` -/
  pi : X × N → ℝ
  mpi : Measurable pi
  /-- `ξ` is independent of `ε` given `(x,n)`. The distribution of `λ` may depend on `ε`. -/
  indep : ∀ w, ∑ l, c true l w = pi w.1
  /-- `c` is the conditional distribution of `(ξ,λ)` given `(x,n,ε)`: a definition, not a restriction. -/
  sel : ∀ b l (S : Set ((X × N) × (ℝ × ℝ))), MeasurableSet S →
    P.real {ω | (xi ω = b ∧ lam ω = l) ∧ ((x ω, n ω), e ω) ∈ S} = ∫ w in S, c b l w ∂((μ.prod κ).prod F)
  /-- JPM behavior -/
  jpm : ∀ᵐ ω ∂P, xi ω = true →
    ((x ω, n ω), e ω) ∈ E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 (Y ω)
  /-- Nash behavior outside the region of multiple equilibria, where the unique equilibrium is pure. -/
  psne : ∀ᵐ ω ∂P, xi ω = false → ((x ω, n ω), e ω) ∉ E.ev RM →
    ((x ω, n ω), e ω) ∈ E.ev fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) (Y ω)
  /-- Nash behavior in the region of multiple equilibria: given `(x, n, ε, ξ = 2, λ = l)`, the distribution of the
  outcome is that of equilibrium `l`. For the mixed equilibrium, `sig E 2` is the product of the two entry
  probabilities `a₂/Δ₂` and `a₁/Δ₁`, so the two entry decisions are independent draws given all those variables. -/
  mix : ∀ l y (S : Set ((X × N) × (ℝ × ℝ))), MeasurableSet S → S ⊆ E.ev RM →
    P.real {ω | ((xi ω = false ∧ lam ω = l) ∧ Y ω = y) ∧ ((x ω, n ω), e ω) ∈ S}
      = ∫ w in S, c false l w * sig E l y w ∂((μ.prod κ).prod F)

section
variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

namespace RVu
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (v : RVu E F μ κ P)

/-- The probability of `Y = y` and `(x,n,ε) ∈ T`, as an integral of the weighted candidates. -/
theorem mixW (hF : NoTies F) (y : Bool × Bool) {T : Set ((X × N) × (ℝ × ℝ))} (mT : MeasurableSet T) :
    P.real {ω | v.Y ω = y ∧ ((v.x ω, v.n ω), v.e ω) ∈ T} =
      ∫ w in T, (∑ l, v.c true l w * cand E none y w + ∑ l, v.c false l w * cand E (some l) y w)
        ∂((μ.prod κ).prod F) := by
  let Lw := (μ.prod κ).prod F
  let W : Ω → (X × N) × (ℝ × ℝ) := fun ω => ((v.x ω, v.n ω), v.e ω)
  have mW : Measurable W := (v.mx.prodMk v.mn).prodMk v.me
  have nt : ∀ᵐ ω ∂P, W ω ∈ E.ev NT := by
    have h : ∀ᵐ w ∂(P.map W), w ∈ E.ev NT := by
      have e : P.map W = Lw := v.law
      rw [e]; exact nt_ae_prod hF
    exact ae_of_ae_map mW.aemeasurable h
  have bc : ∀ b l z, v.c b l z ≤ 1 := fun b l z => by
    have h1 : v.c b l z ≤ ∑ l, v.c b l z :=
      Finset.single_le_sum (f := fun l => v.c b l z) (fun i _ => v.c0 b i z) (Finset.mem_univ l)
    have h2 : ∑ l, v.c b l z ≤ ∑ b, ∑ l, v.c b l z :=
      Finset.single_le_sum (f := fun b => ∑ l, v.c b l z)
        (fun i _ => Finset.sum_nonneg fun l _ => v.c0 i l z) (Finset.mem_univ b)
    rw [v.c1] at h2; linarith
  -- integrals of the weighted candidates
  have ic : ∀ b l k, Integrable (fun w => v.c b l w * cand E k y w) Lw := fun b l k =>
    integrable_of_bdd ((v.mc b l).mul (meas_cand k y)) 2 fun w => by
      change |v.c b l w * cand E k y w| ≤ 2
      rw [abs_mul, abs_of_nonneg (v.c0 _ _ _)]
      have := cand_bdd (E := E) k y w; have := bc b l w; have := v.c0 b l w
      have := abs_nonneg (cand E k y w)
      nlinarith
  have indS : ∀ (R : Set ((X × N) × (ℝ × ℝ))), MeasurableSet R → ∀ b l,
      ∫ w in T, v.c b l w * R.indicator (fun _ => (1 : ℝ)) w ∂Lw = ∫ w in R ∩ T, v.c b l w ∂Lw := by
    intro R hR b l
    rw [← integral_indicator mT, ← integral_indicator (hR.inter mT)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases h1 : w ∈ T <;> by_cases h2 : w ∈ R <;> simp [h1, h2]
  -- JPM
  have kJ : ∀ l, P.real {ω | ((v.xi ω = true ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T}
      = ∫ w in T, v.c true l w * cand E none y w ∂Lw := by
    intro l
    have e1 : P.real {ω | ((v.xi ω = true ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T}
        = P.real {ω | (v.xi ω = true ∧ v.lam ω = l) ∧ W ω ∈ E.ev (RJ y) ∩ T} := by
      refine measureReal_congr ?_
      filter_upwards [nt, v.jpm] with ω h hj
      obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := id h
      have jr := jpm_region (E.h1 (v.x ω, v.n ω)) (E.h2 (v.x ω, v.n ω)) h
      obtain ⟨y0, -, hu⟩ := jpm_unique (E.h1 (v.x ω, v.n ω)) (E.h2 (v.x ω, v.n ω)) n1 n2 n3 n6 n7
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        refine ⟨a, ?_, c⟩
        have := hj a.1; rw [b] at this; exact (jr y).1 this
      · rintro ⟨a, b, c⟩
        exact ⟨⟨a, (hu _ (hj a.1)).trans (hu _ ((jr y).2 b)).symm⟩, c⟩
    rw [e1, v.sel true l _ ((E.meas_RJ y).inter mT)]
    exact (indS _ (E.meas_RJ y) true l).symm
  -- Nash play, equilibrium `l`
  have kN : ∀ l, P.real {ω | ((v.xi ω = false ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T}
      = ∫ w in T, v.c false l w * cand E (some l) y w ∂Lw := by
    intro l
    have mM : MeasurableSet (E.ev RM) := E.meas_RM
    have mset : ∀ R, MeasurableSet R →
        MeasurableSet {ω | ((v.xi ω = false ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ R} := fun R hR =>
      (((v.mxi (measurableSet_singleton _)).inter (v.mlam (measurableSet_singleton _))).inter
        (v.mY (measurableSet_singleton _))).inter (mW hR)
    have split : P.real {ω | ((v.xi ω = false ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T}
        = P.real {ω | ((v.xi ω = false ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T ∩ (E.ev RM)ᶜ}
        + P.real {ω | ((v.xi ω = false ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T ∩ E.ev RM} := by
      rw [← measureReal_union ?_ (mset _ (mT.inter mM))]
      · congr 1; ext ω
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases h : W ω ∈ E.ev RM <;> simp [h]
      · rw [Set.disjoint_left]; rintro ω ⟨-, -, a⟩ ⟨-, -, b⟩; exact a b
    have off : P.real {ω | ((v.xi ω = false ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T ∩ (E.ev RM)ᶜ}
        = ∫ w in T, v.c false l w * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w ∂Lw := by
      have e1 : P.real {ω | ((v.xi ω = false ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T ∩ (E.ev RM)ᶜ}
          = P.real {ω | (v.xi ω = false ∧ v.lam ω = l) ∧ W ω ∈ E.ev (RU y) ∩ T} := by
        refine measureReal_congr ?_
        filter_upwards [nt, v.psne] with ω h hp
        obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := id h
        have pr := psne_region (E.h1 (v.x ω, v.n ω)) (E.h2 (v.x ω, v.n ω)) h
        constructor
        · rintro ⟨⟨a, b⟩, c, d⟩
          refine ⟨a, ?_, c⟩
          have k := hp a.1 d; rw [b] at k
          exact ((pr y).1 k).resolve_right fun g => d g.1
        · rintro ⟨a, b, c⟩
          have d : W ω ∉ E.ev RM := fun g =>
            (ru_excl (z := y) (E.h1 (v.x ω, v.n ω)) (E.h2 (v.x ω, v.n ω)) b).2 g
          have k := ((pr _).1 (hp a.1 d)).resolve_right fun g => d g.1
          exact ⟨⟨a, (ru_excl (E.h1 (v.x ω, v.n ω)) (E.h2 (v.x ω, v.n ω)) b).1 k⟩, c, d⟩
      rw [e1, v.sel false l _ ((E.meas_RU y).inter mT)]
      exact (indS _ (E.meas_RU y) false l).symm
    have on : P.real {ω | ((v.xi ω = false ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T ∩ E.ev RM}
        = ∫ w in T, v.c false l w * (E.ev RM).indicator (sig E l y) w ∂Lw := by
      rw [v.mix l y _ (mT.inter mM) Set.inter_subset_right, ← integral_indicator mT,
        ← integral_indicator (mT.inter mM)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases h1 : w ∈ T <;> by_cases h2 : w ∈ E.ev RM <;> simp [h1, h2]
    have j1 : Integrable (fun w => v.c false l w * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w) Lw :=
      integrable_of_bdd ((v.mc false l).mul (measurable_const.indicator (E.meas_RU y))) 1
        fun w => by
          obtain ⟨a, b⟩ := ind_bdd (E.ev (RU y)) w
          change |v.c false l w * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w| ≤ 1
          rw [abs_of_nonneg (mul_nonneg (v.c0 _ _ _) a)]; exact mul_le_one₀ (bc _ _ _) a b
    have j2 : Integrable (fun w => v.c false l w * (E.ev RM).indicator (sig E l y) w) Lw :=
      integrable_of_bdd ((v.mc false l).mul ((meas_sig E l y).indicator E.meas_RM)) 1
        fun w => by
          obtain ⟨a, b⟩ := is_bdd (E := E) l y w
          change |v.c false l w * (E.ev RM).indicator (sig E l y) w| ≤ 1
          rw [abs_of_nonneg (mul_nonneg (v.c0 _ _ _) a)]; exact mul_le_one₀ (bc _ _ _) a b
    rw [split, off, on, ← integral_add j1.integrableOn j2.integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change _ = v.c false l w * ((E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w + (E.ev RM).indicator (sig E l y) w)
    ring
  -- add up over the values of `(ξ, λ)`
  have tot : P.real {ω | v.Y ω = y ∧ ((v.x ω, v.n ω), v.e ω) ∈ T}
      = ∑ c : Bool × Fin 3, P.real {ω | ((v.xi ω = c.1 ∧ v.lam ω = c.2) ∧ v.Y ω = y) ∧ W ω ∈ T} := by
    rw [← measureReal_biUnion_finset]
    · congr 1; ext ω
      simp only [Set.mem_setOf_eq, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Prod.exists]
      constructor
      · rintro ⟨a, b⟩; exact ⟨v.xi ω, v.lam ω, ⟨⟨rfl, rfl⟩, a⟩, b⟩
      · rintro ⟨_, _, ⟨-, a⟩, b⟩; exact ⟨a, b⟩
    · intro c _ c' _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨⟨⟨a, b⟩, -⟩, -⟩ ⟨⟨⟨a', b'⟩, -⟩, -⟩
      exact hne (Prod.ext (a.symm.trans a') (b.symm.trans b'))
    · intro c _
      exact (((v.mxi (measurableSet_singleton _)).inter (v.mlam (measurableSet_singleton _))).inter
        (v.mY (measurableSet_singleton _))).inter (mW mT)
  rw [tot, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [kJ, kN]
  rw [← integral_finsetSum _ fun l _ => (ic true l none).integrableOn,
    ← integral_finsetSum _ fun l _ => (ic false l (some l)).integrableOn,
    ← integral_add (integrable_finsetSum _ fun l _ => (ic true l none).integrableOn)
      (integrable_finsetSum _ fun l _ => (ic false l (some l)).integrableOn)]

/-- `Pr(λ = l | ξ = 2, x, n, ε)`, and `1/3` where `π = 1`. -/
noncomputable def lm (l : Fin 3) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  {w | 0 < 1 - v.pi w.1}.piecewise (fun w => v.c false l w / (1 - v.pi w.1)) (fun _ => 1 / 3) w

theorem one_sub (w : (X × N) × (ℝ × ℝ)) : 1 - v.pi w.1 = ∑ l, v.c false l w := by
  have := v.c1 w; rw [Fintype.sum_bool, v.indep] at this; linarith
theorem q0 (w : (X × N) × (ℝ × ℝ)) : 0 ≤ 1 - v.pi w.1 := by rw [v.one_sub w]; exact Finset.sum_nonneg fun l _ => v.c0 _ _ _
theorem pi0 (z) : 0 ≤ v.pi z := by
  have := v.indep (z, (0, 0)); rw [← this]; exact Finset.sum_nonneg fun l _ => v.c0 _ _ _
theorem pi1 (z) : v.pi z ≤ 1 := by have h : 0 ≤ 1 - v.pi z := v.q0 (z, (0, 0)); linarith
theorem mlm (l) : Measurable (v.lm l) :=
  ((v.mc false l).div (measurable_const.sub (v.mpi.comp measurable_fst))).piecewise
    (measurableSet_lt measurable_const (measurable_const.sub (v.mpi.comp measurable_fst))) measurable_const
theorem lm0 (l w) : 0 ≤ v.lm l w := by
  by_cases h : w ∈ {w : (X × N) × (ℝ × ℝ) | 0 < 1 - v.pi w.1}
  · rw [lm, Set.piecewise_eq_of_mem _ _ _ h]; exact div_nonneg (v.c0 _ _ _) (v.q0 w)
  · rw [lm, Set.piecewise_eq_of_notMem _ _ _ h]; norm_num
theorem lm1 (w) : ∑ l, v.lm l w = 1 := by
  by_cases h : w ∈ {w : (X × N) × (ℝ × ℝ) | 0 < 1 - v.pi w.1}
  · simp only [lm, Set.piecewise_eq_of_mem _ _ _ h, ← Finset.sum_div, ← v.one_sub w]; exact div_self (ne_of_gt h)
  · simp only [lm, Set.piecewise_eq_of_notMem _ _ _ h]; simp
theorem varpi (l w) : (1 - v.pi w.1) * v.lm l w = v.c false l w := by
  by_cases h : w ∈ {w : (X × N) × (ℝ × ℝ) | 0 < 1 - v.pi w.1}
  · rw [lm, Set.piecewise_eq_of_mem _ _ _ h]; exact mul_div_cancel₀ _ (ne_of_gt h)
  · have e : 1 - v.pi w.1 = 0 := le_antisymm (not_lt.1 h) (v.q0 w)
    rw [e, zero_mul]; rw [v.one_sub w] at e
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => v.c0 false l w).1 e l (Finset.mem_univ l)).symm

/-- **Forward step.** -/
theorem to_umech (hF : NoTies F) : ∃ U : UMech E, U.m.pi = v.pi ∧ U.lam = v.lm ∧
    ∀ y (B : Set X), MeasurableSet B → P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, U.gen F κ y x ∂μ := by
  obtain ⟨m, hm, -⟩ := exists_mmech (E := E) hF v.pi (fun _ _ => 1 / 3) v.mpi (fun _ => measurable_const) v.pi0
    v.pi1 (fun _ _ => by norm_num) (fun _ => by simp)
  refine ⟨{ m := m, lam := v.lm, mlam := v.mlm, lam0 := v.lm0, lam1 := v.lm1 }, hm, rfl, fun y B hB => ?_⟩
  have mT : MeasurableSet ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ))) :=
    (hB.prod MeasurableSet.univ).prod MeasurableSet.univ
  have h := v.mixW hF y mT
  have e1 : {ω | v.Y ω = y ∧ ((v.x ω, v.n ω), v.e ω) ∈ ((B ×ˢ Set.univ) ×ˢ Set.univ : Set ((X × N) × (ℝ × ℝ)))}
      = {ω | v.Y ω = y ∧ v.x ω ∈ B} := by ext ω; simp
  rw [e1] at h
  have bc : ∀ b l w, v.c b l w ≤ 1 := fun b l z => by
    have h1 : v.c b l z ≤ ∑ l, v.c b l z :=
      Finset.single_le_sum (f := fun l => v.c b l z) (fun i _ => v.c0 b i z) (Finset.mem_univ l)
    have h2 : ∑ l, v.c b l z ≤ ∑ b, ∑ l, v.c b l z :=
      Finset.single_le_sum (f := fun b => ∑ l, v.c b l z)
        (fun i _ => Finset.sum_nonneg fun l _ => v.c0 i l z) (Finset.mem_univ b)
    rw [v.c1] at h2; linarith
  have ic : ∀ b l k, Integrable (fun w => v.c b l w * cand E k y w) ((μ.prod κ).prod F) := fun b l k =>
    integrable_of_bdd ((v.mc b l).mul (meas_cand k y)) 2 fun w => by
      change |v.c b l w * cand E k y w| ≤ 2
      rw [abs_mul, abs_of_nonneg (v.c0 _ _ _)]
      have := cand_bdd (E := E) k y w; have := bc b l w; have := v.c0 b l w
      have := abs_nonneg (cand E k y w)
      nlinarith
  have itot : Integrable (fun w => ∑ l, v.c true l w * cand E none y w
      + ∑ l, v.c false l w * cand E (some l) y w) ((μ.prod κ).prod F) :=
    (integrable_finsetSum _ fun l _ => ic true l none).add (integrable_finsetSum _ fun l _ => ic false l (some l))
  rw [h, setIntegral_prod _ itot.integrableOn, Measure.restrict_univ, setIntegral_prod]
  · rw [Measure.restrict_univ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    refine integral_congr_ae ?_
    filter_upwards [rC_ae hF m y (x, n), ae_all_iff.2 fun l => r_ae hF m l y (x, n)] with e k1 k2
    change _ = m.pi (x, n) * m.rC y ((x, n), e) + (1 - m.pi (x, n)) * ∑ l, v.lm l ((x, n), e) * m.r l y ((x, n), e)
    simp only [k1, k2, hm]
    rw [← Finset.sum_mul, v.indep, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← v.varpi l ((x, n), e)]; ring
  · exact itot.integral_prod_left.integrableOn

end RVu

/-- **Converse step.** -/
theorem from_umech (hF : NoTies F) (U : UMech E) :
    ∃ (P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVu E F μ κ P), v.pi = U.m.pi ∧
      ∀ y (B : Set X), MeasurableSet B → P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, U.gen F κ y x ∂μ := by
  classical
  let m := U.m
  let L := (μ.prod κ).prod F
  let a : Bool → Fin 3 → (X × N) × (ℝ × ℝ) → ℝ := fun b l z => if b then m.pi z.1 / 3 else (1 - m.pi z.1) * U.lam l z
  have mpw : Measurable fun w : (X × N) × (ℝ × ℝ) => m.pi w.1 := m.mpi.comp measurable_fst
  let q : Bool → Fin 3 → Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun b l => if b then m.rC else m.r l
  have ma : ∀ b l, Measurable (a b l) := by
    intro b l; cases b
    exacts [(measurable_const.sub mpw).mul (U.mlam l), mpw.div_const 3]
  have a0 : ∀ b l z, 0 ≤ a b l z := by
    intro b l z; cases b
    exacts [mul_nonneg (by linarith [m.pi1 z.1]) (U.lam0 l z), div_nonneg (m.pi0 z.1) (by norm_num)]
  have asT : ∀ z, ∑ l, a true l z = m.pi z.1 := fun z => by
    change ∑ _l : Fin 3, m.pi z.1 / 3 = _; simp; ring
  have asF : ∀ z, ∑ l, a false l z = 1 - m.pi z.1 := fun z => by
    change ∑ l, (1 - m.pi z.1) * U.lam l z = _; rw [← Finset.mul_sum, U.lam1, mul_one]
  have a1 : ∀ z, ∑ b, ∑ l, a b l z = 1 := fun z => by rw [Fintype.sum_bool, asT, asF]; ring
  have ale : ∀ b l z, a b l z ≤ 1 := fun b l z => by
    have h1 : a b l z ≤ ∑ l, a b l z :=
      Finset.single_le_sum (f := fun l => a b l z) (fun i _ => a0 b i z) (Finset.mem_univ l)
    have h2 : ∑ l, a b l z ≤ ∑ b, ∑ l, a b l z :=
      Finset.single_le_sum (f := fun b => ∑ l, a b l z)
        (fun i _ => Finset.sum_nonneg fun l _ => a0 i l z) (Finset.mem_univ b)
    rw [a1] at h2; linarith
  have mq : ∀ b l y, Measurable (q b l y) := by
    intro b l y; cases b
    exacts [m.mr l y, m.mC y]
  have q0 : ∀ b l y w, 0 ≤ q b l y w := by
    intro b l y w; cases b
    exacts [m.r0 l y w, m.C0 y w]
  have q1 : ∀ b l w, ∑ y, q b l y w = 1 := by
    intro b l w; cases b
    exacts [m.r1 l w, m.C1 w]
  have qle : ∀ b l y w, q b l y w ≤ 1 := fun b l y w => by
    rw [← q1 b l w]; exact Finset.single_le_sum (fun i _ => q0 b l i w) (Finset.mem_univ y)
  let f : (Bool × Fin 3) × (Bool × Bool) → (X × N) × (ℝ × ℝ) → ℝ := fun c w => a c.1.1 c.1.2 w * q c.1.1 c.1.2 c.2 w
  have mf : ∀ c, Measurable (f c) := fun c => (ma _ _).mul (mq _ _ _)
  have f0 : ∀ c w, 0 ≤ f c w := fun c w => mul_nonneg (a0 _ _ _) (q0 _ _ _ _)
  have fi : ∀ c, Integrable (f c) L := fun c => integrable_of_bdd (mf c) 1 fun w => by
    rw [abs_of_nonneg (f0 _ _)]; exact mul_le_one₀ (ale _ _ _) (q0 _ _ _ _) (qle _ _ _ _)
  let ι : (Bool × Fin 3) × (Bool × Bool) → (X × N) × (ℝ × ℝ) →
      ((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)) := fun c w => (w, c)
  have mι : ∀ c, Measurable (ι c) := fun c => measurable_prodMk_right
  let P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool))) :=
    ∑ c, (L.withDensity fun w => ENNReal.ofReal (f c w)).map (ι c)
  have Pap : ∀ S, MeasurableSet S → P S = ENNReal.ofReal (∑ c, ∫ w in ι c ⁻¹' S, f c w ∂L) := by
    intro S hS
    rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg
      fun c _ => integral_nonneg_of_ae (Eventually.of_forall fun w => f0 _ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Measure.map_apply (mι c) hS, withDensity_apply _ (mι c hS),
      ofReal_integral_eq_lintegral_ofReal (fi _).integrableOn (Eventually.of_forall fun w => f0 _ _)]
  have Pr : ∀ S, MeasurableSet S → P.real S = ∑ c, ∫ w in ι c ⁻¹' S, f c w ∂L := by
    intro S hS
    rw [Measure.real, Pap S hS, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun c _ => integral_nonneg_of_ae (Eventually.of_forall fun w => f0 _ _)
  -- events determined by `(x,n,ε)` and by a set `C` of values of `((ξ,λ), Y)`
  have ev : ∀ (S : Set ((X × N) × (ℝ × ℝ))), MeasurableSet S → ∀ C : Finset ((Bool × Fin 3) × (Bool × Bool)),
      P.real (S ×ˢ (C : Set _)) = ∑ c ∈ C, ∫ w in S, f c w ∂L := by
    intro S hS C
    rw [Pr _ (hS.prod C.measurableSet), ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
    have z : ∑ c ∈ Finset.univ.filter (fun c => ¬ c ∈ C), ∫ w in ι c ⁻¹' (S ×ˢ (C : Set _)), f c w ∂L = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have : ι c ⁻¹' (S ×ˢ (C : Set _)) = ∅ := by
        ext w; simp only [Finset.mem_filter] at hc; simp [ι, hc.2]
      rw [this, setIntegral_empty]
    rw [z, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun c hc => ?_
    have : ι c ⁻¹' (S ×ˢ (C : Set _)) = S := by ext w; simp [ι, hc]
    rw [this]
  have sumy : ∀ b l w, ∑ y, f ((b, l), y) w = a b l w := fun b l w => by
    change ∑ y, a b l w * q b l y w = _; rw [← Finset.mul_sum, q1, mul_one]
  have sumall : ∀ w, ∑ c, f c w = 1 := fun w => by
    rw [Fintype.sum_prod_type]; simp only [sumy]; rw [Fintype.sum_prod_type]; exact a1 w
  have hP : IsProbabilityMeasure P := ⟨by
    rw [Pap _ MeasurableSet.univ]
    simp only [Set.preimage_univ]
    rw [← integral_finsetSum _ fun c _ => (fi _).integrableOn]
    simp [sumall, L]⟩
  have law : P.map Prod.fst = L := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS, Pap _ (measurable_fst hS)]
    have : ∀ c, ι c ⁻¹' (Prod.fst ⁻¹' S) = S := fun c => rfl
    simp only [this]
    rw [← integral_finsetSum _ fun c _ => (fi _).integrableOn]
    simp only [sumall]
    rw [setIntegral_const, smul_eq_mul, mul_one, ofReal_measureReal]
  have beh : ∀ (G : (Bool × Fin 3) × (Bool × Bool) → Set ((X × N) × (ℝ × ℝ))), (∀ c, MeasurableSet (G c)) →
      (∀ c w, w ∈ G c → f c w = 0) → ∀ᵐ ω ∂P, ω.1 ∉ G ω.2 := by
    intro G mG h
    have e : {ω : ((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)) | ¬ ω.1 ∉ G ω.2}
        = ⋃ c, (G c) ×ˢ {c} := by
      ext ⟨w, c⟩; simp
    rw [ae_iff, e, measure_iUnion_null_iff]
    intro c
    rw [Pap _ ((mG c).prod (measurableSet_singleton _)), ENNReal.ofReal_eq_zero]
    refine le_of_eq (Finset.sum_eq_zero fun c' _ => ?_)
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    obtain ⟨k1, k2⟩ := hw
    rw [show c' = c from k2]; exact h c w k1
  let v : RVu E F μ κ P :=
    { x := fun ω => ω.1.1.1, n := fun ω => ω.1.1.2, e := fun ω => ω.1.2
      xi := fun ω => ω.2.1.1, lam := fun ω => ω.2.1.2, Y := fun ω => ω.2.2
      mx := measurable_fst.comp (measurable_fst.comp measurable_fst)
      mn := measurable_snd.comp (measurable_fst.comp measurable_fst)
      me := measurable_snd.comp measurable_fst
      mxi := measurable_fst.comp (measurable_fst.comp measurable_snd)
      mlam := measurable_snd.comp (measurable_fst.comp measurable_snd)
      mY := measurable_snd.comp measurable_snd
      law := law
      c := a, mc := ma, c0 := a0, c1 := a1
      pi := m.pi, mpi := m.mpi, indep := asT
      sel := by
        intro b l S hS
        have e : {ω : ((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)) |
            (ω.2.1.1 = b ∧ ω.2.1.2 = l) ∧ ω.1 ∈ S}
            = S ×ˢ ((({(b, l)} : Finset (Bool × Fin 3)) ×ˢ (Finset.univ : Finset (Bool × Bool)) :
              Finset ((Bool × Fin 3) × (Bool × Bool))) : Set ((Bool × Fin 3) × (Bool × Bool))) := by
          ext ⟨w, ⟨b', l'⟩, y⟩
          simp only [Set.mem_setOf_eq, Set.mem_prod, Finset.mem_coe, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_univ, and_true, Prod.mk.injEq]
          exact and_comm
        change P.real {ω : ((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)) |
            (ω.2.1.1 = b ∧ ω.2.1.2 = l) ∧ ω.1 ∈ S} = _
        rw [e, ev S hS, Finset.sum_product, Finset.sum_singleton,
          ← integral_finsetSum _ fun y _ => (fi _).integrableOn]
        simp only [sumy]; rfl
      jpm := by
        have h := beh (fun c => if c.1.1 = true then
            (E.ev fun a1 a2 d1 d2 => IsJPM a1 a2 d1 d2 c.2)ᶜ else ∅) (fun c => by
              split_ifs
              exacts [(E.meas_jpm _).compl, MeasurableSet.empty]) (fun c w hw => by
              split_ifs at hw with hc
              · change a c.1.1 c.1.2 w * q c.1.1 c.1.2 c.2 w = 0
                rw [hc]; change _ * m.rC c.2 w = 0
                rw [m.Cs _ _ hw, mul_zero]
              · exact absurd hw (Set.notMem_empty _))
        filter_upwards [h] with ω h1 h2
        have h2' : ω.2.1.1 = true := h2
        simp only [h2', ite_true, Set.mem_compl_iff, not_not] at h1
        exact h1
      psne := by
        have h := beh (fun c => if c.1.1 = true then ∅ else (E.ev RM)ᶜ ∩
            (E.ev fun a1 a2 d1 d2 => IsPSNE (u1 a1 d1) (u2 a2 d2) c.2)ᶜ) (fun c => by
              split_ifs
              exacts [MeasurableSet.empty, E.meas_RM.compl.inter (E.meas_psne _).compl]) (fun c w hw => by
              split_ifs at hw with hc
              · exact absurd hw (Set.notMem_empty _)
              · have hc' : c.1.1 = false := by simpa using hc
                change a c.1.1 c.1.2 w * q c.1.1 c.1.2 c.2 w = 0
                rw [hc']; change _ * m.r c.1.2 c.2 w = 0
                rw [m.rU _ _ _ hw.1 hw.2, mul_zero])
        filter_upwards [h] with ω h1 h2 h3
        have h2' : ω.2.1.1 = false := h2
        by_contra h4
        refine h1 ?_
        simp only [h2', Bool.false_eq_true, ite_false]
        exact ⟨h3, h4⟩
      mix := by
        intro l y S hS hM
        have e : {ω : ((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)) |
            ((ω.2.1.1 = false ∧ ω.2.1.2 = l) ∧ ω.2.2 = y) ∧ ω.1 ∈ S}
            = S ×ˢ (({((false, l), y)} : Finset ((Bool × Fin 3) × (Bool × Bool))) :
              Set ((Bool × Fin 3) × (Bool × Bool))) := by
          ext ⟨w, ⟨b', l'⟩, y'⟩
          simp only [Set.mem_setOf_eq, Set.mem_prod, Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq]
          exact and_comm
        change P.real {ω : ((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)) |
            ((ω.2.1.1 = false ∧ ω.2.1.2 = l) ∧ ω.2.2 = y) ∧ ω.1 ∈ S} = _
        rw [e, ev S hS, Finset.sum_singleton]
        refine setIntegral_congr_fun hS fun w hw => ?_
        change a false l w * m.r l y w = a false l w * sig E l y w
        rw [m.rM l y w (hM hw)] }
  refine ⟨P, hP, v, rfl, fun y B hB => ?_⟩
  obtain ⟨U', h1, h2, h3⟩ := v.to_umech hF
  rw [h3 y B hB]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  refine integral_congr_ae ?_
  filter_upwards [rC_ae hF U.m y (x, n), ae_all_iff.2 fun l => r_ae hF U.m l y (x, n), rC_ae hF U'.m y (x, n),
    ae_all_iff.2 fun l => r_ae hF U'.m l y (x, n)] with e k1 k2 k3 k4
  have p : U'.m.pi (x, n) = U.m.pi (x, n) := by rw [h1]
  simp only [k1, k2, k3, k4, h2, p, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have k := v.varpi l ((x, n), e)
  have k' : (1 - U.m.pi (x, n)) * v.lm l ((x, n), e) = (1 - U.m.pi (x, n)) * U.lam l ((x, n), e) := k
  rw [← mul_assoc, k', mul_assoc]

/-- **Mixed strategies with unrestricted equilibrium selection, from random variables**: `ξ` is independent of `ε` given `(x,n)`,
and nothing is assumed about how `λ` depends on `(x,n,ε)`. -/
theorem unrestricted_obs_equiv (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ (P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVu E F μ κ P), ∀ y (B : Set X), MeasurableSet B →
        P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) ↔
    ∀ᵐ x ∂μ, ∀ u, dot4 u (fun y => Q y x) ≤
        ∫ n, max (dot4 u fun y => pC E F y (x, n)) (hNC E F u (x, n)) ∂κ := by
  rw [← unrestricted_sharp_set hF Q mQ Q0 Q1]
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  constructor
  · rintro ⟨P, hP, v, hv⟩
    obtain ⟨U, -, -, hU⟩ := v.to_umech hF
    refine ⟨U, ae_all_iff.2 fun y => ?_⟩
    have ig : Integrable (U.gen F κ y) μ := by
      have mo : Measurable fun w : (X × N) × (ℝ × ℝ) => U.m.pi w.1 * U.m.rC y w
          + (1 - U.m.pi w.1) * ∑ l, U.lam l w * U.m.r l y w :=
        ((U.m.mpi.comp measurable_fst).mul (U.m.mC y)).add ((measurable_const.sub (U.m.mpi.comp measurable_fst)).mul
          (Finset.measurable_sum _ fun l _ => (U.mlam l).mul (U.m.mr l y)))
      have i : Integrable (fun w : (X × N) × (ℝ × ℝ) => U.m.pi w.1 * U.m.rC y w
          + (1 - U.m.pi w.1) * ∑ l, U.lam l w * U.m.r l y w) ((μ.prod κ).prod F) :=
        integrable_of_bdd mo 1 fun w => by
          have a := U.m.pi0 w.1; have b := U.m.pi1 w.1
          have c := U.m.C0 y w; have d := U.m.C_le y w
          have s := abs_le.1 (sum_mul_bdd (fun l => U.lam0 l w) (U.lam1 w) (c := fun l => U.m.r l y w) (B := 1)
            fun l => by rw [abs_of_nonneg (U.m.r0 _ _ _)]; exact U.m.r_le _ _ _)
          rw [abs_le]; constructor <;>
            nlinarith [mul_nonneg a c, mul_nonneg a (sub_nonneg.2 d), mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 s.2),
              mul_nonneg (sub_nonneg.2 b) (by linarith [s.1] : 0 ≤ ∑ l, U.lam l w * U.m.r l y w + 1)]
      exact i.integral_prod_left.integral_prod_left
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ => (integrable_of_bdd (mQ y) 1 fun x => by
        rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _).integrableOn)
      (fun s _ _ => ig.integrableOn) fun s hs _ => ?_
    rw [← hv y s hs, hU y s hs]
  · rintro ⟨U, hU⟩
    obtain ⟨P, hP, v, -, hv⟩ := from_umech (μ := μ) (κ := κ) hF U
    refine ⟨P, hP, v, fun y B hB => ?_⟩
    rw [hv y B hB]
    exact setIntegral_congr_ae hB (hU.mono fun x hx _ => (hx y).symm)

end
end EntryGame
