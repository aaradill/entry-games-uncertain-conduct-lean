import EntryGame.Unres

/-! Mixed strategies in terms of random variables: from `(x, ν, ε, ξ, λ, Y)` that satisfy Assumptions G1, G2 and
selection that does not depend on `ε` to the mixture formula of the paper, the converse, and the resulting "if and only if"
statements: the sharp identified set, the one with a given `π`, and the one with selection that does not depend on `n`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Filter
open scoped ENNReal
namespace EntryGame
variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- Random variables that satisfy the assumptions with mixed strategies. `xi = true` is JPM and `lam = l` is
equilibrium `l`. -/
structure RVm (E : Env X N) (F : Measure (ℝ × ℝ)) (μ : Measure X) (κ : Measure N)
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
  /-- `c b l (x,n) = Pr(ξ = b, λ = l | x, n)` -/
  c : Bool → Fin 3 → X × N → ℝ
  mc : ∀ b l, Measurable (c b l)
  c0 : ∀ b l z, 0 ≤ c b l z
  c1 : ∀ z, ∑ b, ∑ l, c b l z = 1
  /-- Selection with mixed strategies: given `(x,n,ε)`, the distribution of `(ξ,λ)` is the one given `(x,n)`. -/
  sel : ∀ b l (S : Set ((X × N) × (ℝ × ℝ))), MeasurableSet S →
    P.real {ω | (xi ω = b ∧ lam ω = l) ∧ ((x ω, n ω), e ω) ∈ S} = ∫ w in S, c b l w.1 ∂((μ.prod κ).prod F)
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
      = ∫ w in S, c false l w.1 * sig E l y w ∂((μ.prod κ).prod F)

section
variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

theorem nt_ae_prod (hF : NoTies F) : ∀ᵐ w ∂((μ.prod κ).prod F), w ∈ E.ev NT := by
  have mNT : MeasurableSet (E.ev NT) := by
    have a := E.ma1; have b := E.ma2; have c := E.md1; have d := E.md2
    have o : Measurable fun _ : (X × N) × (ℝ × ℝ) => (0 : ℝ) := measurable_const
    exact (measurableSet_eq_fun a o).compl.inter ((measurableSet_eq_fun b o).compl.inter
      ((measurableSet_eq_fun a b).compl.inter ((measurableSet_eq_fun a c).compl.inter
      ((measurableSet_eq_fun b d).compl.inter ((measurableSet_eq_fun a (c.add d)).compl.inter
      (measurableSet_eq_fun b (c.add d)).compl)))))
  exact (Measure.ae_prod_iff_ae_ae (p := fun w => w ∈ E.ev NT) mNT).2
    (Eventually.of_forall fun z => E.nt_ae hF z)

theorem cand_int (k) (y) (z : X × N) : Integrable (fun e => cand E k y (z, e)) F :=
  integrable_of_bdd ((meas_cand k y).comp measurable_prodMk_left) 2 fun e => cand_bdd k y (z, e)

theorem cand_none (y) (z : X × N) : ∫ e, cand E none y (z, e) ∂F = pC E F y z := int_ind (E.meas_RJ y) z

theorem cand_some (l y) (z : X × N) : ∫ e, cand E (some l) y (z, e) ∂F = pM E F l y z := by
  have iU : Integrable (fun e => (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e)) F :=
    integrable_of_bdd ((measurable_const.indicator (E.meas_RU y)).comp measurable_prodMk_left) 1 fun e => by
      change |(E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e)| ≤ 1
      rw [abs_of_nonneg (ind_bdd _ _).1]; exact (ind_bdd _ _).2
  change ∫ e, ((E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e) + (E.ev RM).indicator (sig E l y) (z, e)) ∂F = _
  rw [integral_add iU (is_int l y z), int_ind (E.meas_RU y)]; rfl

theorem mcond_meas (hF : NoTies F) (m : MMech E) (y) : Measurable (m.cond F y) := by
  have : m.cond F y = fun z => m.pi z * pC E F y z + (1 - m.pi z) * ∑ l, m.om l z * pM E F l y z :=
    funext fun z => m.cond_eq hF y z
  rw [this]
  exact (m.mpi.mul (meas_pC E F y)).add ((measurable_const.sub m.mpi).mul
    (Finset.measurable_sum _ fun l _ => (m.mom l).mul (meas_pM l y)))

theorem mcond_bdd (m : MMech E) (y) (z) : |m.cond F y z| ≤ 1 := by
  have o : ∀ e, |m.pi z * m.rC y (z, e) + (1 - m.pi z) * ∑ l, m.om l z * m.r l y (z, e)| ≤ 1 := by
    intro e
    have a := m.pi0 z; have b := m.pi1 z
    have c := m.C0 y (z, e); have d := m.C_le y (z, e)
    have s := sum_mul_bdd (fun l => m.om0 l z) (m.om1 z) (c := fun l => m.r l y (z, e)) (B := 1) fun l => by
      rw [abs_of_nonneg (m.r0 _ _ _)]; exact m.r_le _ _ _
    have s' := abs_le.1 s
    rw [abs_le]; constructor <;>
      nlinarith [mul_nonneg a c, mul_nonneg a (sub_nonneg.2 d), mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 s'.2),
        mul_nonneg (sub_nonneg.2 b) (by linarith [s'.1] : 0 ≤ ∑ l, m.om l z * m.r l y (z, e) + 1)]
  have := norm_integral_le_of_norm_le_const (μ := F) (C := 1)
    (f := fun e => m.pi z * m.rC y (z, e) + (1 - m.pi z) * ∑ l, m.om l z * m.r l y (z, e))
    (Eventually.of_forall fun e => by rw [Real.norm_eq_abs]; exact o e)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

theorem mgen_int (hF : NoTies F) (m : MMech E) (y) : Integrable (m.gen F κ y) μ := by
  have : Integrable (m.cond F y) (μ.prod κ) := integrable_of_bdd (mcond_meas hF m y) 1 (mcond_bdd m y)
  exact this.integral_prod_left

namespace RVm
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (v : RVm E F μ κ P)

/-- `π(x,n) = Pr(ξ = 1 | x, n)` -/
def pi (z : X × N) : ℝ := ∑ l, v.c true l z
/-- `ω(l | x,n) = Pr(λ = l | ξ = 2, x, n)`, and `1/3` where `π = 1`. -/
noncomputable def om (l : Fin 3) (z : X × N) : ℝ :=
  {z | 0 < 1 - v.pi z}.piecewise (fun z => v.c false l z / (1 - v.pi z)) (fun _ => 1 / 3) z

theorem mpi : Measurable v.pi := Finset.measurable_sum _ fun l _ => v.mc true l
theorem one_sub (z) : 1 - v.pi z = ∑ l, v.c false l z := by
  have := v.c1 z; rw [Fintype.sum_bool] at this; unfold pi; linarith
theorem pi0 (z) : 0 ≤ v.pi z := Finset.sum_nonneg fun l _ => v.c0 _ _ _
theorem q0 (z) : 0 ≤ 1 - v.pi z := by rw [one_sub]; exact Finset.sum_nonneg fun l _ => v.c0 _ _ _
theorem mom (l) : Measurable (v.om l) :=
  ((v.mc false l).div (measurable_const.sub v.mpi)).piecewise
    (measurableSet_lt measurable_const (measurable_const.sub v.mpi)) measurable_const
theorem om0 (l z) : 0 ≤ v.om l z := by
  by_cases h : z ∈ {z | 0 < 1 - v.pi z}
  · rw [om, Set.piecewise_eq_of_mem _ _ _ h]; exact div_nonneg (v.c0 _ _ _) (v.q0 z)
  · rw [om, Set.piecewise_eq_of_notMem _ _ _ h]; norm_num
theorem om1 (z) : ∑ l, v.om l z = 1 := by
  by_cases h : z ∈ {z | 0 < 1 - v.pi z}
  · simp only [om, Set.piecewise_eq_of_mem _ _ _ h, ← Finset.sum_div, ← v.one_sub]; exact div_self (ne_of_gt h)
  · simp only [om, Set.piecewise_eq_of_notMem _ _ _ h]; simp
/-- `ϖ_l = (1 - π) ω_l` -/
theorem varpi (l z) : (1 - v.pi z) * v.om l z = v.c false l z := by
  by_cases h : z ∈ {z | 0 < 1 - v.pi z}
  · rw [om, Set.piecewise_eq_of_mem _ _ _ h]; exact mul_div_cancel₀ _ (ne_of_gt h)
  · have e : 1 - v.pi z = 0 := le_antisymm (not_lt.1 h) (v.q0 z)
    rw [e, zero_mul]; rw [one_sub] at e
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => v.c0 false l z).1 e l (Finset.mem_univ l)).symm

/-- **Forward step.** The distribution of the outcome given `(x,n)`, and given `x`, is the mixture
of the paper, with weights `π` and `(1-π) ω_l` that are measurable jointly in `(x,n)`. -/
theorem mixture (hF : NoTies F) (y : Bool × Bool) {S : Set (X × N)} (hS : MeasurableSet S) :
    P.real {ω | v.Y ω = y ∧ (v.x ω, v.n ω) ∈ S} =
      ∫ z in S, (v.pi z * pC E F y z + ∑ l, (1 - v.pi z) * v.om l z * pM E F l y z) ∂(μ.prod κ) := by
  let Lw := (μ.prod κ).prod F
  let W : Ω → (X × N) × (ℝ × ℝ) := fun ω => ((v.x ω, v.n ω), v.e ω)
  have mW : Measurable W := (v.mx.prodMk v.mn).prodMk v.me
  let T : Set ((X × N) × (ℝ × ℝ)) := Prod.fst ⁻¹' S
  have mT : MeasurableSet T := measurable_fst hS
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
  have ic : ∀ b l k, Integrable (fun w => v.c b l w.1 * cand E k y w) Lw := fun b l k =>
    integrable_of_bdd (((v.mc b l).comp measurable_fst).mul (meas_cand k y)) 2 fun w => by
      change |v.c b l w.1 * cand E k y w| ≤ 2
      rw [abs_mul, abs_of_nonneg (v.c0 _ _ _)]
      have := cand_bdd (E := E) k y w; have := bc b l w.1; have := v.c0 b l w.1
      have := abs_nonneg (cand E k y w)
      nlinarith
  have indS : ∀ (R : Set ((X × N) × (ℝ × ℝ))), MeasurableSet R → ∀ b l,
      ∫ w in T, v.c b l w.1 * R.indicator (fun _ => (1 : ℝ)) w ∂Lw = ∫ w in R ∩ T, v.c b l w.1 ∂Lw := by
    intro R hR b l
    rw [← integral_indicator mT, ← integral_indicator (hR.inter mT)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases h1 : w ∈ T <;> by_cases h2 : w ∈ R <;> simp [h1, h2]
  -- JPM
  have kJ : ∀ l, P.real {ω | ((v.xi ω = true ∧ v.lam ω = l) ∧ v.Y ω = y) ∧ W ω ∈ T}
      = ∫ w in T, v.c true l w.1 * cand E none y w ∂Lw := by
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
      = ∫ w in T, v.c false l w.1 * cand E (some l) y w ∂Lw := by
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
        = ∫ w in T, v.c false l w.1 * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w ∂Lw := by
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
        = ∫ w in T, v.c false l w.1 * (E.ev RM).indicator (sig E l y) w ∂Lw := by
      rw [v.mix l y _ (mT.inter mM) Set.inter_subset_right, ← integral_indicator mT,
        ← integral_indicator (mT.inter mM)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases h1 : w ∈ T <;> by_cases h2 : w ∈ E.ev RM <;> simp [h1, h2]
    have j1 : Integrable (fun w => v.c false l w.1 * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w) Lw :=
      integrable_of_bdd (((v.mc false l).comp measurable_fst).mul (measurable_const.indicator (E.meas_RU y))) 1
        fun w => by
          obtain ⟨a, b⟩ := ind_bdd (E.ev (RU y)) w
          change |v.c false l w.1 * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w| ≤ 1
          rw [abs_of_nonneg (mul_nonneg (v.c0 _ _ _) a)]; exact mul_le_one₀ (bc _ _ _) a b
    have j2 : Integrable (fun w => v.c false l w.1 * (E.ev RM).indicator (sig E l y) w) Lw :=
      integrable_of_bdd (((v.mc false l).comp measurable_fst).mul ((meas_sig E l y).indicator E.meas_RM)) 1
        fun w => by
          obtain ⟨a, b⟩ := is_bdd (E := E) l y w
          change |v.c false l w.1 * (E.ev RM).indicator (sig E l y) w| ≤ 1
          rw [abs_of_nonneg (mul_nonneg (v.c0 _ _ _) a)]; exact mul_le_one₀ (bc _ _ _) a b
    rw [split, off, on, ← integral_add j1.integrableOn j2.integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change _ = v.c false l w.1 * ((E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w + (E.ev RM).indicator (sig E l y) w)
    ring
  -- add up over the values of `(ξ, λ)`
  have tot : P.real {ω | v.Y ω = y ∧ (v.x ω, v.n ω) ∈ S}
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
  have eT : T = S ×ˢ Set.univ := by ext; simp [T]
  have itot : Integrable (fun w => ∑ l, v.c true l w.1 * cand E none y w
      + ∑ l, v.c false l w.1 * cand E (some l) y w) Lw :=
    (integrable_finsetSum _ fun l _ => ic true l none).add (integrable_finsetSum _ fun l _ => ic false l (some l))
  rw [eT, setIntegral_prod _ itot.integrableOn, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_add (integrable_finsetSum _ fun l _ => (cand_int none y z).const_mul _)
      (integrable_finsetSum _ fun l _ => (cand_int (some l) y z).const_mul _),
    integral_finsetSum _ fun l _ => (cand_int none y z).const_mul _,
    integral_finsetSum _ fun l _ => (cand_int (some l) y z).const_mul _]
  simp only [integral_const_mul, cand_none, cand_some, v.varpi, ← Finset.sum_mul]
  rfl

/-- The same statement with a mechanism `MMech`. -/
theorem to_mmech (hF : NoTies F) : ∃ m : MMech E, m.pi = v.pi ∧ m.om = v.om ∧
    ∀ y (B : Set X), MeasurableSet B → P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, m.gen F κ y x ∂μ := by
  obtain ⟨m, h1, h2⟩ := exists_mmech (E := E) hF v.pi v.om v.mpi v.mom v.pi0
    (fun z => by linarith [v.q0 z]) v.om0 v.om1
  refine ⟨m, h1, h2, fun y B hB => ?_⟩
  have h := v.mixture hF y (hB.prod MeasurableSet.univ : MeasurableSet (B ×ˢ (Set.univ : Set N)))
  have e1 : {ω | v.Y ω = y ∧ (v.x ω, v.n ω) ∈ B ×ˢ (Set.univ : Set N)} = {ω | v.Y ω = y ∧ v.x ω ∈ B} := by
    ext ω; simp
  have e2 : ∀ z, v.pi z * pC E F y z + ∑ l, (1 - v.pi z) * v.om l z * pM E F l y z = m.cond F y z := fun z => by
    rw [m.cond_eq hF, h1, h2, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1] at h; simp only [e2] at h
  rw [h, setIntegral_prod]
  · simp only [Measure.restrict_univ]; rfl
  · exact (integrable_of_bdd (mcond_meas hF m y) 1 (mcond_bdd m y)).integrableOn

end RVm

/-- **Converse step.** Every mechanism, hence (by `exists_mmech`) every measurable pair `(π, ω)`, is generated by
random variables that satisfy the assumptions. Where `π = 1`, `ω` is arbitrary; given JPM, `λ` is uniform. -/
theorem from_mmech (hF : NoTies F) (m : MMech E) :
    ∃ (P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVm E F μ κ P), v.pi = m.pi ∧ (∀ l z, v.c false l z = (1 - m.pi z) * m.om l z) ∧
      (∀ l z, v.c true l z = m.pi z / 3) ∧
      ∀ y (B : Set X), MeasurableSet B → P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, m.gen F κ y x ∂μ := by
  classical
  let L := (μ.prod κ).prod F
  let a : Bool → Fin 3 → X × N → ℝ := fun b l z => if b then m.pi z / 3 else (1 - m.pi z) * m.om l z
  let q : Bool → Fin 3 → Bool × Bool → (X × N) × (ℝ × ℝ) → ℝ := fun b l => if b then m.rC else m.r l
  have ma : ∀ b l, Measurable (a b l) := by
    intro b l; cases b
    exacts [(measurable_const.sub m.mpi).mul (m.mom l), m.mpi.div_const 3]
  have a0 : ∀ b l z, 0 ≤ a b l z := by
    intro b l z; cases b
    exacts [mul_nonneg (by linarith [m.pi1 z]) (m.om0 l z), div_nonneg (m.pi0 z) (by norm_num)]
  have asT : ∀ z, ∑ l, a true l z = m.pi z := fun z => by
    change ∑ _l : Fin 3, m.pi z / 3 = _; simp; ring
  have asF : ∀ z, ∑ l, a false l z = 1 - m.pi z := fun z => by
    change ∑ l, (1 - m.pi z) * m.om l z = _; rw [← Finset.mul_sum, m.om1, mul_one]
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
  let f : (Bool × Fin 3) × (Bool × Bool) → (X × N) × (ℝ × ℝ) → ℝ := fun c w => a c.1.1 c.1.2 w.1 * q c.1.1 c.1.2 c.2 w
  have mf : ∀ c, Measurable (f c) := fun c => ((ma _ _).comp measurable_fst).mul (mq _ _ _)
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
  have sumy : ∀ b l w, ∑ y, f ((b, l), y) w = a b l w.1 := fun b l w => by
    change ∑ y, a b l w.1 * q b l y w = _; rw [← Finset.mul_sum, q1, mul_one]
  have sumall : ∀ w, ∑ c, f c w = 1 := fun w => by
    rw [Fintype.sum_prod_type]; simp only [sumy]; rw [Fintype.sum_prod_type]; exact a1 w.1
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
  let v : RVm E F μ κ P :=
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
              · change a c.1.1 c.1.2 w.1 * q c.1.1 c.1.2 c.2 w = 0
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
                change a c.1.1 c.1.2 w.1 * q c.1.1 c.1.2 c.2 w = 0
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
        change a false l w.1 * m.r l y w = a false l w.1 * sig E l y w
        rw [m.rM l y w (hM hw)] }
  have hpi : v.pi = m.pi := funext fun z => asT z
  refine ⟨P, hP, v, hpi, fun l z => rfl, fun l z => rfl, fun y B hB => ?_⟩
  obtain ⟨m', h1, h2, h3⟩ := v.to_mmech hF
  rw [h3 y B hB]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  change m'.cond F y (x, n) = m.cond F y (x, n)
  rw [m'.cond_eq hF, m.cond_eq hF, h1, h2, hpi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have k := v.varpi l (x, n)
  rw [hpi] at k
  have k' : v.c false l (x, n) = (1 - m.pi (x, n)) * m.om l (x, n) := rfl
  rw [← mul_assoc, ← mul_assoc, k, k']

/-- Two versions of the distribution of the outcome given `x` with the same integrals are equal a.s. -/
theorem eq_of_integrals (hF : NoTies F) {Q : Bool × Bool → X → ℝ} (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) (m : MMech E)
    (h : ∀ y (B : Set X), MeasurableSet B → ∫ x in B, Q y x ∂μ = ∫ x in B, m.gen F κ y x ∂μ) :
    ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x := by
  refine ae_all_iff.2 fun y => ?_
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => (integrable_of_bdd (mQ y) 1 fun x => by
      rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _).integrableOn)
    (fun s _ _ => (mgen_int hF m y).integrableOn) fun s hs _ => h y s hs

/-- Random variables with a property of the selection probabilities exist that reproduce `Q` if and only if a
mechanism with the corresponding property generates `Q`. -/
theorem rvm_iff (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1)
    (R : (Bool → Fin 3 → X × N → ℝ) → Prop) (R' : (X × N → ℝ) → (Fin 3 → X × N → ℝ) → Prop)
    (h1 : ∀ {P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)))} (v : RVm E F μ κ P),
      R v.c → R' v.pi v.om)
    (h2 : ∀ p o, R' p o → R fun b l z => if b then p z / 3 else (1 - p z) * o l z) :
    (∃ (P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVm E F μ κ P), R v.c ∧ ∀ y (B : Set X), MeasurableSet B →
        P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) ↔
    ∃ m : MMech E, R' m.pi m.om ∧ ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x := by
  constructor
  · rintro ⟨P, hP, v, hR, hv⟩
    obtain ⟨m, e1, e2, e3⟩ := v.to_mmech hF
    refine ⟨m, by rw [e1, e2]; exact h1 v hR, eq_of_integrals hF mQ Q0 Q1 m fun y B hB => ?_⟩
    rw [← hv y B hB, e3 y B hB]
  · rintro ⟨m, hR, hm⟩
    obtain ⟨P, hP, v, -, e1, e2, e3⟩ := from_mmech (μ := μ) (κ := κ) hF m
    have ec : v.c = fun b l z => if b then m.pi z / 3 else (1 - m.pi z) * m.om l z := by
      funext b l z; cases b
      · exact e1 l z
      · exact e2 l z
    refine ⟨P, hP, v, by rw [ec]; exact h2 _ _ hR, fun y B hB => ?_⟩
    rw [e3 y B hB]
    exact setIntegral_congr_ae hB (hm.mono fun x hx _ => (hx y).symm)

/-- **The sharp identified set with mixed strategies, from random variables.** -/
theorem mixed_obs_equiv (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ (P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVm E F μ κ P), ∀ y (B : Set X), MeasurableSet B →
        P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) ↔
    ∀ᵐ x ∂μ, ∀ u, dot4 u (fun y => Q y x) ≤ ∫ n, max (dot4 u fun y => pC E F y (x, n))
        (max (dot4 u fun y => pM E F 0 y (x, n)) (max (dot4 u fun y => pM E F 1 y (x, n))
          (dot4 u fun y => pM E F 2 y (x, n)))) ∂κ := by
  rw [← mixed_sharp_set hF Q mQ Q0 Q1]
  have h := rvm_iff (E := E) (μ := μ) (κ := κ) hF Q mQ Q0 Q1 (fun _ => True) (fun _ _ => True)
    (fun _ _ => trivial) fun _ _ _ => trivial
  simpa only [true_and] using h

/-- **Mixed strategies with a given `π`, from random variables**: `Pr(ξ = 1 | x, n)` is the given `p`. -/
theorem mixed_param_obs_equiv (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) (p : X × N → ℝ) (mp : Measurable p)
    (p0 : ∀ z, 0 ≤ p z) (p1 : ∀ z, p z ≤ 1) :
    (∃ (P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVm E F μ κ P), (fun z => ∑ l, v.c true l z) = p ∧ ∀ y (B : Set X), MeasurableSet B →
        P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) ↔
    ∀ᵐ x ∂μ, ∀ u, dot4 u (fun y => Q y x) ≤ ∫ n, (p (x, n) * (dot4 u fun y => pC E F y (x, n)) +
        (1 - p (x, n)) * max (dot4 u fun y => pM E F 0 y (x, n)) (max (dot4 u fun y => pM E F 1 y (x, n))
          (dot4 u fun y => pM E F 2 y (x, n)))) ∂κ := by
  rw [← mixed_param_set hF Q mQ Q0 Q1 p mp p0 p1]
  refine rvm_iff (E := E) (μ := μ) (κ := κ) hF Q mQ Q0 Q1 (fun c => (fun z => ∑ l, c true l z) = p)
    (fun q _ => q = p) (fun v h => h) fun q _ h => ?_
  subst h; funext z; simp; ring

/-- **Mixed strategies, selection that does not depend on `n`, from random variables**: the distribution of `(ξ,λ)` given `(x,n)` does not
depend on `n`. -/
theorem mixed_no_nu_obs_equiv (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ (P : Measure (((X × N) × (ℝ × ℝ)) × ((Bool × Fin 3) × (Bool × Bool)))) (_ : IsProbabilityMeasure P)
      (v : RVm E F μ κ P), (∀ b l x n n', v.c b l (x, n) = v.c b l (x, n')) ∧
        ∀ y (B : Set X), MeasurableSet B → P.real {ω | v.Y ω = y ∧ v.x ω ∈ B} = ∫ x in B, Q y x ∂μ) ↔
    ∀ᵐ x ∂μ, ∃ c : Fin 4 → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k = 1 ∧ ∀ y, Q y x = ∑ k, c k * pbar E F κ k y x := by
  rw [← mixed_no_nu hF Q mQ Q0 Q1]
  refine rvm_iff (E := E) (μ := μ) (κ := κ) hF Q mQ Q0 Q1
    (fun c => ∀ b l x n n', c b l (x, n) = c b l (x, n'))
    (fun p o => ∀ x n n', p (x, n) = p (x, n') ∧ ∀ l, o l (x, n) = o l (x, n')) (fun v h x n n' => ?_)
    fun p o h b l x n n' => ?_
  · have e : v.pi (x, n) = v.pi (x, n') := Finset.sum_congr rfl fun l _ => h true l x n n'
    refine ⟨e, fun l => ?_⟩
    unfold RVm.om
    by_cases k : 0 < 1 - v.pi (x, n)
    · have k' : 0 < 1 - v.pi (x, n') := by rw [← e]; exact k
      rw [Set.piecewise_eq_of_mem _ _ _ (show (x, n) ∈ {z | 0 < 1 - v.pi z} from k),
        Set.piecewise_eq_of_mem _ _ _ (show (x, n') ∈ {z | 0 < 1 - v.pi z} from k'), e, h false l x n n']
    · have k' : ¬ 0 < 1 - v.pi (x, n') := by rw [← e]; exact k
      rw [Set.piecewise_eq_of_notMem _ _ _ (show (x, n) ∉ {z | 0 < 1 - v.pi z} from k),
        Set.piecewise_eq_of_notMem _ _ _ (show (x, n') ∉ {z | 0 < 1 - v.pi z} from k')]
  · simp only [(h x n n').1, (h x n n').2 l]

/-- The mixed equilibrium: `sig E 2` is the joint distribution of two independent entry decisions, with
`Pr(Y₁ = 1) = a₂/Δ₂` and `Pr(Y₂ = 1) = a₁/Δ₁`. -/
theorem msne_independent (w : (X × N) × (ℝ × ℝ)) (b1 b2 : Bool) :
    (∑ y2, sig E 2 (true, y2) w = (E.t2 w.1.1 - w.2.2) / E.D2 w.1) ∧
    (∑ y1, sig E 2 (y1, true) w = (E.t1 w.1.1 - w.2.1) / E.D1 w.1) ∧
    sig E 2 (b1, b2) w = (∑ y2, sig E 2 (b1, y2) w) * ∑ y1, sig E 2 (y1, b2) w := by
  have s : ∀ b1 b2, sig E 2 (b1, b2) w =
      (if b1 then (E.t2 w.1.1 - w.2.2) / E.D2 w.1 else 1 - (E.t2 w.1.1 - w.2.2) / E.D2 w.1) *
      (if b2 then (E.t1 w.1.1 - w.2.1) / E.D1 w.1 else 1 - (E.t1 w.1.1 - w.2.1) / E.D1 w.1) := fun _ _ => rfl
  simp only [s, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨by ring, by ring, by ring⟩

end
end EntryGame
