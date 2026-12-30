import EntryGame.Mixed
import EntryGame.FactorCore
import EntryGame.Eps

/-! Mixed strategies with unrestricted equilibrium selection, with a probability of JPM that does not depend
on `ε` and a selection of equilibria that may depend on it in an arbitrary way. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Filter
open scoped ENNReal
namespace EntryGame
variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

/-- Selection mechanisms: `m` gives the probability `m.pi (x,n)` of JPM and the behavior under JPM and under each
equilibrium (`m.om` is not used), and `lam l (x,n,e)` is the probability that equilibrium `l` is selected. -/
structure UMech (E : Env X N) where
  m : MMech E
  lam : Fin 3 → (X × N) × (ℝ × ℝ) → ℝ
  mlam : ∀ l, Measurable (lam l)
  lam0 : ∀ l w, 0 ≤ lam l w
  lam1 : ∀ w, ∑ l, lam l w = 1

noncomputable def UMech.gen {E : Env X N} (U : UMech E) (F : Measure (ℝ × ℝ)) (κ : Measure N)
    (y : Bool × Bool) (x : X) : ℝ :=
  ∫ n, ∫ e, (U.m.pi (x, n) * U.m.rC y ((x, n), e)
    + (1 - U.m.pi (x, n)) * ∑ l, U.lam l ((x, n), e) * U.m.r l y ((x, n), e)) ∂F ∂κ

/-- `max{u₁₀, u₀₁, ∑ u_y σ₃(y)}` -/
noncomputable def mx (E : Env X N) (u : Bool × Bool → ℝ) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  max (u (true, false)) (max (u (false, true)) (∑ y, u y * sig E 2 y w))

/-- The support function `h^{NC}` of Nash play. -/
noncomputable def hNC (E : Env X N) (F : Measure (ℝ × ℝ)) (u : Bool × Bool → ℝ) (z : X × N) : ℝ :=
  ∑ y, u y * E.pr F (RU y) z + ∫ e, (E.ev RM).indicator (mx E u) (z, e) ∂F

theorem sum_sig (E : Env X N) (u : Bool × Bool → ℝ) (w) :
    ∑ y, u y * sig E 0 y w = u (true, false) ∧ ∑ y, u y * sig E 1 y w = u (false, true) := by
  constructor
  · change ∑ y, u y * (if y = (true, false) then (1 : ℝ) else 0) = _; simp
  · change ∑ y, u y * (if y = (false, true) then (1 : ℝ) else 0) = _; simp

theorem mx_greatest (E : Env X N) (u : Bool × Bool → ℝ) (w) :
    IsGreatest {v | ∃ l, v = ∑ y, u y * sig E l y w} (mx E u w) := by
  have h := max3_greatest fun l => ∑ y, u y * sig E l y w
  simp only [(sum_sig E u w).1, (sum_sig E u w).2] at h
  exact h

section
variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

/-- The candidate predictions at `(x, n, e)`: the JPM outcome, and the outcome distribution under equilibrium `l`. -/
noncomputable def cand (E : Env X N) (k : Option (Fin 3)) (y : Bool × Bool) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  match k with
  | none => (E.ev (RJ y)).indicator (fun _ => (1 : ℝ)) w
  | some l => (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w + (E.ev RM).indicator (sig E l y) w

theorem meas_cand (k y) : Measurable (cand E k y) := by
  rcases k with _ | l
  · exact measurable_const.indicator (E.meas_RJ y)
  · exact (measurable_const.indicator (E.meas_RU y)).add ((meas_sig E l y).indicator E.meas_RM)

theorem ind_bdd (S : Set ((X × N) × (ℝ × ℝ))) (w) :
    0 ≤ S.indicator (fun _ => (1 : ℝ)) w ∧ S.indicator (fun _ => (1 : ℝ)) w ≤ 1 := by
  simp only [Set.indicator]; split_ifs <;> norm_num

theorem cand_bdd (k y w) : |cand E k y w| ≤ 2 := by
  rcases k with _ | l
  · obtain ⟨a, b⟩ := ind_bdd (E.ev (RJ y)) w
    change |(E.ev (RJ y)).indicator (fun _ => (1 : ℝ)) w| ≤ 2
    rw [abs_of_nonneg a]; linarith
  · obtain ⟨a, b⟩ := ind_bdd (E.ev (RU y)) w
    obtain ⟨c, d⟩ := is_bdd (E := E) l y w
    change |(E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w + (E.ev RM).indicator (sig E l y) w| ≤ 2
    rw [abs_of_nonneg (by linarith)]; linarith

theorem rC_ae (hF : NoTies F) (m : MMech E) (y : Bool × Bool) (z : X × N) :
    ∀ᵐ e ∂F, m.rC y (z, e) = cand E none y (z, e) := by
  filter_upwards [E.nt_ae hF z] with e n
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := id n
  obtain ⟨y0, hy0, hu⟩ := jpm_unique (E.h1 z) (E.h2 z) n1 n2 n3 n6 n7
  rw [sum_supp_one (m.C1 (z, e)) (y0 := y0) fun y' h => m.Cs y' (z, e) fun h' => h (hu y' h')]
  have i := jpm_region (E.h1 z) (E.h2 z) n y
  change _ = (E.ev (RJ y)).indicator (fun _ => (1 : ℝ)) (z, e)
  by_cases h : y = y0
  · have : (z, e) ∈ E.ev (RJ y) := i.1 (h ▸ hy0)
    rw [Set.indicator_of_mem this, ite_eq_left h]
  · have : (z, e) ∉ E.ev (RJ y) := fun h' => h (hu y (i.2 h'))
    rw [Set.indicator_of_notMem this, ite_eq_right h]

theorem r_ae (hF : NoTies F) (m : MMech E) (l) (y : Bool × Bool) (z : X × N) :
    ∀ᵐ e ∂F, m.r l y (z, e) = cand E (some l) y (z, e) := by
  filter_upwards [E.nt_ae hF z] with e n
  change _ = (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e) + (E.ev RM).indicator (sig E l y) (z, e)
  have reg := psne_region (E.h1 z) (E.h2 z) n
  by_cases hM : (z, e) ∈ E.ev RM
  · have hU : (z, e) ∉ E.ev (RU y) := fun h => (ru_excl (z := y) (E.h1 z) (E.h2 z) h).2 hM
    rw [Set.indicator_of_notMem hU, zero_add, Set.indicator_of_mem hM, m.rM l y _ hM]
  · rw [Set.indicator_of_notMem hM, add_zero]
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := n
    obtain ⟨y0, hy0, hu⟩ := psne_unique (E.h1 z) (E.h2 z) n1 n2 n4 n5
      fun h => hM ⟨h.1.le, h.2.1, h.2.2.1.le, h.2.2.2⟩
    rw [sum_supp_one (m.r1 l (z, e)) (y0 := y0) fun y' h => m.rU l y' (z, e) hM fun h' => h (hu y' h')]
    have i : (z, e) ∈ E.ev (RU y) ↔ y = y0 :=
      ⟨fun h => hu y ((reg y).2 (Or.inl h)), fun h => by
        subst h; exact ((reg _).1 hy0).resolve_right fun h => hM h.1⟩
    by_cases h : y = y0
    · rw [Set.indicator_of_mem (i.2 h), ite_eq_left h]
    · rw [Set.indicator_of_notMem (fun h' => h (i.1 h')), ite_eq_right h]

/-- Weighted sum of the candidates. -/
noncomputable def mixc (E : Env X N) (W : Option (Fin 3) → X × (N × (ℝ × ℝ)) → ℝ) (y : Bool × Bool)
    (c : X × (N × (ℝ × ℝ))) : ℝ := ∑ k, W k c * cand E k y (ph c)

theorem mixc_meas {W : Option (Fin 3) → X × (N × (ℝ × ℝ)) → ℝ} (hW : IsW W) (y) : Measurable (mixc E W y) :=
  Finset.measurable_sum _ fun k _ => (hW.meas k).mul ((meas_cand k y).comp mph)
theorem mixc_bdd {W : Option (Fin 3) → X × (N × (ℝ × ℝ)) → ℝ} (hW : IsW W) (y c) : |mixc E W y c| ≤ 2 :=
  sum_mul_bdd (fun k => hW.nonneg k c) (hW.sum_one c) fun k => cand_bdd k y _

/-- The distribution generated by the mechanism, as an integral over `(n, e)`. -/
theorem UMech.gen_eq (hF : NoTies F) (U : UMech E) {W : Option (Fin 3) → X × (N × (ℝ × ℝ)) → ℝ} (hW : IsW W)
    (h0 : ∀ c, W none c = U.m.pi (ph c).1) (h1 : ∀ l c, W (some l) c = (1 - U.m.pi (ph c).1) * U.lam l (ph c))
    (y x) : U.gen F κ y x = ∫ c, mixc E W y (x, c) ∂(κ.prod F) := by
  have i : Integrable (fun c : N × (ℝ × ℝ) => mixc E W y (x, c)) (κ.prod F) :=
    integrable_of_bdd ((mixc_meas hW y).comp measurable_prodMk_left) 2 fun c => mixc_bdd hW y (x, c)
  rw [integral_prod _ i, UMech.gen]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  refine integral_congr_ae ?_
  filter_upwards [rC_ae hF U.m y (x, n), ae_all_iff.2 fun l => r_ae hF U.m l y (x, n)] with e k1 k2
  simp only [k1, k2, mixc, Fintype.sum_option, h0, h1]
  change _ = U.m.pi (x, n) * cand E none y ((x, n), e)
    + ∑ l, (1 - U.m.pi (x, n)) * U.lam l ((x, n), e) * cand E (some l) y ((x, n), e)
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The integrand with the best equilibrium in direction `u`. -/
noncomputable def top (E : Env X N) (u : Bool × Bool → ℝ) (a : ℝ) (w : (X × N) × (ℝ × ℝ)) : ℝ :=
  a * ∑ y, u y * (E.ev (RJ y)).indicator (fun _ => (1 : ℝ)) w
    + (1 - a) * (∑ y, u y * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) w + (E.ev RM).indicator (mx E u) w)

theorem mx_meas (u) : Measurable (mx E u) :=
  measurable_const.max (measurable_const.max (Finset.measurable_sum _ fun y _ => (meas_sig E 2 y).const_mul (u y)))

theorem mx_bdd (u : Bool × Bool → ℝ) (w) : |(E.ev RM).indicator (mx E u) w| ≤ ∑ y, |u y| := by
  have nn : 0 ≤ ∑ y, |u y| := Finset.sum_nonneg fun y _ => abs_nonneg _
  by_cases h : w ∈ E.ev RM
  · rw [Set.indicator_of_mem h]
    obtain ⟨⟨l, hl⟩, -⟩ := mx_greatest E u w
    rw [hl]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (sig_nonneg E l y h)]
    exact mul_le_of_le_one_right (abs_nonneg _) (sig_le E l y h)
  · rw [Set.indicator_of_notMem h, abs_zero]; exact nn

theorem top_int (u : Bool × Bool → ℝ) (a : ℝ) (z : X × N) :
    Integrable (fun e => top E u a (z, e)) F ∧
    ∫ e, top E u a (z, e) ∂F = a * dot4 u (fun y => pC E F y z) + (1 - a) * hNC E F u z := by
  have iS : ∀ S, MeasurableSet S → Integrable (fun e => S.indicator (fun _ => (1 : ℝ)) (z, e)) F := fun S hS =>
    integrable_of_bdd ((measurable_const.indicator hS).comp measurable_prodMk_left) 1 fun e => by
      change |S.indicator (fun _ => (1 : ℝ)) (z, e)| ≤ 1
      rw [abs_of_nonneg (ind_bdd S _).1]; exact (ind_bdd S _).2
  have iM : Integrable (fun e => (E.ev RM).indicator (mx E u) (z, e)) F :=
    integrable_of_bdd (((mx_meas u).indicator E.meas_RM).comp measurable_prodMk_left) (∑ y, |u y|) fun e =>
      mx_bdd u (z, e)
  have i1 : Integrable (fun e => ∑ y, u y * (E.ev (RJ y)).indicator (fun _ => (1 : ℝ)) (z, e)) F :=
    integrable_finsetSum _ fun y _ => (iS _ (E.meas_RJ y)).const_mul _
  have i2 : Integrable (fun e => ∑ y, u y * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e)) F :=
    integrable_finsetSum _ fun y _ => (iS _ (E.meas_RU y)).const_mul _
  have i3 : Integrable (fun e => ∑ y, u y * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (z, e)
      + (E.ev RM).indicator (mx E u) (z, e)) F := i2.add iM
  refine ⟨(i1.const_mul a).add (i3.const_mul (1 - a)), ?_⟩
  unfold top
  rw [integral_add (i1.const_mul a) (i3.const_mul (1 - a)), integral_const_mul, integral_const_mul,
    integral_add i2 iM, integral_finsetSum _ fun y _ => (iS _ (E.meas_RJ y)).const_mul _,
    integral_finsetSum _ fun y _ => (iS _ (E.meas_RU y)).const_mul _]
  simp only [integral_const_mul, int_ind (E.meas_RJ _), int_ind (E.meas_RU _)]
  rfl

/-- Pointwise: any weights give at most `top`, and weights on the best equilibrium give `top`. -/
theorem mixc_le_top {W : Option (Fin 3) → X × (N × (ℝ × ℝ)) → ℝ} (hW : IsW W) (u : Bool × Bool → ℝ) (c) :
    ∑ y, u y * mixc E W y c ≤ top E u (W none c) (ph c) ∧
    ((∃ l, (∀ l', l' ≠ l → W (some l') c = 0) ∧ ∑ y, u y * sig E l y (ph c) = mx E u (ph c)) →
      ∑ y, u y * mixc E W y c = top E u (W none c) (ph c)) := by
  have s1 : ∑ l, W (some l) c = 1 - W none c := by
    have := hW.sum_one c; rw [Fintype.sum_option] at this; linarith
  have e : ∑ y, u y * mixc E W y c = W none c * ∑ y, u y * (E.ev (RJ y)).indicator (fun _ => (1 : ℝ)) (ph c)
      + (1 - W none c) * ∑ y, u y * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (ph c)
      + ∑ l, W (some l) c * ∑ y, u y * (E.ev RM).indicator (sig E l y) (ph c) := by
    simp only [mixc, Fintype.sum_option, cand]
    rw [← s1]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    have c1 : ∑ y, ∑ l, u y * (W (some l) c * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (ph c))
        = ∑ y, ∑ l, W (some l) c * (u y * (E.ev (RU y)).indicator (fun _ => (1 : ℝ)) (ph c)) :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => by ring
    have c2 : ∑ y, ∑ l, u y * (W (some l) c * (E.ev RM).indicator (sig E l y) (ph c))
        = ∑ l, ∑ y, W (some l) c * (u y * (E.ev RM).indicator (sig E l y) (ph c)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => by ring
    have c0 : ∑ y, u y * (W none c * (E.ev (RJ y)).indicator (fun _ => (1 : ℝ)) (ph c))
        = ∑ y, W none c * (u y * (E.ev (RJ y)).indicator (fun _ => (1 : ℝ)) (ph c)) :=
      Finset.sum_congr rfl fun y _ => by ring
    rw [c0, c1, c2]; ring
  by_cases hM : ph c ∈ E.ev RM
  · simp only [Set.indicator_of_mem hM] at e
    have g := mx_greatest E u (ph c)
    constructor
    · rw [e, top]; simp only [Set.indicator_of_mem hM]
      have : ∑ l, W (some l) c * ∑ y, u y * sig E l y (ph c) ≤ (1 - W none c) * mx E u (ph c) := by
        rw [← s1, Finset.sum_mul]
        exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (g.2 ⟨l, rfl⟩) (hW.nonneg _ _)
      linarith
    · rintro ⟨l, h1, h2⟩
      rw [e, top]; simp only [Set.indicator_of_mem hM]
      have a1 : ∑ l', W (some l') c * ∑ y, u y * sig E l' y (ph c) = W (some l) c * mx E u (ph c) := by
        rw [Finset.sum_eq_single l (fun l' _ h => by rw [h1 l' h, zero_mul]) (by simp), h2]
      have a2 : W (some l) c = 1 - W none c := by
        rw [← s1, Finset.sum_eq_single l (fun l' _ h => h1 l' h) (by simp)]
      rw [a1, a2]; ring
  · have z : ∀ l, ∑ y, u y * (E.ev RM).indicator (sig E l y) (ph c) = 0 := fun l => by
      simp [Set.indicator_of_notMem hM]
    simp only [z, mul_zero, Finset.sum_const_zero, add_zero] at e
    have : ∑ y, u y * mixc E W y c = top E u (W none c) (ph c) := by
      rw [e, top]; simp only [Set.indicator_of_notMem hM, add_zero]
    exact ⟨this.le, fun _ => this⟩

theorem hNC_meas {r : Bool × Bool → X → ℝ} (mr : ∀ j, Measurable (r j)) :
    Measurable fun z : X × N => hNC E F (fun j => r j z.1) z := by
  have m1 : Measurable fun z : X × N => ∑ y, r y z.1 * E.pr F (RU y) z :=
    Finset.measurable_sum _ fun y _ => ((mr y).comp measurable_fst).mul (E.meas_pr (E.meas_RU y))
  have k : ∀ j, Measurable fun w : (X × N) × (ℝ × ℝ) => r j w.1.1 := fun j =>
    (mr j).comp (measurable_fst.comp measurable_fst)
  have m2 : Measurable ((E.ev RM).indicator fun w : (X × N) × (ℝ × ℝ) => mx E (fun j => r j w.1.1) w) := by
    refine Measurable.indicator ?_ E.meas_RM
    exact (k _).max ((k _).max (Finset.measurable_sum _ fun y _ => (k y).mul (meas_sig E 2 y)))
  refine m1.add ?_
  have e : (fun z : X × N => ∫ e, (E.ev RM).indicator (mx E fun j => r j z.1) (z, e) ∂F)
      = fun z => ∫ e, (E.ev RM).indicator (fun w : (X × N) × (ℝ × ℝ) => mx E (fun j => r j w.1.1) w) (z, e) ∂F := by
    funext z
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    by_cases h : (z, e) ∈ E.ev RM <;> simp [h]
  rw [e]
  exact m2.stronglyMeasurable.integral_prod_right'.measurable

/-- **Mixed strategies with unrestricted equilibrium selection.** With `π` independent of `ε` given `(x,n)` and unrestricted
equilibrium selection, the mechanisms generate `Q` at this parameter value if and only if, a.s., the inequality
with `max{u'p^C, h^{NC}(u)}` holds in every direction. -/
theorem unrestricted_sharp_set (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (mQ : ∀ y, Measurable (Q y))
    (Q0 : ∀ y x, 0 ≤ Q y x) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    (∃ U : UMech E, ∀ᵐ x ∂μ, ∀ y, Q y x = U.gen F κ y x) ↔
      ∀ᵐ x ∂μ, ∀ u, dot4 u (fun y => Q y x) ≤
        ∫ n, max (dot4 u fun y => pC E F y (x, n)) (hNC E F u (x, n)) ∂κ := by
  classical
  have Qle : ∀ y x, Q y x ≤ 1 := fun y x => by
    rw [← Q1 x]; exact Finset.single_le_sum (fun i _ => Q0 i x) (Finset.mem_univ y)
  -- for given weights, the value in direction `u` as an integral over `n`
  have val : ∀ {W : Option (Fin 3) → X × (N × (ℝ × ℝ)) → ℝ}, IsW W → ∀ (u : Bool × Bool → ℝ) x,
      ∑ y, u y * ∫ c, mixc E W y (x, c) ∂(κ.prod F)
        = ∫ n, ∫ e, ∑ y, u y * mixc E W y (x, (n, e)) ∂F ∂κ := by
    intro W hW u x
    have i : ∀ y, Integrable (fun c : N × (ℝ × ℝ) => mixc E W y (x, c)) (κ.prod F) := fun y =>
      integrable_of_bdd ((mixc_meas hW y).comp measurable_prodMk_left) 2 fun c => mixc_bdd hW y (x, c)
    have i' : Integrable (fun c : N × (ℝ × ℝ) => ∑ y, u y * mixc E W y (x, c)) (κ.prod F) :=
      integrable_finsetSum _ fun y _ => (i y).const_mul _
    rw [← integral_prod _ i', integral_finsetSum _ fun y _ => (i y).const_mul _]
    simp only [integral_const_mul]
  have hb : ∀ (u : Bool × Bool → ℝ) z, |dot4 u fun y => pC E F y z| ≤ ∑ y, |u y| * 2 := fun u z =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (pC_bdd y z) (abs_nonneg _))
  have hb2 : ∀ (u : Bool × Bool → ℝ) z, |hNC E F u z| ≤ ∑ y, |u y| * 2 := fun u z => by
    have b1 : |∑ y, u y * E.pr F (RU y) z| ≤ ∑ y, |u y| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (E.pr_nonneg _ _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pr_le_one z))
    have b2 : |∫ e, (E.ev RM).indicator (mx E u) (z, e) ∂F| ≤ ∑ y, |u y| := by
      have := norm_integral_le_of_norm_le_const (μ := F) (C := ∑ y, |u y|)
        (f := fun e => (E.ev RM).indicator (mx E u) (z, e))
        (Eventually.of_forall fun e => by rw [Real.norm_eq_abs]; exact mx_bdd u (z, e))
      rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
    unfold hNC
    refine (abs_add_le _ _).trans ?_
    rw [← Finset.sum_mul]; linarith
  have mdot : ∀ {r : Bool × Bool → X → ℝ}, (∀ j, Measurable (r j)) →
      Measurable fun z : X × N => dot4 (fun j => r j z.1) fun y => pC E F y z := fun mr =>
    Finset.measurable_sum _ fun y _ => ((mr y).comp measurable_fst).mul (meas_pC E F y)
  have imax : ∀ (u : Bool × Bool → ℝ) x,
      Integrable (fun n => max (dot4 u fun y => pC E F y (x, n)) (hNC E F u (x, n))) κ := fun u x => by
    have m := (mdot (r := fun j _ => u j) fun _ => measurable_const).max
      (hNC_meas (E := E) (F := F) (r := fun j _ => u j) fun _ => measurable_const)
    refine integrable_of_bdd (m.comp measurable_prodMk_left) (∑ y, |u y| * 2) fun n => ?_
    have a := abs_le.1 (hb u (x, n)); have b := abs_le.1 (hb2 u (x, n))
    change |max (dot4 u fun y => pC E F y (x, n)) (hNC E F u (x, n))| ≤ _
    rw [abs_le]; exact ⟨a.1.trans (le_max_left _ _), max_le a.2 b.2⟩
  constructor
  · rintro ⟨U, hU⟩
    let W : Option (Fin 3) → X × (N × (ℝ × ℝ)) → ℝ := fun k => match k with
      | none => fun c => U.m.pi (ph c).1
      | some l => fun c => (1 - U.m.pi (ph c).1) * U.lam l (ph c)
    have mp : Measurable fun c : X × (N × (ℝ × ℝ)) => U.m.pi (ph c).1 := U.m.mpi.comp (measurable_fst.comp mph)
    have hW : IsW W := by
      refine ⟨fun k => ?_, fun k c => ?_, fun c => ?_, fun k c h => absurd trivial h⟩
      · rcases k with _ | l
        exacts [mp, (measurable_const.sub mp).mul ((U.mlam l).comp mph)]
      · rcases k with _ | l
        exacts [U.m.pi0 _, mul_nonneg (by linarith [U.m.pi1 (ph c).1]) (U.lam0 _ _)]
      · rw [Fintype.sum_option]
        change U.m.pi (ph c).1 + ∑ l, (1 - U.m.pi (ph c).1) * U.lam l (ph c) = 1
        rw [← Finset.mul_sum, U.lam1]; ring
    filter_upwards [hU] with x hx u
    have e : dot4 u (fun y => Q y x) = ∫ n, ∫ e, ∑ y, u y * mixc E W y (x, (n, e)) ∂F ∂κ := by
      rw [← val hW u x]
      exact Finset.sum_congr rfl fun y _ => by
        change u y * Q y x = _
        rw [hx y, U.gen_eq hF hW (fun c => rfl) (fun l c => rfl)]
    rw [e]
    have i' : Integrable (fun c : N × (ℝ × ℝ) => ∑ y, u y * mixc E W y (x, c)) (κ.prod F) :=
      integrable_finsetSum _ fun y _ => (integrable_of_bdd ((mixc_meas hW y).comp measurable_prodMk_left) 2
        fun c => mixc_bdd hW y (x, c)).const_mul _
    refine integral_mono i'.integral_prod_left (imax u x) fun n => ?_
    obtain ⟨t1, t2⟩ := top_int (E := E) (F := F) u (U.m.pi (x, n)) (x, n)
    have ie : Integrable (fun e => ∑ y, u y * mixc E W y (x, (n, e))) F :=
      integrable_finsetSum _ fun y _ => (integrable_of_bdd ((mixc_meas hW y).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))) 2
        fun e => mixc_bdd hW y (x, (n, e))).const_mul _
    refine (integral_mono ie t1 fun e => (mixc_le_top hW u (x, (n, e))).1).trans ?_
    rw [t2]
    have a := U.m.pi0 (x, n); have b := U.m.pi1 (x, n)
    have c := mul_le_mul_of_nonneg_left (le_max_left (dot4 u fun y => pC E F y (x, n)) (hNC E F u (x, n))) a
    have d := mul_le_mul_of_nonneg_left (le_max_right (dot4 u fun y => pC E F y (x, n)) (hNC E F u (x, n)))
      (sub_nonneg.2 b)
    linarith
  · intro hae
    obtain ⟨w, hw, ⟨g, mg, bg, hg⟩, hwe⟩ := factor_core (μ := μ) (κ := κ.prod F) (κ0 := κ)
      (f := Prod.fst) measurePreserving_fst (fun k y c => cand E k y (ph c))
      (fun k y => (meas_cand k y).comp mph) (B := 2) (fun k y c => cand_bdd k y _) Q mQ (B' := 1)
      (fun j x => by rw [abs_of_nonneg (Q0 _ _)]; exact Qle _ _)
      (fun u x => ∫ n, max (dot4 u fun y => pC E F y (x, n)) (hNC E F u (x, n)) ∂κ)
      (by
        intro r mr
        -- the best equilibrium, and the better of JPM and Nash play
        obtain ⟨t, t1, t2, t3, -, t5⟩ := exists_sel
          (fun (l : Fin 3) (c : X × (N × (ℝ × ℝ))) => ∑ y, r y c.1 * sig E l y (ph c))
          (fun l => Finset.measurable_sum _ fun y _ => ((mr y).comp measurable_fst).mul ((meas_sig E l y).comp mph))
          (fun _ => Set.univ) (fun _ => MeasurableSet.univ) (fun _ => ⟨0, trivial⟩)
        let D : Set (X × N) := {z | hNC E F (fun j => r j z.1) z ≤ dot4 (fun j => r j z.1) fun y => pC E F y z}
        have mD : MeasurableSet D := measurableSet_le (hNC_meas mr) (mdot mr)
        let g : X × N → ℝ := D.indicator fun _ => 1
        have mg : Measurable g := measurable_const.indicator mD
        have bg : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun z => by
          simp only [g, Set.indicator]; split_ifs <;> norm_num
        have mgc : Measurable fun c : X × (N × (ℝ × ℝ)) => g (c.1, c.2.1) :=
          mg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        let s : Option (Fin 3) → X × (N × (ℝ × ℝ)) → ℝ := fun k => match k with
          | none => fun c => g (c.1, c.2.1)
          | some l => fun c => (1 - g (c.1, c.2.1)) * t l c
        have hs : IsW s := by
          refine ⟨fun k => ?_, fun k c => ?_, fun c => ?_, fun k c h => absurd trivial h⟩
          · rcases k with _ | l
            exacts [mgc, (measurable_const.sub mgc).mul (t1 l)]
          · rcases k with _ | l
            exacts [(bg _).1, mul_nonneg (by linarith [(bg (c.1, c.2.1)).2]) (t2 _ _)]
          · rw [Fintype.sum_option]
            change g (c.1, c.2.1) + ∑ l, (1 - g (c.1, c.2.1)) * t l c = 1
            rw [← Finset.mul_sum, t3]; ring
        refine ⟨s, hs, ⟨g, mg, fun c => rfl⟩, fun x => le_of_eq ?_⟩
        have e1 : ∀ c : N × (ℝ × ℝ), ∑ k, s k (x, c) * ∑ j, r j x * cand E k j (ph (x, c))
            = ∑ y, r y x * mixc E s y (x, c) := by
          intro c
          simp only [mixc, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring
        simp only [e1]
        have i' : Integrable (fun c : N × (ℝ × ℝ) => ∑ y, r y x * mixc E s y (x, c)) (κ.prod F) :=
          integrable_finsetSum _ fun y _ => (integrable_of_bdd ((mixc_meas hs y).comp measurable_prodMk_left) 2
            fun c => mixc_bdd hs y (x, c)).const_mul _
        rw [integral_prod _ i']
        refine integral_congr_ae (Eventually.of_forall fun n => ?_)
        have e2 : ∀ e, ∑ y, r y x * mixc E s y (x, (n, e)) = top E (fun j => r j x) (g (x, n)) ((x, n), e) := by
          intro e
          refine (mixc_le_top hs (fun j => r j x) (x, (n, e))).2 ?_
          obtain ⟨l, -, hmx, hc⟩ := t5 (x, (n, e))
          refine ⟨l, fun l' hl => ?_, ?_⟩
          · have := hc fun i => if i = l' then 1 else 0
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
            change (1 - g (x, n)) * t l' (x, (n, e)) = 0
            rw [this, ite_eq_right (Ne.symm hl), mul_zero]
          · have gr := mx_greatest E (fun j => r j x) (ph (x, (n, e)))
            refine le_antisymm (gr.2 ⟨l, rfl⟩) ?_
            obtain ⟨l', hl'⟩ := gr.1
            rw [hl']; exact hmx l' trivial
        simp only [e2, (top_int (E := E) (F := F) (fun j => r j x) (g (x, n)) (x, n)).2]
        by_cases h : (x, n) ∈ D
        · have : g (x, n) = 1 := Set.indicator_of_mem h _
          rw [this, max_eq_left (show hNC E F (fun j => r j x) (x, n) ≤ _ from h)]; ring
        · have : g (x, n) = 0 := Set.indicator_of_notMem h _
          have h' : ¬ hNC E F (fun j => r j x) (x, n) ≤ dot4 (fun j => r j x) fun y => pC E F y (x, n) := h
          rw [this, max_eq_right (not_le.1 h').le]; ring)
      hae
    -- mechanisms from the weights
    have hgc : ∀ c : X × (N × (ℝ × ℝ)), w none c = g (ph c).1 := fun c => hg c
    let A : Set ((X × N) × (ℝ × ℝ)) := {c | 0 < 1 - g c.1}
    have mg1 : Measurable fun c : (X × N) × (ℝ × ℝ) => 1 - g c.1 := measurable_const.sub (mg.comp measurable_fst)
    have mA : MeasurableSet A := measurableSet_lt measurable_const mg1
    let lam : Fin 3 → (X × N) × (ℝ × ℝ) → ℝ := fun l =>
      A.piecewise (fun c => w (some l) (ps c) / (1 - g c.1)) fun _ => 1 / 3
    have ss : ∀ c, ∑ l, w (some l) (ps c) = 1 - g c.1 := fun c => by
      have := hw.sum_one (ps c); rw [Fintype.sum_option, hgc] at this
      change g c.1 + _ = 1 at this; linarith
    obtain ⟨m, hmp, -⟩ := exists_mmech (E := E) hF g (fun _ _ => 1 / 3) mg (fun _ => measurable_const)
      (fun z => (bg z).1) (fun z => (bg z).2) (fun _ _ => by norm_num) (fun _ => by simp)
    let U : UMech E :=
      { m := m, lam := lam
        mlam := fun l => (((hw.meas (some l)).comp mps).div mg1).piecewise mA measurable_const
        lam0 := fun l c => by
          by_cases h : c ∈ A
          · simp only [lam, Set.piecewise_eq_of_mem _ _ _ h]; exact div_nonneg (hw.nonneg _ _) (le_of_lt h)
          · simp only [lam, Set.piecewise_eq_of_notMem _ _ _ h]; norm_num
        lam1 := fun c => by
          by_cases h : c ∈ A
          · simp only [lam, Set.piecewise_eq_of_mem _ _ _ h, ← Finset.sum_div, ss]; exact div_self (ne_of_gt h)
          · simp only [lam, Set.piecewise_eq_of_notMem _ _ _ h]; simp }
    refine ⟨U, ?_⟩
    filter_upwards [hwe] with x hx y
    rw [hx y, U.gen_eq hF hw (fun c => by rw [hgc]; change _ = m.pi _; rw [hmp]) (fun l c => ?_)]
    · rfl
    · change _ = (1 - m.pi (ph c).1) * lam l (ph c)
      rw [hmp]
      by_cases h : ph c ∈ A
      · simp only [lam, Set.piecewise_eq_of_mem _ _ _ h]
        rw [mul_div_cancel₀ _ (ne_of_gt h)]; rfl
      · have z : 1 - g (ph c).1 = 0 := le_antisymm (not_lt.1 h) (by linarith [(bg (ph c).1).2])
        rw [z, zero_mul]
        have := ss (ph c); rw [z] at this
        exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hw.nonneg (some l) _).1 this l (Finset.mem_univ l)

/-- The identified set with selection independent of `ε` is contained in this one. -/
theorem mixed_subset_unrestricted {Q : Bool × Bool → X → ℝ}
    (h : ∃ m : MMech E, ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) :
    ∃ U : UMech E, ∀ᵐ x ∂μ, ∀ y, Q y x = U.gen F κ y x := by
  obtain ⟨m, hm⟩ := h
  exact ⟨{ m := m, lam := fun l w => m.om l w.1, mlam := fun l => (m.mom l).comp measurable_fst
           lam0 := fun l w => m.om0 l _, lam1 := fun w => m.om1 _ }, hm⟩

end
end EntryGame
