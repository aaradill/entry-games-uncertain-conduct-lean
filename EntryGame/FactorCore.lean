import EntryGame.Core

/-! A version of `selection_core` in which one of the weights, that of the candidate `none`, may depend on part
`f n` of the latent variables only. Used for unrestricted equilibrium selection with mixed strategies, where the
probability of JPM does not depend on `ε` and the selection of equilibria does. -/

set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace EntryGame

variable {X N N0 L J : Type*} [MeasurableSpace X] [MeasurableSpace N] [MeasurableSpace N0] [Fintype L] [Nonempty L]
  [Fintype J] {μ : Measure X} {κ : Measure N} {κ0 : Measure N0} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
  [IsProbabilityMeasure κ0]

/-- No restriction on the availability of candidates. -/
abbrev IsW (w : Option L → X × N → ℝ) : Prop := IsWeight (fun _ => Set.univ) w

theorem factor_core {f : N → N0} (hf : MeasurePreserving f κ κ0) (p : Option L → J → X × N → ℝ)
    (hp : ∀ k j, Measurable (p k j)) {B : ℝ} (hB : ∀ k j z, |p k j z| ≤ B) (q : J → X → ℝ)
    (hq : ∀ j, Measurable (q j)) {B' : ℝ} (hB' : ∀ j x, |q j x| ≤ B') (M : (J → ℝ) → X → ℝ)
    (hdir : ∀ r : J → X → ℝ, (∀ j, Measurable (r j)) → ∃ s : Option L → X × N → ℝ, IsW s ∧
      (∃ g : X × N0 → ℝ, Measurable g ∧ ∀ z : X × N, s none z = g (z.1, f z.2)) ∧
      ∀ x, M (fun j => r j x) x ≤ ∫ n, ∑ k, s k (x, n) * ∑ j, r j x * p k j (x, n) ∂κ)
    (hae : ∀ᵐ x ∂μ, ∀ u : J → ℝ, ∑ j, u j * q j x ≤ M u x) :
    ∃ w : Option L → X × N → ℝ, IsW w ∧
      (∃ g : X × N0 → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧ ∀ z : X × N, w none z = g (z.1, f z.2)) ∧
      ∀ᵐ x ∂μ, ∀ j, q j x = ∫ n, ∑ k, w k (x, n) * p k j (x, n) ∂κ := by
  classical
  let ρ := μ.prod κ
  let H := PiLp 2 fun _ : Option L => Lp ℝ 2 ρ
  let F := PiLp 2 fun _ : J => Lp ℝ 2 μ
  let ff : X × N → X × N0 := fun z => (z.1, f z.2)
  have hff : MeasurePreserving ff ρ (μ.prod κ0) := (MeasurePreserving.id μ).prod hf
  let ι : Lp ℝ 2 (μ.prod κ0) →ₗᵢ[ℝ] Lp ℝ 2 ρ := Lp.compMeasurePreservingₗᵢ ℝ ff hff
  have hι : ∀ g, ∀ᵐ z ∂ρ, ι g z = g (ff z) := fun g => Lp.coeFn_compMeasurePreserving g hff
  let A : F →L[ℝ] H :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Option L => Lp ℝ 2 ρ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k => ∑ j, (mulL (κ := κ) (p k j) (hp k j) B (hB k j)).comp
        (PiLp.proj 2 (fun _ : J => Lp ℝ 2 μ) j))
  have hA : ∀ (r : F) k, ∀ᵐ z ∂ρ, (A r) k z = ∑ j, r j z.1 * p k j z := by
    intro r k
    have e : (A r) k = ∑ j, mulL (κ := κ) (p k j) (hp k j) B (hB k j) (r j) := by
      simp [A]
      rfl
    rw [e]
    have a1 := Lp.coeFn_finsetSum Finset.univ
      (fun j => mulL (κ := κ) (p k j) (hp k j) B (hB k j) (r j))
    have a2 : ∀ᵐ z ∂ρ, ∀ j, mulL (κ := κ) (p k j) (hp k j) B (hB k j) (r j) z = r j z.1 * p k j z :=
      ae_all_iff.2 fun j => mulL_ae (p k j) (hp k j) B (hB k j) (r j)
    filter_upwards [a1, a2] with z h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => h2 j
  let C1 : Set H := {w | ∀ k, ∀ᵐ z ∂ρ, w k z ∈ Set.Ici (0 : ℝ)}
  let C2 : Set H := {w | ∀ᵐ z ∂ρ, (∑ k, w k : Lp ℝ 2 ρ) z ∈ ({1} : Set ℝ)}
  let C3 : Set H := {w | w none ∈ Set.range ι}
  let C : Set H := C1 ∩ (C2 ∩ C3)
  have sumae : ∀ w : H, ∀ᵐ z ∂ρ, (∑ k, w k : Lp ℝ 2 ρ) z = ∑ k, w k z := by
    intro w
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k => w k] with z hz
    rw [hz, Finset.sum_apply]
  have c1 : ∀ k, Continuous fun w : H => w k := fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option L => Lp ℝ 2 ρ) k).continuous
  have hcl : IsClosed C := by
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · have : C1 = ⋂ k, {w : H | ∀ᵐ z ∂ρ, w k z ∈ Set.Ici (0 : ℝ)} := by ext w; simp [C1]
      rw [this]
      exact isClosed_iInter fun k => (isClosed_ae_mem (fun _ => Set.Ici 0) fun _ => isClosed_Ici).preimage (c1 k)
    · exact (isClosed_ae_mem (fun _ => {1}) fun _ => isClosed_singleton).preimage
        (continuous_finsetSum _ fun k _ => c1 k)
    · exact (ι.isometry.isClosedEmbedding.isClosed_range).preimage (c1 none)
  have hcv : Convex ℝ C := by
    rintro w ⟨w1, w2, ⟨g, hg⟩⟩ w' ⟨w1', w2', ⟨g', hg'⟩⟩ a b ha hb hab
    have co : ∀ k, ∀ᵐ z ∂ρ, (a • w + b • w' : H) k z = a * w k z + b * w' k z := by
      intro k
      have e : (a • w + b • w' : H) k = a • w k + b • w' k := rfl
      rw [e]
      filter_upwards [Lp.coeFn_add (a • w k) (b • w' k), Lp.coeFn_smul a (w k),
        Lp.coeFn_smul b (w' k)] with z h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]; rfl
    refine ⟨fun k => ?_, ?_, ?_⟩
    · filter_upwards [co k, w1 k, w1' k] with z h1 h2 h3
      rw [h1]; exact add_nonneg (mul_nonneg ha h2) (mul_nonneg hb h3)
    · change ∀ᵐ z ∂ρ, (∑ k, (a • w + b • w' : H) k : Lp ℝ 2 ρ) z ∈ ({1} : Set ℝ)
      filter_upwards [ae_all_iff.2 co, w2, w2', sumae w, sumae w', sumae (a • w + b • w')]
        with z h1 h2 h3 h4 h5 h6
      rw [h4] at h2; rw [h5] at h3
      rw [h6]
      simp only [Set.mem_singleton_iff] at h2 h3 ⊢
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, h2, h3]
      linarith
    · refine ⟨a • g + b • g', ?_⟩
      rw [map_add, map_smul, map_smul, hg, hg']; rfl
  have toC : ∀ s : Option L → X × N → ℝ, IsW s →
      (∃ g : X × N0 → ℝ, Measurable g ∧ ∀ z : X × N, s none z = g (z.1, f z.2)) →
      ∃ w ∈ C, ∀ k, ∀ᵐ z ∂ρ, w k z = s k z := by
    rintro s hs ⟨g, mg, hg⟩
    have hm : ∀ k, MemLp (s k) 2 ρ := fun k =>
      MemLp.of_bound (hs.meas k).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hs.nonneg k z)]; exact hs.le_one k z)
    let w : H := WithLp.toLp 2 fun k => (hm k).toLp
    have hw : ∀ k, ∀ᵐ z ∂ρ, w k z = s k z := fun k => (hm k).coeFn_toLp
    refine ⟨w, ⟨fun k => ?_, ?_, ?_⟩, hw⟩
    · filter_upwards [hw k] with z hz
      rw [hz]; exact hs.nonneg k z
    · change ∀ᵐ z ∂ρ, (∑ k, w k : Lp ℝ 2 ρ) z ∈ ({1} : Set ℝ)
      filter_upwards [sumae w, ae_all_iff.2 hw] with z h1 h2
      rw [h1]; simp only [h2, hs.sum_one]; rfl
    · let g' : X × N0 → ℝ := fun z => max 0 (min 1 (g z))
      have mg' : Measurable g' := measurable_const.max (measurable_const.min mg)
      have bg' : ∀ z, 0 ≤ g' z ∧ g' z ≤ 1 := fun z =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hg' : MemLp g' 2 (μ.prod κ0) :=
        MemLp.of_bound mg'.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (bg' z).1]; exact (bg' z).2)
      refine ⟨hg'.toLp, ?_⟩
      refine Lp.ext ?_
      have k1 : ∀ᵐ z ∂ρ, (hg'.toLp : X × N0 → ℝ) (ff z) = g' (ff z) :=
        hff.quasiMeasurePreserving.ae hg'.coeFn_toLp
      filter_upwards [hι hg'.toLp, k1, hw none] with z h1 h2 h3
      rw [h1, h2, h3, hg z]
      have a := hs.nonneg none z; have b := hs.le_one none z
      rw [hg z] at a b
      change max 0 (min 1 (g (z.1, f z.2))) = _
      rw [min_eq_right b, max_eq_right a]
  have hCne : C.Nonempty := by
    obtain ⟨s, hs, hg, -⟩ := hdir (fun _ _ => 0) fun _ => measurable_const
    obtain ⟨w, hw, -⟩ := toC s hs hg
    exact ⟨w, hw⟩
  have hCb : ∀ w ∈ C, ‖w‖ ≤ Real.sqrt (Fintype.card (Option L)) := by
    rintro w ⟨w1, w2, -⟩
    have : ∀ k, ‖w k‖ ≤ 1 := by
      intro k
      have := Lp.norm_le_of_ae_bound (p := 2) (μ := ρ) (f := w k) (C := 1) zero_le_one ?_
      · have hu : measureUnivNNReal ρ = 1 := by simp [measureUnivNNReal]
        simpa [hu] using this
      · filter_upwards [ae_all_iff.2 w1, w2, sumae w] with z h1 h2 h3
        rw [h3] at h2
        have nn : ∀ i, 0 ≤ w i z := fun i => h1 i
        rw [Real.norm_eq_abs, abs_of_nonneg (nn k), ← (h2 : ∑ i, w i z = 1)]
        exact Finset.single_le_sum (f := fun i => w i z) (fun i _ => nn i) (Finset.mem_univ k)
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ k, ‖w k‖ ^ 2 ≤ ∑ _k : Option L, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          have := this k; have := norm_nonneg (w k); nlinarith
      _ = Fintype.card (Option L) := by simp
  have hqm : ∀ j, MemLp (q j) 2 μ := fun j =>
    MemLp.of_bound (hq j).aestronglyMeasurable B' (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hB' j x)
  let Q : F := WithLp.toLp 2 fun j => (hqm j).toLp
  have hQ : ∀ j, ∀ᵐ x ∂μ, Q j x = q j x := fun j => (hqm j).coeFn_toLp
  have inF : ∀ r : F, ⟪Q, r⟫_ℝ = ∫ x, ∑ j, r j x * q j x ∂μ := by
    intro r
    rw [PiLp.inner_apply, integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hQ j] with x hx
      rw [hx]; simp
    · intro j _
      exact (Lp.memLp (r j)).integrable_mul (hqm j)
  have inH : ∀ (w : H) (r : F) (s : Option L → X × N → ℝ), (∀ k, ∀ᵐ z ∂ρ, w k z = s k z) →
      ⟪w, A r⟫_ℝ = ∫ z, ∑ k, s k z * ∑ j, r j z.1 * p k j z ∂ρ := by
    intro w r s hs
    rw [PiLp.inner_apply, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hs k, hA r k] with z h1 h2
      rw [h1, h2]; simp [mul_comm]
    · intro k _
      have := (Lp.memLp (w k)).integrable_mul (Lp.memLp ((A r) k))
      refine this.congr ?_
      filter_upwards [hs k, hA r k] with z h1 h2
      simp only [Pi.mul_apply, h1, h2]
  have dir : ∀ r : F, ∃ w ∈ C, ⟪Q, r⟫_ℝ ≤ ⟪w, A r⟫_ℝ := by
    intro r
    let r' : J → X → ℝ := fun j => (Lp.aestronglyMeasurable (r j)).mk
    have r'm : ∀ j, Measurable (r' j) := fun j => (Lp.aestronglyMeasurable (r j)).stronglyMeasurable_mk.measurable
    have r'e : ∀ᵐ x ∂μ, ∀ j, r j x = r' j x := ae_all_iff.2 fun j => (Lp.aestronglyMeasurable (r j)).ae_eq_mk
    obtain ⟨s, hs, hg, hmax⟩ := hdir r' r'm
    obtain ⟨w, hw, hws⟩ := toC s hs hg
    refine ⟨w, hw, ?_⟩
    rw [inF, inH w r s hws]
    have int : Integrable (fun z => ∑ k, s k z * ∑ j, r j z.1 * p k j z) ρ := by
      refine integrable_finsetSum _ fun k _ => ?_
      refine ((Lp.memLp (w k)).integrable_mul (Lp.memLp ((A r) k))).congr ?_
      filter_upwards [hws k, hA r k] with z h1 h2
      simp only [Pi.mul_apply, h1, h2]
    rw [integral_prod _ int]
    refine integral_mono_ae ?_ int.integral_prod_left ?_
    · exact integrable_finsetSum _ fun j _ => (Lp.memLp (r j)).integrable_mul (hqm j)
    · filter_upwards [hae, r'e] with x h1 h2
      have e : (fun j => r j x) = fun j => r' j x := funext h2
      have := h1 fun j => r j x
      refine this.trans ?_
      rw [e]
      refine (hmax x).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun n => ?_)
      simp only [h2]
  obtain ⟨w, hwC, hwe⟩ := support_core A hcl hcv hCne hCb Q dir
  obtain ⟨w1, w2, ⟨γ, hγ⟩⟩ := hwC
  -- a version that satisfies the constraints everywhere
  let γm : X × N0 → ℝ := (Lp.aestronglyMeasurable γ).mk
  let g : X × N0 → ℝ := fun z => max 0 (min 1 (γm z))
  have mg : Measurable g := measurable_const.max
    (measurable_const.min (Lp.aestronglyMeasurable γ).stronglyMeasurable_mk.measurable)
  have bg : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun z => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let w' : Option L → X × N → ℝ := fun k => (Lp.aestronglyMeasurable (w k)).mk
  have w'm : ∀ k, Measurable (w' k) := fun k => (Lp.aestronglyMeasurable (w k)).stronglyMeasurable_mk.measurable
  have w'e : ∀ᵐ z ∂ρ, ∀ k, w k z = w' k z := ae_all_iff.2 fun k => (Lp.aestronglyMeasurable (w k)).ae_eq_mk
  have mgf : Measurable fun z : X × N => g (ff z) := mg.comp hff.measurable
  let G : Set (X × N) := (⋂ l : L, {z | 0 ≤ w' (some l) z}) ∩ {z | g (ff z) + ∑ l : L, w' (some l) z = 1}
  have hG : MeasurableSet G :=
    (MeasurableSet.iInter fun l => measurableSet_le measurable_const (w'm (some l))).inter
      (measurableSet_eq_fun (mgf.add (Finset.measurable_sum _ fun l _ => w'm (some l))) measurable_const)
  have nnae : ∀ᵐ z ∂ρ, ∀ k, 0 ≤ w k z := ae_all_iff.2 w1
  have oneae : ∀ᵐ z ∂ρ, ∑ k, w k z = 1 := by
    filter_upwards [w2, sumae w] with z h1 h2
    rw [h2] at h1; exact h1
  have g0ae : ∀ᵐ z ∂ρ, w none z = g (ff z) := by
    have k1 : ∀ᵐ z ∂ρ, γ (ff z) = γm (ff z) :=
      hff.quasiMeasurePreserving.ae (Lp.aestronglyMeasurable γ).ae_eq_mk
    filter_upwards [hι γ, k1, nnae, oneae] with z h1 h2 h3 h4
    have e : w none z = γm (ff z) := by rw [← hγ, h1, h2]
    have a := h3 none
    have b : w none z ≤ 1 := by
      rw [← h4]; exact Finset.single_le_sum (f := fun i => w i z) (fun i _ => h3 i) (Finset.mem_univ none)
    rw [e] at a b ⊢
    change _ = max 0 (min 1 _)
    rw [min_eq_right b, max_eq_right a]
  have hGae : ∀ᵐ z ∂ρ, z ∈ G := by
    filter_upwards [nnae, oneae, g0ae, w'e] with z h1 h2 h3 h4
    refine ⟨Set.mem_iInter.2 fun l => ?_, ?_⟩
    · have := h1 (some l); rw [h4] at this; exact this
    · rw [Fintype.sum_option, h3] at h2; simp only [h4] at h2; exact h2
  obtain ⟨l0⟩ := ‹Nonempty L›
  let W : Option L → X × N → ℝ := fun k => match k with
    | none => fun z => g (ff z)
    | some l => G.piecewise (w' (some l)) fun z => if l = l0 then 1 - g (ff z) else 0
  have hWw : IsW W := by
    refine ⟨fun k => ?_, fun k z => ?_, fun z => ?_, fun k z hz => absurd trivial hz⟩
    · rcases k with _ | l
      · exact mgf
      · refine (w'm (some l)).piecewise hG ?_
        by_cases h : l = l0
        · simp only [h, ite_true]; exact measurable_const.sub mgf
        · simp only [h, ite_false]; exact measurable_const
    · rcases k with _ | l
      · exact (bg _).1
      · change 0 ≤ G.piecewise (w' (some l)) (fun z => if l = l0 then 1 - g (ff z) else 0) z
        by_cases h : z ∈ G
        · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact Set.mem_iInter.1 h.1 l
        · rw [Set.piecewise_eq_of_notMem _ _ _ h]
          split_ifs
          · linarith [(bg (ff z)).2]
          · exact le_rfl
    · rw [Fintype.sum_option]
      change g (ff z) + ∑ l, G.piecewise (w' (some l)) (fun z => if l = l0 then 1 - g (ff z) else 0) z = 1
      by_cases h : z ∈ G
      · simp only [Set.piecewise_eq_of_mem _ _ _ h]; exact h.2
      · simp only [Set.piecewise_eq_of_notMem _ _ _ h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  have hWe : ∀ k, ∀ᵐ z ∂ρ, w k z = W k z := by
    intro k
    rcases k with _ | l
    · exact g0ae
    · filter_upwards [hGae, w'e] with z h1 h2
      change _ = G.piecewise (w' (some l)) (fun z => if l = l0 then 1 - g (ff z) else 0) z
      rw [Set.piecewise_eq_of_mem _ _ _ h1, h2]
  refine ⟨W, hWw, ⟨g, mg, bg, fun z => rfl⟩, ae_all_iff.2 fun j => ?_⟩
  have gm : Measurable fun z => ∑ k, W k z * p k j z :=
    Finset.measurable_sum _ fun k _ => (hWw.meas k).mul (hp k j)
  have gb : ∀ z, |∑ k, W k z * p k j z| ≤ B := fun z =>
    sum_mul_bdd (fun k => hWw.nonneg k z) (hWw.sum_one z) fun k => hB k j z
  have gi : Integrable (fun z => ∑ k, W k z * p k j z) ρ := integrable_of_bdd gm B gb
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => ((hqm j).integrable one_le_two).integrableOn)
    (fun s _ _ => gi.integral_prod_left.integrableOn) ?_
  intro D hD _
  let fD : Lp ℝ 2 μ := (memLp_indicator_const 2 hD.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ D))).toLp _
  have hfD : ∀ᵐ x ∂μ, fD x = D.indicator (fun _ => (1 : ℝ)) x := MemLp.coeFn_toLp _
  let r : F := WithLp.toLp 2 fun i => if i = j then fD else 0
  have hr : ∀ᵐ x ∂μ, ∀ i, r i x = if i = j then D.indicator (fun _ => (1 : ℝ)) x else 0 := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : i = j
    · have : r i = fD := by simp [r, h]
      rw [this]; filter_upwards [hfD] with x hx; rw [hx]; simp [h]
    · have : r i = 0 := by simp [r, h]
      rw [this]; filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; rw [hx]; simp [h]
  have e := hwe r
  rw [inF, inH w r W hWe] at e
  have l : ∫ x, ∑ i, r i x * q i x ∂μ = ∫ x in D, q j x ∂μ := by
    rw [← integral_indicator hD]
    refine integral_congr_ae ?_
    filter_upwards [hr] with x hx
    simp only [hx, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : x ∈ D <;> simp [h]
  have l2 : ∫ z, ∑ k, W k z * ∑ i, r i z.1 * p k i z ∂ρ
      = ∫ x in D, ∫ n, ∑ k, W k (x, n) * p k j (x, n) ∂κ ∂μ := by
    have hr' : ∀ᵐ z ∂ρ, ∀ i, r i z.1 = if i = j then D.indicator (fun _ => (1 : ℝ)) z.1 else 0 :=
      measurePreserving_fst.quasiMeasurePreserving.ae hr
    have e1 : ∫ z, ∑ k, W k z * ∑ i, r i z.1 * p k i z ∂ρ
        = ∫ z, (D ×ˢ (Set.univ : Set N)).indicator (fun z => ∑ k, W k z * p k j z) z ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hr'] with z hz
      simp only [hz, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases h : z.1 ∈ D <;> simp [h, Set.indicator]
    rw [e1, integral_prod _ (gi.indicator (hD.prod MeasurableSet.univ)), ← integral_indicator hD]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ D <;> simp [h, Set.indicator]
  rw [← l, ← l2]; exact e

end EntryGame
