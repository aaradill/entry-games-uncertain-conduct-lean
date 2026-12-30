import EntryGame.Sharp

/-! Flexible specification of `π`: the moment functions, and an approximation of `π` within a tolerance `η`. -/

set_option linter.unusedSectionVars false
open MeasureTheory Filter
namespace EntryGame
variable {X N : Type*} [MeasurableSpace X] [MeasurableSpace N]

section
variable (E : Env X N) (F : Measure (ℝ × ℝ))

/-- `r₁₁`, `r_L`, `r_U` -/
noncomputable def r11 (z : X × N) : ℝ := E.pr F (RU (true, true)) z - pC E F (true, true) z
noncomputable def rL (z : X × N) : ℝ := E.pr F (RU (true, false)) z - pC E F (true, false) z
noncomputable def rU (z : X × N) : ℝ := pC E F (true, false) z - E.pr F (RU (true, false)) z - E.pr F RM z

/-- Conditional expectations given `x` of the three moment functions, when `Q` is the distribution of the
outcome given `x` and `g(x,n)` is the probability of JPM. -/
noncomputable def c11 (κ : Measure N) (Q : Bool × Bool → X → ℝ) (g : X × N → ℝ) (x : X) : ℝ :=
  Q (true, true) x - ∫ n, E.pr F (RU (true, true)) (x, n) ∂κ + ∫ n, g (x, n) * r11 E F (x, n) ∂κ
noncomputable def cL (κ : Measure N) (Q : Bool × Bool → X → ℝ) (g : X × N → ℝ) (x : X) : ℝ :=
  Q (true, false) x - ∫ n, E.pr F (RU (true, false)) (x, n) ∂κ + ∫ n, g (x, n) * rL E F (x, n) ∂κ
noncomputable def cU (κ : Measure N) (Q : Bool × Bool → X → ℝ) (g : X × N → ℝ) (x : X) : ℝ :=
  ∫ n, (E.pr F (RU (true, false)) (x, n) + E.pr F RM (x, n)) ∂κ - Q (true, false) x
    + ∫ n, g (x, n) * rU E F (x, n) ∂κ
end

variable {E : Env X N} {F : Measure (ℝ × ℝ)} {μ : Measure X} {κ : Measure N}
  [IsProbabilityMeasure F] [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]

theorem meas_r11 : Measurable (r11 E F) := (E.meas_pr (E.meas_RU _)).sub (meas_pC E F _)
theorem meas_rL : Measurable (rL E F) := (E.meas_pr (E.meas_RU _)).sub (meas_pC E F _)
theorem meas_rU : Measurable (rU E F) :=
  ((meas_pC E F _).sub (E.meas_pr (E.meas_RU _))).sub (E.meas_pr E.meas_RM)

/-- `g₁₀ + μ` is a probability: the two events are disjoint. -/
theorem ru_rm_le (z : X × N) : E.pr F (RU (true, false)) z + E.pr F RM z ≤ 1 := by
  have d : Disjoint {e | (z, e) ∈ E.ev (RU (true, false))} {e | (z, e) ∈ E.ev RM} := by
    rw [Set.disjoint_left]
    intro e h h'
    exact (ru_excl (z := (true, false)) (E.h1 z) (E.h2 z) (show RU (true, false) _ _ _ _ from h)).2 h'
  have m : MeasurableSet {e | (z, e) ∈ E.ev RM} := measurable_prodMk_left E.meas_RM
  unfold Env.pr
  rw [← measureReal_union d m]
  exact measureReal_le_one

/-- `|r_j| ≤ 1`. -/
theorem r_le_one (z : X × N) : |r11 E F z| ≤ 1 ∧ |rL E F z| ≤ 1 ∧ |rU E F z| ≤ 1 := by
  have a := fun R => E.pr_nonneg F R z
  have b := fun R => pr_le_one (E := E) (F := F) (R := R) z
  have c := ru_rm_le (E := E) (F := F) z
  unfold r11 rL rU pC
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith [a (RJ (true, true)), a (RU (true, true)), b (RJ (true, true)), b (RU (true, true)),
      a (RJ (true, false)), a (RU (true, false)), b (RJ (true, false)), b (RU (true, false)), a RM]

theorem int_gr {g r : X × N → ℝ} (mg : Measurable g) (g0 : ∀ z, 0 ≤ g z) (g1 : ∀ z, g z ≤ 1)
    (mr : Measurable r) (hr : ∀ z, |r z| ≤ 1) (x : X) : Integrable (fun n => g (x, n) * r (x, n)) κ :=
  integrable_of_bdd ((mg.mul mr).comp measurable_prodMk_left) 1 fun n => by
    change |g (x, n) * r (x, n)| ≤ 1
    rw [abs_mul, abs_of_nonneg (g0 _)]
    exact mul_le_one₀ (g1 _) (abs_nonneg _) (hr _)

/-- **Linearity.** The moments are linear in `π`. -/
theorem eta_linear (Q : Bool × Bool → X → ℝ) {g p : X × N → ℝ} (mg : Measurable g) (g0 : ∀ z, 0 ≤ g z)
    (g1 : ∀ z, g z ≤ 1) (mp : Measurable p) (p0 : ∀ z, 0 ≤ p z) (p1 : ∀ z, p z ≤ 1) (x : X) :
    c11 E F κ Q g x = c11 E F κ Q p x + ∫ n, (g (x, n) - p (x, n)) * r11 E F (x, n) ∂κ ∧
    cL E F κ Q g x = cL E F κ Q p x + ∫ n, (g (x, n) - p (x, n)) * rL E F (x, n) ∂κ ∧
    cU E F κ Q g x = cU E F κ Q p x + ∫ n, (g (x, n) - p (x, n)) * rU E F (x, n) ∂κ := by
  have k : ∀ {r : X × N → ℝ}, Measurable r → (∀ z, |r z| ≤ 1) →
      ∫ n, (g (x, n) - p (x, n)) * r (x, n) ∂κ = ∫ n, g (x, n) * r (x, n) ∂κ - ∫ n, p (x, n) * r (x, n) ∂κ := by
    intro r mr hr
    rw [← integral_sub (int_gr mg g0 g1 mr hr x) (int_gr mp p0 p1 mr hr x)]
    exact integral_congr_ae (Eventually.of_forall fun n => by ring)
  unfold c11 cL cU
  rw [k meas_r11 fun z => (r_le_one z).1, k meas_rL fun z => (r_le_one z).2.1,
    k meas_rU fun z => (r_le_one z).2.2]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Under the model, the conditional moment conditions hold a.s. at the true `π`. -/
theorem cmi_true (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (m : Mech E)
    (h : ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) (mQ : ∀ y, Measurable (Q y)) (Q1 : ∀ x, ∑ y, Q y x = 1) :
    ∀ᵐ x ∂μ, c11 E F κ Q m.pi x = 0 ∧ 0 ≤ cL E F κ Q m.pi x ∧ 0 ≤ cU E F κ Q m.pi x := by
  have k := (param_pi_set (μ := μ) (κ := κ) hF Q mQ Q1 m.pi m.mpi m.pi0 m.pi1).1 ⟨m, rfl, h⟩
  filter_upwards [k] with x hx
  obtain ⟨-, h11, hl, hu⟩ := hx
  have iR : ∀ R, MeasurableSet (E.ev R) → Integrable (fun n => E.pr F R (x, n)) κ := fun R hR =>
    integrable_of_bdd ((E.meas_pr hR).comp measurable_prodMk_left) 1 fun n => by
      change |E.pr F R (x, n)| ≤ 1
      rw [abs_of_nonneg (E.pr_nonneg _ _ _)]; exact pr_le_one _
  have i1 := int_gr (κ := κ) m.mpi m.pi0 m.pi1 (meas_r11 (E := E) (F := F)) (fun z => (r_le_one z).1) x
  have i2 := int_gr (κ := κ) m.mpi m.pi0 m.pi1 (meas_rL (E := E) (F := F)) (fun z => (r_le_one z).2.1) x
  have i3 := int_gr (κ := κ) m.mpi m.pi0 m.pi1 (meas_rU (E := E) (F := F)) (fun z => (r_le_one z).2.2) x
  have iS : Integrable (fun n => E.pr F (RU (true, false)) (x, n) + E.pr F RM (x, n)) κ :=
    (iR _ (E.meas_RU _)).add (iR _ E.meas_RM)
  refine ⟨?_, ?_, ?_⟩
  · have e : ∫ n, (m.pi (x, n) * pC E F (true, true) (x, n)
        + (1 - m.pi (x, n)) * E.pr F (RU (true, true)) (x, n)) ∂κ
        = ∫ n, E.pr F (RU (true, true)) (x, n) ∂κ - ∫ n, m.pi (x, n) * r11 E F (x, n) ∂κ := by
      rw [← integral_sub (iR _ (E.meas_RU _)) i1]
      exact integral_congr_ae (Eventually.of_forall fun n => by simp only [r11]; ring)
    rw [c11, h11, e]; ring
  · have e : ∫ n, (m.pi (x, n) * pC E F (true, false) (x, n)
        + (1 - m.pi (x, n)) * E.pr F (RU (true, false)) (x, n)) ∂κ
        = ∫ n, E.pr F (RU (true, false)) (x, n) ∂κ - ∫ n, m.pi (x, n) * rL E F (x, n) ∂κ := by
      rw [← integral_sub (iR _ (E.meas_RU _)) i2]
      exact integral_congr_ae (Eventually.of_forall fun n => by simp only [rL]; ring)
    rw [e] at hl; rw [cL]; linarith
  · have e : ∫ n, (m.pi (x, n) * pC E F (true, false) (x, n)
        + (1 - m.pi (x, n)) * (E.pr F (RU (true, false)) (x, n) + E.pr F RM (x, n))) ∂κ
        = ∫ n, (E.pr F (RU (true, false)) (x, n) + E.pr F RM (x, n)) ∂κ + ∫ n, m.pi (x, n) * rU E F (x, n) ∂κ := by
      rw [← integral_add iS i3]
      exact integral_congr_ae (Eventually.of_forall fun n => by simp only [rU]; ring)
    rw [e] at hu; rw [cU]; linarith

/-- **Tolerance.** If `g` is within `η` of the
true `π` a.s., the moment conditions hold at `g` up to `η`, and the four relaxed moments
have nonnegative conditional expectations. -/
theorem eta_condition (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (m : Mech E)
    (h : ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) (mQ : ∀ y, Measurable (Q y)) (Q1 : ∀ x, ∑ y, Q y x = 1)
    {g : X × N → ℝ} (mg : Measurable g) (g0 : ∀ z, 0 ≤ g z) (g1 : ∀ z, g z ≤ 1) {η : ℝ}
    (hη : ∀ᵐ x ∂μ, ∀ᵐ n ∂κ, |m.pi (x, n) - g (x, n)| ≤ η) :
    ∀ᵐ x ∂μ, (|c11 E F κ Q g x| ≤ η ∧ -η ≤ cL E F κ Q g x ∧ -η ≤ cU E F κ Q g x) ∧
      (0 ≤ c11 E F κ Q g x + η ∧ 0 ≤ -c11 E F κ Q g x + η ∧ 0 ≤ cL E F κ Q g x + η ∧
        0 ≤ cU E F κ Q g x + η) := by
  filter_upwards [cmi_true hF Q m h mQ Q1, hη] with x hx hd
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨e1, e2, e3⟩ := eta_linear (E := E) (F := F) (κ := κ) Q mg g0 g1 m.mpi m.pi0 m.pi1 x
  have b : ∀ {r : X × N → ℝ}, (∀ z, |r z| ≤ 1) → |∫ n, (g (x, n) - m.pi (x, n)) * r (x, n) ∂κ| ≤ η := by
    intro r hr
    have := norm_integral_le_of_norm_le_const (μ := κ) (C := η)
      (f := fun n => (g (x, n) - m.pi (x, n)) * r (x, n)) (by
        filter_upwards [hd] with n hn
        rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
        calc _ ≤ |m.pi (x, n) - g (x, n)| * 1 := mul_le_mul_of_nonneg_left (hr _) (abs_nonneg _)
          _ ≤ η := by rw [mul_one]; exact hn)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have b1 := abs_le.1 (b (r := r11 E F) fun z => (r_le_one z).1)
  have b2 := abs_le.1 (b (r := rL E F) fun z => (r_le_one z).2.1)
  have b3 := abs_le.1 (b (r := rU E F) fun z => (r_le_one z).2.2)
  rw [e1, e2, e3, h1, abs_le]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith [b1.1, b1.2, b2.1, b3.1]

/-- **"The converse fails."** Without strategic interaction (`D₁ = D₂ = 0`) the conditions hold with `η = 0` at
every function `g`, however far it is from the true `π`. -/
theorem eta_converse_fails (hF : NoTies F) (Q : Bool × Bool → X → ℝ) (m : Mech E)
    (h : ∀ᵐ x ∂μ, ∀ y, Q y x = m.gen F κ y x) (mQ : ∀ y, Measurable (Q y)) (Q1 : ∀ x, ∑ y, Q y x = 1)
    (d1 : ∀ z, E.D1 z = 0) (d2 : ∀ z, E.D2 z = 0) {g : X × N → ℝ} (mg : Measurable g) (g0 : ∀ z, 0 ≤ g z)
    (g1 : ∀ z, g z ≤ 1) :
    ∀ᵐ x ∂μ, c11 E F κ Q g x = 0 ∧ 0 ≤ cL E F κ Q g x ∧ 0 ≤ cU E F κ Q g x := by
  have z1 : ∀ z, r11 E F z = 0 := fun z => by
    have : {e | (z, e) ∈ E.ev (RU (true, true))} = {e | (z, e) ∈ E.ev (RJ (true, true))} := by
      ext e
      change (E.D1 z < E.t1 z.1 - e.1 ∧ E.D2 z < E.t2 z.1 - e.2) ↔
        (E.D1 z + E.D2 z < E.t1 z.1 - e.1 ∧ E.D1 z + E.D2 z < E.t2 z.1 - e.2)
      rw [d1, d2, add_zero]
    unfold r11 pC Env.pr; rw [this, sub_self]
  have z2 : ∀ z, rL E F z = 0 := fun z => by
    have : {e | (z, e) ∈ E.ev (RU (true, false))} = {e | (z, e) ∈ E.ev (RJ (true, false))} := by
      ext e
      change ((0 < E.t1 z.1 - e.1 ∧ E.t2 z.1 - e.2 < 0) ∨
        (E.D1 z < E.t1 z.1 - e.1 ∧ 0 ≤ E.t2 z.1 - e.2 ∧ E.t2 z.1 - e.2 < E.D2 z)) ↔
        (max 0 (E.t2 z.1 - e.2) < E.t1 z.1 - e.1 ∧ E.t2 z.1 - e.2 < E.D1 z + E.D2 z)
      rw [d1, d2, add_zero, max_lt_iff]
      constructor
      · rintro (⟨p, q⟩ | ⟨p, q, r⟩)
        · exact ⟨⟨p, by linarith⟩, q⟩
        · linarith
      · rintro ⟨⟨p, -⟩, q⟩; exact Or.inl ⟨p, q⟩
    unfold rL pC Env.pr; rw [this, sub_self]
  have z3 : ∀ z, rU E F z = 0 := fun z => by
    have e : E.pr F RM z = 0 := by
      have : {e | (z, e) ∈ E.ev RM} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun e => ?_
        rintro ⟨p, q, -, -⟩
        rw [d1] at q; linarith
      unfold Env.pr; rw [this]; simp
    have := z2 z; unfold rL at this; unfold rU; rw [e]; linarith
  filter_upwards [cmi_true hF Q m h mQ Q1] with x hx
  obtain ⟨e1, e2, e3⟩ := eta_linear (E := E) (F := F) (κ := κ) Q mg g0 g1 m.mpi m.pi0 m.pi1 x
  simp only [z1, z2, z3, mul_zero, integral_zero, add_zero] at e1 e2 e3
  rw [e1, e2, e3]; exact hx

end EntryGame
