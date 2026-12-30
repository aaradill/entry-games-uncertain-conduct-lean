import Mathlib.Data.Finset.Fold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Uniform coverage, definitions and deterministic steps.
`ι` indexes the pairs (component j, instrument g); `eq i` says that j = 0 (the equality). -/
set_option linter.unusedSectionVars false
namespace EntryGame.P34
open Finset

variable {ι : Type*} [Fintype ι]

/-- How the squared standardized violations are combined: a continuous function that is nondecreasing
in each term and positively homogeneous. Examples: the maximum, and sums with nonnegative weights. -/
structure Agg (ι : Type*) where
  Φ : (ι → ℝ) → ℝ
  mono : ∀ t t' : ι → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i ≤ t' i) → Φ t ≤ Φ t'
  homog : ∀ (r : ℝ) (t : ι → ℝ), 0 ≤ r → Φ (fun i => r * t i) = r * Φ t
  cont : Continuous Φ

lemma Agg.nonneg (Φ : Agg ι) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 ≤ Φ.Φ t := by
  have h := Φ.homog 0 t le_rfl
  simp only [zero_mul] at h
  rw [← h]; exact Φ.mono _ _ (fun _ => le_rfl) ht

/-- The maximum (and zero) -/
noncomputable def Agg.max' (ι : Type*) [Fintype ι] : Agg ι where
  Φ t := univ.fold max 0 t
  mono t t' _ h := by
    have h1 : univ.fold max 0 t' ≤ univ.fold max 0 t' := le_rfl
    rw [fold_max_le] at h1 ⊢
    exact ⟨h1.1, fun i hi => (h i).trans (h1.2 i hi)⟩
  homog r t hr := by
    induction (univ : Finset ι) using Finset.cons_induction_on with
    | empty => simp
    | cons i D hi ih => rw [fold_cons, fold_cons, ih, mul_max_of_nonneg _ _ hr]
  cont := by
    induction (univ : Finset ι) using Finset.cons_induction_on with
    | empty => simpa using continuous_const
    | cons i D hi ih => simp only [fold_cons]; exact (continuous_apply i).max ih

/-- a sum with nonnegative weights -/
def Agg.sum' (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) : Agg ι where
  Φ t := ∑ i, c i * t i
  mono t t' _ h := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hc i)
  homog r t _ := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  cont := by fun_prop

/-- First over the components at each instrument, then over the instruments -/
def Agg.comp' {J G : Type*} (O : Agg G) (I : Agg J) (hI : ∀ t : J → ℝ, (∀ i, 0 ≤ t i) → 0 ≤ I.Φ t) :
    Agg (J × G) where
  Φ t := O.Φ fun g => I.Φ fun j => t (j, g)
  mono t t' h0 h := O.mono _ _ (fun g => hI _ fun j => h0 (j, g)) fun g =>
    I.mono _ _ (fun j => h0 (j, g)) fun j => h (j, g)
  homog r t hr := by simp only [I.homog r _ hr]; exact O.homog r _ hr
  cont := O.cont.comp (continuous_pi fun g => I.cont.comp (by fun_prop))

variable [DecidableEq ι] (Φ : Agg ι) (eq : ι → Prop) [DecidablePred eq]

/-- `x²` for the equality and `[x]_-²` for an inequality. -/
noncomputable def tm (i : ι) (x : ℝ) : ℝ := if eq i then x ^ 2 else (min x 0) ^ 2

/-- The terms evaluated at `m/σ`, `σ² = s`, combined with `Φ`; the moments outside `D` are dropped. -/
noncomputable def Stat (D : Finset ι) (m s : ι → ℝ) : ℝ :=
  Φ.Φ fun i => if i ∈ D then tm eq i (m i / √(s i)) else 0

/-- Sample mean of component i -/
noncomputable def avg {n : ℕ} (a : Fin n → ι → ℝ) (i : ι) : ℝ := (n : ℝ)⁻¹ * ∑ k, a k i

/-- Sample covariance -/
noncomputable def cv {n : ℕ} (a : Fin n → ι → ℝ) (i j : ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k, (a k i - avg a i) * (a k j - avg a j)

/-- The test statistic -/
noncomputable def Tn (ε : ℝ) {n : ℕ} (a : Fin n → ι → ℝ) : ℝ :=
  Stat Φ eq univ (fun i => √n * avg a i) (fun i => cv a i i + ε)

/-- The moment selection function -/
noncomputable def phi (ε κ bn : ℝ) {n : ℕ} (a : Fin n → ι → ℝ) (i : ι) : ℝ :=
  if eq i then 0 else if 1 < κ⁻¹ * (√n * avg a i) / √(cv a i i + ε) then √(cv a i i + ε) * bn else 0

/-- The statistic in the bootstrap sample with indices `β` -/
noncomputable def Tb (ε κ bn : ℝ) {n : ℕ} (a : Fin n → ι → ℝ) (β : Fin n → Fin n) : ℝ :=
  Stat Φ eq univ (fun i => √n * (avg (a ∘ β) i - avg a i) + phi eq ε κ bn a i)
    (fun i => cv (a ∘ β) i i + ε)

/-- Proportion of the `B` values that do not exceed `x` -/
noncomputable def prop {B : ℕ} (t : Fin B → ℝ) (x : ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b, if t b ≤ x then (1 : ℝ) else 0

/-- Sample quantile at level `l` -/
noncomputable def quant {B : ℕ} (t : Fin B → ℝ) (l : ℝ) : ℝ := sInf {x | l ≤ prop t x}

/-- The critical value: the `1-α+η` sample quantile plus `η` -/
noncomputable def crit (ε κ bn α η : ℝ) {n B : ℕ} (a : Fin n → ι → ℝ) (β : Fin B → Fin n → Fin n) : ℝ :=
  quant (fun b => Tb Φ eq ε κ bn a (β b)) (1 - α + η) + η

variable {Φ eq}

lemma tm_nonneg (i : ι) (x : ℝ) : 0 ≤ tm eq i x := by unfold tm; split_ifs <;> positivity

lemma tm_scale (i : ι) (x : ℝ) {c : ℝ} (hc : 0 ≤ c) : tm eq i (c * x) = c ^ 2 * tm eq i x := by
  unfold tm; split_ifs
  · ring
  · rw [show min (c * x) 0 = c * min x 0 by rw [mul_min_of_nonneg _ _ hc, mul_zero]]; ring

lemma tm_div (i : ι) (x : ℝ) {s : ℝ} (hs : 0 < s) : tm eq i (x / √s) = tm eq i x / s := by
  rw [div_eq_inv_mul, tm_scale i x (by positivity), inv_pow, Real.sq_sqrt hs.le, div_eq_inv_mul]

/-- An inequality's term does not increase when a nonnegative amount is added -/
lemma tm_add_le {i : ι} (x : ℝ) {m : ℝ} (hm : 0 ≤ m) (h0 : eq i → m = 0) :
    tm eq i (x + m) ≤ tm eq i x := by
  unfold tm; split_ifs with h
  · simp [h0 h]
  · have h1 : min x 0 ≤ min (x + m) 0 := min_le_min (by linarith) le_rfl
    have h2 : min (x + m) 0 ≤ 0 := min_le_right _ _
    nlinarith

lemma tmD_nonneg (D : Finset ι) (m s : ι → ℝ) (i : ι) :
    0 ≤ if i ∈ D then tm eq i (m i / √(s i)) else 0 := by
  split_ifs
  · exact tm_nonneg _ _
  · exact le_rfl

lemma Stat_nonneg (D : Finset ι) (m s : ι → ℝ) : 0 ≤ Stat Φ eq D m s := Φ.nonneg (tmD_nonneg D m s)

/-- For the maximum -/
lemma Stat_le {D : Finset ι} {m s : ι → ℝ} {x : ℝ} :
    Stat (Agg.max' ι) eq D m s ≤ x ↔ 0 ≤ x ∧ ∀ i ∈ D, tm eq i (m i / √(s i)) ≤ x := by
  simp only [Stat, Agg.max', Finset.fold_max_le, mem_univ, true_implies]
  refine and_congr_right fun h0 => forall_congr' fun i => ?_
  by_cases hi : i ∈ D <;> simp [hi, h0]

/-- Dropping moments can only lower the statistic -/
lemma Stat_mono {D D' : Finset ι} (h : D ⊆ D') (m s : ι → ℝ) : Stat Φ eq D m s ≤ Stat Φ eq D' m s := by
  refine Φ.mono _ _ (tmD_nonneg D m s) fun i => ?_
  by_cases hi : i ∈ D
  · simp [hi, h hi]
  · simp only [hi, if_false]; exact tmD_nonneg D' m s i

/-- `T ≤ T⁰` -/
lemma T_le_T0 (D : Finset ι) (z h s : ι → ℝ) (hh : ∀ i ∈ D, 0 ≤ h i) (he : ∀ i, eq i → h i = 0)
    (hs : ∀ i, 0 < s i) : Stat Φ eq D (fun i => z i + h i) s ≤ Stat Φ eq D z s := by
  refine Φ.mono _ _ (tmD_nonneg D _ s) fun i => ?_
  by_cases hi : i ∈ D
  · simp only [hi, if_true]
    rw [tm_div _ _ (hs i), tm_div _ _ (hs i)]
    have := hs i
    gcongr
    exact tm_add_le _ (hh i hi) (he i)
  · simp [hi]

/-- Step for `T_n`: moments outside `D` are not violated, the others have nonnegative means, and the
estimated variances are at least `s/r`. -/
lemma upper {D : Finset ι} {z m s s' : ι → ℝ} {r : ℝ} (hr : 0 < r) (hm : ∀ i, 0 ≤ m i)
    (he : ∀ i, eq i → m i = 0) (hD : ∀ i ∉ D, ¬ eq i ∧ 0 ≤ z i + m i) (hs : ∀ i, 0 < s i)
    (hs' : ∀ i, 0 < s' i) (hss : ∀ i, s i ≤ r * s' i) :
    Stat Φ eq univ (fun i => z i + m i) s' ≤ r * Stat Φ eq D z s := by
  unfold Stat
  rw [← Φ.homog r _ hr.le]
  refine Φ.mono _ _ (tmD_nonneg univ _ s') fun i => ?_
  simp only [mem_univ, if_true]
  rw [tm_div _ _ (hs' i)]
  by_cases hi : i ∈ D
  · simp only [hi, if_true]
    rw [tm_div _ _ (hs i), ← mul_div_assoc, div_le_div_iff₀ (hs' i) (hs i)]
    calc _ ≤ tm eq i (z i) * (r * s' i) :=
          mul_le_mul (tm_add_le _ (hm i) (he i)) (hss i) (hs i).le (tm_nonneg _ _)
      _ = _ := by ring
  · have := hD i hi
    simp [tm, this.1, min_eq_right this.2, hi]

/-- Step for the bootstrap: the moments outside `D` are dropped, `φ = 0` in `D`, and the bootstrap
variances are at most `r s`. -/
lemma lower {D : Finset ι} {z p s s' : ι → ℝ} {r : ℝ} (hr : 0 < r) (hp : ∀ i ∈ D, p i = 0)
    (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i) (hss : ∀ i, s' i ≤ r * s i) :
    Stat Φ eq D z s ≤ r * Stat Φ eq univ (fun i => z i + p i) s' := by
  unfold Stat
  rw [← Φ.homog r _ hr.le]
  refine Φ.mono _ _ (tmD_nonneg D _ s) fun i => ?_
  by_cases hi : i ∈ D
  · simp only [hi, mem_univ, if_true, hp i hi, add_zero]
    rw [tm_div _ _ (hs' i), tm_div _ _ (hs i), ← mul_div_assoc, div_le_div_iff₀ (hs i) (hs' i)]
    calc _ ≤ tm eq i (z i) * (r * s i) := mul_le_mul_of_nonneg_left (hss i) (tm_nonneg _ _)
      _ = _ := by ring
  · simp only [hi, if_false, mem_univ, if_true]; exact mul_nonneg hr.le (tm_nonneg _ _)

/-- `φ = 0` when the standardized mean does not exceed `κ` -/
lemma phi_zero {ε κ bn : ℝ} {n : ℕ} {a : Fin n → ι → ℝ} {i : ι} (hε : 0 < ε) (hκ : 0 < κ)
    (hv : 0 ≤ cv a i i) (h : √n * avg a i ≤ κ * √ε) : phi eq ε κ bn a i = 0 := by
  unfold phi; split_ifs with h1 h2
  · rfl
  · exfalso
    have hs : 0 < √(cv a i i + ε) := Real.sqrt_pos.2 (by linarith)
    rw [lt_div_iff₀ hs, one_mul, inv_mul_eq_div, lt_div_iff₀ hκ] at h2
    have : √ε ≤ √(cv a i i + ε) := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  · rfl

lemma cv_nonneg {n : ℕ} (a : Fin n → ι → ℝ) (i : ι) : 0 ≤ cv a i i :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_self_nonneg _)

lemma cv_eq {n : ℕ} (hn : n ≠ 0) (a : Fin n → ι → ℝ) (i j : ι) :
    cv a i j = (n : ℝ)⁻¹ * ∑ k, a k i * a k j - avg a i * avg a j := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e (i) : ∑ k, a k i = n * avg a i := by unfold avg; field_simp
  unfold cv
  have : ∑ k, (a k i - avg a i) * (a k j - avg a j)
      = ∑ k, a k i * a k j - avg a j * ∑ k, a k i - avg a i * ∑ k, a k j + n * (avg a i * avg a j) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [this, e, e]; field_simp; ring

/-! Quantiles -/
lemma prop_mono {B : ℕ} (t : Fin B → ℝ) {x y : ℝ} (h : x ≤ y) : prop t x ≤ prop t y := by
  unfold prop; gcongr with b
  by_cases h1 : t b ≤ x
  · simp [h1, h1.trans h]
  · simp only [h1, if_false]; split_ifs <;> norm_num

lemma quant_set_nonempty {B : ℕ} (hB : B ≠ 0) (t : Fin B → ℝ) {l : ℝ} (hl : l ≤ 1) :
    {x | l ≤ prop t x}.Nonempty := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB
  refine ⟨univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hB⟩, mem_univ _⟩ t, ?_⟩
  have : prop t (univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hB⟩, mem_univ _⟩ t) = 1 := by
    unfold prop
    rw [sum_congr rfl fun b _ => ite_eq_left (le_sup' t (mem_univ b))]
    simp [hB']
  simpa [this] using hl

/-- If the proportion of values that do not exceed `x` is below `l`, the `l` quantile is at least `x` -/
lemma le_quant {B : ℕ} (hB : B ≠ 0) (t : Fin B → ℝ) {l x : ℝ} (hl : l ≤ 1) (h : prop t x < l) :
    x ≤ quant t l := by
  refine le_csInf (quant_set_nonempty hB t hl) fun y hy => ?_
  by_contra hc
  exact absurd (hy.trans (prop_mono t (not_le.1 hc).le)) (not_le.2 h)

lemma quant_nonneg {B : ℕ} (t : Fin B → ℝ) {l : ℝ} (hl : 0 < l) (ht : ∀ b, 0 ≤ t b) :
    0 ≤ quant t l := by
  refine Real.sInf_nonneg fun y hy => ?_
  by_contra hc
  have : prop t y = 0 := by
    unfold prop
    rw [sum_eq_zero fun b _ => ite_eq_right (by linarith [ht b, not_le.1 hc])]; simp
  have hy' : l ≤ prop t y := hy
  linarith

/-! The four statistics of the paper, `ι = (equality or inequality u) × (instrument g)`. -/
section forms
variable {J G : Type*} [Fintype J] [Fintype G] [DecidableEq J] [DecidableEq G]

/-- Which pairs belong to the equality -/
abbrev isEq (J G : Type*) : Option J × G → Prop := fun i => i.1 = none

noncomputable def KS3 (J G : Type*) [Fintype J] [Fintype G] : Agg (Option J × G) :=
  (Agg.max' G).comp' (Agg.max' (Option J)) fun _ h => Agg.nonneg _ h
noncomputable def KS1 (J G : Type*) [Fintype J] [Fintype G] : Agg (Option J × G) :=
  (Agg.max' G).comp' (Agg.sum' (fun _ : Option J => 1) fun _ => zero_le_one) fun _ h => Agg.nonneg _ h
noncomputable def CvM3 (J : Type*) {G : Type*} [Fintype J] [Fintype G] (c : G → ℝ) (hc : ∀ g, 0 ≤ c g) :
    Agg (Option J × G) :=
  (Agg.sum' c hc).comp' (Agg.max' (Option J)) fun _ h => Agg.nonneg _ h
noncomputable def CvM1 (J : Type*) {G : Type*} [Fintype J] [Fintype G] (c : G → ℝ) (hc : ∀ g, 0 ≤ c g) :
    Agg (Option J × G) :=
  (Agg.sum' c hc).comp' (Agg.sum' (fun _ : Option J => 1) fun _ => zero_le_one) fun _ h => Agg.nonneg _ h

/-- `S₃(m,Σ)` -/
noncomputable def S3 (m s : Option J → ℝ) : ℝ :=
  (univ : Finset J).fold max ((m none / √(s none)) ^ 2) fun u => (min (m (some u) / √(s (some u))) 0) ^ 2
/-- `S₁(m,Σ)` -/
noncomputable def S1 (m s : Option J → ℝ) : ℝ :=
  (m none / √(s none)) ^ 2 + ∑ u : J, (min (m (some u) / √(s (some u))) 0) ^ 2

lemma inner3 (m s : Option J × G → ℝ) (g : G) :
    (Agg.max' (Option J)).Φ (fun j => if (j, g) ∈ (univ : Finset (Option J × G)) then
      tm (isEq J G) (j, g) (m (j, g) / √(s (j, g))) else 0) = S3 (fun j => m (j, g)) fun j => s (j, g) := by
  simp only [mem_univ, if_true, Agg.max', S3]
  apply le_antisymm
  · rw [fold_max_le]
    refine ⟨(le_fold_max _).2 (Or.inl (sq_nonneg _)), ?_⟩
    rintro (_ | u) _
    · rw [le_fold_max]; left; simp [tm, isEq]
    · rw [le_fold_max]; right; exact ⟨u, mem_univ _, by simp [tm, isEq]⟩
  · rw [fold_max_le]
    refine ⟨(le_fold_max _).2 (Or.inr ⟨none, mem_univ _, by simp [tm, isEq]⟩), fun u _ => ?_⟩
    exact (le_fold_max _).2 (Or.inr ⟨some u, mem_univ _, by simp [tm, isEq]⟩)

lemma inner1 (m s : Option J × G → ℝ) (g : G) :
    (Agg.sum' (fun _ : Option J => (1 : ℝ)) fun _ => zero_le_one).Φ
      (fun j => if (j, g) ∈ (univ : Finset (Option J × G)) then
      tm (isEq J G) (j, g) (m (j, g) / √(s (j, g))) else 0) = S1 (fun j => m (j, g)) fun j => s (j, g) := by
  simp [Agg.sum', S1, tm, isEq, Fintype.sum_option]

lemma max_eq [Nonempty G] {f : G → ℝ} (hf : ∀ g, 0 ≤ f g) :
    univ.fold max 0 f = univ.sup' univ_nonempty f := by
  apply le_antisymm
  · rw [fold_max_le]
    obtain ⟨g⟩ := ‹Nonempty G›
    exact ⟨(hf g).trans (le_sup' f (mem_univ g)), fun g _ => le_sup' f (mem_univ g)⟩
  · exact sup'_le _ _ fun g hg => (le_fold_max _).2 (Or.inr ⟨g, hg, le_rfl⟩)

lemma S3_nonneg (m s : Option J → ℝ) : 0 ≤ S3 m s := (le_fold_max _).2 (Or.inl (sq_nonneg _))
lemma S1_nonneg (m s : Option J → ℝ) : 0 ≤ S1 m s := by unfold S1; positivity

/-- Kolmogorov-Smirnov with `S₃`: the statistic `T_n` of the paper -/
lemma KS3_eq [Nonempty G] (m s : Option J × G → ℝ) : Stat (KS3 J G) (isEq J G) univ m s =
    univ.sup' univ_nonempty fun g => S3 (fun j => m (j, g)) fun j => s (j, g) := by
  rw [← max_eq fun g => S3_nonneg _ _]
  show univ.fold max 0 (fun g => _) = _
  congr 1; ext g; exact inner3 m s g

lemma KS1_eq [Nonempty G] (m s : Option J × G → ℝ) : Stat (KS1 J G) (isEq J G) univ m s =
    univ.sup' univ_nonempty fun g => S1 (fun j => m (j, g)) fun j => s (j, g) := by
  rw [← max_eq fun g => S1_nonneg _ _]
  show univ.fold max 0 (fun g => _) = _
  congr 1; ext g; exact inner1 m s g

lemma CvM3_eq (c : G → ℝ) (hc : ∀ g, 0 ≤ c g) (m s : Option J × G → ℝ) :
    Stat (CvM3 J c hc) (isEq J G) univ m s = ∑ g, c g * S3 (fun j => m (j, g)) fun j => s (j, g) := by
  show ∑ g, c g * _ = _
  exact sum_congr rfl fun g _ => by rw [← inner3 m s g]

lemma CvM1_eq (c : G → ℝ) (hc : ∀ g, 0 ≤ c g) (m s : Option J × G → ℝ) :
    Stat (CvM1 J c hc) (isEq J G) univ m s = ∑ g, c g * S1 (fun j => m (j, g)) fun j => s (j, g) := by
  show ∑ g, c g * _ = _
  exact sum_congr rfl fun g _ => by rw [← inner1 m s g]

/-- The maximum over instruments of `S₃` is the maximum over all the pairs -/
lemma KS3_max (D : Finset (Option J × G)) (m s : Option J × G → ℝ) :
    Stat (KS3 J G) (isEq J G) D m s = Stat (Agg.max' _) (isEq J G) D m s := by
  simp only [Stat, KS3, Agg.comp', Agg.max']
  apply le_antisymm
  · simp only [fold_max_le]
    refine ⟨(le_fold_max _).2 (Or.inl le_rfl), fun g _ => ⟨(le_fold_max _).2 (Or.inl le_rfl), fun j _ => ?_⟩⟩
    exact (le_fold_max _).2 (Or.inr ⟨(j, g), mem_univ _, le_rfl⟩)
  · rw [fold_max_le]
    refine ⟨(le_fold_max _).2 (Or.inl le_rfl), fun i _ => ?_⟩
    refine (le_fold_max _).2 (Or.inr ⟨i.2, mem_univ _, ?_⟩)
    exact (le_fold_max _).2 (Or.inr ⟨i.1, mem_univ _, le_rfl⟩)
end forms

end EntryGame.P34
