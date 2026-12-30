import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! None of the six inequalities of the identified set with behavioral selection that may depend on `ε` is
redundant given the equality for `(0,0)`, when each of the seven values of the predicted set has positive
probability.

Given the covariates, let `c0`, `a`, `b`, `d`, `e`, `f`, `g` be the probabilities that the predicted set is
`{(0,0)}`, `{(1,0)}`, `{(0,1)}`, `{(1,1)}`, `{(1,0),(0,1)}`, `{(1,0),(1,1)}` and `{(0,1),(1,1)}`. The lower
bound for an outcome is the probability that the set is that outcome alone, and the upper bound the
probability that the set contains it. For each of the six inequalities we give a probability distribution of
the outcome that satisfies the equality and the other five inequalities and violates that one. -/

open Finset

namespace EntryGame

/-- The probability distribution with these four values on `(0,0)`, `(1,0)`, `(0,1)` and `(1,1)` -/
def vec4 (q00 q10 q01 q11 : ℝ) (y : Bool × Bool) : ℝ :=
  if y.1 then (if y.2 then q11 else q10) else (if y.2 then q01 else q00)

lemma vec4_sum (q00 q10 q01 q11 : ℝ) : ∑ y, vec4 q00 q10 q01 q11 y = q00 + q10 + q01 + q11 := by
  simp [vec4, Fintype.sum_prod_type]; ring

lemma vec4_nonneg {q00 q10 q01 q11 : ℝ} (h0 : 0 ≤ q00) (h1 : 0 ≤ q10) (h2 : 0 ≤ q01) (h3 : 0 ≤ q11)
    (y : Bool × Bool) : 0 ≤ vec4 q00 q10 q01 q11 y := by
  obtain ⟨y1, y2⟩ := y
  cases y1 <;> cases y2 <;> simp [vec4] <;> assumption

/-- The six inequalities: lower and upper bounds for `(1,0)`, `(0,1)` and `(1,1)`. -/
def ineq6 (a b d e f g : ℝ) (Q : Bool × Bool → ℝ) (k : Fin 6) : Prop :=
  ![a ≤ Q (true, false), Q (true, false) ≤ a + e + f, b ≤ Q (false, true), Q (false, true) ≤ b + e + g,
    d ≤ Q (true, true), Q (true, true) ≤ d + f + g] k

/-- **None of the six inequalities is redundant.** If the six values of the predicted set other than
`{(0,0)}` have positive probability, then for each inequality there is a probability distribution of the
outcome that gives `(0,0)` the probability `c0` (the equality) and satisfies the other five inequalities, but
not this one. -/
theorem minimal_six {c0 a b d e f g : ℝ} (h0 : 0 ≤ c0) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hs : c0 + a + b + d + e + f + g = 1) (k : Fin 6) :
    ∃ Q : Bool × Bool → ℝ, (∀ y, 0 ≤ Q y) ∧ ∑ y, Q y = 1 ∧ Q (false, false) = c0 ∧
      ¬ ineq6 a b d e f g Q k ∧ ∀ k', k' ≠ k → ineq6 a b d e f g Q k' := by
  fin_cases k
  · have m0 : 0 < min a g := lt_min ha hg
    have m1 := min_le_left a g; have m2 := min_le_right a g
    refine ⟨vec4 c0 (a - min a g / 2) (b + e + g) (d + f + min a g / 2),
      vec4_nonneg h0 (by linarith) (by linarith) (by linarith), by rw [vec4_sum]; linarith,
      by simp [vec4], ?_, ?_⟩
    · intro h
      have h' : a ≤ a - min a g / 2 := h
      linarith
    · intro k' hk'; fin_cases k' <;> simp [ineq6, vec4] at hk' ⊢ <;> linarith
  · refine ⟨vec4 c0 (a + e + f + g / 2) b (d + g / 2),
      vec4_nonneg h0 (by linarith) (by linarith) (by linarith), by rw [vec4_sum]; linarith,
      by simp [vec4], ?_, ?_⟩
    · intro h
      have h' : a + e + f + g / 2 ≤ a + e + f := h
      linarith
    · intro k' hk'; fin_cases k' <;> simp [ineq6, vec4] at hk' ⊢ <;> linarith
  · have m0 : 0 < min b f := lt_min hb hf
    have m1 := min_le_left b f; have m2 := min_le_right b f
    refine ⟨vec4 c0 (a + e + f) (b - min b f / 2) (d + g + min b f / 2),
      vec4_nonneg h0 (by linarith) (by linarith) (by linarith), by rw [vec4_sum]; linarith,
      by simp [vec4], ?_, ?_⟩
    · intro h
      have h' : b ≤ b - min b f / 2 := h
      linarith
    · intro k' hk'; fin_cases k' <;> simp [ineq6, vec4] at hk' ⊢ <;> linarith
  · refine ⟨vec4 c0 a (b + e + g + f / 2) (d + f / 2),
      vec4_nonneg h0 (by linarith) (by linarith) (by linarith), by rw [vec4_sum]; linarith,
      by simp [vec4], ?_, ?_⟩
    · intro h
      have h' : b + e + g + f / 2 ≤ b + e + g := h
      linarith
    · intro k' hk'; fin_cases k' <;> simp [ineq6, vec4] at hk' ⊢ <;> linarith
  · have m0 : 0 < min d e := lt_min hd he
    have m1 := min_le_left d e; have m2 := min_le_right d e
    refine ⟨vec4 c0 (a + e + f) (b + g + min d e / 2) (d - min d e / 2),
      vec4_nonneg h0 (by linarith) (by linarith) (by linarith), by rw [vec4_sum]; linarith,
      by simp [vec4], ?_, ?_⟩
    · intro h
      have h' : d ≤ d - min d e / 2 := h
      linarith
    · intro k' hk'; fin_cases k' <;> simp [ineq6, vec4] at hk' ⊢ <;> linarith
  · refine ⟨vec4 c0 a (b + e / 2) (d + f + g + e / 2),
      vec4_nonneg h0 (by linarith) (by linarith) (by linarith), by rw [vec4_sum]; linarith,
      by simp [vec4], ?_, ?_⟩
    · intro h
      have h' : d + f + g + e / 2 ≤ d + f + g := h
      linarith
    · intro k' hk'; fin_cases k' <;> simp [ineq6, vec4] at hk' ⊢ <;> linarith

end EntryGame
