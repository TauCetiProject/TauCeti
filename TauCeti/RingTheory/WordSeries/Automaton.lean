/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.DFAO
public import TauCeti.RingTheory.WordSeries.Recognizable
public import TauCeti.RingTheory.WordSeries.Support

/-!
# Deterministic automata and recognizable word series

This file compares deterministic finite automata with linear representations of words, in both
directions.

A deterministic automaton with finitely many states and output in a semiring `R` gives a linear
representation: the matrix of a word `w` has entry `1` at `(s, t)` when reading `w` leads from the
state `s` to the state `t`, and `0` otherwise. Since exactly one state is reached, the coefficient
of a word in the series of this representation is the output of the automaton. Taking the output `1`
at the accepting states and `0` at the others shows that the characteristic series of a regular
language is recognizable, over every semiring and every alphabet.

Conversely, a linear representation `(μ, λ, γ)` with states `σ` and coefficients in `R` gives a
deterministic automaton with output whose states are the row vectors `σ → R`: it starts at `λ`,
reading a letter `i` multiplies the vector on the right by `μ(i)`, and the output at `v` is `v γ`.
Its output at a word is the coefficient of the word. When `R` is finite there are finitely many
states, so the words whose coefficient lies in a given subset of `R` form a regular language. In
particular the support of a recognizable series is regular.

## Main definitions

* `TauCeti.DFAO.toLinearRepresentation`: the linear representation of a deterministic automaton with
  output.
* `TauCeti.WordSeries.LinearRepresentation.toDFAO`: the deterministic automaton with output of a
  linear representation.

## Main results

* `TauCeti.DFAO.toSeries_toLinearRepresentation`: the series of the representation of an automaton
  has the outputs of the automaton as coefficients.
* `DFA.toSeries_toLinearRepresentation`: for an acceptor, it is the characteristic series of the
  accepted language.
* `Language.IsRegular.isRecognizable_ofLanguage`: the characteristic series of a regular language is
  recognizable.
* `TauCeti.WordSeries.LinearRepresentation.output_eval_toDFAO`: the output of the automaton of a
  representation at a word is the coefficient of the word in the series of the representation.
* `TauCeti.WordSeries.IsRecognizable.isRegular_of_forall_mem_iff`,
  `TauCeti.WordSeries.IsRecognizable.isRegular_support`: over a finite semiring, the words whose
  coefficient in a recognizable series lies in a given set form a regular language, and so does the
  support.
* `Language.isRegular_iff_exists_isRecognizable`: over a finite semiring with `1 ≠ 0`, the regular
  languages are the supports of the recognizable series.

## References

* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 3.
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Proposition I.3, p. 57, for the transition matrices of a deterministic automaton.
-/

public section

noncomputable section

open Matrix TauCeti TauCeti.WordSeries

variable {ι R σ : Type*} [Semiring R]

namespace TauCeti.DFAO

variable [Fintype σ] [DecidableEq σ] (M : DFAO ι σ R)

/-- The linear representation of a deterministic automaton with output in `R`: the matrices are the
`0`–`1` matrices of the transition functions, the row vector is the indicator of the start state and
the column vector is the output function. -/
def toLinearRepresentation : LinearRepresentation ι R σ where
  μ := FreeMonoid.lift fun i => .of fun s => Pi.single (M.step s i) 1
  row := Pi.single M.start 1
  col := M.output

/-- In the matrix of a word `w`, the row of a state `s` has entry `1` at the state reached from `s`
by reading `w` and `0` elsewhere. -/
@[simp] theorem toLinearRepresentation_μ_apply (w : FreeMonoid ι) (s : σ) :
    M.toLinearRepresentation.μ w s = Pi.single (M.evalFrom s w.toList) 1 := by
  induction w using FreeMonoid.inductionOn' generalizing s with
  | one => ext t; simp [Matrix.one_eq_pi_single]
  | of_mul i w ih =>
    have h : M.toLinearRepresentation.μ (.of i) s = Pi.single (M.step s i) 1 := by
      ext t; simp [toLinearRepresentation]
    simp [Matrix.mul_apply_eq_vecMul, h, Matrix.row, ih]

@[simp] theorem toLinearRepresentation_row :
    M.toLinearRepresentation.row = Pi.single M.start 1 := (rfl)

@[simp] theorem toLinearRepresentation_col : M.toLinearRepresentation.col = M.output := (rfl)

/-- The coefficient of a word in the series of a state `s` is the output of the automaton at the
word, read from `s`. -/
@[simp] theorem stateSeries_toLinearRepresentation (s : σ) :
    M.toLinearRepresentation.stateSeries s =
      WordSeries.mk fun w => M.output (M.evalFrom s w.toList) := by
  ext w
  simp [mulVec]

/-- The coefficient of a word in the series of the linear representation of an automaton is the
output of the automaton at the word. -/
@[simp] theorem toSeries_toLinearRepresentation :
    M.toLinearRepresentation.toSeries = WordSeries.mk fun w => M.output (M.eval w.toList) := by
  ext w
  simp [mulVec, eval_eq_evalFrom]

end TauCeti.DFAO

/-- The transition matrices of a deterministic automaton, the indicator of its start state and the
indicator of its accepting states are a linear representation of the characteristic series of the
accepted language. -/
theorem DFA.toSeries_toLinearRepresentation [Fintype σ] [DecidableEq σ] (M : DFA ι σ) :
    (DFAO.mk M.step M.start (M.accept.indicator 1)).toLinearRepresentation.toSeries =
      ofLanguage R M.accepts := by
  classical
  ext w
  simp [DFAO.eval_eq_evalFrom, DFAO.evalFrom_eq_foldl, Set.indicator_apply, DFA.mem_accepts,
    DFA.eval, DFA.evalFrom]

/-- The characteristic series of a regular language is recognizable, over every alphabet. -/
theorem Language.IsRegular.isRecognizable_ofLanguage {L : Language ι} (hL : L.IsRegular) :
    IsRecognizable (ofLanguage R L) := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  rw [← M.toSeries_toLinearRepresentation]
  exact LinearRepresentation.isRecognizable_toSeries _

namespace TauCeti.WordSeries

namespace LinearRepresentation

variable [Fintype σ] [DecidableEq σ] (L : LinearRepresentation ι R σ)

/-- The deterministic automaton with output of a linear representation `(μ, λ, γ)`. Its states are
the row vectors, it starts at `λ`, reading a letter `i` multiplies a vector on the right by `μ(i)`,
and the output at a vector `v` is `v γ`. -/
def toDFAO : DFAO ι (σ → R) R where
  step v i := v ᵥ* L.μ (.of i)
  start := L.row
  output v := v ⬝ᵥ L.col

@[simp] theorem toDFAO_step (v : σ → R) (i : ι) : L.toDFAO.step v i = v ᵥ* L.μ (.of i) := (rfl)

@[simp] theorem toDFAO_start : L.toDFAO.start = L.row := (rfl)

@[simp] theorem toDFAO_output (v : σ → R) : L.toDFAO.output v = v ⬝ᵥ L.col := (rfl)

/-- Reading a word multiplies the state on the right by the matrix of the word. -/
@[simp] theorem evalFrom_toDFAO (v : σ → R) (l : List ι) :
    L.toDFAO.evalFrom v l = v ᵥ* L.μ (.ofList l) := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih => simp [ih, FreeMonoid.ofList_cons]

/-- The state reached by reading a word is the product of the initial row vector and the matrix of
the word. -/
@[simp] theorem eval_toDFAO (l : List ι) : L.toDFAO.eval l = L.row ᵥ* L.μ (.ofList l) := by
  simp [DFAO.eval_eq_evalFrom]

/-- The output of the automaton of a linear representation at a word is the coefficient of that word
in the series of the representation. -/
theorem output_eval_toDFAO (l : List ι) :
    L.toDFAO.output (L.toDFAO.eval l) = coeff (.ofList l) L.toSeries := by
  simp [dotProduct_mulVec]

end LinearRepresentation

namespace IsRecognizable

variable [Finite R] {f : WordSeries ι R}

/-- Over a finite semiring, a language is regular if it consists of the words whose coefficient in a
recognizable series lies in a given set. -/
theorem isRegular_of_forall_mem_iff (hf : IsRecognizable f) {S : Set R} {L : Language ι}
    (hL : ∀ l, l ∈ L ↔ coeff (.ofList l) f ∈ S) : L.IsRegular := by
  obtain ⟨σ, _, _, A, rfl⟩ := isRecognizable_def.mp hf
  refine Language.isRegular_iff.mpr ⟨_, .ofFinite (σ → R), A.toDFAO.toDFA S, ?_⟩
  ext l
  rw [DFAO.mem_accepts_toDFA, A.output_eval_toDFAO, hL]

/-- Over a finite semiring, the support of a recognizable series is a regular language. -/
theorem isRegular_support (hf : IsRecognizable f) : (support f).IsRegular :=
  hf.isRegular_of_forall_mem_iff (S := {0}ᶜ) (by simp)

end IsRecognizable

end TauCeti.WordSeries

variable (R) in
/-- Over a finite semiring in which `1 ≠ 0`, the regular languages are exactly the supports of the
recognizable series. -/
theorem Language.isRegular_iff_exists_isRecognizable [Finite R] [NeZero (1 : R)] {L : Language ι} :
    L.IsRegular ↔ ∃ f : WordSeries ι R, IsRecognizable f ∧ support f = L :=
  ⟨fun hL => ⟨_, hL.isRecognizable_ofLanguage, support_ofLanguage L⟩,
    fun ⟨_, hf, h⟩ => h ▸ hf.isRegular_support⟩
