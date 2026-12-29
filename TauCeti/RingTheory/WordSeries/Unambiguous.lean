/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Algebraic
public import TauCeti.RingTheory.WordSeries.Grammar

/-!
# Unambiguous algebraic systems

Let `r` be the solution of a proper algebraic system over `ℕ` with finitely many unknowns. The
support of a component `r i` is the language that the grammar of the system generates from the
unknown `zᵢ`. The component is *unambiguous* when its coefficients are at most `1`. Then `r i` is
the characteristic series of this language, and the language has an algebraic characteristic series
over every commutative semiring, not only over `ℕ`.

If all the coefficients of the system are `0` or `1`, the coefficient of a word in `r i` counts its
derivation trees from `zᵢ`, and unambiguity is the usual notion for grammars. The condition used
here is on the coefficients of the solution, and refers to no derivation tree. It is a property of
the system, not of the language: over one letter `x`, the systems `z = x + x z` and `z = x + z²`
generate the same language, and only the first is unambiguous.

## Main results

* `TauCeti.WordSeries.ofLanguage_language_systemGrammar_eq_iff`: a component of the solution is the
  characteristic series of its language if and only if its coefficients are `0` or `1`.
* `TauCeti.WordSeries.isAlgebraicSeries_ofLanguage_of_unambiguous`: the language of an unambiguous
  component has an algebraic characteristic series over every commutative semiring.
* `TauCeti.WordSeries.isAlgebraicSupport_language_of_unambiguous`: this language is an algebraic
  support over every nontrivial commutative semiring.

## References

* N. Chomsky, M.-P. Schützenberger, *The algebraic theory of context-free languages*, in *Computer
  Programming and Formal Systems*, North-Holland, 1963, 118-161.
* A. Salomaa, M. Soittola, *Automata-Theoretic Aspects of Formal Power Series*, Springer, 1978,
  Chapter IV.
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Proposition I.7, p. 80.
-/

public section

namespace TauCeti.WordSeries

variable {ι : Type*} {κ : Type} [Fintype κ]

/-- If coefficients cannot cancel, as in `ℕ`, a component of the solution of a proper system is the
characteristic series of the language that the grammar of the system generates from its unknown if
and only if its coefficients are `0` or `1`. -/
theorem ofLanguage_language_systemGrammar_eq_iff {R : Type*} [CommSemiring R]
    [Subsingleton (AddUnits R)] [NoZeroDivisors R] {p : κ → FreeAlgebra R (ι ⊕ κ)}
    {r : κ → WordSeries ι R} (hp : IsProperSystem p) (hr : IsSolution p r) (i : κ) :
    ofLanguage R (systemGrammar p i).language = r i ↔
      ∀ w, coeff w (r i) = 0 ∨ coeff w (r i) = 1 := by
  rw [← support_eq_language_systemGrammar hp hr, ofLanguage_support_eq_self_iff]

variable {p : κ → FreeAlgebra ℕ (ι ⊕ κ)} {r : κ → WordSeries ι ℕ}

/-- **Unambiguous languages**: if the coefficients of the `i`-th component of the solution over `ℕ`
of a proper system are at most `1`, then the language that the grammar of the system generates from
`zᵢ` has an algebraic characteristic series over every commutative semiring. -/
theorem isAlgebraicSeries_ofLanguage_of_unambiguous (R : Type*) [CommSemiring R]
    (hp : IsProperSystem p) (hr : IsSolution p r) (i : κ) (hu : ∀ w, coeff w (r i) ≤ 1) :
    IsAlgebraicSeries (ofLanguage R (systemGrammar p i).language) :=
  support_eq_language_systemGrammar hp hr i ▸ (hr.isAlgebraicSeries hp i).ofLanguage_support
    (fun w => Nat.le_one_iff_eq_zero_or_eq_one.1 (hu w)) (Nat.castRingHom R)

/-- If the coefficients of the `i`-th component of the solution over `ℕ` of a proper system are at
most `1`, then the language that the grammar of the system generates from `zᵢ` is an algebraic
support over every nontrivial commutative semiring. -/
theorem isAlgebraicSupport_language_of_unambiguous (R : Type*) [CommSemiring R] [Nontrivial R]
    (hp : IsProperSystem p) (hr : IsSolution p r) (i : κ) (hu : ∀ w, coeff w (r i) ≤ 1) :
    (systemGrammar p i).language.IsAlgebraicSupport R :=
  (isAlgebraicSeries_ofLanguage_of_unambiguous R hp hr i hu).isAlgebraicSupport_of_ofLanguage

end TauCeti.WordSeries
