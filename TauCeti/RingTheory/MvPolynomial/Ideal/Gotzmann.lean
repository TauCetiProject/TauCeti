/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Gotzmann
public import TauCeti.RingTheory.MvPolynomial.Ideal.Lex
import TauCeti.Combinatorics.Enumerative.Macaulay.LexSegment

/-!
# Gotzmann representation for lex ideals

In large degrees the monomials of a lex ideal form the upper shadow of the preceding
lex segment. The growth formula for lex segments therefore gives equality in Macaulay's
bound from then on. This yields a unique Gotzmann representation of the Hilbert function.
Since the representation only depends on the Hilbert function, it transfers to any ideal
with the same Hilbert function.

## References

* J. Mermin, *Lexicographic ideals*, Theorem 2.2.8(2) (growth of lex ideals).
* C. Blancafort, *Hilbert functions of graded algebras over Artinian rings*, Corollary 3.7(i)
  and Definition 3.10 (Gotzmann representation).
-/

public section

open Filter MvPolynomial

namespace Ideal.IsLex

variable {σ k : Type*} [LinearOrder σ] [Finite σ] [Field k] {I : Ideal (MvPolynomial σ k)}

/-- The Hilbert function of a lex ideal eventually attains Macaulay's growth bound. -/
theorem eventually_hilbertFunction_succ_eq_macaulayUpper (hI : I.IsLex) :
    ∀ᶠ d in atTop, I.hilbertFunction (d + 1) = Nat.macaulayUpper d (I.hilbertFunction d) := by
  have := Fintype.ofFinite σ
  have hcount (d : ℕ) : I.hilbertFunction d =
      ({u : σ →₀ ℕ | u.degree = d} \ I.monomialsOfDegree d).ncard := by
    have hsub : (I.monomialsOfDegree d : Set (σ →₀ ℕ)) ⊆ {u | u.degree = d} :=
      fun _ hu ↦ (mem_monomialsOfDegree.mp hu).1
    rw [Set.ncard_sdiff hsub, Finsupp.ncard_setOf_degree_eq, Set.ncard_coe_finset,
      hI.isMonomial.hilbertFunction_eq]
  filter_upwards [I.eventually_monomialUpShadow_monomialsOfDegree_eq, eventually_gt_atTop 0]
    with d hsh hd
  rw [hcount, hcount, ← hsh]
  exact (hI.isLexSegment d).ncard_diff_monomialUpShadow hd

/-- **Gotzmann representation for lex ideals.** There is a unique weakly decreasing list
`a` of natural numbers such that in all sufficiently large degrees `d` the Hilbert function
of the quotient is the sum of `C(d + aᵢ - i, aᵢ)` over the list, starting at index zero. -/
theorem existsUnique_gotzmannRepresentation (hI : I.IsLex) :
    ∃! a : List ℕ, a.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop, I.hilbertFunction d = a.gotzmannSum d :=
  TauCeti.existsUnique_gotzmannRepresentation_iff.mpr
    hI.eventually_hilbertFunction_succ_eq_macaulayUpper

end Ideal.IsLex
