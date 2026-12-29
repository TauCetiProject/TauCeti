/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Gotzmann
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
import TauCeti.Combinatorics.Enumerative.Macaulay.LexSegment
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.MvPolynomial.Ideal.Macaulay

/-!
# Gotzmann representation of Hilbert functions

The Hilbert function of a homogeneous ideal in finitely many variables over a field attains
Macaulay's growth bound in all large degrees. Hence it has a unique Gotzmann representation: there
is exactly one weakly decreasing list `a₀ ≥ a₁ ≥ ⋯` with `H(d) = ∑ᵢ C(d + aᵢ - i, aᵢ)` for all
large `d`.

In large degrees the monomials of a lex ideal form the upper shadow of the preceding
lex segment. The growth formula for lex segments therefore gives equality in Macaulay's
bound from then on. By Macaulay's theorem every homogeneous ideal has the Hilbert function of a
lex ideal, so the same holds for it.

## Main results

* `Ideal.IsHomogeneous.eventually_hilbertFunction_succ_eq_macaulayUpper`: eventual equality in
  Macaulay's growth bound.
* `Ideal.IsHomogeneous.existsUnique_gotzmannRepresentation`: existence and uniqueness of the
  Gotzmann representation.
* `MvPolynomial.IsHomogeneous.eventually_hilbertFunction_span_singleton_eq_gotzmannSum_iff`: the
  Gotzmann representation of the ideal of a nonzero form of degree `e` in `a + 2` variables is
  `a, …, a` with `e` entries.

## References

* J. Mermin, *Lexicographic ideals*, Theorem 2.2.8(2) (growth of lex ideals).
* C. Blancafort, *Hilbert functions of graded algebras over Artinian rings*, Corollary 3.7(i)
  and Definition 3.10 (Gotzmann representation).
-/

public section

open Filter MvPolynomial

namespace Ideal

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ k : Type*} [Finite σ] [Field k] {I : Ideal (MvPolynomial σ k)}

/-- The Hilbert function of a lex ideal eventually attains Macaulay's growth bound. -/
private theorem IsLex.eventually_hilbertFunction_succ_eq_macaulayUpper [LinearOrder σ]
    (hI : I.IsLex) :
    ∀ᶠ d in atTop, I.hilbertFunction (d + 1) = Nat.macaulayUpper d (I.hilbertFunction d) := by
  have := Fintype.ofFinite σ
  have hcount (d : ℕ) : I.hilbertFunction d =
      ({u : σ →₀ ℕ | u.degree = d} \ I.monomialsOfDegree d).ncard := by
    rw [Finsupp.ncard_setOf_degree_eq_sdiff (fun _ hu ↦ (mem_monomialsOfDegree.mp hu).1),
      hI.isMonomial.hilbertFunction_eq]
  filter_upwards [I.eventually_monomialUpShadow_monomialsOfDegree_eq, eventually_gt_atTop 0]
    with d hsh hd
  rw [hcount, hcount, ← hsh]
  exact (hI.isLexSegment d).ncard_diff_monomialUpShadow hd

/-- The Hilbert function of a homogeneous ideal attains Macaulay's growth bound in all large
degrees. -/
theorem IsHomogeneous.eventually_hilbertFunction_succ_eq_macaulayUpper
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) :
    ∀ᶠ d in atTop, I.hilbertFunction (d + 1) = Nat.macaulayUpper d (I.hilbertFunction d) := by
  let := (exists_wellFoundedGT σ).choose
  obtain ⟨J, ⟨hJ, hJI⟩, -⟩ := hI.existsUnique_isLex_hilbertFunction_eq
  simpa only [hJI] using hJ.eventually_hilbertFunction_succ_eq_macaulayUpper

/-- **Gotzmann representation.** For a homogeneous ideal in finitely many variables over a field
there is a unique weakly decreasing list `a` of natural numbers such that in all sufficiently
large degrees `d` the Hilbert function of the quotient is the sum of `C(d + aᵢ - i, aᵢ)` over the
list, starting at index zero. The list is empty when the Hilbert function is eventually zero. -/
theorem IsHomogeneous.existsUnique_gotzmannRepresentation
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) :
    ∃! a : List ℕ, a.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop, I.hilbertFunction d = a.gotzmannSum d :=
  TauCeti.existsUnique_gotzmannRepresentation_iff.mpr
    hI.eventually_hilbertFunction_succ_eq_macaulayUpper

omit [Finite σ] in
/-- The Hilbert function of the ideal of a nonzero form of degree `e` in `a + 2` variables is
eventually the Gotzmann sum of the list with `e` entries `a`. -/
theorem _root_.MvPolynomial.IsHomogeneous.eventually_hilbertFunction_span_singleton_eq_gotzmannSum
    [Fintype σ] {a e : ℕ} (hσ : Fintype.card σ = a + 2) {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous e) (hf0 : f ≠ 0) :
    ∀ᶠ d in atTop, (span {f}).hilbertFunction d = (List.replicate e a).gotzmannSum d := by
  filter_upwards [eventually_ge_atTop e] with d hd
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h := hf.hilbertFunction_span_singleton_add hf0 s
  rw [hσ, ← List.gotzmannSum_replicate_add] at h
  exact Nat.add_right_cancel h

omit [Finite σ] in
/-- The Gotzmann representation of the ideal of a nonzero form of degree `e` in `a + 2` variables
is the list with `e` entries `a`. -/
theorem
    _root_.MvPolynomial.IsHomogeneous.eventually_hilbertFunction_span_singleton_eq_gotzmannSum_iff
    [Fintype σ] {a e : ℕ} (hσ : Fintype.card σ = a + 2) {f : MvPolynomial σ k}
    (hf : f.IsHomogeneous e) (hf0 : f ≠ 0) {l : List ℕ} :
    (l.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop, (span {f}).hilbertFunction d = l.gotzmannSum d) ↔
      l = List.replicate e a := by
  have hI : (span {f}).IsHomogeneous (homogeneousSubmodule σ k) :=
    isHomogeneous_span_singleton _ ⟨e, hf⟩
  have hrep := hf.eventually_hilbertFunction_span_singleton_eq_gotzmannSum hσ hf0
  refine ⟨fun h ↦ hI.existsUnique_gotzmannRepresentation.unique h ⟨by simp, hrep⟩, ?_⟩
  rintro rfl
  exact ⟨by simp, hrep⟩

end Ideal
