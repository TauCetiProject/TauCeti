/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Group
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
import TauCeti.RepresentationTheory.Invariants

/-!
# The first cohomology of an extension of the tame group

Let `P` be a normal subgroup of a group `W` such that `W ⧸ P` is the tame group, with the generators
`F` and `τ` and the relation `F * τ * F⁻¹ = τ ^ q`. The main example is a discretization of the Weil
group of a local field modulo an open subgroup of the wild inertia. There `P` is the finite image of
the wild inertia.

Let `A` be a finite-dimensional representation of `W` over a field in which the order of `P` is not
zero. Then inflation from `W ⧸ P` is an isomorphism `H¹(W ⧸ P, A^P) ≅ H¹(W, A)`, so the tame complex
of `A^P` computes the dimension of `H¹(W, A)`.

## Main results

* `TauCeti.TameCohomology.finrank_H1_of_quotient`: the dimension of `H¹(W, A)`.
* `TauCeti.TameCohomology.finrank_H1_eq_finrank_invariants_of_quotient`: it is the dimension of the
  invariants if `q` is not an eigenvalue of `F` on `A^P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.2.
-/

public section

universe u

open CategoryTheory TauCeti.GraphOfGroups Module groupCohomology

namespace TauCeti.TameCohomology

variable {k W : Type u} [Field k] [Group W] {q : ℕ} (P : Subgroup W) [P.Normal]
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* W ⧸ P) (A : Rep.{u} k W)

/-- `H¹(W, A)` has the dimension of `H¹(W ⧸ P, A^P)` if the order of `P` is not zero in `k`. The
quotient can be any group. -/
private theorem finrank_H1_quotientToInvariants (hP : (Nat.card P : k) ≠ 0) :
    finrank k (H1 (A.quotientToInvariants P)) = finrank k (H1 A) :=
  have := TauCeti.groupCohomology.isIso_HInfRes_f_of_bijective_nsmul (S := P) A (by
    simpa only [Nat.cast_smul_eq_nsmul] using MulAction.bijective₀ (α := A) hP) 0
  (asIso (HInfRes A P 1).f).toLinearEquiv.finrank_eq

/-- **The dimension of `H¹` of an extension of the tame group.** It is the sum of the dimension of
the invariants and of the dimension of the cokernel of the second differential of the tame complex
of `A^P`. -/
theorem finrank_H1_of_quotient [FiniteDimensional k A] (hP : (Nat.card P : k) ≠ 0) :
    finrank k (H1 A) = finrank k A.ρ.invariants +
      finrank k (A.quotientToInvariants P ⧸ LinearMap.range
        (d₁ q ((A.quotientToInvariants P).ρ (e (.of true)))
          ((A.quotientToInvariants P).ρ (e (.of false))))) := by
  have : FiniteDimensional k (A.quotientToInvariants P) :=
    inferInstanceAs (FiniteDimensional k (Representation.invariants (A.ρ.comp P.subtype)))
  rw [← finrank_H1_quotientToInvariants P A hP, finrank_H1 e,
    ← (A.ρ.quotientToInvariantsInvariantsEquiv P).finrank_eq]

/-- Let `F : W` be a lift of the Frobenius generator. If `q` is not an eigenvalue of `F` on `A^P`,
then `H¹(W, A)` has the dimension of the invariants. -/
theorem finrank_H1_eq_finrank_invariants_of_quotient [FiniteDimensional k A]
    (hP : (Nat.card P : k) ≠ 0) {F : W} (hF : F = e (.of true))
    (h : ∀ a, (∀ p ∈ P, A.ρ p a = a) → A.ρ F a = (q : k) • a → a = 0) :
    finrank k (H1 A) = finrank k A.ρ.invariants := by
  have : FiniteDimensional k (A.quotientToInvariants P) :=
    inferInstanceAs (FiniteDimensional k (Representation.invariants (A.ρ.comp P.subtype)))
  rw [← finrank_H1_quotientToInvariants P A hP, finrank_H1_eq_finrank_invariants e,
    ← (A.ρ.quotientToInvariantsInvariantsEquiv P).finrank_eq]
  · rw [← hF]
    exact fun a ha ↦ Subtype.ext (h a (fun p hp ↦ a.property ⟨p, hp⟩) (congrArg Subtype.val ha))

end TauCeti.TameCohomology
