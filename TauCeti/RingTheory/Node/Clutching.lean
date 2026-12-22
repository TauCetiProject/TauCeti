/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.BranchSequence
public import TauCeti.RingTheory.Pullback

/-!
# The split nodal algebra as a fibre product

The split node's coordinate ring consists of pairs of polynomial functions with equal constant
terms, as follows from the branch sequence. This is the affine algebra for clutching two smooth
branches along their origins.

## References

* [GromovWitten, standard node](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/Clutching/StandardNode.lean).
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.NodeAlgebra

variable (R : Type*) [CommRing R]

/-- Restriction to the two branches identifies the split node with the fibre product of the
two polynomial rings over their augmentations. -/
def branchPullbackEquiv : NodeAlgebra R 0 ≃ₐ[R]
    (aeval (0 : R) : R[X] →ₐ[R] R).pullback (aeval (0 : R)) :=
  AlgEquiv.ofBijective ((branchMap R).codRestrict _ fun z ↦ by
    exact AlgHom.mem_pullback_iff.2 (by simp [← coeff_zero_eq_aeval_zero'])) <| by
    constructor
    · intro z w h
      exact branchMap_injective R (congrArg Subtype.val h)
    · intro p
      have h := AlgHom.pullback_comm_sq_apply _ _ p
      have heq : p.val.1.coeff 0 = p.val.2.coeff 0 := by
        simpa [← coeff_zero_eq_aeval_zero'] using h
      obtain ⟨z, hz⟩ := (mem_range_branchMap_iff R p.val).mpr heq
      exact ⟨z, Subtype.ext hz⟩

/-- The equivalence acts by restriction to the two branches. -/
@[simp]
theorem coe_branchPullbackEquiv_apply (z : NodeAlgebra R 0) :
    (branchPullbackEquiv R z : R[X] × R[X]) = branchMap R z := by
  exact AlgHom.coe_codRestrict _ _ _ z

/-- The inverse equivalence descends the given pair of branch polynomials. -/
@[simp]
theorem branchMap_branchPullbackEquiv_symm_apply
    (p : (aeval (0 : R) : R[X] →ₐ[R] R).pullback (aeval (0 : R))) :
    branchMap R ((branchPullbackEquiv R).symm p) = (p : R[X] × R[X]) := by
  rw [← coe_branchPullbackEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The first projection of the pullback equivalence is restriction to the first branch. -/
@[simp]
theorem pullbackFst_comp_branchPullbackEquiv :
    ((aeval (0 : R) : R[X] →ₐ[R] R).pullbackFst (aeval (0 : R))).comp
      (branchPullbackEquiv R).toAlgHom = (AlgHom.fst R R[X] R[X]).comp (branchMap R) := by
  apply AlgHom.ext
  intro z
  exact congrArg Prod.fst (coe_branchPullbackEquiv_apply R z)

/-- The second projection of the pullback equivalence is restriction to the second branch. -/
@[simp]
theorem pullbackSnd_comp_branchPullbackEquiv :
    ((aeval (0 : R) : R[X] →ₐ[R] R).pullbackSnd (aeval (0 : R))).comp
      (branchPullbackEquiv R).toAlgHom = (AlgHom.snd R R[X] R[X]).comp (branchMap R) := by
  apply AlgHom.ext
  intro z
  exact congrArg Prod.snd (coe_branchPullbackEquiv_apply R z)

end TauCeti.NodeAlgebra
