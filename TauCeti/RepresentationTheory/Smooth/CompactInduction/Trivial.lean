/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.AlgebraicInduction

/-!
# Compact induction of the trivial representation

Let `U` be an open subgroup of a topological group `G` and `A` a commutative ring. The compact
induction `c-Ind_U^G A` of the trivial representation of `U` consists of the functions on `U \ G`
with finite support. This file identifies it with the permutation representation `A[G ⧸ U]`: the
characteristic function of `U` corresponds to the coset `U`, and its translate by `g` to `g U`.

## Main definitions

* `Representation.compactInductionTrivialEquiv U e`: the equivalence of representations, for the
  trivial representation on any module `W` with `e : W ≃ₗ[A] A`.
* `TauCeti.SmoothRep.cIndTrivialIso A U`: the isomorphism `c-Ind_U^G A ≅ A[G ⧸ U]` of smooth
  representations.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5.
-/

public section

namespace Representation

variable {A G W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup W] [Module A W] (U : OpenSubgroup G) (e : W ≃ₗ[A] A)

/-- **Compact induction of the trivial representation is a permutation representation.** For an
open subgroup `U` of `G` and a module `W` with `e : W ≃ₗ[A] A`, the compact induction of the trivial
representation of `U` on `W` is equivalent to `A[G ⧸ U]`. -/
noncomputable def compactInductionTrivialEquiv :
    (trivial A (U : Subgroup G) W).compactInduction.toRepresentation.Equiv
      (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
  (compactInductionEquivInd U.isOpen).trans
    (((Equiv.trivialCongr (U : Subgroup G) e).ind (U : Subgroup G).subtype).trans
      (TauCeti.indTrivialEquiv A (U : Subgroup G)))

/-- The equivalence `c-Ind_U^G A ≃ A[G ⧸ U]` sends the function supported on `U` with value `w` to
`e w` times the coset `U`. -/
@[simp]
theorem compactInductionTrivialEquiv_compactInductionUnit (w : W) :
    compactInductionTrivialEquiv U e (compactInductionUnit U.isOpen w) =
      MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (e w) := by
  rw [compactInductionTrivialEquiv, Equiv.trans_apply, Equiv.trans_apply,
    coe_compactInductionEquivInd, compactInductionToInd_compactInductionUnit, Equiv.ind_mk,
    Equiv.trivialCongr_apply, TauCeti.indTrivialEquiv_apply_mk, inv_one]

/-- The inverse of `c-Ind_U^G A ≃ A[G ⧸ U]` sends `r` times the coset `g U` to the translate by `g`
of the function supported on `U` with value `e⁻¹ r`. -/
@[simp]
theorem compactInductionTrivialEquiv_symm_apply_single (g : G) (r : A) :
    (compactInductionTrivialEquiv U e).symm
        (MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) r) =
      (trivial A (U : Subgroup G) W).compactInduction.toRepresentation g
        (compactInductionUnit U.isOpen (e.symm r)) := by
  have h : compactInductionTrivialEquiv U e
      ((trivial A (U : Subgroup G) W).compactInduction.toRepresentation g
        (compactInductionUnit U.isOpen (e.symm r))) =
      MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) r := by
    rw [← Equiv.coe_toIntertwiningMap, IntertwiningMap.isIntertwining,
      Equiv.coe_toIntertwiningMap, compactInductionTrivialEquiv_compactInductionUnit,
      e.apply_symm_apply, ofMulAction_single, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  rw [← h, Equiv.symm_apply_apply]

end Representation

namespace TauCeti.SmoothRep

open CategoryTheory _root_.Representation

universe u v

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (U : OpenSubgroup G)

/-- **The isomorphism `c-Ind_U^G A ≅ A[G ⧸ U]` of smooth representations**, for an open subgroup `U`
of `G`. The copy `ULift A` of `A` places the module in the universe of the smooth representations
of `G`. -/
noncomputable def cIndTrivialIso :
    (cIndFunctor.{u, v, max u v} A (U : Subgroup G)).obj
        (SmoothRep.of (trivial A (U : Subgroup G) (ULift.{v} A))) ≅
      SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
  let E : (trivial A (U : Subgroup G) (ULift.{v} A)).compactInduction.toRepresentation.Equiv
      (ofMulAction A G (G ⧸ (U : Subgroup G))) := compactInductionTrivialEquiv U ULift.moduleEquiv
  mkIso E.toLinearEquiv E.isIntertwining'

/-- The isomorphism `c-Ind_U^G A ≅ A[G ⧸ U]` sends the function supported on `U` with value `a` to
`a` times the coset `U`. -/
@[simp]
theorem cIndTrivialIso_hom_compactInductionUnit (a : ULift.{v} A) :
    (dsimp% only ((cIndTrivialIso A U).hom.hom.hom
        (compactInductionUnit (τ := trivial A (U : Subgroup G) (ULift.{v} A)) U.isOpen a))) =
      MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) a.down := by
  unfold cIndTrivialIso
  refine (mkIso_hom_hom_hom_apply _ _ _).trans ?_
  rw [Equiv.toLinearEquiv_apply, Equiv.coe_toIntertwiningMap]
  exact compactInductionTrivialEquiv_compactInductionUnit (W := ULift.{v} A) U ULift.moduleEquiv a

/-- The inverse of `c-Ind_U^G A ≅ A[G ⧸ U]` sends `r` times the coset `g U` to the translate by `g`
of the function supported on `U` with value `r`. -/
@[simp]
theorem cIndTrivialIso_inv_single (g : G) (r : A) :
    (dsimp% only ((cIndTrivialIso A U).inv.hom.hom
        (MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) r))) =
      (trivial A (U : Subgroup G) (ULift.{v} A)).compactInduction.toRepresentation g
        (compactInductionUnit (τ := trivial A (U : Subgroup G) (ULift.{v} A)) U.isOpen
          (ULift.up r)) := by
  unfold cIndTrivialIso
  refine (mkIso_inv_hom_hom_apply _ _ _).trans ?_
  rw [Equiv.coe_symm]
  exact compactInductionTrivialEquiv_symm_apply_single (W := ULift.{v} A) U ULift.moduleEquiv g r

end TauCeti.SmoothRep
