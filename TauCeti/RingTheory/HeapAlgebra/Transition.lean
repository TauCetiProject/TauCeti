/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HeapAlgebra.BaseChange
public import TauCeti.RingTheory.HeapAlgebra.Pointed
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Changing the origin over a cover of an affine heap

An `S`-point `e` of an affine heap with coordinate algebra `A` is an origin after scalar
extension to `S`. For example take `S = A` and the identity algebra map. The group on the
extended algebra then has the expected points over every `S`-algebra, by
`AlgHom.pointedPointsEquiv`.

The change of origin agrees with the pointed heap isomorphism and commutes with
arbitrary maps of the base algebras. Thus the transition defined by the two inclusions
into `A ⊗ A` pulls back to the corresponding transition for each pair of inclusions into
the triple tensor product, where `AlgHom.changeOrigin_trans` applies.

## References

* A. Huber and S. Müller-Stach, *On the relation between Nori motives and Kontsevich
  periods*, Appendix A, Proposition A.6.
-/

public section

namespace AlgHom

open TauCeti TauCeti.HeapAlgebra

open Algebra.TensorProduct WithConv Heap Heap.PointedGroup
open scoped TensorProduct

variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [CommSemiring A] [Algebra R A] [HeapAlgebra R A] (e f : A →ₐ[R] S)

section Points

variable (B : Type*) [CommSemiring B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]

/-- The points of the group obtained by using `e` as origin after extending scalars
are the pointed group of the original heap, with origin the image of `e`. -/
noncomputable def pointedPointsEquiv :
    letI := pointedHopfAlgebra (AlgHom.liftEquiv R S A S e)
    WithConv (S ⊗[R] A →ₐ[S] B) ≃*
      PointedGroup (toConv ((IsScalarTower.toAlgHom R S B).comp e)) :=
  letI := pointedHopfAlgebra (AlgHom.liftEquiv R S A S e)
  { (WithConv.congr (AlgHom.liftEquiv R S A B)).symm.trans (PointedGroup.equiv _).symm with
    map_mul' := by
      intro x y
      apply PointedGroup.ext
      simp only [symm_congr, Equiv.trans_toFun, Equiv.toFun_as_coe, WithConv.congr_apply,
        equiv_symm_apply, ofPointedGroup_toPointedGroup, ofPointedGroup_mul,
        pointedHopfAlgebra_mul, liftEquiv_symm_heap, toConv_ofConv]
      congr 3
      ext a
      simp }

variable {B}

/-- The forward map is restriction to the original coordinates. -/
@[simp]
theorem ofPointedGroup_pointedPointsEquiv (x : WithConv (S ⊗[R] A →ₐ[S] B)) :
    (pointedPointsEquiv e B x).ofPointedGroup =
      toConv ((AlgHom.liftEquiv R S A B).symm x.ofConv) := by
  simp [pointedPointsEquiv]

/-- The inverse extends the point by the given scalar action. -/
@[simp]
theorem pointedPointsEquiv_symm_apply_ofConv
    (x : PointedGroup (toConv ((IsScalarTower.toAlgHom R S B).comp e))) :
    letI := pointedHopfAlgebra (AlgHom.liftEquiv R S A S e)
    ((pointedPointsEquiv e B).symm x).ofConv =
      AlgHom.liftEquiv R S A B x.ofPointedGroup.ofConv := by
  simp [pointedPointsEquiv]

/-- The transition on coordinates induces the pointed group isomorphism on points. -/
theorem pointedPointsEquiv_comp_changeOrigin (x : WithConv (S ⊗[R] A →ₐ[S] B)) :
    pointedPointsEquiv f B (toConv (x.ofConv.comp
      (changeOrigin (AlgHom.liftEquiv R S A S e) (AlgHom.liftEquiv R S A S f)).toAlgHom)) =
    pointedGroupEquiv (toConv ((IsScalarTower.toAlgHom R S B).comp e))
      (toConv ((IsScalarTower.toAlgHom R S B).comp f)) (pointedPointsEquiv e B x) := by
  apply PointedGroup.ext
  simp only [ofPointedGroup_pointedPointsEquiv, ofPointedGroup_pointedGroupEquiv,
    comp_changeOrigin, liftEquiv_symm_heap, toConv_ofConv]
  congr 3 <;> ext a <;> simp

end Points

/-- In coordinates over `S`, apply the original ternary operation to the universal
point and the two given origins, then extend by `S`-linearity. -/
theorem changeOrigin_liftEquiv_toAlgHom :
    (changeOrigin (AlgHom.liftEquiv R S A S e) (AlgHom.liftEquiv R S A S f)).toAlgHom =
      AlgHom.liftEquiv R S A (S ⊗[R] A)
        (heap (toConv includeRight) (toConv (includeLeft.comp e))
          (toConv (includeLeft.comp f))).ofConv := by
  have hi : (AlgHom.liftEquiv R S A (S ⊗[R] A)).symm (.id S _) = includeRight := by
    ext a
    simp
  apply (AlgHom.liftEquiv R S A (S ⊗[R] A)).symm.injective
  simp only [changeOrigin_toAlgHom, liftEquiv_symm_heap, hi,
    Equiv.symm_apply_apply]
  congr 3 <;> ext a <;> simp

/-- Pulling a transition back along a map of base algebras transports both origins.
In particular this describes all three pullbacks from a double to a triple overlap. -/
theorem changeOrigin_liftEquiv_rTensor {T : Type*} [CommSemiring T] [Algebra R T]
    (φ : S →ₐ[R] T) (x : S ⊗[R] A) :
    changeOrigin (AlgHom.liftEquiv R T A T (φ.comp e)) (AlgHom.liftEquiv R T A T (φ.comp f))
        (rTensor A φ x) =
      rTensor A φ (changeOrigin (AlgHom.liftEquiv R S A S e) (AlgHom.liftEquiv R S A S f) x) := by
  have h (s : S) : rTensor A φ (algebraMap S (S ⊗[R] A) s) =
      algebraMap T (T ⊗[R] A) (φ s) := by simp [rTensor]
  have hn := AlgHom.liftEquiv_rTensor_apply
    (heap (toConv (includeRight : A →ₐ[R] S ⊗[R] A)) (toConv (includeLeft.comp e))
      (toConv (includeLeft.comp f))).ofConv φ (rTensor A φ) h x
  simp only [← AlgEquiv.toAlgHom_apply, changeOrigin_liftEquiv_toAlgHom]
  simpa [rTensor, ← AlgHom.comp_assoc] using hn

end AlgHom
