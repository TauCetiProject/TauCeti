/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.DivisionAlgebra
public import TauCeti.RepresentationTheory.Species.RankTwo.Modulated
public import TauCeti.Algebra.Category.FGModuleCat.Vertex
import TauCeti.Algebra.Algebra.Frobenius.DivisionRing
import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# The rank-two arrow of a division algebra

Let `D` be a finite-dimensional division algebra over a field `k`. A representation of the species
`TauCeti.FieldSpecies.ofDivisionAlgebra k D` is a finite-dimensional `k`-space `V` with a `D`-linear
map `D ⊗ₖ V → W`, or equivalently with a `k`-linear map from `V` to a `D`-space `W`. This file
determines when there are finitely many indecomposable ones: the two duals of the arrow are
isomorphic, its two dimensions are `1` and `dimₖ D`, and so the condition is `dimₖ D ≤ 3`.

The regular modules at the two vertices and the free object are always indecomposable. The fourth
indecomposable is the multiplication `D ⊗ₖ D → D`, which corresponds to the identity map of `D`. For
`dimₖ D = 2`, as for the complex numbers over the reals, there are no others.

## Main definitions

* `TauCeti.FieldSpecies.mulObj`: the representation given by multiplication.
* `TauCeti.FieldSpecies.mulEnd`: its endomorphism ring is `Dᵐᵒᵖ`.

## Main results

* `TauCeti.FieldSpecies.finite_indecomposable_ofDivisionAlgebra_iff`: the condition `dimₖ D ≤ 3`.
* `TauCeti.FieldSpecies.card_indecomposable_ofDivisionAlgebra`: the number of indecomposables.
* `TauCeti.FieldSpecies.nonempty_iso_of_finrank_eq_two`: the four indecomposables for `dimₖ D = 2`.

## References

* V. Dlab and C. M. Ringel, *Indecomposable representations of graphs and algebras*, Memoirs of the
  AMS 173 (1976), condition (i) of a modulation, p. 2, and Theorem (a), pp. 2–3.
* V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, Canad. J. Math. 30
  (1978), §1, p. 1228, for the real subspaces of a complex vector space.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Comma FGModuleCat Limits MulOpposite Module
open scoped CategoryTheory.Comma
open TauCeti.DimensionSequence TauCeti.Species TauCeti.Species.Arrow

universe u

namespace TauCeti.FieldSpecies

variable (k D : Type u) [Field k] [DivisionRing D] [Algebra k D] [Module.Finite k D]

-- The right scalars act on the arrow through the central action of the base field.
private def rightDualEquiv :
    Module.Dual k D ≃+ ((ofDivisionAlgebra k D).arrowAt false true).rightDual.carrier where
  toFun g :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun b x ↦ (g.map_smul b.unop x).trans (mul_comm _ _) }
  invFun g :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun b x ↦ (g.map_smul (op b) x).trans (mul_comm (G := k) _ _) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The left and the right dual of the arrow are isomorphic. A nonzero functional `t` on `D` takes
the `D`-linear form `x ↦ x * d` to the `k`-linear form `x ↦ t (d * x)`. -/
theorem nonempty_leftDual_iso_rightDual_ofDivisionAlgebra :
    Nonempty (((ofDivisionAlgebra k D).arrowAt false true).leftDual.Iso
      ((ofDivisionAlgebra k D).arrowAt false true).rightDual) := by
  obtain ⟨t, ht⟩ := exists_ne (0 : Module.Dual k D)
  have hf := t.isFrobeniusFunctional_iff_ne_zero.mpr ht
  let e : ((ofDivisionAlgebra k D).arrowAt false true).leftDual.carrier ≃+
      ((ofDivisionAlgebra k D).arrowAt false true).rightDual.carrier :=
    ((LinearMap.ringLmapEquivSelf D ℕ D).toAddEquiv.trans hf.toDualEquiv.toAddEquiv).trans
      (rightDualEquiv k D)
  have he (φ : D →ₗ[D] D) (x : D) : e φ x = t (φ 1 * x) := by
    -- The first map of `e` evaluates `φ` at one.
    change rightDualEquiv k D (hf.toDualEquiv (φ 1)) x = _
    exact hf.toDualEquiv_apply_apply (φ 1) x
  exact ⟨{
    left := .refl _
    right := .refl _
    map := e
    map_left := fun (b : k) (φ : D →ₗ[D] D) ↦ LinearMap.ext fun (x : D) ↦ by
      have h : t (φ (b • (1 : D)) * x) = b * t (φ 1 * x) := by
        rw [LinearMap.map_smul_of_tower, smul_mul_assoc, map_smul, smul_eq_mul]
      let := TrivSqZeroExt.moduleMulOpposite k D
      let := TrivSqZeroExt.isCentralScalar_moduleMulOpposite k D
      have hs := OppositeDual.homModule_smul_apply k D D D b φ (1 : D)
      exact (he _ x).trans ((congrArg (fun y ↦ t (y * x)) hs).trans
        (h.trans (congrArg (b * ·) (he φ x).symm)))
    map_right := fun (d : D) (φ : D →ₗ[D] D) ↦ LinearMap.ext fun (x : D) ↦ by
      have h : t (φ 1 * d * x) = e φ (d * x) := by rw [he, mul_assoc]
      exact (he _ x).trans (h.trans
        (((ofDivisionAlgebra k D).arrowAt false true).rightDual_op_smul_apply d (e φ) x).symm) }⟩

/-- **Finite type for the arrow of a division algebra.** There are finitely many indecomposable
representations exactly when the algebra has dimension at most three. -/
theorem finite_indecomposable_ofDivisionAlgebra_iff :
    Finite (((ofDivisionAlgebra k D).arrowAt false true).IndecomposableClasses
      ((finiteLeft_def _).mpr ((ofDivisionAlgebra k D).finiteLeft false true))) ↔
        finrank k D ≤ 3 := by
  obtain ⟨e⟩ := nonempty_leftDual_iso_rightDual_ofDivisionAlgebra k D
  rw [finite_indecomposable_iff_mul_le_three _ (rightDualPeriodTwo
      ((finiteLeft_def _).mpr ((ofDivisionAlgebra k D).finiteLeft false true)) e),
    finrank_left_ofDivisionAlgebra, finrank_right_ofDivisionAlgebra, one_mul]
  exact and_iff_right ((finiteRight_def _).mpr ((ofDivisionAlgebra k D).finiteRight false true))

/-- If the algebra has dimension one, two or three, then the number of indecomposable
representations is three, four or six respectively. -/
theorem card_indecomposable_ofDivisionAlgebra (h : finrank k D ≤ 3) :
    Nat.card (((ofDivisionAlgebra k D).arrowAt false true).IndecomposableClasses
      ((finiteLeft_def _).mpr ((ofDivisionAlgebra k D).finiteLeft false true))) =
        coxeterOrder (finrank k D : ℕ) := by
  obtain ⟨e⟩ := nonempty_leftDual_iso_rightDual_ofDivisionAlgebra k D
  rw [card_indecomposable_eq_coxeterOrder _ (rightDualPeriodTwo
      ((finiteLeft_def _).mpr ((ofDivisionAlgebra k D).finiteLeft false true)) e)
      ((finite_indecomposable_ofDivisionAlgebra_iff k D).mpr h),
    finrank_left_ofDivisionAlgebra, finrank_right_ofDivisionAlgebra, one_mul]

attribute [local instance 100] BalancedTensorProduct.leftModule

/-- Multiplication `D ⊗ₖ D → D`, as a structure map from the `k`-space `D` to the regular left
`D`-module. -/
def mulHom : ((ofDivisionAlgebra k D).tensor false true).obj (FGModuleCat.of k D) ⟶
    FGModuleCat.of D D :=
  letI := TrivSqZeroExt.moduleMulOpposite k D
  letI := TrivSqZeroExt.isCentralScalar_moduleMulOpposite k D
  ConcreteCategory.ofHom (C := FGModuleCat D)
    ({  toFun := BalancedTensorProduct.liftAddHom AddMonoidHom.mul fun b m n ↦ by simp
        map_add' := map_add _
        map_smul' := fun d z ↦ by
          induction z using BalancedTensorProduct.induction_on with
          | ht m n => simp [mul_assoc]
          | ha x y hx hy => simp only [smul_add, map_add, hx, hy] } :
      BalancedTensorProduct ℤ k D D →ₗ[D] D)

/-- The structure map multiplies the two factors of a pure tensor. -/
@[simp]
theorem mulHom_tmul (a x : D) :
    letI := TrivSqZeroExt.moduleMulOpposite k D
    (mulHom k D).hom.hom
      (BalancedTensorProduct.tmul ℤ k a x : BalancedTensorProduct ℤ k D D) = a * x := by
  let := TrivSqZeroExt.moduleMulOpposite k D
  let := TrivSqZeroExt.isCentralScalar_moduleMulOpposite k D
  exact BalancedTensorProduct.liftAddHom_tmul _ _ a x

-- The vertex spaces have to compute, so that morphisms can be applied to elements of `D`.
/-- The representation of the species given by the multiplication of `D`. In terms of subspaces it
is the whole space `D`, as a `k`-subspace of the one-dimensional `D`-space `D`. -/
@[expose, implicit_reducible]
def mulObj : Comma ((ofDivisionAlgebra k D).tensor false true) (𝟭 _) :=
  ⟨FGModuleCat.of k D, FGModuleCat.of D D, mulHom k D⟩

/-- The multiplication object has dimension `dimₖ D` at the source and one at the target. -/
@[simp]
theorem dimensionVector_mulObj : (mulObj k D).dimensionVector = ((finrank k D : ℤ), 1) := by
  rw [Prod.ext_iff, dimensionVector_fst, dimensionVector_snd]
  exact ⟨rfl, congrArg Nat.cast (finrank_self D)⟩

variable {k D} in
-- A map of source spaces is determined by its composite with multiplication.
private theorem map_comp_mulHom_apply (f : FGModuleCat.of k D ⟶ FGModuleCat.of k D) (a x : D) :
    letI := TrivSqZeroExt.moduleMulOpposite k D
    (((ofDivisionAlgebra k D).tensor false true).map f ≫ mulHom k D).hom.hom
      (BalancedTensorProduct.tmul ℤ k a x : BalancedTensorProduct ℤ k D D) = a * f.hom.hom x :=
  (congrArg (mulHom k D).hom.hom (tensorFunctor_map_tmul _ _ f a x)).trans
    (mulHom_tmul k D a (f.hom.hom x))

variable {k D} in
/-- An endomorphism of the multiplication object is the same map on both spaces. -/
theorem mulObj_left_apply (f : mulObj k D ⟶ mulObj k D) (x : D) :
    f.left.hom.hom x = f.right.hom.hom x := by
  -- Name the two maps on `D`, which is the underlying type of both vertex spaces.
  let l : D → D := f.left.hom.hom
  let r : D → D := f.right.hom.hom
  change l x = r x
  let := TrivSqZeroExt.moduleMulOpposite k D
  have h := congrArg (fun g ↦ g.hom.hom
    (BalancedTensorProduct.tmul ℤ k (1 : D) x : BalancedTensorProduct ℤ k D D)) f.w
  refine (one_mul (l x)).symm.trans ((map_comp_mulHom_apply f.left 1 x).symm.trans (h.trans ?_))
  exact congrArg r ((mulHom_tmul k D 1 x).trans (one_mul x))

/-- The multiplication object is indecomposable. -/
theorem indecomposable_mulObj : Indecomposable (mulObj k D) := by
  refine indecomposable_of_map_comp_injective (mulHom k D) fun f g h ↦
    FGModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  let := TrivSqZeroExt.moduleMulOpposite k D
  have h' := congrArg (fun g ↦ g.hom.hom
    (BalancedTensorProduct.tmul ℤ k (1 : D) x : BalancedTensorProduct ℤ k D D)) h
  exact (one_mul (M := D) _).symm.trans ((map_comp_mulHom_apply f 1 x).symm.trans (h'.trans
    ((map_comp_mulHom_apply g 1 x).trans (one_mul (M := D) _))))

private theorem mulObj_snd_map_bijective :
    Function.Bijective ((Comma.snd _ _).map :
      (mulObj k D ⟶ mulObj k D) → ((Comma.snd _ _).obj _ ⟶ (Comma.snd _ _).obj _)) := by
  refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
  · have hr : f.right = g.right := h
    refine Comma.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun (x : D) ↦ ?_)) hr
    exact (mulObj_left_apply f x).trans ((congrArg (fun r ↦ r.hom.hom x) hr).trans
      (mulObj_left_apply g x).symm)
  · let r : D →ₗ[D] D := g.hom.hom
    let l : FGModuleCat.of k D ⟶ FGModuleCat.of k D := FGModuleCat.ofHom (r.restrictScalars k)
    refine ⟨⟨l, g, FGModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)⟩, rfl⟩
    let := TrivSqZeroExt.moduleMulOpposite k D
    induction z using BalancedTensorProduct.induction_on with
    | ht a x =>
      exact (map_comp_mulHom_apply l a x).trans ((r.map_smul a x).symm.trans
        (congrArg r (mulHom_tmul k D a x).symm))
    | ha x y hx hy => simp only [map_add, hx, hy]

/-- Right multiplications of `D`, acting on both spaces, are the endomorphisms of the
multiplication object. -/
def mulEnd : Dᵐᵒᵖ ≃+* End (mulObj k D) :=
  (regularEnd D).trans ((Comma.snd _ _).mapEndRingEquivOfBijective (mulObj k D)
    (mulObj_snd_map_bijective k D)).symm

/-- On the target space the endomorphism is right multiplication. -/
@[simp]
theorem mulEnd_right (b : Dᵐᵒᵖ) : (mulEnd k D b).asHom.right = (regularEnd D b).asHom := by
  rw [mulEnd, RingEquiv.trans_apply, ← snd_map]
  exact Functor.map_mapEndRingEquivOfBijective_symm_apply_asHom _ _ _ _

/-- On the source space the endomorphism is again a right multiplication. -/
@[simp]
theorem mulEnd_left_apply (b : Dᵐᵒᵖ) (x : D) :
    (mulEnd k D b).asHom.left.hom.hom x = x * b.unop := by
  rw [mulObj_left_apply, mulEnd_right]
  exact regularEnd_apply b x

/-- An endomorphism is right multiplication by its value at one. -/
@[simp]
theorem mulEnd_symm_apply (f : End (mulObj k D)) :
    (mulEnd k D).symm f = op (f.asHom.right.hom.hom (1 : D)) := by
  rw [mulEnd, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, regularEnd_symm_apply,
    Functor.mapEndRingEquivOfBijective_apply_asHom, snd_map]

/-- **The quadratic case.** If `D` has dimension two over `k`, then every indecomposable
representation is one of the two simple ones, the free one and the one given by multiplication.
Their dimension vectors are `(1, 0)`, `(0, 1)`, `(1, 1)` and `(2, 1)`, so the list has no
repetition. -/
theorem nonempty_iso_of_finrank_eq_two (h : finrank k D = 2)
    {X : Comma ((ofDivisionAlgebra k D).tensor false true) (𝟭 _)} (hX : Indecomposable X) :
    Nonempty (X ≅ regularAtSource _) ∨ Nonempty (X ≅ atSink _ (FGModuleCat.of D D)) ∨
      Nonempty (X ≅ freeObj _) ∨ Nonempty (X ≅ mulObj k D) := by
  obtain ⟨e⟩ := nonempty_leftDual_iso_rightDual_ofDivisionAlgebra k D
  have hl := ((ofDivisionAlgebra k D).arrowAt false true).finiteLeft_def.mpr
    ((ofDivisionAlgebra k D).finiteLeft false true)
  have hr := ((ofDivisionAlgebra k D).arrowAt false true).finiteRight_def.mpr
    ((ofDivisionAlgebra k D).finiteRight false true)
  have c : ((ofDivisionAlgebra k D).arrowAt false true).op.IsRankTwoCertificate [1, 2, 1, 2] := by
    rw [isRankTwoCertificate_op_iff_of_iso (rightDualPeriodTwo hl e),
      finrank_left_ofDivisionAlgebra, finrank_right_ofDivisionAlgebra, h, one_mul,
      Nat.cast_ofNat, coxeterOrder_two]
    exact ⟨⟨hl, hr⟩, by decide, rfl⟩
  have hs := c.isReflectionSequence
  have hv := hs.dimensionVector_mem_branchSystem c.isDimensionSequence hX
  have hb : branchSystem [1, 2, 1, 2] = {(1, 0), (0, 1), (1, 1), (2, 1)} := by decide
  rw [hb] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  refine hv.imp (fun hv ↦ ?_) (Or.imp (fun hv ↦ ?_) (Or.imp (fun hv ↦ ?_) fun hv ↦ ?_))
  · exact (hs.nonempty_iso_iff c.isDimensionSequence hX (indecomposable_regularAtSource _)).mpr
      (hv.trans (dimensionVector_regularAtSource _).symm)
  · exact (hs.nonempty_iso_iff c.isDimensionSequence hX indecomposable_atSink).mpr
      (hv.trans dimensionVector_atSink.symm)
  · refine (hs.nonempty_iso_iff c.isDimensionSequence hX (indecomposable_freeObj _)).mpr
      (hv.trans ((dimensionVector_freeObj _).trans ?_).symm)
    rw [finrank_tensorFunctor_obj, finrank_left_ofDivisionAlgebra, one_mul, finrank_self]
    rfl
  · refine (hs.nonempty_iso_iff c.isDimensionSequence hX (indecomposable_mulObj k D)).mpr
      (hv.trans ((dimensionVector_mulObj k D).trans ?_).symm)
    rw [h, Nat.cast_ofNat]

end TauCeti.FieldSpecies
