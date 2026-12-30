/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.Topology.LocallyConstant.Comap

/-!
# Locally constant functions on a connected space

On a connected topological space `X`, every locally constant function `X → Y` is constant, and
since `X` is nonempty the constant value is uniquely determined. Thus `LocallyConstant.const X`
is a bijection `Y ≃ LocallyConstant X Y`, and upgrades to multiplicative, additive, and ring
equivalences whenever `Y` carries the corresponding algebraic structure.

## Main definitions

* `LocallyConstant.constEquiv`: `Y ≃ LocallyConstant X Y` on a connected space `X`.
* `LocallyConstant.constMulEquiv` and `LocallyConstant.constAddEquiv`: the multiplicative and
  additive equivalences.
* `LocallyConstant.constLinearEquiv`: `Y ≃ₗ[R] LocallyConstant X Y` for an `R`-module `Y`.
* `LocallyConstant.constRingEquiv`: `Y ≃+* LocallyConstant X Y` for a type `Y` with addition
  and multiplication.

## Main results

* `LocallyConstant.comap_bijective_of_connectedSpace`: pulling back along a continuous map between
  connected spaces is a bijection on locally constant functions.
* `LocallyConstant.const_surjective_iff`: all locally constant functions to a type with at least two
  elements are constant exactly when the space is preconnected.
* `LocallyConstant.connectedSpace_iff_of_comap_bijective`: bijective pullback with nontrivial
  coefficients preserves and reflects connectedness.
-/

public section

namespace LocallyConstant

variable (X Y : Type*) [TopologicalSpace X] [ConnectedSpace X]

/-- On a connected space, every locally constant function is constant, giving an equivalence
between `Y` and `LocallyConstant X Y`. -/
noncomputable def constEquiv : Y ≃ LocallyConstant X Y where
  toFun := const X
  invFun f := f (Classical.arbitrary X)
  left_inv _ := rfl
  right_inv f := (f.eq_const (Classical.arbitrary X)).symm

@[simp]
theorem constEquiv_apply (y : Y) : constEquiv X Y y = const X y :=
  (rfl)

theorem constEquiv_symm_apply (f : LocallyConstant X Y) (x : X) :
    (constEquiv X Y).symm f = f x :=
  f.apply_eq_of_preconnectedSpace _ x

/-- On a connected space, constant functions identify `Y` multiplicatively with
`LocallyConstant X Y`. -/
@[to_additive
/-- On a connected space, constant functions identify `Y` additively with
`LocallyConstant X Y`. -/]
noncomputable def constMulEquiv [Mul Y] : Y ≃* LocallyConstant X Y where
  toEquiv := constEquiv X Y
  map_mul' _ _ := rfl

@[to_additive (attr := simp)]
theorem constMulEquiv_apply [Mul Y] (y : Y) : constMulEquiv X Y y = const X y :=
  (rfl)

@[to_additive]
theorem constMulEquiv_symm_apply [Mul Y] (f : LocallyConstant X Y) (x : X) :
    (constMulEquiv X Y).symm f = f x :=
  constEquiv_symm_apply X Y f x

/-- On a connected space, constant functions identify an `R`-module `Y` linearly with
`LocallyConstant X Y`. -/
noncomputable def constLinearEquiv (R : Type*) [Semiring R] [AddCommMonoid Y] [Module R Y] :
    Y ≃ₗ[R] LocallyConstant X Y where
  toAddEquiv := constAddEquiv X Y
  map_smul' _ _ := rfl

@[simp]
theorem constLinearEquiv_apply (R : Type*) [Semiring R] [AddCommMonoid Y] [Module R Y] (y : Y) :
    constLinearEquiv X Y R y = const X y :=
  (rfl)

theorem constLinearEquiv_symm_apply (R : Type*) [Semiring R] [AddCommMonoid Y] [Module R Y]
    (f : LocallyConstant X Y) (x : X) : (constLinearEquiv X Y R).symm f = f x :=
  constEquiv_symm_apply X Y f x

/-- On a connected space, constant functions give a ring equivalence `Y ≃+* LocallyConstant X Y`. -/
noncomputable def constRingEquiv [Add Y] [Mul Y] : Y ≃+* LocallyConstant X Y where
  toEquiv := constEquiv X Y
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem constRingEquiv_apply [Add Y] [Mul Y] (y : Y) :
    constRingEquiv X Y y = const X y :=
  (rfl)

theorem constRingEquiv_symm_apply [Add Y] [Mul Y] (f : LocallyConstant X Y) (x : X) :
    (constRingEquiv X Y).symm f = f x :=
  constEquiv_symm_apply X Y f x

@[simp]
theorem constRingEquiv_toRingHom [NonAssocSemiring Y] :
    (constRingEquiv X Y : Y →+* LocallyConstant X Y) = constRingHom :=
  RingHom.ext fun _ ↦ (rfl)

variable {X Y} in
/-- Pulling back along a continuous map between connected spaces is a bijection on locally
constant functions: on both sides they are the constant functions. -/
theorem comap_bijective_of_connectedSpace {Z : Type*} [TopologicalSpace Z] [ConnectedSpace Z]
    (f : C(Z, X)) : Function.Bijective (comap f : LocallyConstant X Y → LocallyConstant Z Y) := by
  -- Pulling back a constant function gives the constant function with the same value.
  have h : comap f ∘ constEquiv X Y = constEquiv Z Y := rfl
  exact (Function.Bijective.of_comp_iff _ (constEquiv X Y).bijective).1
    (h ▸ (constEquiv Z Y).bijective)

end LocallyConstant

/-- If pullback along `φ` is bijective on locally constant functions with values in a
nontrivial type, the source is connected if and only if the target is connected. -/
theorem LocallyConstant.connectedSpace_iff_of_comap_bijective
    {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial α] (φ : C(Y, X))
    (h : Function.Bijective (LocallyConstant.comap (Z := α) φ)) :
    ConnectedSpace Y ↔ ConnectedSpace X :=
  TopologicalSpace.Clopens.connectedSpace_iff_of_comap_bijective φ
    (TopologicalSpace.Clopens.comap_bijective_of_locallyConstant_comap_bijective φ h)

/-- All locally constant functions from `X` to a type with at least two elements are constant if and
only if `X` is preconnected. -/
theorem LocallyConstant.const_surjective_iff {X Y : Type*} [TopologicalSpace X] [Nontrivial Y] :
    Function.Surjective (LocallyConstant.const X : Y → LocallyConstant X Y) ↔
      PreconnectedSpace X := by
  refine ⟨fun h ↦ preconnectedSpace_iff_clopen.mpr fun s hs ↦ ?_, fun _ f ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Y
    classical
    -- The function with value `a` on `s` and `b` outside `s` is constant.
    obtain ⟨c, hc⟩ := h ((LocallyConstant.ofIsClopen hs).map ![a, b])
    by_contra! hne
    obtain ⟨⟨x, hx⟩, hu⟩ := hne
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem s).mp hu
    have hca : c = a := by simpa [LocallyConstant.ofIsClopen, hx] using DFunLike.congr_fun hc x
    have hcb : c = b := by simpa [LocallyConstant.ofIsClopen, hy] using DFunLike.congr_fun hc y
    exact hab (hca.symm.trans hcb)
  · obtain hX | ⟨⟨x⟩⟩ := isEmpty_or_nonempty X
    · exact ⟨Classical.arbitrary Y, LocallyConstant.ext fun x ↦ hX.elim x⟩
    · exact ⟨f x, (f.eq_const x).symm⟩
