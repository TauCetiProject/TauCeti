/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.LocallyConstant
public import Mathlib.Topology.DiscreteQuotient
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.Topology.LocallyConstant.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Scalar towers and precomposition for locally constant functions

Mathlib equips `LocallyConstant X Y` with the pointwise actions on `Y`. This file
records that the pointwise actions inherit scalar towers and commuting actions from `Y`, which
is what makes `LocallyConstant X N` a target for linear maps out of tensor products such as
`N ⊗[R] M` with its `S`-module structure, and that evaluation commutes with finite sums
(`LocallyConstant.finsetSum_apply`). A finite product of locally constant functions is locally
constant (`IsLocallyConstant.finsetProd`). On a finite discrete space every locally constant
function is a combination of characteristic functions of points (`LocallyConstant.sum_smul_charFn`).
On every space, a locally constant integer function is a difference of locally constant
natural-number functions (`LocallyConstant.map_toNat_sub_map_toNat_neg`).
The ring homomorphism `LocallyConstant.comapRingHom f` is pullback along `f`
(`LocallyConstant.comapRingHom_apply`).

It also packages precomposition with a locally constant map `π : X → Y` as a linear map
`IsLocallyConstant.funLeft` from all functions on `Y` to locally constant functions on `X`, the
analogue of `LinearMap.funLeft`. The typical choice of `π` is the projection of `X` to a discrete
quotient: every locally constant function is pulled back from the discrete quotient by its fibres
(`LocallyConstant.funLeft_lift`). On a discrete space, `LocallyConstant.linearEquivFnOfDiscrete`
identifies `LocallyConstant X M` with `X → M`. For a discrete module `M`,
`LocallyConstant.linearEquivContinuousMap` identifies `LocallyConstant X M` with `C(X, M)`.
-/

public section

namespace LocallyConstant

variable {X Y A B : Type*} [TopologicalSpace X]

instance [SMul A B] [SMul A Y] [SMul B Y] [IsScalarTower A B Y] :
    IsScalarTower A B (LocallyConstant X Y) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ smul_assoc _ _ _⟩

instance [SMul A Y] [SMul B Y] [SMulCommClass A B Y] :
    SMulCommClass A B (LocallyConstant X Y) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ smul_comm _ _ _⟩

@[simp, norm_cast]
theorem coe_finsetSum {ι : Type*} [AddCommMonoid Y] (s : Finset ι) (f : ι → LocallyConstant X Y) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum (FunLike.coeAddMonoidHom (LocallyConstant X Y)) f s

theorem finsetSum_apply {ι : Type*} [AddCommMonoid Y] (s : Finset ι) (f : ι → LocallyConstant X Y)
    (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simp

/-- A locally constant function on a finite discrete space is the sum of its values times the
characteristic functions of the points. -/
theorem sum_smul_charFn [Fintype X] [DiscreteTopology X] [Semiring Y] (f : LocallyConstant X Y) :
    ∑ x, f x • charFn Y (isClopen_discrete {x}) = f := by
  classical
  ext y
  simp [coe_charFn, Set.indicator_apply]

/-- A locally constant integer function is the difference of its positive and negative parts, which
are locally constant natural-number functions. -/
theorem map_toNat_sub_map_toNat_neg (r : LocallyConstant X ℤ) :
    (r.map Int.toNat).map ((↑) : ℕ → ℤ) - ((-r).map Int.toNat).map (↑) = r :=
  ext fun x ↦ Int.toNat_sub_toNat_neg (r x)

/-- The locally constant natural-number functions generate the locally constant integer functions as
an additive group. -/
theorem closure_range_map_natCast :
    AddSubgroup.closure (Set.range fun r : LocallyConstant X ℕ ↦ r.map ((↑) : ℕ → ℤ)) = ⊤ :=
  eq_top_iff.2 fun r _ ↦ by
    rw [← r.map_toNat_sub_map_toNat_neg]
    exact sub_mem (AddSubgroup.subset_closure ⟨_, rfl⟩) (AddSubgroup.subset_closure ⟨_, rfl⟩)

/-- An integer cast into `LocallyConstant X Y` is the corresponding constant function. -/
theorem intCast_eq_const [IntCast Y] (n : ℤ) : (n : LocallyConstant X Y) = const X (n : Y) :=
  (rfl)

/-- Changing coefficients by a ring homomorphism preserves the integer-valued Dirac
measure, given by the coefficient map from locally constant integer-valued functions. -/
@[simp]
theorem _root_.RingHom.mapAddMonoidHom_comp_intCast [NonAssocRing A] [NonAssocRing B]
    (f : A →+* B) :
    (mapAddMonoidHom ↑f).comp (mapAddMonoidHom (Int.castAddHom A)) =
      (mapAddMonoidHom (Int.castAddHom B) : LocallyConstant X ℤ →+ LocallyConstant X B) := by
  ext φ x
  simp

/-- Mathlib's `LocallyConstant.comapRingHom f` is pullback `LocallyConstant.comap f` along `f`. -/
@[simp]
theorem comapRingHom_apply [TopologicalSpace Y] {Z : Type*} [Semiring Z] (f : C(X, Y))
    (g : LocallyConstant Y Z) : comapRingHom f g = g.comap f :=
  (rfl)

end LocallyConstant

namespace IsLocallyConstant

/-- A finite product of locally constant functions is locally constant. -/
@[to_additive /-- A finite sum of locally constant functions is locally constant. -/]
theorem finsetProd {ι X M : Type*} [TopologicalSpace X] [CommMonoid M] (s : Finset ι)
    {f : ι → X → M} (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact IsLocallyConstant.const 1
  | insert i s hi h =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (h fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end IsLocallyConstant

section FunLeft

variable {X Y : Type*} [TopologicalSpace X] {π : X → Y}

/-- Precomposition with a locally constant map `π : X → Y`, as a linear map from all functions on
`Y` to locally constant functions on `X`. -/
def IsLocallyConstant.funLeft (hπ : IsLocallyConstant π) (A M : Type*) [Semiring A]
    [AddCommMonoid M] [Module A M] : (Y → M) →ₗ[A] LocallyConstant X M where
  toFun g := ⟨g ∘ π, hπ.comp g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem IsLocallyConstant.coe_funLeft (hπ : IsLocallyConstant π) (A M : Type*) [Semiring A]
    [AddCommMonoid M] [Module A M] (g : Y → M) : ⇑(hπ.funLeft A M g) = g ∘ π :=
  (rfl)

/-- Precomposition with a surjective locally constant map is injective. -/
theorem IsLocallyConstant.funLeft_injective (hπ : IsLocallyConstant π)
    (hsurj : Function.Surjective π) (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M] :
    Function.Injective (hπ.funLeft A M) := fun _ _ h ↦
  hsurj.injective_comp_right (by simpa using congrArg DFunLike.coe h)

/-- Precomposition with an injective locally constant map is surjective: a locally constant
function on `X` extends by zero off the image of `π`. -/
theorem IsLocallyConstant.funLeft_surjective (hπ : IsLocallyConstant π)
    (hinj : Function.Injective π) (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M] :
    Function.Surjective (hπ.funLeft A M) := fun f ↦
  ⟨Function.extend π f 0, LocallyConstant.ext fun x ↦ by simp [hinj.extend_apply]⟩

/-- Precomposing with `π` after precomposing with `g` is precomposing with `g ∘ π`. -/
theorem IsLocallyConstant.funLeft_comp {Z : Type*} (hπ : IsLocallyConstant π) (g : Y → Z)
    (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M] :
    (hπ.comp g).funLeft A M = hπ.funLeft A M ∘ₗ LinearMap.funLeft A M g :=
  (rfl)

/-- A locally constant function is pulled back from the discrete quotient by its fibres. -/
theorem LocallyConstant.funLeft_lift {M : Type*} (A : Type*) [Semiring A] [AddCommMonoid M]
    [Module A M] (f : LocallyConstant X M) :
    f.discreteQuotient.proj_isLocallyConstant.funLeft A M f.lift = f :=
  LocallyConstant.ext fun x ↦ by
    rw [IsLocallyConstant.coe_funLeft]
    exact congrFun f.lift_comp_proj x

end FunLeft

namespace LocallyConstant

variable {X M : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- On a discrete space every function is locally constant, so `DFunLike.coe` is a linear
equivalence `LocallyConstant X M ≃ₗ[A] (X → M)`. -/
def linearEquivFnOfDiscrete (A : Type*) [Semiring A] [AddCommMonoid M] [Module A M] :
    LocallyConstant X M ≃ₗ[A] (X → M) where
  __ := FunLike.coeLinearMap A (LocallyConstant X M)
  invFun f := ⟨f, .of_discrete f⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_linearEquivFnOfDiscrete (A : Type*) [Semiring A] [AddCommMonoid M] [Module A M] :
    ⇑(linearEquivFnOfDiscrete A : LocallyConstant X M ≃ₗ[A] (X → M)) = DFunLike.coe :=
  (rfl)

@[simp]
theorem coe_linearEquivFnOfDiscrete_symm_apply (A : Type*) [Semiring A] [AddCommMonoid M]
    [Module A M] (f : X → M) :
    ⇑((linearEquivFnOfDiscrete A : LocallyConstant X M ≃ₗ[A] (X → M)).symm f) = f :=
  (rfl)

end LocallyConstant

namespace LocallyConstant

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [DiscreteTopology M]

/-- For a discrete module `M`, locally constant maps `X → M` are linearly equivalent to continuous
maps `X → M`. -/
def linearEquivContinuousMap (A : Type*) [Semiring A] [AddCommMonoid M] [Module A M]
    [ContinuousAdd M] [ContinuousConstSMul A M] :
    LocallyConstant X M ≃ₗ[A] C(X, M) where
  toLinearMap := toContinuousMapLinearMap A
  __ := equivContinuousMap X M

/-- Applying `linearEquivContinuousMap` preserves the underlying function. -/
@[simp]
theorem linearEquivContinuousMap_apply (A : Type*) [Semiring A] [AddCommMonoid M] [Module A M]
    [ContinuousAdd M] [ContinuousConstSMul A M] (f : LocallyConstant X M) (x : X) :
    linearEquivContinuousMap A f x = f x :=
  congrFun (coe_continuousMap f) x

/-- Applying the inverse of `linearEquivContinuousMap` preserves the underlying function. -/
@[simp]
theorem linearEquivContinuousMap_symm_apply (A : Type*) [Semiring A] [AddCommMonoid M]
    [Module A M] [ContinuousAdd M] [ContinuousConstSMul A M] (f : C(X, M)) (x : X) :
    (linearEquivContinuousMap A).symm f x = f x :=
  congrFun (coe_equivContinuousMap_symm f) x

end LocallyConstant
