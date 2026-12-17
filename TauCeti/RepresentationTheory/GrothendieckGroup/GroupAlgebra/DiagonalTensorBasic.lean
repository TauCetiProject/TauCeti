/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Induction
public import TauCeti.CategoryTheory.Exact.Functor
public import Mathlib.RingTheory.Flat.Basic

/-!
# Diagonal tensor products of group algebra modules: foundations

For a finite group `G` and a field `k`, this file sets up the diagonal tensor product
of `k[G]`-modules: the tensor product over `k` equipped with the diagonal action of `G`.
It defines the diagonal module structure and its functoriality in both factors, and the
untwisting equivalence identifying the diagonal tensor product of `k[G]` with a module
`M` with the balanced extension of `M` along the algebra map of `k` in `k[G]`.
The remaining constructions (the diagonal functor, its effect on `K₀`, and the trivial
module calculation) are in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/DiagonalTensor.lean`.

## Main results

* `TauCeti.diagModule'`: the diagonal tensor product of two modules carrying only their
  group algebra module structures.
* `TauCeti.diagMap`: the diagonal tensor product of two module maps.
* `TauCeti.untwistEquiv`: the untwisting equivalence for the diagonal action.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

attribute [local instance low] BalancedExtension.moduleBase

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

section DiagModule

variable {Q M : Type u} [AddCommGroup Q] [Module k[G] Q] [Module k Q] [IsScalarTower k k[G] Q]
  [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]

/-- The diagonal tensor product of two `k[G]`-modules: the tensor product over `k` with the
diagonal action of `G`. -/
noncomputable abbrev diagModule (Q M : Type u) [AddCommGroup Q] [Module k[G] Q] [Module k Q]
    [IsScalarTower k k[G] Q] [AddCommGroup M] [Module k[G] M] [Module k M]
    [IsScalarTower k k[G] M] : Type u :=
  let ρQ : Representation k G Q := Representation.ofModule' (k := k) (G := G) Q
  let ρM : Representation k G M := Representation.ofModule' (k := k) (G := G) M
  (ρQ.tprod ρM).asModule

omit [Finite G] in
/-- The diagonal action of `single g c` on a pure tensor in a diagonal tensor product,
expressed through the algebra homomorphism of the tensor product representation. -/
theorem diagModule_asAlgebraHom_single_tmul (g : G) (c : k) (p : Q) (m : M) :
    ((Representation.ofModule' (k := k) (G := G) Q).tprod
        (Representation.ofModule' (k := k) (G := G) M)).asAlgebraHom
        (MonoidAlgebra.single g c) (p ⊗ₜ[k] m) =
      c • ((MonoidAlgebra.single g (1 : k) • p) ⊗ₜ[k]
        (MonoidAlgebra.single g (1 : k) • m)) := by
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
    Representation.tprod_apply, TensorProduct.map_tmul,
    Representation.ofModule'_apply, Representation.ofModule'_apply]

end DiagModule

/-- The diagonal tensor product, with the `k`-module structures on the factors induced from
their `k[G]`-module structures. -/
noncomputable abbrev diagModule' (Q M : Type u) [AddCommGroup Q] [Module k[G] Q]
    [AddCommGroup M] [Module k[G] M] : Type u :=
  letI : Module k Q := Module.compHom Q (algebraMap k k[G])
  letI : Module k M := Module.compHom M (algebraMap k k[G])
  letI : IsScalarTower k k[G] Q :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := Q) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] M :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := M) (fun _ _ => rfl)
  diagModule (k := k) (G := G) Q M

section DiagMap

variable {Q M : Type u} [AddCommGroup Q] [Module k[G] Q] [Module k Q] [IsScalarTower k k[G] Q]
  [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
  {Q' M' : Type u} [AddCommGroup Q'] [Module k[G] Q'] [Module k Q']
  [IsScalarTower k k[G] Q'] [AddCommGroup M'] [Module k[G] M'] [Module k M']
  [IsScalarTower k k[G] M']

omit [Finite G] in
/-- The algebra action of the diagonal tensor product commutes with `TensorProduct.map`
of two `k[G]`-linear maps. -/
theorem diagModule_asAlgebraHom_map (f : Q →ₗ[k[G]] Q') (g : M →ₗ[k[G]] M')
    (r : k[G]) (y : Q ⊗[k] M) :
    ((Representation.ofModule' (k := k) (G := G) Q').tprod
        (Representation.ofModule' (k := k) (G := G) M')).asAlgebraHom r
        (TensorProduct.map (LinearMap.restrictScalars k f) (LinearMap.restrictScalars k g) y) =
      TensorProduct.map (LinearMap.restrictScalars k f) (LinearMap.restrictScalars k g)
        (((Representation.ofModule' (k := k) (G := G) Q).tprod
          (Representation.ofModule' (k := k) (G := G) M)).asAlgebraHom r y) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply, ← map_add]
  | single g c =>
    induction y using TensorProduct.inductionOn with
    | tmul p m =>
      rw [TensorProduct.map_tmul, diagModule_asAlgebraHom_single_tmul,
        diagModule_asAlgebraHom_single_tmul, map_smul, TensorProduct.map_tmul]
      simp only [LinearMap.restrictScalars_apply]
      rw [map_smul, map_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, ← map_add]

omit [Finite G] in
/-- The identity equivalence out of a diagonal tensor product commutes with
`TensorProduct.map`. -/
theorem diagModule_asModuleEquiv_map (f : Q →ₗ[k[G]] Q') (g : M →ₗ[k[G]] M')
    (x : diagModule (k := k) (G := G) Q M) :
    ((Representation.ofModule' (k := k) (G := G) Q').tprod
      (Representation.ofModule' (k := k) (G := G) M')).asModuleEquiv
      (TensorProduct.map (LinearMap.restrictScalars k f) (LinearMap.restrictScalars k g) x) =
    TensorProduct.map (LinearMap.restrictScalars k f) (LinearMap.restrictScalars k g)
      (((Representation.ofModule' (k := k) (G := G) Q).tprod
        (Representation.ofModule' (k := k) (G := G) M)).asModuleEquiv x) := rfl

/-- The diagonal tensor product of two `k[G]`-linear maps. -/
@[expose]
noncomputable def diagMap (f : Q →ₗ[k[G]] Q') (g : M →ₗ[k[G]] M') :
    diagModule (k := k) (G := G) Q M →ₗ[k[G]] diagModule (k := k) (G := G) Q' M' where
  toFun := TensorProduct.map (LinearMap.restrictScalars k f) (LinearMap.restrictScalars k g)
  map_add' := map_add _
  map_smul' r x := by
    have e1 := Representation.asModuleEquiv_map_smul
      (ρ := (Representation.ofModule' (k := k) (G := G) Q).tprod
        (Representation.ofModule' (k := k) (G := G) M)) r x
    have e2 := Representation.asModuleEquiv_map_smul
      (ρ := (Representation.ofModule' (k := k) (G := G) Q').tprod
        (Representation.ofModule' (k := k) (G := G) M')) r
        (TensorProduct.map (LinearMap.restrictScalars k f)
          (LinearMap.restrictScalars k g) x)
    apply ((Representation.ofModule' (k := k) (G := G) Q').tprod
      (Representation.ofModule' (k := k) (G := G) M')).asModuleEquiv.injective
    rw [diagModule_asModuleEquiv_map, e1, RingHom.id_apply, e2,
      diagModule_asModuleEquiv_map, diagModule_asAlgebraHom_map]

end DiagMap





section DiagFunctorPrep

variable {Q M Q' M' : Type u} [AddCommGroup Q] [Module k[G] Q] [Module k Q]
  [IsScalarTower k k[G] Q] [AddCommGroup M] [Module k[G] M] [Module k M]
  [IsScalarTower k k[G] M] [AddCommGroup Q'] [Module k[G] Q'] [Module k Q']
  [IsScalarTower k k[G] Q'] [AddCommGroup M'] [Module k[G] M'] [Module k M']
  [IsScalarTower k k[G] M']

/-- A diagonal tensor product is finite over `k[G]` when both factors are. -/
theorem diagModule_finite [Module.Finite k[G] Q] [Module.Finite k[G] M] :
    Module.Finite k[G] (diagModule (k := k) (G := G) Q M) := by
  have hQ : Module.Finite k Q := Module.Finite.trans k[G] Q
  have hM : Module.Finite k M := Module.Finite.trans k[G] M
  have hT : Module.Finite k (Q ⊗[k] M) := Module.Finite.tensorProduct k Q M
  exact Module.Finite.of_restrictScalars_finite k k[G] _

omit [Finite G] in
/-- The diagonal tensor product of maps, applied to an element. -/
theorem diagMap_apply (f : Q →ₗ[k[G]] Q') (g : M →ₗ[k[G]] M')
    (x : diagModule (k := k) (G := G) Q M) :
    diagMap f g x =
      TensorProduct.map (LinearMap.restrictScalars k f) (LinearMap.restrictScalars k g) x :=
  rfl

omit [Finite G] in
/-- The diagonal tensor product of identity maps is the identity. -/
theorem diagMap_id :
    diagMap (LinearMap.id : Q →ₗ[k[G]] Q) (LinearMap.id : M →ₗ[k[G]] M) = LinearMap.id := by
  ext x
  change TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : Q →ₗ[k[G]] Q))
    (LinearMap.restrictScalars k (LinearMap.id : M →ₗ[k[G]] M)) x = x
  induction x using TensorProduct.inductionOn with
  | tmul p m => simp
  | add x y _hx _hy => simp [map_add]

omit [Finite G] in
/-- The diagonal tensor product of maps respects composition. -/
theorem diagMap_comp {Q'' M'' : Type u} [AddCommGroup Q''] [Module k[G] Q'']
    [Module k Q''] [IsScalarTower k k[G] Q''] [AddCommGroup M''] [Module k[G] M'']
    [Module k M''] [IsScalarTower k k[G] M'']
    (f₁ : Q →ₗ[k[G]] Q') (f₂ : Q' →ₗ[k[G]] Q'') (g₁ : M →ₗ[k[G]] M')
    (g₂ : M' →ₗ[k[G]] M'') :
    diagMap (f₂ ∘ₗ f₁) (g₂ ∘ₗ g₁) = (diagMap f₂ g₂) ∘ₗ (diagMap f₁ g₁) := by
  ext x
  change TensorProduct.map (LinearMap.restrictScalars k (f₂ ∘ₗ f₁))
      (LinearMap.restrictScalars k (g₂ ∘ₗ g₁)) x =
    TensorProduct.map (LinearMap.restrictScalars k f₂) (LinearMap.restrictScalars k g₂)
      (TensorProduct.map (LinearMap.restrictScalars k f₁) (LinearMap.restrictScalars k g₁) x)
  induction x using TensorProduct.inductionOn with
  | tmul p m => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

end DiagFunctorPrep

section Untwist

variable {M : Type u} [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]

/-- The bilinear map underlying the untwisting isomorphism: a monomial `single h c`
sends `m` to the balanced tensor of `single h c` against the inverse translate of
`m`. -/
noncomputable def untwistBilinear :
    k[G] →ₗ[k] M →ₗ[k] BalancedExtension (algebraMap k k[G]) M :=
  LinearMap.mk₂ k (fun a m => Finsupp.sum a.coeff fun h c =>
      BalancedExtension.tmul (algebraMap k k[G]) (MonoidAlgebra.single h c)
        (MonoidAlgebra.single h⁻¹ (1 : k) • m))
    (by
      intro a₁ a₂ m
      classical
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index]
      · intro h _
        simp
      · intro h _ c₁ c₂
        rw [MonoidAlgebra.single_add, BalancedExtension.add_tmul])
    (by
      intro c a m
      rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun i => by simp),
        Finsupp.smul_sum]
      refine Finsupp.sum_congr (fun h _ => ?_)
      rw [BalancedExtension.smul_tmul', MonoidAlgebra.smul_single, smul_eq_mul])
    (by
      intro a m₁ m₂
      simp only [smul_add, BalancedExtension.tmul_add, ← Finset.sum_add_distrib,
        Finsupp.sum])
    (by
      intro c a m
      have hsm : ∀ p : M, c • p = (algebraMap k k[G] c) • p :=
        fun p => (IsScalarTower.algebraMap_smul (A := k[G]) c p).symm
      have h1 : (algebraMap k k[G] c) = MonoidAlgebra.single (1 : G) c := by simp
      rw [Finsupp.smul_sum]
      refine Finsupp.sum_congr (fun h _ => ?_)
      have key : ∀ p : M, (MonoidAlgebra.single h⁻¹ (1 : k)) • (c • p) =
          c • ((MonoidAlgebra.single h⁻¹ (1 : k)) • p) := by
        intro p
        rw [hsm, ← mul_smul, hsm, ← mul_smul, h1, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single]
        simp
      rw [key, BalancedExtension.tmul_smul, BalancedExtension.smul_tmul',
        MonoidAlgebra.smul_single, smul_eq_mul, h1, MonoidAlgebra.single_mul_single,
        mul_one, mul_comm c])

/-- The untwisting map on the tensor product: it sends a pure tensor `a ⊗ₜ m` to the sum
over `h` of the balanced tensors of `single h (aₕ)` with `h⁻¹ • m`, in the extension of
scalars. -/
noncomputable def untwistTensor :
    k[G] ⊗[k] M →ₗ[k] BalancedExtension (algebraMap k k[G]) M :=
  TensorProduct.lift untwistBilinear

omit [Finite G] in
/-- The untwisting map on a pure tensor whose first factor is a monomial. -/
theorem untwistTensor_single_tmul (h : G) (c : k) (m : M) :
    untwistTensor ((MonoidAlgebra.single h c) ⊗ₜ[k] m) =
      BalancedExtension.tmul (algebraMap k k[G]) (MonoidAlgebra.single h c)
        (MonoidAlgebra.single h⁻¹ (1 : k) • m) := by
  simp only [untwistTensor, TensorProduct.lift.tmul, untwistBilinear,
    LinearMap.mk₂_apply, MonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp)]

omit [Finite G] in
/-- The untwisting map intertwines the diagonal action on a pure tensor — left
multiplication by `single g 1` on the first factor together with the action of
`single g 1` on the second — with the module action on the extension of scalars. -/
theorem untwistTensor_single_mul_tmul (g : G) (a : k[G]) (m : M) :
    untwistTensor ((MonoidAlgebra.single g (1 : k) * a) ⊗ₜ[k]
      (MonoidAlgebra.single g (1 : k) • m)) =
      (MonoidAlgebra.single g (1 : k)) • untwistTensor (a ⊗ₜ[k] m) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    rw [mul_add, add_tmul, map_add, ha₁, ha₂, ← smul_add, ← map_add, ← add_tmul]
  | single h c =>
    rw [MonoidAlgebra.single_mul_single, untwistTensor_single_tmul,
      untwistTensor_single_tmul]
    have hact : (MonoidAlgebra.single (g * h)⁻¹ (1 : k)) •
        ((MonoidAlgebra.single g (1 : k)) • m) =
        (MonoidAlgebra.single h⁻¹ (1 : k)) • m := by
      rw [← mul_smul, MonoidAlgebra.single_mul_single]
      simp [mul_inv_rev, mul_assoc]
    rw [hact, BalancedExtension.smul_tmul, MonoidAlgebra.single_mul_single]

omit [Finite G] in
/-- The identity equivalence out of a diagonal tensor product, applied to a pure
tensor, is the pure tensor itself. -/
theorem diagModule_asModuleEquiv_tmul (a : k[G]) (m : M) :
    ((Representation.ofModule' (k := k) (G := G) k[G]).tprod
      (Representation.ofModule' (k := k) (G := G) M)).asModuleEquiv (a ⊗ₜ[k] m) =
      a ⊗ₜ[k] m :=
  rfl

omit [Finite G] in
/-- The untwisting map intertwines the diagonal action of a monomial with the module
action on the extension of scalars. -/
theorem untwistTensor_asAlgebraHom_single (g : G) (c : k) (y : k[G] ⊗[k] M) :
    untwistTensor (((Representation.ofModule' (k := k) (G := G) k[G]).tprod
        (Representation.ofModule' (k := k) (G := G) M)).asAlgebraHom
          (MonoidAlgebra.single g c) y) =
      MonoidAlgebra.single g c • untwistTensor y := by
  induction y using TensorProduct.inductionOn with
  | tmul a m =>
    rw [diagModule_asAlgebraHom_single_tmul, map_smul, smul_eq_mul, untwistTensor_single_mul_tmul]
    have h1 : (algebraMap k k[G] c) = MonoidAlgebra.single (1 : G) c := by simp
    have hsc : MonoidAlgebra.single g c =
        MonoidAlgebra.single (1 : G) c * MonoidAlgebra.single g (1 : k) := by
      rw [MonoidAlgebra.single_mul_single]; simp
    rw [hsc, mul_smul, ← h1, IsScalarTower.algebraMap_smul]
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂, map_add, smul_add]

/-- The untwisting map, upgraded to a `k[G]`-linear map out of the diagonal tensor
product. -/
noncomputable def untwistLinear :
    diagModule (k := k) (G := G) k[G] M →ₗ[k[G]]
      BalancedExtension (algebraMap k k[G]) M where
  toFun x := untwistTensor
    (((Representation.ofModule' (k := k) (G := G) k[G]).tprod
      (Representation.ofModule' (k := k) (G := G) M)).asModuleEquiv x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' := by
    intro r x
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, map_zero, map_zero, RingHom.id_apply, zero_smul]
    | add a b ha hb =>
      rw [add_smul, map_add, map_add, ha, hb]
      simp only [RingHom.id_apply]
      rw [add_smul]
    | single g c =>
      rw [Representation.asModuleEquiv_map_smul, untwistTensor_asAlgebraHom_single,
        RingHom.id_apply]

/-- The inclusion of `M` into the diagonal tensor product as tensors with first
factor `1`, as a semilinear map for the extension of scalars. -/
@[expose]
noncomputable def untwistInvMap :
    M →ₛₗ[algebraMap k k[G]] diagModule (k := k) (G := G) k[G] M where
  toFun m := (1 : k[G]) ⊗ₜ[k] m
  map_add' m₁ m₂ := TensorProduct.tmul_add 1 m₁ m₂
  map_smul' c m := by
    have h1 : (algebraMap k k[G] c) = MonoidAlgebra.single (1 : G) c := by simp
    rw [h1]
    have h := Representation.asModuleEquiv_map_smul
      (ρ := (Representation.ofModule' (k := k) (G := G) k[G]).tprod
        (Representation.ofModule' (k := k) (G := G) M))
      (MonoidAlgebra.single (1 : G) c) ((1 : k[G]) ⊗ₜ[k] m)
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
      diagModule_asModuleEquiv_tmul, Representation.tprod_apply, TensorProduct.map_tmul,
      Representation.ofModule'_apply, Representation.ofModule'_apply] at h
    have h11 : MonoidAlgebra.single (1 : G) (1 : k) = (1 : k[G]) := by
      rw [← MonoidAlgebra.of_apply]; exact map_one _
    rw [h11, one_smul, one_smul] at h
    have hL : (1 : k[G]) ⊗ₜ[k] (c • m) = c • ((1 : k[G]) ⊗ₜ[k] m) := by
      rw [show c • ((1 : k[G]) ⊗ₜ[k] m) = (c • (1 : k[G])) ⊗ₜ[k] m from rfl]
      exact TensorProduct.tmul_smul (R := k) c (1 : k[G]) m
    rw [hL]
    exact h.symm

/-- The inverse of the untwisting map: extension of scalars of the inclusion of `M`
as the tensors with first factor `1`. -/
noncomputable def untwistInvLinear :
    BalancedExtension (algebraMap k k[G]) M →ₗ[k[G]]
      diagModule (k := k) (G := G) k[G] M :=
  BalancedExtension.lift (R := k) (S := k[G]) (f := algebraMap k k[G]) (P := M)
    (Q := diagModule (k := k) (G := G) k[G] M) untwistInvMap

omit [Finite G] in
/-- The inclusion of `M` into the diagonal tensor product, applied to an element. -/
theorem untwistInvMap_apply (p : M) :
    untwistInvMap p = (1 : k[G]) ⊗ₜ[k] p :=
  rfl

omit [Finite G] in
/-- The inverse untwisting map, applied to a balanced pure tensor. -/
theorem untwistInvLinear_tmul (s : k[G]) (p : M) :
    untwistInvLinear (BalancedExtension.tmul (algebraMap k k[G]) s p) =
      s • untwistInvMap p :=
  BalancedExtension.lift_tmul _ s p

omit [Finite G] in
/-- The untwisting linear map, applied to a pure tensor, is the untwisting map of
the tensor product. -/
theorem untwistLinear_tmul (a : k[G]) (m : M) :
    untwistLinear (a ⊗ₜ[k] m) = untwistTensor (a ⊗ₜ[k] m) := by
  change untwistTensor
      (((Representation.ofModule' (k := k) (G := G) k[G]).tprod
        (Representation.ofModule' (k := k) (G := G) M)).asModuleEquiv (a ⊗ₜ[k] m)) =
    untwistTensor (a ⊗ₜ[k] m)
  rw [diagModule_asModuleEquiv_tmul]

omit [Finite G] in
/-- The untwisting map is a left inverse of its inverse. -/
theorem untwist_inv_comp :
    untwistLinear ∘ₗ untwistInvLinear =
      (LinearMap.id : BalancedExtension (algebraMap k k[G]) M →ₗ[k[G]]
        BalancedExtension (algebraMap k k[G]) M) := by
  apply BalancedExtension.hom_ext
  intro p
  have hΨ : untwistInvLinear (BalancedExtension.tmul (algebraMap k k[G]) (1 : k[G]) p) =
      ((1 : k[G]) ⊗ₜ[k] p) := by
    rw [untwistInvLinear_tmul, untwistInvMap_apply]
    exact one_smul _ _
  have h1 : (1 : k[G]) = MonoidAlgebra.single (1 : G) (1 : k) := by
    rw [← MonoidAlgebra.of_apply]; exact (map_one _).symm
  rw [LinearMap.comp_apply, hΨ, untwistLinear_tmul, h1, untwistTensor_single_tmul]
  simp only [inv_one, ← h1, one_smul, LinearMap.id_apply]

omit [Finite G] in
/-- The untwisting map is a right inverse of its inverse. -/
theorem untwist_comp_inv :
    untwistInvLinear ∘ₗ untwistLinear =
      (LinearMap.id : diagModule (k := k) (G := G) k[G] M →ₗ[k[G]]
        diagModule (k := k) (G := G) k[G] M) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [untwistLinear_tmul]
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [TensorProduct.zero_tmul, map_zero, map_zero]
      rfl
    | add a₁ a₂ ha₁ ha₂ =>
      rw [add_tmul, map_add, map_add, ha₁, ha₂]
      rfl
    | single h c =>
      rw [untwistTensor_single_tmul, untwistInvLinear_tmul, untwistInvMap_apply]
      have hkey := Representation.asModuleEquiv_map_smul
        (ρ := (Representation.ofModule' (k := k) (G := G) k[G]).tprod
          (Representation.ofModule' (k := k) (G := G) M))
        (MonoidAlgebra.single h c)
        ((1 : k[G]) ⊗ₜ[k] (MonoidAlgebra.single h⁻¹ (1 : k) • m))
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
        diagModule_asModuleEquiv_tmul, Representation.tprod_apply, TensorProduct.map_tmul,
        Representation.ofModule'_apply, Representation.ofModule'_apply] at hkey
      rw [smul_eq_mul, mul_one, ← mul_smul, MonoidAlgebra.single_mul_single,
        mul_inv_cancel, mul_one] at hkey
      have h11 : MonoidAlgebra.single (1 : G) (1 : k) = (1 : k[G]) := by
        rw [← MonoidAlgebra.of_apply]; exact map_one _
      rw [h11, one_smul,
        show c • (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] m) =
          (c • MonoidAlgebra.single h (1 : k)) ⊗ₜ[k] m from rfl,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one] at hkey
      exact hkey
  | add x y hx hy =>
    rw [show untwistLinear (x + y) = untwistLinear x + untwistLinear y from
      map_add _ _ _, map_add, hx, hy]
    rfl

/-- **The untwisting equivalence.** The diagonal tensor product of the regular
module with `M` is the extension of scalars of `M` along `algebraMap k k[G]`. -/
noncomputable def untwistEquiv :
    diagModule (k := k) (G := G) k[G] M ≃ₗ[k[G]]
      BalancedExtension (algebraMap k k[G]) M :=
  LinearEquiv.ofLinearMap untwistLinear untwistInvLinear untwist_inv_comp untwist_comp_inv

end Untwist


end TauCeti
