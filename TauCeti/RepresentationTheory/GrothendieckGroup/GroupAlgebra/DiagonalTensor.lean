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
# Diagonal tensor products of group algebra modules

For a finite group `G` and a field `k`, the diagonal tensor product of two `k[G]`-modules
is their tensor product over `k` equipped with the diagonal action of `G`. Tensoring with a
fixed finite projective module is exact on finite modules, so it induces a homomorphism
`TauCeti.diagTensorK0` from the Grothendieck group of finite modules to `K₀(proj k[G])`,
and tensoring with the trivial module is the
identity (`TauCeti.diagTrivEquiv`, `TauCeti.diagTensorK0_of_trivial`).

## Main results

* `TauCeti.diagModule'`: the diagonal tensor product of two modules carrying only their
  group algebra module structures.
* `TauCeti.diagFunctor`: the diagonal tensor product with a fixed finite projective
  module, as a functor from finitely generated modules to finite projective modules.
* `TauCeti.diagTensorK0`: the induced homomorphism from the Grothendieck group of
  finite modules to `K₀` of finite projective modules.
* `TauCeti.diagTensorK0_of_trivial`: the diagonal tensor product with the trivial module
  fixes the class of a finite projective module.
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

/-- The untwisting map on the tensor product: `a ⊗ m ↦ ∑ₕ aₕ · [single h (aₕ) ⊗ h⁻¹ • m]`
in the extension of scalars. -/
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
/-- The untwisting map intertwines left multiplication on the first factor with the
module action on the extension of scalars. -/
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


section PiUntwist

variable {M : Type u} [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
  {n : ℕ}

theorem pi_sum_single {α : Type u} [AddCommMonoid α] (f : Fin n → α) :
    ∑ i : Fin n, Pi.single i (f i) = f := by
  funext a
  rw [Finset.sum_apply, Finset.sum_pi_single]
  simp

omit [Finite G] in
theorem single_apply_eq (i : Fin n) (a : k[G]) :
    (LinearMap.single k[G] (fun _ : Fin n => k[G]) i) a = Pi.single i a := rfl

omit [Finite G] in
theorem smul_single_diag (g : G) (c : k)
    (z : diagModule (k := k) (G := G) k[G] M) :
    (MonoidAlgebra.single g c) • z =
      ((Representation.ofModule' (k := k) (G := G) k[G]).tprod
        (Representation.ofModule' (k := k) (G := G) M)).asAlgebraHom
        (MonoidAlgebra.single g c) z := rfl

omit [Finite G] in
theorem diagMap_tmul {Q Q' M' : Type u} [AddCommGroup Q] [Module k[G] Q] [Module k Q]
    [IsScalarTower k k[G] Q] [AddCommGroup Q'] [Module k[G] Q'] [Module k Q']
    [IsScalarTower k k[G] Q'] [AddCommGroup M'] [Module k[G] M'] [Module k M']
    [IsScalarTower k k[G] M'] (f : Q →ₗ[k[G]] Q') (g : M →ₗ[k[G]] M') (a : Q) (m : M) :
    diagMap f g ((a ⊗ₜ[k] m : diagModule (k := k) (G := G) Q M)) =
      ((f a) ⊗ₜ[k] (g m) : diagModule (k := k) (G := G) Q' M') :=
  TensorProduct.map_tmul (LinearMap.restrictScalars k f) (LinearMap.restrictScalars k g) a m

omit [Finite G] in
theorem asModuleEquiv_tmul_pi (φ : Fin n → k[G]) (m : M) :
    ((Representation.ofModule' (k := k) (G := G) (Fin n → k[G])).tprod
      (Representation.ofModule' (k := k) (G := G) M)).asModuleEquiv (φ ⊗ₜ[k] m) =
      φ ⊗ₜ[k] m := rfl

/-- The bilinear map underlying the pi untwisting map: a tuple of group algebra
elements and a module element are sent to the tuple of their pure tensors. -/
@[expose]
noncomputable def piDiagBilinear :
    (Fin n → k[G]) →ₗ[k] M →ₗ[k] (Fin n → diagModule (k := k) (G := G) k[G] M) :=
  LinearMap.mk₂ k (fun φ m => fun i => (φ i) ⊗ₜ[k] m)
    (by
      intro φ₁ φ₂ m
      funext i
      change ((φ₁ i + φ₂ i) ⊗ₜ[k] m) = φ₁ i ⊗ₜ[k] m + φ₂ i ⊗ₜ[k] m
      exact TensorProduct.add_tmul (φ₁ i) (φ₂ i) m)
    (by
      intro c φ m
      funext i
      change (c • (φ i)) ⊗ₜ[k] m = c • ((φ i) ⊗ₜ[k] m)
      rfl)
    (by
      intro φ m₁ m₂
      funext i
      change ((φ i) ⊗ₜ[k] (m₁ + m₂)) = φ i ⊗ₜ[k] m₁ + φ i ⊗ₜ[k] m₂
      exact TensorProduct.tmul_add (φ i) m₁ m₂)
    (by
      intro c φ m
      funext i
      change (φ i) ⊗ₜ[k] (c • m) = c • ((φ i) ⊗ₜ[k] m)
      rw [TensorProduct.tmul_smul (R := k)])

omit [Finite G] in
theorem piDiagBilinear_apply (φ : Fin n → k[G]) (m : M) (i : Fin n) :
    piDiagBilinear φ m i = (φ i) ⊗ₜ[k] m := rfl

omit [Finite G] in
theorem piDiagFwd_asAlgebraHom_single (g : G) (c : k)
    (y : (Fin n → k[G]) ⊗[k] M) :
    TensorProduct.lift piDiagBilinear
        (((Representation.ofModule' (k := k) (G := G) (Fin n → k[G])).tprod
          (Representation.ofModule' (k := k) (G := G) M)).asAlgebraHom
          (MonoidAlgebra.single g c) y) =
      (MonoidAlgebra.single g c) • (TensorProduct.lift piDiagBilinear y) := by
  induction y using TensorProduct.inductionOn with
  | tmul φ m =>
    rw [diagModule_asAlgebraHom_single_tmul, map_smul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    funext i
    rw [Pi.smul_apply, Pi.smul_apply, piDiagBilinear_apply, piDiagBilinear_apply,
      Pi.smul_apply]
    exact ((smul_single_diag g c _).trans
      (diagModule_asAlgebraHom_single_tmul g c (φ i) m)).symm
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂, map_add, smul_add]

/-- The forward pi untwisting map: the diagonal tensor product of a tuple of group
algebra elements with a module is identified, componentwise, with a tuple of diagonal
tensor products. -/
noncomputable def piDiagFwd :
    diagModule (k := k) (G := G) (Fin n → k[G]) M →ₗ[k[G]]
      (Fin n → diagModule (k := k) (G := G) k[G] M) where
  toFun x := TensorProduct.lift piDiagBilinear
    (((Representation.ofModule' (k := k) (G := G) (Fin n → k[G])).tprod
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
      rw [Representation.asModuleEquiv_map_smul, piDiagFwd_asAlgebraHom_single,
        RingHom.id_apply]

omit [Finite G] in
theorem piDiagFwd_tmul (φ : Fin n → k[G]) (m : M) :
    piDiagFwd (φ ⊗ₜ[k] m) = fun i => (φ i) ⊗ₜ[k] m := by
  change TensorProduct.lift piDiagBilinear
      (((Representation.ofModule' (k := k) (G := G) (Fin n → k[G])).tprod
        (Representation.ofModule' (k := k) (G := G) M)).asModuleEquiv (φ ⊗ₜ[k] m)) = _
  rw [asModuleEquiv_tmul_pi, TensorProduct.lift.tmul]
  rfl

omit [Finite G] in
theorem piDiagFwd_diagMap_single (i : Fin n)
    (w : diagModule (k := k) (G := G) k[G] M) :
    piDiagFwd (diagMap (LinearMap.single k[G] (fun _ : Fin n => k[G]) i) LinearMap.id w) =
      (LinearMap.single k[G] (fun _ : Fin n => diagModule (k := k) (G := G) k[G] M) i) w := by
  induction w using TensorProduct.inductionOn with
  | tmul a m =>
    refine (congrArg piDiagFwd (diagMap_tmul _ _ a m)).trans ?_
    rw [piDiagFwd_tmul]
    funext j
    change Pi.single (M := fun _ : Fin n => k[G]) i a j ⊗ₜ[k] LinearMap.id m =
      Pi.single (M := fun _ : Fin n => diagModule (k := k) (G := G) k[G] M) i (a ⊗ₜ[k] m) j
    by_cases h : j = i
    · subst h
      rw [LinearMap.id_apply]
      exact (congrArg (· ⊗ₜ[k] m) (Pi.single_eq_same (M := fun _ : Fin n => k[G]) j a)).trans
        (Pi.single_eq_same (M := fun _ : Fin n => diagModule (k := k) (G := G) k[G] M) j
          (a ⊗ₜ[k] m)).symm
    · have e1 : (Pi.single i a : Fin n → k[G]) j = 0 := Pi.single_eq_of_ne h _
      have e2 : (Pi.single i (a ⊗ₜ[k] m) : Fin n → diagModule (k := k) (G := G) k[G] M) j = 0 :=
        Pi.single_eq_of_ne h _
      rw [e2, e1, TensorProduct.zero_tmul]
      rfl
  | add w₁ w₂ hw₁ hw₂ =>
    rw [show diagMap (LinearMap.single k[G] (fun _ : Fin n => k[G]) i) LinearMap.id
          (w₁ + w₂) = diagMap (LinearMap.single k[G] (fun _ : Fin n => k[G]) i) LinearMap.id w₁ +
          diagMap (LinearMap.single k[G] (fun _ : Fin n => k[G]) i) LinearMap.id w₂ from
        map_add _ _ _, map_add, hw₁, hw₂]
    exact (map_add _ _ _).symm

/-- The inverse pi untwisting map, assembled from the component projections and the
diagonal maps of the single-coordinate inclusions. -/
noncomputable def piDiagInv :
    (Fin n → diagModule (k := k) (G := G) k[G] M) →ₗ[k[G]]
      diagModule (k := k) (G := G) (Fin n → k[G]) M :=
  ∑ i : Fin n, (diagMap (LinearMap.single k[G] (fun _ : Fin n => k[G]) i)
      LinearMap.id) ∘ₗ (LinearMap.proj i)

omit [Finite G] in
theorem piDiag_inv_comp :
    piDiagFwd ∘ₗ piDiagInv =
      (LinearMap.id : (Fin n → diagModule (k := k) (G := G) k[G] M) →ₗ[k[G]]
        (Fin n → diagModule (k := k) (G := G) k[G] M)) := by
  apply LinearMap.ext
  intro ψ
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  change piDiagFwd ((∑ i : Fin n, ((diagMap
        (LinearMap.single k[G] (fun _ : Fin n => k[G]) i) LinearMap.id) ∘ₗ
      (LinearMap.proj i))) ψ) = ψ
  rw [LinearMap.sum_apply, map_sum]
  refine (Finset.sum_congr (g := fun i => Pi.single i (ψ i)) rfl (fun i _ => ?_)).trans ?_
  · exact piDiagFwd_diagMap_single i (LinearMap.proj i ψ)
  · exact pi_sum_single ψ

omit [Finite G] in
theorem piDiag_comp_inv :
    piDiagInv ∘ₗ piDiagFwd =
      (LinearMap.id : diagModule (k := k) (G := G) (Fin n → k[G]) M →ₗ[k[G]]
        diagModule (k := k) (G := G) (Fin n → k[G]) M) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  induction x using TensorProduct.inductionOn with
  | tmul φ m =>
    change (∑ i : Fin n, ((diagMap
          (LinearMap.single k[G] (fun _ : Fin n => k[G]) i) LinearMap.id) ∘ₗ
        (LinearMap.proj i))) (piDiagFwd (φ ⊗ₜ[k] m)) = φ ⊗ₜ[k] m
    rw [LinearMap.sum_apply, piDiagFwd_tmul]
    refine (Finset.sum_congr (g := fun i => (Pi.single i (φ i)) ⊗ₜ[k] m) rfl
      (fun i _ => ?_)).trans ?_
    · change diagMap (LinearMap.single k[G] (fun _ : Fin n => k[G]) i) LinearMap.id
          ((φ i) ⊗ₜ[k] m) = (Pi.single i (φ i)) ⊗ₜ[k] m
      exact diagMap_tmul _ _ _ _
    · rw [← TensorProduct.sum_tmul, pi_sum_single]
  | add x y hx hy =>
    rw [show piDiagFwd (x + y) = piDiagFwd x + piDiagFwd y from map_add _ _ _, map_add, hx, hy]
    rfl

/-- The pi untwisting equivalence: the diagonal tensor product of a tuple of group
algebra elements with a module is linearly equivalent to the tuple of diagonal tensor
products. -/
noncomputable def piDiagEquiv :
    diagModule (k := k) (G := G) (Fin n → k[G]) M ≃ₗ[k[G]]
      (Fin n → diagModule (k := k) (G := G) k[G] M) :=
  LinearEquiv.ofLinearMap piDiagFwd piDiagInv piDiag_inv_comp piDiag_comp_inv

end PiUntwist

section DiagProjective

variable {Q : Type u} [AddCommGroup Q] [Module k[G] Q] [Module k Q] [IsScalarTower k k[G] Q]
  {M : Type u} [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M] {n : ℕ}


omit [Finite G] in
theorem diagModule_projective_free :
    Module.Projective k[G] (diagModule (k := k) (G := G) (Fin n → k[G]) M) := by
  have hcomp : Module.Projective k[G] (Fin n → (k[G] ⊗[k] M)) := inferInstance
  have hpi : Module.Projective k[G] (Fin n → diagModule (k := k) (G := G) k[G] M) :=
    Module.Projective.of_equiv
      (LinearEquiv.piCongrRight fun _ : Fin n =>
        untwistEquiv.trans (BalancedExtension.tensorProductEquiv k k[G] M)).symm
  exact Module.Projective.of_equiv piDiagEquiv.symm

omit [Finite G] in
/-- **Projectivity of the diagonal tensor product.** If `Q` is a finite projective
`k[G]`-module, then the diagonal tensor product of `Q` with any `k[G]`-module is
projective. -/
theorem diagModule_projective [Module.Finite k[G] Q] [Module.Projective k[G] Q] :
    Module.Projective k[G] (diagModule (k := k) (G := G) Q M) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' k[G] Q
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hfree : Module.Projective k[G] (diagModule (k := k) (G := G) (Fin n → k[G]) M) :=
    diagModule_projective_free
  refine Module.Projective.of_split (diagMap σ LinearMap.id) (diagMap π LinearMap.id) ?_
  rw [← diagMap_comp, hσ, LinearMap.id_comp]
  exact diagMap_id

end DiagProjective

section DiagFunctor

variable (P : Type u) [AddCommGroup P] [Module k[G] P] [Module.Finite k[G] P]
  [Module.Projective k[G] P]

/-- The diagonal tensor product with a fixed module, as a linear map, for modules carrying
only their `k[G]`-module structure. -/
noncomputable def diagMapCat (X Y : Type u) [AddCommGroup X] [Module k[G] X]
    [AddCommGroup Y] [Module k[G] Y] (f : X →ₗ[k[G]] Y) :
    diagModule' (k := k) (G := G) P X →ₗ[k[G]] diagModule' (k := k) (G := G) P Y :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k X := Module.compHom X (algebraMap k k[G])
  letI : Module k Y := Module.compHom Y (algebraMap k k[G])
  letI : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] X :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := X) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] Y :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := Y) (fun _ _ => rfl)
  { toFun := TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
      (LinearMap.restrictScalars k f),
    map_add' := map_add _,
    map_smul' := by
      intro r x
      have e1 := Representation.asModuleEquiv_map_smul
        (ρ := (Representation.ofModule' (k := k) (G := G) P).tprod
          (Representation.ofModule' (k := k) (G := G) X)) r x
      have e2 := Representation.asModuleEquiv_map_smul
        (ρ := (Representation.ofModule' (k := k) (G := G) P).tprod
          (Representation.ofModule' (k := k) (G := G) Y)) r
        (TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
          (LinearMap.restrictScalars k f) x)
      apply ((Representation.ofModule' (k := k) (G := G) P).tprod
        (Representation.ofModule' (k := k) (G := G) Y)).asModuleEquiv.injective
      rw [diagModule_asModuleEquiv_map, e1, RingHom.id_apply, e2,
        diagModule_asModuleEquiv_map, diagModule_asAlgebraHom_map] }

omit [Module.Finite k[G] P] [Module.Projective k[G] P] in
omit [Finite G] in
theorem diagMapCat_id (X : Type u) [AddCommGroup X] [Module k[G] X] :
    diagMapCat P X X (LinearMap.id : X →ₗ[k[G]] X) = LinearMap.id := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k X := Module.compHom X (algebraMap k k[G])
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G] X :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := X) (fun _ _ => rfl)
  ext x
  change TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
    (LinearMap.restrictScalars k (LinearMap.id : X →ₗ[k[G]] X)) x = x
  induction x using TensorProduct.inductionOn with
  | tmul p m => simp
  | add x y _hx _hy => simp [map_add]

omit [Module.Finite k[G] P] [Module.Projective k[G] P] in
omit [Finite G] in
theorem diagMapCat_comp (X Y Z : Type u) [AddCommGroup X] [Module k[G] X]
    [AddCommGroup Y] [Module k[G] Y] [AddCommGroup Z] [Module k[G] Z]
    (f : X →ₗ[k[G]] Y) (g : Y →ₗ[k[G]] Z) :
    diagMapCat P X Z (g ∘ₗ f) = (diagMapCat P Y Z g) ∘ₗ (diagMapCat P X Y f) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k X := Module.compHom X (algebraMap k k[G])
  let : Module k Y := Module.compHom Y (algebraMap k k[G])
  let : Module k Z := Module.compHom Z (algebraMap k k[G])
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G] X :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := X) (fun _ _ => rfl)
  let : IsScalarTower k k[G] Y :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := Y) (fun _ _ => rfl)
  let : IsScalarTower k k[G] Z :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := Z) (fun _ _ => rfl)
  ext x
  change TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
      (LinearMap.restrictScalars k (g ∘ₗ f)) x =
    TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
      (LinearMap.restrictScalars k g)
      (TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
        (LinearMap.restrictScalars k f) x)
  induction x using TensorProduct.inductionOn with
  | tmul p m => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The diagonal tensor product with a fixed finite projective module, as a functor on
the category of all `k[G]`-modules. -/
@[expose]
noncomputable def diagModFunctor : ModuleCat.{u} k[G] ⥤ ModuleCat.{u} k[G] where
  obj := fun X => ModuleCat.of k[G] (diagModule' (k := k) (G := G) P ↥X)
  map := fun {X Y} f => ModuleCat.ofHom (diagMapCat P ↥X ↥Y (ConcreteCategory.hom f))
  map_id := by
    intro X
    change ModuleCat.ofHom (diagMapCat P ↥X ↥X
        (ConcreteCategory.hom (C := ModuleCat.{u} k[G]) (𝟙 X))) =
      ModuleCat.ofHom LinearMap.id
    rw [show (ConcreteCategory.hom (C := ModuleCat.{u} k[G]) (𝟙 X) :
        ↥X →ₗ[k[G]] ↥X) = LinearMap.id from rfl, diagMapCat_id]
  map_comp := by
    intro X Y Z f g
    show ModuleCat.ofHom (diagMapCat P ↥X ↥Z (ConcreteCategory.hom (f ≫ g))) =
      ModuleCat.ofHom (diagMapCat P ↥X ↥Y (ConcreteCategory.hom f)) ≫
        ModuleCat.ofHom (diagMapCat P ↥Y ↥Z (ConcreteCategory.hom g))
    rw [show (ConcreteCategory.hom (f ≫ g) : ↥X →ₗ[k[G]] ↥Z) =
        (ConcreteCategory.hom g : ↥Y →ₗ[k[G]] ↥Z) ∘ₗ
          (ConcreteCategory.hom f : ↥X →ₗ[k[G]] ↥Y) from rfl, diagMapCat_comp,
      ModuleCat.ofHom_comp]


omit [Module.Finite k[G] P] [Module.Projective k[G] P] in
omit [Finite G] in
theorem diagMapCat_add (X Y : Type u) [AddCommGroup X] [Module k[G] X]
    [AddCommGroup Y] [Module k[G] Y] (f g : X →ₗ[k[G]] Y) :
    diagMapCat P X Y (f + g) = diagMapCat P X Y f + diagMapCat P X Y g := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k X := Module.compHom X (algebraMap k k[G])
  let : Module k Y := Module.compHom Y (algebraMap k k[G])
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G] X :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := X) (fun _ _ => rfl)
  let : IsScalarTower k k[G] Y :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := Y) (fun _ _ => rfl)
  ext z
  change TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
      (LinearMap.restrictScalars k (f + g)) z =
    TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
      (LinearMap.restrictScalars k f) z +
    TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
      (LinearMap.restrictScalars k g) z
  induction z using TensorProduct.inductionOn with
  | tmul p m =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.restrictScalars_add, LinearMap.add_apply, ← TensorProduct.tmul_add]
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, map_add, add_add_add_comm]

instance :
    (diagModFunctor P : ModuleCat.{u} k[G] ⥤ ModuleCat.{u} k[G]).Additive where
  map_add := by
    intro X Y f g
    change ModuleCat.ofHom (diagMapCat P ↥X ↥Y (ConcreteCategory.hom (f + g))) =
      ModuleCat.ofHom (diagMapCat P ↥X ↥Y (ConcreteCategory.hom f)) +
        ModuleCat.ofHom (diagMapCat P ↥X ↥Y (ConcreteCategory.hom g))
    rw [show (ConcreteCategory.hom (f + g) : ↥X →ₗ[k[G]] ↥Y) =
        (ConcreteCategory.hom f : ↥X →ₗ[k[G]] ↥Y) +
          (ConcreteCategory.hom g : ↥X →ₗ[k[G]] ↥Y) from rfl, diagMapCat_add,
      ModuleCat.ofHom_add]

/-- The diagonal tensor product with a fixed finite projective module is finitely generated
and projective on finitely generated modules. -/
theorem diagModFunctor_property (X : FGModuleCat.{u} k[G]) :
    (finiteProjectiveModules k[G]) ((ModuleCat.isFG k[G]).ι ⋙ diagModFunctor P |>.obj X) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k ↥((ModuleCat.isFG k[G]).ι.obj X) :=
    Module.compHom ↥((ModuleCat.isFG k[G]).ι.obj X) (algebraMap k k[G])
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G] ↥((ModuleCat.isFG k[G]).ι.obj X) :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := ↥((ModuleCat.isFG k[G]).ι.obj X)) (fun _ _ => rfl)
  have hfin : Module.Finite k[G] ↥((ModuleCat.isFG k[G]).ι.obj X) :=
    (ModuleCat.isFG_iff _).mp X.property
  exact finiteProjectiveModules_iff.mpr ⟨diagModule_finite, diagModule_projective⟩

/-- The diagonal tensor functor from finitely generated modules to finitely generated
projective modules. -/
@[expose]
noncomputable def diagFunctor :
    FGModuleCat.{u} k[G] ⥤ (finiteProjectiveModules k[G]).FullSubcategory :=
  (finiteProjectiveModules k[G]).lift ((ModuleCat.isFG k[G]).ι ⋙ diagModFunctor P)
    (fun X ↦ diagModFunctor_property P X)


instance :
    (diagFunctor P : FGModuleCat.{u} k[G] ⥤
      (finiteProjectiveModules k[G]).FullSubcategory).Additive where
  map_add := by
    intro X Y f g
    apply (finiteProjectiveModules k[G]).ι.map_injective
    change (diagModFunctor P).map ((ModuleCat.isFG k[G]).ι.map (f + g)) =
      (diagModFunctor P).map ((ModuleCat.isFG k[G]).ι.map f) +
        (diagModFunctor P).map ((ModuleCat.isFG k[G]).ι.map g)
    exact (diagModFunctor P).map_add (f := (ModuleCat.isFG k[G]).ι.map f)
      (g := (ModuleCat.isFG k[G]).ι.map g)

theorem diagFunctor_comp_ι :
    diagFunctor P ⋙ (finiteProjectiveModules k[G]).ι =
      (ModuleCat.isFG k[G]).ι ⋙ diagModFunctor P := rfl

end DiagFunctor


section DiagExact

variable {P : Type u} [AddCommGroup P] [Module k[G] P] [Module k P]
  [IsScalarTower k k[G] P] {X Y : Type u} [AddCommGroup X] [Module k[G] X] [Module k X]
  [IsScalarTower k k[G] X] [AddCommGroup Y] [Module k[G] Y] [Module k Y]
  [IsScalarTower k k[G] Y]

omit [Finite G] in
/-- The diagonal tensor map with the identity on the first factor is, as a function, the
left tensor product of the restricted map. -/
theorem diagMap_id_lTensor (g : X →ₗ[k[G]] Y) :
    ⇑(diagMap (LinearMap.id : P →ₗ[k[G]] P) g) =
      ⇑((LinearMap.restrictScalars k g).lTensor P) := rfl

omit [Finite G] in
/-- The diagonal tensor product with a fixed module preserves surjectivity. -/
theorem diagMap_id_surjective (g : X →ₗ[k[G]] Y)
    (hg : Function.Surjective g) :
    Function.Surjective (diagMap (LinearMap.id : P →ₗ[k[G]] P) g) := by
  intro z
  change ∃ w, TensorProduct.map (LinearMap.restrictScalars k (LinearMap.id : P →ₗ[k[G]] P))
    (LinearMap.restrictScalars k g) w = z
  induction z using TensorProduct.inductionOn with
  | tmul p y =>
    obtain ⟨x, hx⟩ := hg y
    refine ⟨p ⊗ₜ[k] x, ?_⟩
    rw [TensorProduct.map_tmul]
    simp only [LinearMap.restrictScalars_apply, LinearMap.id_apply, hx]
  | add z₁ z₂ hz₁ hz₂ =>
    obtain ⟨w₁, hw₁⟩ := hz₁
    obtain ⟨w₂, hw₂⟩ := hz₂
    exact ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂]⟩

/-- Tensoring with a fixed module over a field preserves surjectivity. -/
theorem lTensor_surjective {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (f : X →ₗ[k] Y) (hf : Function.Surjective f) :
    Function.Surjective (f.lTensor P) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul p y =>
    obtain ⟨x, hx⟩ := hf y
    exact ⟨p ⊗ₜ[k] x, by rw [LinearMap.lTensor_tmul, hx]⟩
  | add z₁ z₂ hz₁ hz₂ =>
    obtain ⟨w₁, hw₁⟩ := hz₁
    obtain ⟨w₂, hw₂⟩ := hz₂
    exact ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂]⟩

end DiagExact

section DiagK0

variable (P : Type u) [AddCommGroup P] [Module k[G] P] [Module.Finite k[G] P]
  [Module.Projective k[G] P]

/-- The diagonal tensor functor is conflation-exact. -/
theorem diagFunctor_isConflationExact :
    (finiteModulesExactStructure k[G]).IsConflationExact
      (finiteProjectiveModulesExactStructure k[G]) (diagFunctor P) where
  map_conflation {S} hS := by
    rw [finiteModulesExactStructure_conflation_iff] at hS
    rw [finiteProjectiveModulesExactStructure_conflation_iff]
    -- `diagFunctor` is defined as the lift of `diagModFunctor` along the inclusion of
    -- finitely generated modules, so the mapped complex is definitionally the
    -- `diagModFunctor`-image of the included complex.
    change ((S.map (ModuleCat.isFG k[G]).ι).map (diagModFunctor P)).ShortExact
    let : Module k P := Module.compHom P (algebraMap k k[G])
    let : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    let : Module k ↥(S.map (ModuleCat.isFG k[G]).ι).X₁ :=
      Module.compHom ↥(S.map (ModuleCat.isFG k[G]).ι).X₁ (algebraMap k k[G])
    let : Module k ↥(S.map (ModuleCat.isFG k[G]).ι).X₂ :=
      Module.compHom ↥(S.map (ModuleCat.isFG k[G]).ι).X₂ (algebraMap k k[G])
    let : Module k ↥(S.map (ModuleCat.isFG k[G]).ι).X₃ :=
      Module.compHom ↥(S.map (ModuleCat.isFG k[G]).ι).X₃ (algebraMap k k[G])
    let : IsScalarTower k k[G] ↥(S.map (ModuleCat.isFG k[G]).ι).X₁ :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := ↥(S.map (ModuleCat.isFG k[G]).ι).X₁) (fun _ _ => rfl)
    let : IsScalarTower k k[G] ↥(S.map (ModuleCat.isFG k[G]).ι).X₂ :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := ↥(S.map (ModuleCat.isFG k[G]).ι).X₂) (fun _ _ => rfl)
    let : IsScalarTower k k[G] ↥(S.map (ModuleCat.isFG k[G]).ι).X₃ :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := ↥(S.map (ModuleCat.isFG k[G]).ι).X₃) (fun _ _ => rfl)
    have hfun_f : ⇑((diagModFunctor P).map ((S.map (ModuleCat.isFG k[G]).ι).f)) =
        ⇑((LinearMap.restrictScalars k
          (ConcreteCategory.hom ((S.map (ModuleCat.isFG k[G]).ι).f) :
            ↥(S.map (ModuleCat.isFG k[G]).ι).X₁ →ₗ[k[G]]
              ↥(S.map (ModuleCat.isFG k[G]).ι).X₂)).lTensor P) := rfl
    have hfun_g : ⇑((diagModFunctor P).map ((S.map (ModuleCat.isFG k[G]).ι).g)) =
        ⇑((LinearMap.restrictScalars k
          (ConcreteCategory.hom ((S.map (ModuleCat.isFG k[G]).ι).g) :
            ↥(S.map (ModuleCat.isFG k[G]).ι).X₂ →ₗ[k[G]]
              ↥(S.map (ModuleCat.isFG k[G]).ι).X₃)).lTensor P) := rfl
    have hexact : Function.Exact
        ⇑(LinearMap.restrictScalars k
          (ConcreteCategory.hom ((S.map (ModuleCat.isFG k[G]).ι).f) :
            ↥(S.map (ModuleCat.isFG k[G]).ι).X₁ →ₗ[k[G]]
              ↥(S.map (ModuleCat.isFG k[G]).ι).X₂))
        ⇑(LinearMap.restrictScalars k
          (ConcreteCategory.hom ((S.map (ModuleCat.isFG k[G]).ι).g) :
            ↥(S.map (ModuleCat.isFG k[G]).ι).X₂ →ₗ[k[G]]
              ↥(S.map (ModuleCat.isFG k[G]).ι).X₃)) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact
    have hinj : Function.Injective
        ⇑(LinearMap.restrictScalars k
          (ConcreteCategory.hom ((S.map (ModuleCat.isFG k[G]).ι).f) :
            ↥(S.map (ModuleCat.isFG k[G]).ι).X₁ →ₗ[k[G]]
              ↥(S.map (ModuleCat.isFG k[G]).ι).X₂)) :=
      hS.moduleCat_injective_f
    have hsurj : Function.Surjective
        ⇑(LinearMap.restrictScalars k
          (ConcreteCategory.hom ((S.map (ModuleCat.isFG k[G]).ι).g) :
            ↥(S.map (ModuleCat.isFG k[G]).ι).X₂ →ₗ[k[G]]
              ↥(S.map (ModuleCat.isFG k[G]).ι).X₃)) :=
      hS.moduleCat_surjective_g
    apply ModuleCat.shortComplex_shortExact
    · rw [ShortComplex.map_f, ShortComplex.map_g, hfun_f, hfun_g]
      exact Module.Flat.lTensor_exact P hexact
    · rw [ShortComplex.map_f, hfun_f]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ hinj
    · rw [ShortComplex.map_g, hfun_g]
      exact lTensor_surjective _ hsurj

/-- The diagonal tensor product with a fixed finite projective module, as a homomorphism
on Grothendieck groups. -/
noncomputable def diagTensorK0 (Ph : (finiteProjectiveModules k[G]).FullSubcategory) :
    ExactK0.{u} (finiteModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
  ExactK0.map _ (diagFunctor_isConflationExact (k := k) (G := G) ↥Ph.obj)

theorem diagTensorK0_of (Ph : (finiteProjectiveModules k[G]).FullSubcategory)
    (X : FGModuleCat.{u} k[G]) :
    diagTensorK0 Ph (ExactK0.of X) =
      (ExactK0.of ((diagFunctor ↥Ph.obj).obj X) :
        ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :=
  ExactK0.map_of.{u, u} _ (diagFunctor_isConflationExact (k := k) (G := G) ↥Ph.obj) X

end DiagK0

section TrivValue

omit [Finite G] in
/-- A monomial acts trivially on the trivial module. -/
theorem single_smul_trivial (g : G) (t : (Representation.trivial k G k).asModule) :
    (MonoidAlgebra.single g (1 : k)) • t = t := by
  have h : (MonoidAlgebra.single g (1 : k)) • t =
      (Representation.trivial k G k).asAlgebraHom (MonoidAlgebra.single g (1 : k)) t := rfl
  rw [h, Representation.asAlgebraHom_single]
  simp only [one_smul]
  exact Representation.trivial_apply (k := k) (G := G) (V := k) g t

/-- The trivial module, as a `k`-module, is `k` itself. -/
noncomputable def trivAsModuleEquiv :
    (Representation.trivial k G k).asModule ≃ₗ[k] k :=
  (Representation.trivial k G k).asModuleEquiv

/-- The diagonal tensor product with the trivial module, as a linear map to the first
factor, for a module carrying only its `k[G]`-module structure. -/
noncomputable def diagTrivFwd (P : Type u) [AddCommGroup P] [Module k[G] P] :
    diagModule' (k := k) (G := G) P (Representation.trivial k G k).asModule →ₗ[k[G]] P :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k (Representation.trivial k G k).asModule :=
    Module.compHom (Representation.trivial k G k).asModule (algebraMap k k[G])
  letI : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] (Representation.trivial k G k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := (Representation.trivial k G k).asModule) (fun _ _ => rfl)
  { toFun := fun z => TensorProduct.lift (LinearMap.mk₂ k
    (fun (p : P) (t : (Representation.trivial k G k).asModule) =>
      trivAsModuleEquiv t • p)
      (fun p t₁ t₂ => by rw [smul_add])
      (fun c p t => by exact smul_comm _ _ _)
      (fun p₁ p₂ t => by rw [map_add, add_smul])
      (fun c p t => by
        have h : trivAsModuleEquiv (c • t) = c • trivAsModuleEquiv t := by
          have key := Representation.asModuleEquiv_symm_map_smul
            (ρ := Representation.trivial k G k) c
            ((Representation.trivial k G k).asModuleEquiv t)
          rw [LinearEquiv.symm_apply_apply] at key
          have h3 : (Representation.trivial k G k).asModuleEquiv
              ((algebraMap k k[G] c) • t) =
              c • (Representation.trivial k G k).asModuleEquiv t := by
            rw [← key, LinearEquiv.apply_symm_apply]
          exact h3
        rw [h, smul_eq_mul, ← smul_smul]))
      (((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv z),
    map_add' := by
      intro x y
      rw [map_add, map_add],
    map_smul' := by
      intro r z
      have key : ∀ (r : k[G]) (w : P ⊗[k] (Representation.trivial k G k).asModule),
          TensorProduct.lift (LinearMap.mk₂ k
            (fun (p : P) (t : (Representation.trivial k G k).asModule) =>
      trivAsModuleEquiv t • p)
      (fun p t₁ t₂ => by rw [smul_add])
      (fun c p t => by exact smul_comm _ _ _)
      (fun p₁ p₂ t => by rw [map_add, add_smul])
      (fun c p t => by
        have h : trivAsModuleEquiv (c • t) = c • trivAsModuleEquiv t := by
          have key := Representation.asModuleEquiv_symm_map_smul
            (ρ := Representation.trivial k G k) c
            ((Representation.trivial k G k).asModuleEquiv t)
          rw [LinearEquiv.symm_apply_apply] at key
          have h3 : (Representation.trivial k G k).asModuleEquiv
              ((algebraMap k k[G] c) • t) =
              c • (Representation.trivial k G k).asModuleEquiv t := by
            rw [← key, LinearEquiv.apply_symm_apply]
          exact h3
        rw [h, smul_eq_mul, ← smul_smul]))
            (((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asAlgebraHom r w) =
            r • TensorProduct.lift (LinearMap.mk₂ k
              (fun (p : P) (t : (Representation.trivial k G k).asModule) =>
      trivAsModuleEquiv t • p)
      (fun p t₁ t₂ => by rw [smul_add])
      (fun c p t => by exact smul_comm _ _ _)
      (fun p₁ p₂ t => by rw [map_add, add_smul])
      (fun c p t => by
        have h : trivAsModuleEquiv (c • t) = c • trivAsModuleEquiv t := by
          have key := Representation.asModuleEquiv_symm_map_smul
            (ρ := Representation.trivial k G k) c
            ((Representation.trivial k G k).asModuleEquiv t)
          rw [LinearEquiv.symm_apply_apply] at key
          have h3 : (Representation.trivial k G k).asModuleEquiv
              ((algebraMap k k[G] c) • t) =
              c • (Representation.trivial k G k).asModuleEquiv t := by
            rw [← key, LinearEquiv.apply_symm_apply]
          exact h3
        rw [h, smul_eq_mul, ← smul_smul])) w := by
        intro r w
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, LinearMap.add_apply]
          rw [ha, hb]
          exact (add_smul a b _).symm
        | single g c =>
          induction w using TensorProduct.inductionOn with
          | tmul p t =>
            rw [diagModule_asAlgebraHom_single_tmul, single_smul_trivial, map_smul,
              TensorProduct.lift.tmul, TensorProduct.lift.tmul]
            change c • (trivAsModuleEquiv t • (MonoidAlgebra.single g (1 : k) • p)) =
              (MonoidAlgebra.single g c) • (trivAsModuleEquiv t • p)
            have h1 : ∀ s : k, algebraMap k k[G] s =
                MonoidAlgebra.single (1 : G) s := fun s => by simp
            have hsm : ∀ (s : k) (y : P), s • y =
                (MonoidAlgebra.single (1 : G) s) • y := fun s y =>
              (IsScalarTower.algebraMap_smul (A := k[G]) s y).symm.trans
                (congrArg (· • y) (h1 s))
            rw [smul_smul, hsm, ← mul_smul, MonoidAlgebra.single_mul_single, mul_one,
              one_mul, hsm, ← mul_smul, MonoidAlgebra.single_mul_single, mul_one]
          | add w₁ w₂ hw₁ hw₂ =>
            rw [map_add, map_add, hw₁, hw₂, map_add, smul_add]
      have e1 := Representation.asModuleEquiv_map_smul
        (ρ := ((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule))) r z
      change TensorProduct.lift (LinearMap.mk₂ k
        (fun (p : P) (t : (Representation.trivial k G k).asModule) =>
      trivAsModuleEquiv t • p)
      (fun p t₁ t₂ => by rw [smul_add])
      (fun c p t => by exact smul_comm _ _ _)
      (fun p₁ p₂ t => by rw [map_add, add_smul])
      (fun c p t => by
        have h : trivAsModuleEquiv (c • t) = c • trivAsModuleEquiv t := by
          have key := Representation.asModuleEquiv_symm_map_smul
            (ρ := Representation.trivial k G k) c
            ((Representation.trivial k G k).asModuleEquiv t)
          rw [LinearEquiv.symm_apply_apply] at key
          have h3 : (Representation.trivial k G k).asModuleEquiv
              ((algebraMap k k[G] c) • t) =
              c • (Representation.trivial k G k).asModuleEquiv t := by
            rw [← key, LinearEquiv.apply_symm_apply]
          exact h3
        rw [h, smul_eq_mul, ← smul_smul])) (((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv (r • z)) =
        (RingHom.id k[G]) r • TensorProduct.lift (LinearMap.mk₂ k
          (fun (p : P) (t : (Representation.trivial k G k).asModule) =>
      trivAsModuleEquiv t • p)
      (fun p t₁ t₂ => by rw [smul_add])
      (fun c p t => by exact smul_comm _ _ _)
      (fun p₁ p₂ t => by rw [map_add, add_smul])
      (fun c p t => by
        have h : trivAsModuleEquiv (c • t) = c • trivAsModuleEquiv t := by
          have key := Representation.asModuleEquiv_symm_map_smul
            (ρ := Representation.trivial k G k) c
            ((Representation.trivial k G k).asModuleEquiv t)
          rw [LinearEquiv.symm_apply_apply] at key
          have h3 : (Representation.trivial k G k).asModuleEquiv
              ((algebraMap k k[G] c) • t) =
              c • (Representation.trivial k G k).asModuleEquiv t := by
            rw [← key, LinearEquiv.apply_symm_apply]
          exact h3
        rw [h, smul_eq_mul, ← smul_smul]))
          (((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv z)
      rw [e1, key, RingHom.id_apply] }

/-- The inverse of the diagonal tensor product with the trivial module. -/
noncomputable def diagTrivInv (P : Type u) [AddCommGroup P] [Module k[G] P] :
    P →ₗ[k[G]] diagModule' (k := k) (G := G) P (Representation.trivial k G k).asModule :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k (Representation.trivial k G k).asModule :=
    Module.compHom (Representation.trivial k G k).asModule (algebraMap k k[G])
  letI : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] (Representation.trivial k G k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := (Representation.trivial k G k).asModule) (fun _ _ => rfl)
  { toFun := fun p => ((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv.symm
        (p ⊗ₜ[k] trivAsModuleEquiv.symm (1 : k)),
    map_add' := by
      intro x y
      rw [TensorProduct.add_tmul, map_add],
    map_smul' := by
      intro r p
      have key : ∀ (r : k[G]) (p : P),
          ((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asAlgebraHom r
            (p ⊗ₜ[k] trivAsModuleEquiv.symm (1 : k)) =
          (r • p) ⊗ₜ[k] trivAsModuleEquiv.symm (1 : k) := by
        intro r p
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [map_add, LinearMap.add_apply, ha, hb, add_smul,
            ← TensorProduct.add_tmul]
        | single g c =>
          rw [diagModule_asAlgebraHom_single_tmul, single_smul_trivial,
            show c • ((MonoidAlgebra.single g (1 : k) • p) ⊗ₜ[k]
                trivAsModuleEquiv.symm (1 : k)) =
              (c • (MonoidAlgebra.single g (1 : k) • p)) ⊗ₜ[k]
                trivAsModuleEquiv.symm (1 : k) from rfl]
          have h1 : ∀ s : k, algebraMap k k[G] s =
              MonoidAlgebra.single (1 : G) s := fun s => by simp
          have hsm : ∀ (s : k) (y : P), s • y =
              (MonoidAlgebra.single (1 : G) s) • y := fun s y =>
            (IsScalarTower.algebraMap_smul (A := k[G]) s y).symm.trans
              (congrArg (· • y) (h1 s))
          rw [hsm, ← mul_smul, MonoidAlgebra.single_mul_single, mul_one, one_mul]
      change ((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv.symm ((r • p) ⊗ₜ[k]
          trivAsModuleEquiv.symm (1 : k)) =
        r • ((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv.symm
        (p ⊗ₜ[k] trivAsModuleEquiv.symm (1 : k))
      rw [LinearEquiv.symm_apply_eq, Representation.asModuleEquiv_map_smul,
        LinearEquiv.apply_symm_apply, key] }

omit [Finite G] in
theorem diagTriv_inv_comp (P : Type u) [AddCommGroup P] [Module k[G] P] :
    diagTrivFwd P ∘ₗ diagTrivInv P = (LinearMap.id : P →ₗ[k[G]] P) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k (Representation.trivial k G k).asModule :=
    Module.compHom (Representation.trivial k G k).asModule (algebraMap k k[G])
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G] (Representation.trivial k G k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := (Representation.trivial k G k).asModule) (fun _ _ => rfl)
  apply LinearMap.ext
  intro p
  change TensorProduct.lift (LinearMap.mk₂ k
    (fun (p : P) (t : (Representation.trivial k G k).asModule) =>
      trivAsModuleEquiv t • p)
      (fun p t₁ t₂ => by rw [smul_add])
      (fun c p t => by exact smul_comm _ _ _)
      (fun p₁ p₂ t => by rw [map_add, add_smul])
      (fun c p t => by
        have h : trivAsModuleEquiv (c • t) = c • trivAsModuleEquiv t := by
          have key := Representation.asModuleEquiv_symm_map_smul
            (ρ := Representation.trivial k G k) c
            ((Representation.trivial k G k).asModuleEquiv t)
          rw [LinearEquiv.symm_apply_apply] at key
          have h3 : (Representation.trivial k G k).asModuleEquiv
              ((algebraMap k k[G] c) • t) =
              c • (Representation.trivial k G k).asModuleEquiv t := by
            rw [← key, LinearEquiv.apply_symm_apply]
          exact h3
        rw [h, smul_eq_mul, ← smul_smul]))
      (p ⊗ₜ[k] (trivAsModuleEquiv (k := k) (G := G)).symm (1 : k)) = p
  rw [TensorProduct.lift.tmul]
  change trivAsModuleEquiv ((trivAsModuleEquiv (k := k) (G := G)).symm (1 : k)) • p = p
  rw [LinearEquiv.apply_symm_apply, one_smul]

omit [Finite G] in
theorem diagTriv_comp_inv (P : Type u) [AddCommGroup P] [Module k[G] P] :
    diagTrivInv P ∘ₗ diagTrivFwd P =
      (LinearMap.id : diagModule' (k := k) (G := G) P
        (Representation.trivial k G k).asModule →ₗ[k[G]]
        diagModule' (k := k) (G := G) P (Representation.trivial k G k).asModule) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k (Representation.trivial k G k).asModule :=
    Module.compHom (Representation.trivial k G k).asModule (algebraMap k k[G])
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G] (Representation.trivial k G k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := (Representation.trivial k G k).asModule) (fun _ _ => rfl)
  have ht0 : ∀ s : k, s • (trivAsModuleEquiv (k := k) (G := G)).symm (1 : k) =
      (trivAsModuleEquiv (k := k) (G := G)).symm s := by
    intro s
    have h1 : algebraMap k k[G] s = MonoidAlgebra.single (1 : G) s := by simp
    apply trivAsModuleEquiv.injective
    change (Representation.trivial k G k).asModuleEquiv ((algebraMap k k[G] s) •
        ((Representation.trivial k G k).asModuleEquiv).symm (1 : k)) =
      (Representation.trivial k G k).asModuleEquiv
        (((Representation.trivial k G k).asModuleEquiv).symm s)
    rw [Representation.asModuleEquiv_map_smul, h1, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, Representation.trivial_apply]
    simp only [LinearEquiv.apply_symm_apply]
    rw [smul_eq_mul, mul_one]
  apply LinearMap.ext
  intro z
  change ((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv.symm
      (TensorProduct.lift (LinearMap.mk₂ k
        (fun (p : P) (t : (Representation.trivial k G k).asModule) =>
      trivAsModuleEquiv t • p)
      (fun p t₁ t₂ => by rw [smul_add])
      (fun c p t => by exact smul_comm _ _ _)
      (fun p₁ p₂ t => by rw [map_add, add_smul])
      (fun c p t => by
        have h : trivAsModuleEquiv (c • t) = c • trivAsModuleEquiv t := by
          have key := Representation.asModuleEquiv_symm_map_smul
            (ρ := Representation.trivial k G k) c
            ((Representation.trivial k G k).asModuleEquiv t)
          rw [LinearEquiv.symm_apply_apply] at key
          have h3 : (Representation.trivial k G k).asModuleEquiv
              ((algebraMap k k[G] c) • t) =
              c • (Representation.trivial k G k).asModuleEquiv t := by
            rw [← key, LinearEquiv.apply_symm_apply]
          exact h3
        rw [h, smul_eq_mul, ← smul_smul])) (((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv z) ⊗ₜ[k]
        (trivAsModuleEquiv (k := k) (G := G)).symm (1 : k)) = z
  apply ((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  induction (((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G)
        (Representation.trivial k G k).asModule)).asModuleEquiv z)
          using TensorProduct.inductionOn with
  | tmul p t =>
    rw [TensorProduct.lift.tmul]
    change (trivAsModuleEquiv t • p) ⊗ₜ[k]
        (trivAsModuleEquiv (k := k) (G := G)).symm (1 : k) = p ⊗ₜ[k] t
    rw [TensorProduct.smul_tmul (R := k), ht0, LinearEquiv.symm_apply_apply]
  | add w₁ w₂ hw₁ hw₂ =>
    rw [map_add, TensorProduct.add_tmul, hw₁, hw₂]

/-- The diagonal tensor product with the trivial module is the identity. -/
noncomputable def diagTrivEquiv (P : Type u) [AddCommGroup P] [Module k[G] P] :
    diagModule' (k := k) (G := G) P (Representation.trivial k G k).asModule ≃ₗ[k[G]] P :=
  LinearEquiv.ofLinearMap (diagTrivFwd P) (diagTrivInv P) (diagTriv_inv_comp P)
    (diagTriv_comp_inv P)

end TrivValue

section TrivK0

/-- The diagonal tensor functor sends the class of the trivial module to the class of
the projective module itself. -/
theorem diagTensorK0_of_trivial
    (Ph : (finiteProjectiveModules k[G]).FullSubcategory) :
    letI : Module.Finite k[G] (Representation.trivial k G k).asModule :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    diagTensorK0 Ph (ExactK0.of (FGModuleCat.of k[G] (Representation.trivial k G k).asModule)) =
      (ExactK0.of Ph : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) := by
  rw [diagTensorK0_of]
  exact ExactK0.of_congr (ObjectProperty.isoMk _ (diagTrivEquiv ↥Ph.obj).toModuleIso)

end TrivK0

end TauCeti

