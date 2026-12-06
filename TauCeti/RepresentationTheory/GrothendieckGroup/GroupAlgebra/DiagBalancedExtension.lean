/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DiagonalTensor
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.CartanInduction

/-!
# Diagonal tensor products over balanced extensions: the comparison maps

For a subgroup `D` of a finite group `G`, the diagonal tensor product over `k` of a
`k[G]`-module `P` with a balanced extension along the inclusion `D → G` is a balanced
extension of the diagonal tensor product. This file constructs the two comparison maps:
the forward map, the balanced extension of `p ⊗ n ↦ p ⊗ (1 ⊗ₜ n)`, and the inverse,
which is assembled from a `ℤ`-bilinear form on the balanced tensor product that untwists
the scalar in `tmul f (single h c) n` at the cost of the diagonal action of `h⁻¹` on the
first factor. That the two maps are inverse, and the resulting `K₀` identity, are in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/DiagBalancedExtensionEquiv.lean`.

## Main results

* `TauCeti.diagBalancedExtensionFwd`: the forward comparison map.
* `TauCeti.diagBalancedExtensionLambda`: the `ℤ`-bilinear form defining the inverse on
  pure tensors.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

attribute [local instance low] BalancedExtension.moduleBase

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

section DiagBalancedExtension

variable (D : Subgroup G) {P : Type u} [AddCommGroup P] [Module k[G] P]
  [Module k[↥D] P]
  {N : Type u} [AddCommGroup N] [Module k[↥D] N]

omit [Finite G] in
/-- The algebra map of the subgroup inclusion sends the algebra map of `k` in `k[↥D]` to
the algebra map of `k` in `k[G]`. -/
theorem diagBalancedExtension_f_algebraMap (c : k) :
    (MonoidAlgebra.mapDomainRingHom k D.subtype) (algebraMap k k[↥D] c) =
      algebraMap k k[G] c := by
  have h1 : (algebraMap k k[↥D] c) = MonoidAlgebra.single (1 : ↥D) c := by simp
  have h2 : (algebraMap k k[G] c) = MonoidAlgebra.single (1 : G) c := by simp
  rw [h1, h2, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  simp

omit [Finite G] in
/-- The `k`-action on `P` induced from its `k[↥D]`-action agrees with the one induced
from its `k[G]`-action, when the `k[↥D]`-action is restriction along the inclusion. -/
theorem diagBalancedExtension_smul_eq
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x) (c : k) (x : P) :
    (algebraMap k k[↥D] c) • x = (algebraMap k k[G] c) • x := by
  rw [← diagBalancedExtension_f_algebraMap D c]
  exact hP _ _

/-- The bilinear map underlying the forward intertwining map: `p ⊗ₜ n` is sent to the
class of `p ⊗ₜ (1 ⊗ₜ n)` in the diagonal tensor product over `G`. The diagonal tensor
product over `G` is taken with the `k`-module structure on `P` induced from `k[G]`. -/
noncomputable def diagBalancedExtensionBilinear (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) (fun _ _ => rfl)
    P →ₗ[k] N →ₗ[k] diagModule (k := k) (G := G) P
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k N := Module.compHom N (algebraMap k k[↥D])
  letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  letI : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) (fun _ _ => rfl)
  LinearMap.mk₂ k
    (fun p n =>
      ((Representation.ofModule' (k := k) (G := G) P).tprod
        (Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N))).asModuleEquiv.symm
        (p ⊗ₜ[k] BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 n))
    (by
      intro p₁ p₂ n
      rw [TensorProduct.add_tmul, map_add])
    (by
      intro c p n
      rw [← TensorProduct.smul_tmul']
      exact map_smul _ _ _)
    (by
      intro p n₁ n₂
      rw [BalancedExtension.tmul_add, TensorProduct.tmul_add, map_add])
    (by
      intro c p n
      have key : BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1
            (c • n) =
          (algebraMap k k[G] c) • BalancedExtension.tmul
            (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 n := by
        change BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1
            ((algebraMap k k[↥D] c) • n) =
          (algebraMap k k[G] c) • BalancedExtension.tmul
            (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 n
        rw [BalancedExtension.tmul_smul, one_mul, BalancedExtension.smul_tmul, mul_one,
          diagBalancedExtension_f_algebraMap D c]
      rw [key]
      change ((Representation.ofModule' (k := k) (G := G) P).tprod
          (Representation.ofModule' (k := k) (G := G)
            (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N))).asModuleEquiv.symm
          (p ⊗ₜ[k] (c • BalancedExtension.tmul
            (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 n)) =
        c • ((Representation.ofModule' (k := k) (G := G) P).tprod
          (Representation.ofModule' (k := k) (G := G)
            (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N))).asModuleEquiv.symm
          (p ⊗ₜ[k] BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 n)
      rw [TensorProduct.tmul_smul]
      exact map_smul _ _ _)


/-- The semilinear map underlying the forward intertwining map, obtained from the
bilinear map by the universal property of the tensor product. -/
noncomputable def diagBalancedExtensionPsi (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) (fun _ _ => rfl)
    diagModule (k := k) (G := ↥D) P N →ₛₗ[MonoidAlgebra.mapDomainRingHom k D.subtype]
      diagModule (k := k) (G := G) P
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k N := Module.compHom N (algebraMap k k[↥D])
  letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) (fun _ _ => rfl)
  { toFun := TensorProduct.lift (diagBalancedExtensionBilinear D),
    map_add' := map_add _,
    map_smul' := by
      intro r z
      have key : ∀ (r : k[↥D]) (w : P ⊗[k] N),
          TensorProduct.lift (diagBalancedExtensionBilinear D)
              (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
                (Representation.ofModule' (k := k) (G := ↥D) N)).asAlgebraHom r w) =
            (MonoidAlgebra.mapDomainRingHom k D.subtype) r •
              TensorProduct.lift (diagBalancedExtensionBilinear D) w := by
        intro r w
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, LinearMap.add_apply, ha, hb, ← add_smul]
        | single s c =>
          induction w using TensorProduct.inductionOn with
          | tmul p n =>
            have h1 : (MonoidAlgebra.mapDomainRingHom k D.subtype)
                  (MonoidAlgebra.single s c) =
                MonoidAlgebra.single (D.subtype s) c := by
              rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
            have h2 : ∀ x : diagModule (k := k) (G := G) P
                  (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N),
                (MonoidAlgebra.single (D.subtype s) c : k[G]) • x =
                  ((Representation.ofModule' (k := k) (G := G) P).tprod
                    (Representation.ofModule' (k := k) (G := G)
                      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
                        N))).asModuleEquiv.symm
                    (((Representation.ofModule' (k := k) (G := G) P).tprod
                      (Representation.ofModule' (k := k) (G := G)
                        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
                          N))).asAlgebraHom (MonoidAlgebra.single (D.subtype s) c)
                      (((Representation.ofModule' (k := k) (G := G) P).tprod
                        (Representation.ofModule' (k := k) (G := G)
                          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
                            N))).asModuleEquiv x)) := by
              intro x
              have e := Representation.asModuleEquiv_map_smul
                (ρ := (Representation.ofModule' (k := k) (G := G) P).tprod
                  (Representation.ofModule' (k := k) (G := G)
                    (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)))
                (MonoidAlgebra.single (D.subtype s) c) x
              rw [← e]
              exact (LinearEquiv.symm_apply_apply _ _).symm
            have h3 : (MonoidAlgebra.single s (1 : k) : k[↥D]) • p =
                (MonoidAlgebra.single (D.subtype s) (1 : k) : k[G]) • p := by
              have h := hP (MonoidAlgebra.single s (1 : k)) p
              rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single] at h
              exact h
            have h4 : BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1
                  ((MonoidAlgebra.single s (1 : k) : k[↥D]) • n) =
                (MonoidAlgebra.single (D.subtype s) (1 : k) : k[G]) •
                  BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 n := by
              rw [BalancedExtension.tmul_smul, one_mul, BalancedExtension.smul_tmul, mul_one,
                MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
            rw [diagModule_asAlgebraHom_single_tmul, map_smul, TensorProduct.lift.tmul,
              diagBalancedExtensionBilinear, LinearMap.mk₂_apply, h1, h2, TensorProduct.lift.tmul,
              LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply,
              diagModule_asAlgebraHom_single_tmul, h3, h4]
            exact (map_smul _ _ _).symm
          | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
      change TensorProduct.lift (diagBalancedExtensionBilinear D)
          (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
            (Representation.ofModule' (k := k) (G := ↥D) N)).asAlgebraHom r z) =
        (MonoidAlgebra.mapDomainRingHom k D.subtype) r •
          TensorProduct.lift (diagBalancedExtensionBilinear D) z
      exact key r z }

/-- The forward intertwining map: extension of scalars of the semilinear map. -/
noncomputable def diagBalancedExtensionFwd (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) (fun _ _ => rfl)
    BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N) →ₗ[k[G]]
      diagModule (k := k) (G := G) P
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k N := Module.compHom N (algebraMap k k[↥D])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  letI : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) (fun _ _ => rfl)
  BalancedExtension.lift (diagBalancedExtensionPsi D hP)


omit [Finite G] in
/-- Left multiplication by a scalar of `k` commutes with balanced tensors in the
balanced extension of a diagonal tensor module: the scalar passes through the
tensor factor via the diagonal action of `k[↥D]`. -/
theorem diagBalancedExtension_tmul_smul (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (a : k) (s' : k[G]) :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    ∀ z : diagModule (k := k) (G := ↥D) P N,
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) s' (a • z) =
        a • BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) s' z :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k N := Module.compHom N (algebraMap k k[↥D])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  by
    intro z
    have key : ∀ w : P ⊗[k] N,
        BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) s'
            (a • ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
              (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm w) =
          a • BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) s'
            (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
              (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul p n =>
        have ha : (algebraMap k k[↥D] a) = MonoidAlgebra.single (1 : ↥D) a := by simp
        have e2 : ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
              (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
              ((a • p) ⊗ₜ[k] n) =
            (algebraMap k k[↥D] a) • ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
              (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
              (p ⊗ₜ[k] n) := by
          apply ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
            (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.injective
          rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            LinearEquiv.apply_symm_apply, ha, diagModule_asAlgebraHom_single_tmul,
            show MonoidAlgebra.single (1 : ↥D) (1 : k) = (1 : k[↥D]) from rfl, one_smul,
            one_smul]
          exact (TensorProduct.smul_tmul' a p n).symm
        rw [← map_smul, TensorProduct.smul_tmul', e2, BalancedExtension.tmul_smul,
          diagBalancedExtension_f_algebraMap D a, ← Algebra.commutes]
        change BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
            ((algebraMap k k[G] a) * s')
            (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
              (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm (p ⊗ₜ[k] n)) =
          (algebraMap k k[G] a) • BalancedExtension.tmul
            (MonoidAlgebra.mapDomainRingHom k D.subtype) s'
            (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
              (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm (p ⊗ₜ[k] n))
        rw [BalancedExtension.smul_tmul]
      | add x y hx hy =>
        rw [map_add, smul_add, BalancedExtension.tmul_add, hx, hy, BalancedExtension.tmul_add,
          ← smul_add]
    have hz : z = ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
        (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv z) :=
      (LinearEquiv.symm_apply_apply _ _).symm
    rw [hz]
    exact key _

/-- The `ℤ`-bilinear map underlying the inverse intertwining map: a monomial
`single h c` sends `n` to the balanced tensor of `single h 1` against the diagonal
tensor of the inverse translate of `p` with `c • n`. -/
noncomputable def diagBalancedExtensionLambda (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    k[G] →ₗ[ℤ]
      N →ₗ[ℤ] BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N) :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k N := Module.compHom N (algebraMap k k[↥D])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  LinearMap.mk₂ ℤ
    (fun s n => Finsupp.sum s.coeff fun h c =>
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (MonoidAlgebra.single h 1)
        ((MonoidAlgebra.single h⁻¹ (1 : k) • p) ⊗ₜ[k] (c • n)))
    (by
      intro s₁ s₂ n
      classical
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index]
      · intro h _
        simp only [zero_smul, TensorProduct.tmul_zero]
        exact BalancedExtension.tmul_zero _
      · intro h _ c₁ c₂
        rw [add_smul, TensorProduct.tmul_add]
        exact BalancedExtension.tmul_add _ _ _)
    (by
      intro z s n
      have _hcomm : ∀ (c : k) (m : N), c • ((z : k) • m) = (z : k) • (c • m) := by
        intro c m
        change (algebraMap k k[↥D] c) • ((algebraMap k k[↥D] (z : k)) • m) =
          (algebraMap k k[↥D] (z : k)) • ((algebraMap k k[↥D] c) • m)
        have hsingle : ∀ c' : k, (algebraMap k k[↥D] c') =
            MonoidAlgebra.single (1 : ↥D) c' := fun c' => by simp
        rw [smul_smul, smul_smul, hsingle, hsingle, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, mul_comm c (z : k)]
      have hcomm2 : ∀ (c : k) (m : N), ((z : k) * c) • m = (z : k) • (c • m) := by
        intro c m
        change (algebraMap k k[↥D] ((z : k) * c)) • m =
          (algebraMap k k[↥D] (z : k)) • ((algebraMap k k[↥D] c) • m)
        rw [map_mul, smul_smul]
      rw [(Int.cast_smul_eq_zsmul k z s).symm, MonoidAlgebra.coeff_smul,
        Finsupp.sum_smul_index (fun i => by
          simp only [zero_smul, TensorProduct.tmul_zero]
          exact BalancedExtension.tmul_zero _), Finsupp.smul_sum]
      refine Finsupp.sum_congr (fun h _ => ?_)
      rw [hcomm2, TensorProduct.tmul_smul, (Int.cast_smul_eq_zsmul k z _).symm]
      exact diagBalancedExtension_tmul_smul D hP (z : k) (MonoidAlgebra.single h 1)
        ((MonoidAlgebra.single h⁻¹ (1 : k) • p) ⊗ₜ[k] (s.coeff h • n)))
    (by
      intro s n₁ n₂
      simp only [smul_add, TensorProduct.tmul_add, ← Finset.sum_add_distrib, Finsupp.sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      exact BalancedExtension.tmul_add _ _ _)
    (by
      intro z s n
      have hcomm : ∀ (c : k) (m : N), c • ((z : k) • m) = (z : k) • (c • m) := by
        intro c m
        change (algebraMap k k[↥D] c) • ((algebraMap k k[↥D] (z : k)) • m) =
          (algebraMap k k[↥D] (z : k)) • ((algebraMap k k[↥D] c) • m)
        have hsingle : ∀ c' : k, (algebraMap k k[↥D] c') =
            MonoidAlgebra.single (1 : ↥D) c' := fun c' => by simp
        rw [smul_smul, smul_smul, hsingle, hsingle, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, mul_comm c (z : k)]
      rw [(Int.cast_smul_eq_zsmul k z n).symm,
        (Int.cast_smul_eq_zsmul k z (Finsupp.sum s.coeff _)).symm, Finsupp.smul_sum]
      refine Finsupp.sum_congr (fun h _ => ?_)
      rw [hcomm, TensorProduct.tmul_smul]
      exact diagBalancedExtension_tmul_smul D hP (z : k) (MonoidAlgebra.single h 1)
        ((MonoidAlgebra.single h⁻¹ (1 : k) • p) ⊗ₜ[k] (s.coeff h • n)))


omit [Finite G] in
/-- Evaluation of the inverse intertwining kernel on a monomial scalar. -/
theorem diagBalancedExtensionLambda_single (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) (h : G) (c : k) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    diagBalancedExtensionLambda D hP p (MonoidAlgebra.single h c) n =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (MonoidAlgebra.single h 1)
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
          ((MonoidAlgebra.single h⁻¹ (1 : k) • p) ⊗ₜ[k] (c • n)))) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  change Finsupp.sum (MonoidAlgebra.single h c).coeff (fun h' c' =>
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (MonoidAlgebra.single h' 1)
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
          ((MonoidAlgebra.single h'⁻¹ (1 : k) • p) ⊗ₜ[k] (c' • n)))) =
    BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
      (MonoidAlgebra.single h 1)
      (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
        (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
        ((MonoidAlgebra.single h⁻¹ (1 : k) • p) ⊗ₜ[k] (c • n)))
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp only [zero_smul, TensorProduct.tmul_zero, map_zero]
  exact BalancedExtension.tmul_zero _


omit [Finite G] in
/-- Balancedness of the inverse intertwining kernel: moving a `k[↥D]`-scalar across
the balanced tensor product corresponds to the diagonal action on the second
factor. -/
theorem diagBalancedExtensionLambda_balanced (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) (r : k[↥D]) (s : k[G])
    (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    diagBalancedExtensionLambda D hP p (s * (MonoidAlgebra.mapDomainRingHom k D.subtype) r) n =
      diagBalancedExtensionLambda D hP p s (r • n)) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  have hsingle : ∀ c' : k, (algebraMap k k[↥D] c') =
      MonoidAlgebra.single (1 : ↥D) c' := fun c' => by simp
  induction r using MonoidAlgebra.induction_linear generalizing s n with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ =>
    rw [map_add (MonoidAlgebra.mapDomainRingHom k D.subtype), mul_add,
      map_add (diagBalancedExtensionLambda D hP p), LinearMap.add_apply, add_smul,
      map_add ((diagBalancedExtensionLambda D hP p) s), ih₁, ih₂]
  | single t d =>
    have hf : ∀ (t' : ↥D) (d' : k),
        (MonoidAlgebra.mapDomainRingHom k D.subtype) (MonoidAlgebra.single t' d') =
          MonoidAlgebra.single (D.subtype t') d' := by
      intro t' d'
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    induction s using MonoidAlgebra.induction_linear generalizing n with
    | zero => simp
    | add s₁ s₂ ih₁ ih₂ =>
      rw [add_mul, map_add (diagBalancedExtensionLambda D hP p), LinearMap.add_apply,
        map_add (diagBalancedExtensionLambda D hP p), LinearMap.add_apply, ih₁, ih₂]
    | single h c =>
      have hc : c • ((MonoidAlgebra.single t d) • n) =
          (MonoidAlgebra.single t (c * d)) • n := by
        change (algebraMap k k[↥D] c) • ((MonoidAlgebra.single t d) • n) = _
        rw [smul_smul, hsingle, MonoidAlgebra.single_mul_single, one_mul]
      have hc2 : (MonoidAlgebra.single t (c * d)) • n =
          (MonoidAlgebra.single t (1 : k)) • ((c * d) • n) := by
        have hdecomp : (MonoidAlgebra.single t (c * d) : k[↥D]) =
            MonoidAlgebra.single t 1 * MonoidAlgebra.single 1 (c * d) := by
          rw [MonoidAlgebra.single_mul_single, mul_one, one_mul]
        rw [hdecomp]
        change (MonoidAlgebra.single t 1 * MonoidAlgebra.single 1 (c * d)) • n =
          (MonoidAlgebra.single t (1 : k)) • ((algebraMap k k[↥D] (c * d)) • n)
        rw [hsingle, smul_smul]
      have hX : (MonoidAlgebra.single t (1 : k)) •
            ((MonoidAlgebra.single (h * D.subtype t)⁻¹ (1 : k)) • p) =
          (MonoidAlgebra.single h⁻¹ (1 : k)) • p := by
        have hgrp : D.subtype t * (h * D.subtype t)⁻¹ = h⁻¹ := by
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [hP, hf, smul_smul, MonoidAlgebra.single_mul_single, hgrp, mul_one]
      have hten2 : (MonoidAlgebra.single t (1 : k)) •
            (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
              (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
              ((MonoidAlgebra.single (h * D.subtype t)⁻¹ (1 : k) • p) ⊗ₜ[k] ((c * d) • n))) =
          ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
            (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
            ((MonoidAlgebra.single h⁻¹ (1 : k) • p) ⊗ₜ[k]
              ((MonoidAlgebra.single t (1 : k)) • ((c * d) • n))) := by
        apply ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.injective
        rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, diagModule_asAlgebraHom_single_tmul, hX, one_smul]
      rw [hf, MonoidAlgebra.single_mul_single,
        diagBalancedExtensionLambda_single, diagBalancedExtensionLambda_single, hc, hc2,
        ← hten2, BalancedExtension.tmul_smul, hf, MonoidAlgebra.single_mul_single, mul_one]


omit [Finite G] in
/-- Balancedness of the inverse intertwining kernel, in the form required by the
balanced tensor product universal property. -/
theorem diagBalancedExtensionLambda_balanced' (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    ∀ (a : k[↥D]) (m : BalancedExtension.Scalars
        (MonoidAlgebra.mapDomainRingHom k D.subtype)) (n : N),
      diagBalancedExtensionLambda D hP p (MulOpposite.op a • m) n
        = diagBalancedExtensionLambda D hP p m (a • n)) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  intro a m n
  exact diagBalancedExtensionLambda_balanced D hP p a (m : k[G]) n

omit [Finite G] in
/-- The inverse intertwining kernel is additive in the projective factor. -/
theorem diagBalancedExtensionLambda_add_p (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p₁ p₂ : P) (s : k[G]) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    diagBalancedExtensionLambda D hP (p₁ + p₂) s n =
      diagBalancedExtensionLambda D hP p₁ s n + diagBalancedExtensionLambda D hP p₂ s n) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  change Finsupp.sum s.coeff (fun h c =>
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (MonoidAlgebra.single h 1)
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
          ((MonoidAlgebra.single h⁻¹ (1 : k) • (p₁ + p₂)) ⊗ₜ[k] (c • n)))) =
    Finsupp.sum s.coeff (fun h c =>
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (MonoidAlgebra.single h 1)
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
          ((MonoidAlgebra.single h⁻¹ (1 : k) • p₁) ⊗ₜ[k] (c • n)))) +
    Finsupp.sum s.coeff (fun h c =>
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (MonoidAlgebra.single h 1)
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
          ((MonoidAlgebra.single h⁻¹ (1 : k) • p₂) ⊗ₜ[k] (c • n))))
  have hadd : ∀ (h : G) (c : k),
      ((MonoidAlgebra.single h⁻¹ (1 : k) : k[G]) • (p₁ + p₂)) ⊗ₜ[k] (c • n) =
        ((MonoidAlgebra.single h⁻¹ (1 : k) : k[G]) • p₁) ⊗ₜ[k] (c • n) +
          ((MonoidAlgebra.single h⁻¹ (1 : k) : k[G]) • p₂) ⊗ₜ[k] (c • n) := by
    intro h c
    rw [smul_add, TensorProduct.add_tmul]
  simp only [hadd, Finsupp.sum, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact BalancedExtension.tmul_add _ _ _

omit [Finite G] in
/-- The inverse intertwining kernel is `k`-linear in the projective factor. -/
theorem diagBalancedExtensionLambda_smul_p (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (a : k) (p : P) (s : k[G]) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    diagBalancedExtensionLambda D hP (a • p) s n = a • diagBalancedExtensionLambda D hP p s n) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  change Finsupp.sum s.coeff (fun h c =>
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (MonoidAlgebra.single h 1)
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
          ((MonoidAlgebra.single h⁻¹ (1 : k) • (a • p)) ⊗ₜ[k] (c • n)))) =
    a • Finsupp.sum s.coeff (fun h c =>
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (MonoidAlgebra.single h 1)
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
          ((MonoidAlgebra.single h⁻¹ (1 : k) • p) ⊗ₜ[k] (c • n))))
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun h _ => ?_)
  have hfac : (MonoidAlgebra.single h⁻¹ (1 : k) : k[G]) • (a • p) =
      a • ((MonoidAlgebra.single h⁻¹ (1 : k) : k[G]) • p) := by
    change (MonoidAlgebra.single h⁻¹ (1 : k) : k[G]) • ((algebraMap k k[G] a) • p) =
      (algebraMap k k[G] a) • ((MonoidAlgebra.single h⁻¹ (1 : k) : k[G]) • p)
    rw [smul_smul, smul_smul,
      show (algebraMap k k[G] a) = MonoidAlgebra.single (1 : G) a by simp,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, one_mul,
      mul_one, one_mul]
  rw [hfac, ← TensorProduct.smul_tmul', map_smul]
  exact diagBalancedExtension_tmul_smul D hP a (MonoidAlgebra.single h 1) _

omit [Finite G] in
/-- The inverse intertwining kernel absorbs `k`-scalars in the scalar factor. -/
theorem diagBalancedExtensionLambda_smul_scalar (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (a : k) (p : P) (s : k[G]) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    diagBalancedExtensionLambda D hP p ((algebraMap k k[G] a) * s) n
      = a • diagBalancedExtensionLambda D hP p s n) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  induction s using MonoidAlgebra.induction_linear generalizing n with
  | zero => simp
  | add s₁ s₂ ih₁ ih₂ =>
    rw [mul_add, map_add (diagBalancedExtensionLambda D hP p), LinearMap.add_apply,
      map_add (diagBalancedExtensionLambda D hP p), LinearMap.add_apply, smul_add, ih₁, ih₂]
  | single h c =>
    rw [show (algebraMap k k[G] a) = MonoidAlgebra.single (1 : G) a by simp,
      MonoidAlgebra.single_mul_single, one_mul,
        diagBalancedExtensionLambda_single, diagBalancedExtensionLambda_single]
    have hsm : (a * c) • n = a • (c • n) := by
      change (algebraMap k k[↥D] (a * c)) • n =
        (algebraMap k k[↥D] a) • ((algebraMap k k[↥D] c) • n)
      rw [map_mul, smul_smul]
    rw [hsm, TensorProduct.tmul_smul, map_smul]
    exact diagBalancedExtension_tmul_smul D hP a (MonoidAlgebra.single h 1) _


omit [Finite G] in
/-- The inverse intertwining kernel at the unit scalar. -/
theorem diagBalancedExtensionLambda_one (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    diagBalancedExtensionLambda D hP p 1 n =
      BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm
          (p ⊗ₜ[k] n))) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  have h1 : (1 : k[G]) = MonoidAlgebra.single (1 : G) (1 : k) := rfl
  rw [h1, diagBalancedExtensionLambda_single, inv_one, ← h1, one_smul, one_smul]

/-- The identification of the balanced extension's scalar type with `k[G]`, as a
`ℤ`-linear map. -/
noncomputable def diagBalancedExtensionScalarsSymm (D : Subgroup G) :
    BalancedExtension.Scalars (MonoidAlgebra.mapDomainRingHom k D.subtype) →ₗ[ℤ] k[G] where
  toFun := (BalancedExtension.Scalars.of
    (MonoidAlgebra.mapDomainRingHom k D.subtype)).symm
  map_add' x y := map_add _ x y
  map_smul' z x := map_zsmul _ z x

/-- The inverse intertwining kernel with the scalar factor taken in the balanced
extension's scalar type. -/
noncomputable def diagBalancedExtensionLambdaS (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    BalancedExtension.Scalars (MonoidAlgebra.mapDomainRingHom k D.subtype) →ₗ[ℤ]
      N →ₗ[ℤ] BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N)) :=
  (diagBalancedExtensionLambda D hP p).comp (diagBalancedExtensionScalarsSymm D)

omit [Finite G] in
/-- The scalar-type kernel at a pure scalar is the original kernel. -/
theorem diagBalancedExtensionLambdaS_of (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) (s : k[G]) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    diagBalancedExtensionLambdaS D hP p
        (BalancedExtension.Scalars.of (MonoidAlgebra.mapDomainRingHom k D.subtype) s) n =
      diagBalancedExtensionLambda D hP p s n) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  change diagBalancedExtensionLambda D hP p ((BalancedExtension.Scalars.of
      (MonoidAlgebra.mapDomainRingHom k D.subtype)).symm
      (BalancedExtension.Scalars.of (MonoidAlgebra.mapDomainRingHom k D.subtype) s)) n =
    diagBalancedExtensionLambda D hP p s n
  rw [AddEquiv.symm_apply_apply]

omit [Finite G] in
/-- Balancedness of the scalar-type kernel. -/
theorem diagBalancedExtensionLambdaS_balanced (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    ∀ (a : k[↥D]) (m : BalancedExtension.Scalars
        (MonoidAlgebra.mapDomainRingHom k D.subtype)) (n : N),
      diagBalancedExtensionLambdaS D hP p (MulOpposite.op a • m) n
        = diagBalancedExtensionLambdaS D hP p m (a • n)) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  intro a m n
  have h2 : (BalancedExtension.Scalars.of
      (MonoidAlgebra.mapDomainRingHom k D.subtype)).symm (MulOpposite.op a • m) =
      (BalancedExtension.Scalars.of
        (MonoidAlgebra.mapDomainRingHom k D.subtype)).symm m *
        (MonoidAlgebra.mapDomainRingHom k D.subtype) a := by
    have h1 : MulOpposite.op a • m =
        BalancedExtension.Scalars.of (MonoidAlgebra.mapDomainRingHom k D.subtype)
          ((BalancedExtension.Scalars.of
            (MonoidAlgebra.mapDomainRingHom k D.subtype)).symm m *
            (MonoidAlgebra.mapDomainRingHom k D.subtype) a) := by
      conv_lhs => rw [← AddEquiv.apply_symm_apply
        (BalancedExtension.Scalars.of (MonoidAlgebra.mapDomainRingHom k D.subtype)) m]
      rw [BalancedExtension.Scalars.op_smul_of]
    rw [h1, AddEquiv.symm_apply_apply]
  change diagBalancedExtensionLambda D hP p ((BalancedExtension.Scalars.of
      (MonoidAlgebra.mapDomainRingHom k D.subtype)).symm (MulOpposite.op a • m)) n =
    diagBalancedExtensionLambda D hP p ((BalancedExtension.Scalars.of
      (MonoidAlgebra.mapDomainRingHom k D.subtype)).symm m) (a • n)
  rw [h2]
  exact diagBalancedExtensionLambda_balanced D hP p a
    ((BalancedExtension.Scalars.of (MonoidAlgebra.mapDomainRingHom k D.subtype)).symm m) n

omit [Finite G] in
/-- The lifted inverse intertwining kernel on pure tensors. -/
theorem diagBalancedExtensionLift_tmul (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) (s : k[G]) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    BalancedTensorProduct.lift (diagBalancedExtensionLambdaS D hP p)
      (diagBalancedExtensionLambdaS_balanced D hP p)
        (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) s n) =
      diagBalancedExtensionLambda D hP p s n) := by
  rw [BalancedExtension.tmul_def, BalancedTensorProduct.lift_tmul]
  exact diagBalancedExtensionLambdaS_of D hP p s n

/-- The inverse intertwining map, as a `k`-bilinear map out of the projective factor and
the balanced extension: on pure tensors it is the inverse intertwining kernel. -/
noncomputable def diagBalancedExtensionBilinInv (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N)) :=
      Module.compHom _ (algebraMap k k[G])
    P →ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N →ₗ[k]
      BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N)) :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k N := Module.compHom N (algebraMap k k[↥D])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
      (diagModule (k := k) (G := ↥D) P N)) :=
    Module.compHom _ (algebraMap k k[G])
  LinearMap.mk₂ k
    (fun p => BalancedTensorProduct.lift (diagBalancedExtensionLambdaS D hP p)
        (diagBalancedExtensionLambdaS_balanced D hP p))
    (fun p₁ p₂ x => by
      induction x using BalancedExtension.induction_on with
      | tmul s n =>
        rw [diagBalancedExtensionLift_tmul,
          diagBalancedExtensionLift_tmul, diagBalancedExtensionLift_tmul]
        exact diagBalancedExtensionLambda_add_p D hP p₁ p₂ s n
      | add x y ihx ihy =>
        rw [map_add, map_add, map_add, ihx, ihy]
        exact add_add_add_comm _ _ _ _)
    (fun a p x => by
      induction x using BalancedExtension.induction_on with
      | tmul s n =>
        rw [diagBalancedExtensionLift_tmul, diagBalancedExtensionLift_tmul]
        exact diagBalancedExtensionLambda_smul_p D hP a p s n
      | add x y ihx ihy =>
        rw [map_add, map_add, smul_add, ihx, ihy])
    (fun p x y => map_add _ _ _)
    (fun a p x => by
      change BalancedTensorProduct.lift (diagBalancedExtensionLambdaS D hP p)
        (diagBalancedExtensionLambdaS_balanced D hP p)
          ((algebraMap k k[G] a) • x) =
        (algebraMap k k[G] a) • BalancedTensorProduct.lift (diagBalancedExtensionLambdaS D hP p)
          (diagBalancedExtensionLambdaS_balanced D hP p) x
      induction x using BalancedExtension.induction_on with
      | tmul s n =>
        rw [BalancedExtension.smul_tmul,
          diagBalancedExtensionLift_tmul, diagBalancedExtensionLift_tmul]
        exact diagBalancedExtensionLambda_smul_scalar D hP a p s n
      | add x y ihx ihy =>
        rw [smul_add, map_add, map_add, smul_add, ihx, ihy])

omit [Finite G] in
/-- The inverse intertwining bilinear map on pure tensors is the kernel. -/
theorem diagBalancedExtensionBilinInv_tmul (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) (s : k[G]) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N)) :=
      Module.compHom _ (algebraMap k k[G])
    diagBalancedExtensionBilinInv D hP p
        (BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) s n) =
      diagBalancedExtensionLambda D hP p s n) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  let : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  let : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
      (diagModule (k := k) (G := ↥D) P N)) :=
    Module.compHom _ (algebraMap k k[G])
  exact diagBalancedExtensionLift_tmul D hP p s n


omit [Finite G] in
/-- The inverse intertwining kernel intertwines the diagonal monomial action. -/
theorem diagBalancedExtensionLambda_diag_smul (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (g : G) (p : P) (s : k[G]) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    diagBalancedExtensionLambda D hP ((MonoidAlgebra.single g (1 : k)) • p)
        ((MonoidAlgebra.single g (1 : k)) * s) n =
      (MonoidAlgebra.single g (1 : k)) • diagBalancedExtensionLambda D hP p s n) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  induction s using MonoidAlgebra.induction_linear generalizing n with
  | zero => simp
  | add s₁ s₂ ih₁ ih₂ =>
    rw [mul_add, map_add (diagBalancedExtensionLambda D hP ((MonoidAlgebra.single g (1 : k)) • p)),
      LinearMap.add_apply, map_add (diagBalancedExtensionLambda D hP p),
        LinearMap.add_apply, smul_add,
      ih₁, ih₂]
  | single h c =>
    have hten : (MonoidAlgebra.single (g * h)⁻¹ (1 : k) : k[G]) •
          ((MonoidAlgebra.single g (1 : k)) • p) =
        (MonoidAlgebra.single h⁻¹ (1 : k)) • p := by
      have hgrp : (g * h)⁻¹ * g = h⁻¹ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [smul_smul, MonoidAlgebra.single_mul_single, hgrp, mul_one]
    rw [MonoidAlgebra.single_mul_single, one_mul,
      diagBalancedExtensionLambda_single, diagBalancedExtensionLambda_single,
      hten, BalancedExtension.smul_tmul, MonoidAlgebra.single_mul_single, mul_one]

omit [Finite G] in
/-- The inverse intertwining bilinear map intertwines the diagonal monomial action. -/
theorem diagBalancedExtensionBilinInv_diag_smul (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (g : G) (p : P)
    (x : BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N)) :=
      Module.compHom _ (algebraMap k k[G])
    diagBalancedExtensionBilinInv D hP ((MonoidAlgebra.single g (1 : k)) • p)
        ((MonoidAlgebra.single g (1 : k)) • x) =
      (MonoidAlgebra.single g (1 : k)) • diagBalancedExtensionBilinInv D hP p x) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  let : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  let : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
      (diagModule (k := k) (G := ↥D) P N)) :=
    Module.compHom _ (algebraMap k k[G])
  induction x using BalancedExtension.induction_on with
  | tmul s n =>
    rw [BalancedExtension.smul_tmul,
      diagBalancedExtensionBilinInv_tmul, diagBalancedExtensionBilinInv_tmul]
    exact diagBalancedExtensionLambda_diag_smul D hP g p s n
  | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]

omit [Finite G] in
/-- The forward intertwining map on pure tensors of the balanced extension. -/
theorem diagBalancedExtensionFwd_tmul (D : Subgroup G) {P : Type u} [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (s : k[G]) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
        (fun _ _ => rfl)
    ∀ z : diagModule (k := k) (G := ↥D) P N,
      diagBalancedExtensionFwd D hP (BalancedExtension.tmul
          (MonoidAlgebra.mapDomainRingHom k D.subtype) s z) =
        s • diagBalancedExtensionPsi D hP z) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G]
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
      (fun _ _ => rfl)
  intro z
  exact BalancedExtension.lift_tmul _ _ _

omit [Finite G] in
/-- The semilinear intertwining map on pure tensors. -/
theorem diagBalancedExtensionPsi_tmul (D : Subgroup G) {P : Type u} [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
        (fun _ _ => rfl)
    diagBalancedExtensionPsi D hP (p ⊗ₜ[k] n) =
      (((Representation.ofModule' (k := k) (G := G) P).tprod
        (Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
            N))).asModuleEquiv.symm)
        (p ⊗ₜ[k] BalancedExtension.tmul
          (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 n)) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G]
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
      (fun _ _ => rfl)
  exact TensorProduct.lift.tmul _ _

omit [Finite G] in
/-- The semilinear intertwining map on pure tensors, transported through the
canonical identification. -/
theorem diagBalancedExtensionPsi_symm_tmul (D : Subgroup G) {P : Type u}
    [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P) (n : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    letI : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      Module.compHom _ (algebraMap k k[G])
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
        (fun _ _ => rfl)
    diagBalancedExtensionPsi D hP
        ((((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm)
          (p ⊗ₜ[k] n)) =
      (((Representation.ofModule' (k := k) (G := G) P).tprod
        (Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
            N))).asModuleEquiv.symm)
        (p ⊗ₜ[k] BalancedExtension.tmul
          (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 n)) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : Module k (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    Module.compHom _ (algebraMap k k[G])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G]
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
      (fun _ _ => rfl)
  exact TensorProduct.lift.tmul _ _

end DiagBalancedExtension

end TauCeti
