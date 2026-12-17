/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DiagonalTensor

/-!
# Diagonal tensor products over balanced extensions: the forward comparison map

For a subgroup `D` of a finite group `G`, the diagonal tensor product over `k` of a
`k[G]`-module `P` with a balanced extension along the inclusion `D → G` is a balanced
extension of the diagonal tensor product. This file constructs the forward comparison
map, the balanced extension of `p ⊗ n ↦ p ⊗ (1 ⊗ₜ n)`, and the computation lemmas for
it. The `ℤ`-bilinear form defining the inverse map and the inverse-side lemmas are in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/DiagBalancedExtension.lean`.

## Main results

* `TauCeti.diagBalancedExtensionFwd`: the forward comparison map.
* `TauCeti.diagBalancedExtensionPsi`: the map underlying the forward comparison.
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
@[expose]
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
@[expose]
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
