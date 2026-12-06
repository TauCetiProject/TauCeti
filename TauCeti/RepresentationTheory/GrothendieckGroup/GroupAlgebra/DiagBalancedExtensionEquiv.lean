/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DiagBalancedExtension
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DiagonalTensor
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.CartanInduction

/-!
# Diagonal tensor products over balanced extensions: the equivalence

For a subgroup `D` of a finite group `G`, the diagonal tensor product over `k` of a
`k[G]`-module `P` with a balanced extension along the inclusion `D → G` is a balanced
extension of the diagonal tensor product; the comparison maps of
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/DiagBalancedExtension.lean`
are mutually inverse, giving a `k[G]`-linear equivalence. At the trivial module the
diagonal factor collapses, and on `K₀` this identifies the diagonal tensor product with
the induced trivial class as projective induction after projective restriction.

## Main results

* `TauCeti.diagBalancedExtensionEquiv`: the equivalence of the two presentations.
* `TauCeti.diagModuleTrivEquiv`: the diagonal tensor product with the trivial module is
  the module itself.
* `TauCeti.diagTensorK0_indK0_of_trivial`: the intertwining identity on `K₀`.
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

/-- The inverse intertwining map, as a `k[G]`-linear map out of the diagonal tensor
product with the balanced extension. -/
noncomputable def diagBalancedExtensionInv (D : Subgroup G) {P : Type u}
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
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
        (fun _ _ => rfl)
    diagModule (k := k) (G := G) P
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) →ₗ[k[G]]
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
  letI : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  letI : IsScalarTower k k[G]
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
      (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) (fun _ _ => rfl)
  { toFun := TensorProduct.lift (diagBalancedExtensionBilinInv D hP),
    map_add' := map_add _,
    map_smul' := by
      intro r z
      have key : ∀ (r : k[G]) (w : P ⊗[k]
          BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N),
          TensorProduct.lift (diagBalancedExtensionBilinInv D hP)
              (((Representation.ofModule' (k := k) (G := G) P).tprod
                (Representation.ofModule' (k := k) (G := G)
                  (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
                    N))).asAlgebraHom r w) =
            r • TensorProduct.lift (diagBalancedExtensionBilinInv D hP) w := by
        intro r w
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, ← add_smul]
        | single g c =>
          induction w using TensorProduct.inductionOn with
          | tmul p x =>
            have hcc : ∀ y : BalancedExtension
                  (MonoidAlgebra.mapDomainRingHom k D.subtype)
                  (diagModule (k := k) (G := ↥D) P N),
                c • ((MonoidAlgebra.single g (1 : k)) • y) =
                  (MonoidAlgebra.single g c) • y := by
              intro y
              change (algebraMap k k[G] c) • ((MonoidAlgebra.single g (1 : k)) • y) =
                (MonoidAlgebra.single g c) • y
              rw [smul_smul,
                show (algebraMap k k[G] c) = MonoidAlgebra.single (1 : G) c by simp,
                MonoidAlgebra.single_mul_single, one_mul, mul_one]
            rw [diagModule_asAlgebraHom_single_tmul, map_smul, TensorProduct.lift.tmul,
              diagBalancedExtensionBilinInv_diag_smul]
            exact hcc _
          | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
      change TensorProduct.lift (diagBalancedExtensionBilinInv D hP)
          (((Representation.ofModule' (k := k) (G := G) P).tprod
            (Representation.ofModule' (k := k) (G := G)
              (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
                N))).asAlgebraHom r z) =
        r • TensorProduct.lift (diagBalancedExtensionBilinInv D hP) z
      exact key r z }


omit [Finite G] in
/-- The canonical identification of a diagonal tensor module with the plain tensor
product is the identity on pure tensors, at the ambient group. -/
theorem diagBalancedExtension_asModuleEquiv_symm_tmul (_D : Subgroup G) {P : Type u}
    [AddCommGroup P]
    [Module k[G] P] {N : Type u} [AddCommGroup N] [Module k[G] N] (u : P) (v : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[G])
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := N) (fun _ _ => rfl)
    (((Representation.ofModule' (k := k) (G := G) P).tprod
      (Representation.ofModule' (k := k) (G := G) N)).asModuleEquiv.symm)
      (u ⊗ₜ[k] v) = u ⊗ₜ[k] v) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[G])
  let : IsScalarTower k k[G] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
  let : IsScalarTower k k[G] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := N) (fun _ _ => rfl)
  rfl

omit [Finite G] in
/-- The canonical identification of a diagonal tensor module with the plain tensor
product is the identity on pure tensors, at the subgroup. -/
theorem diagBalancedExtension_asModuleEquiv_symm_tmul' (D : Subgroup G) {P : Type u}
    [AddCommGroup P]
    [Module k[G] P] [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (u : P) (v : N) :
    (letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k N := Module.compHom N (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] N :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
    (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
      (Representation.ofModule' (k := k) (G := ↥D) N)).asModuleEquiv.symm)
      (u ⊗ₜ[k] v) = u ⊗ₜ[k] v) := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k N := Module.compHom N (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] N :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := N) (fun _ _ => rfl)
  rfl

omit [Finite G] in
/-- The inverse intertwining map on pure tensors is the inverse intertwining
bilinear map. -/
theorem diagBalancedExtensionInv_tmul (D : Subgroup G) {P : Type u} [AddCommGroup P] [Module k[G] P]
    [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x)
    {N : Type u} [AddCommGroup N] [Module k[↥D] N] (p : P)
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
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
        (fun _ _ => rfl)
    diagBalancedExtensionInv D hP (p ⊗ₜ[k] x) = diagBalancedExtensionBilinInv D hP p x) := by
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
/-- The forward intertwining map is a left inverse of the inverse intertwining map. -/
theorem diagBalancedExtensionFwd_comp_diagBalancedExtensionInv (D : Subgroup G) {P : Type u}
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
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
        (fun _ _ => rfl)
    ∀ y : diagModule (k := k) (G := G) P
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N),
      diagBalancedExtensionFwd D hP (diagBalancedExtensionInv D hP y) = y) := by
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
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul p x =>
    rw [diagBalancedExtensionInv_tmul]
    induction x using BalancedExtension.induction_on with
    | tmul s n =>
      rw [diagBalancedExtensionBilinInv_tmul]
      induction s using MonoidAlgebra.induction_linear generalizing n with
      | zero =>
        simp only [map_zero, LinearMap.zero_apply, BalancedExtension.zero_tmul,
          TensorProduct.tmul_zero]; rfl
      | add s₁ s₂ ih₁ ih₂ =>
        have e1 : diagBalancedExtensionLambda D hP p (s₁ + s₂) n =
            diagBalancedExtensionLambda D hP p s₁ n + diagBalancedExtensionLambda D hP p s₂ n := by
          rw [map_add (diagBalancedExtensionLambda D hP p), LinearMap.add_apply]
        have e2 : diagBalancedExtensionFwd D hP (diagBalancedExtensionLambda D hP p s₁ n +
              diagBalancedExtensionLambda D hP p s₂ n) =
            diagBalancedExtensionFwd D hP (diagBalancedExtensionLambda D hP p s₁ n) +
              diagBalancedExtensionFwd D hP
                (diagBalancedExtensionLambda D hP p s₂ n) := map_add _ _ _
        have e3 : BalancedExtension.tmul
              (MonoidAlgebra.mapDomainRingHom k D.subtype) (s₁ + s₂) n =
            BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) s₁ n +
              BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
                s₂ n := BalancedExtension.add_tmul _ _ _
        have e4 : p ⊗ₜ[k] (BalancedExtension.tmul
              (MonoidAlgebra.mapDomainRingHom k D.subtype) s₁ n +
              BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
                s₂ n) =
            p ⊗ₜ[k] BalancedExtension.tmul
              (MonoidAlgebra.mapDomainRingHom k D.subtype) s₁ n +
              p ⊗ₜ[k] BalancedExtension.tmul
                (MonoidAlgebra.mapDomainRingHom k D.subtype) s₂ n :=
          TensorProduct.tmul_add _ _ _
        rw [e1, e2, e3, e4, ih₁, ih₂]; rfl
      | single h c =>
        have htr : ∀ x : diagModule (k := k) (G := G) P
              (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N),
            (MonoidAlgebra.single h (1 : k)) • x =
              (((Representation.ofModule' (k := k) (G := G) P).tprod
                (Representation.ofModule' (k := k) (G := G)
                  (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
                    N))).asModuleEquiv.symm)
                (((Representation.ofModule' (k := k) (G := G) P).tprod
                  (Representation.ofModule' (k := k) (G := G)
                    (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
                      N))).asAlgebraHom (MonoidAlgebra.single h (1 : k))
                  (((Representation.ofModule' (k := k) (G := G) P).tprod
                    (Representation.ofModule' (k := k) (G := G)
                      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
                        N))).asModuleEquiv x)) := by
          intro x
          have e := Representation.asModuleEquiv_map_smul
            (ρ := (Representation.ofModule' (k := k) (G := G) P).tprod
              (Representation.ofModule' (k := k) (G := G)
                (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)))
            (MonoidAlgebra.single h (1 : k)) x
          rw [← e]
          exact (LinearEquiv.symm_apply_apply _ _).symm
        have hu : (MonoidAlgebra.single h (1 : k)) •
              ((MonoidAlgebra.single h⁻¹ (1 : k)) • p) = p := by
          rw [smul_smul, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
            show (MonoidAlgebra.single (1 : G) (1 : k) : k[G]) = 1 from rfl, one_smul]
        have hf : (MonoidAlgebra.mapDomainRingHom k D.subtype) (algebraMap k k[↥D] c) =
            algebraMap k k[G] c := by
          rw [show (algebraMap k k[↥D] c) = MonoidAlgebra.single (1 : ↥D) c by simp,
            MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
            show D.subtype (1 : ↥D) = (1 : G) by simp]
          simp
        have hv : (MonoidAlgebra.single h (1 : k)) •
              BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1
                (c • n) =
            BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
              (MonoidAlgebra.single h c) n := by
          rw [BalancedExtension.smul_tmul, mul_one]
          change BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
              (MonoidAlgebra.single h (1 : k)) ((algebraMap k k[↥D] c) • n) =
            BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype)
              (MonoidAlgebra.single h c) n
          rw [BalancedExtension.tmul_smul, hf,
            show (algebraMap k k[G] c) = MonoidAlgebra.single (1 : G) c by simp,
            MonoidAlgebra.single_mul_single, mul_one, one_mul]
        rw [diagBalancedExtensionLambda_single, diagBalancedExtensionFwd_tmul,
          diagBalancedExtensionPsi_symm_tmul, htr,
          LinearEquiv.apply_symm_apply, diagModule_asAlgebraHom_single_tmul, one_smul,
          hu, hv, diagBalancedExtension_asModuleEquiv_symm_tmul D]
    | add x y ihx ihy =>
      have e1 : diagBalancedExtensionBilinInv D hP p (x + y) =
          diagBalancedExtensionBilinInv D hP p x +
            diagBalancedExtensionBilinInv D hP p y := map_add _ _ _
      have e2 : diagBalancedExtensionFwd D hP (diagBalancedExtensionBilinInv D hP p x +
          diagBalancedExtensionBilinInv D hP p y) =
          diagBalancedExtensionFwd D hP (diagBalancedExtensionBilinInv D hP p x) +
            diagBalancedExtensionFwd D hP (diagBalancedExtensionBilinInv D hP p y) := map_add _ _ _
      have e3 : p ⊗ₜ[k] (x + y) = p ⊗ₜ[k] x + p ⊗ₜ[k] y :=
        TensorProduct.tmul_add _ _ _
      rw [e1, e2, e3, ihx, ihy]; rfl
  | add x y ihx ihy =>
    have e1 : diagBalancedExtensionInv D hP (x + y) = diagBalancedExtensionInv D hP x +
      diagBalancedExtensionInv D hP y := map_add _ _ _
    have e2 : diagBalancedExtensionFwd D hP (diagBalancedExtensionInv D hP x +
          diagBalancedExtensionInv D hP y) =
        diagBalancedExtensionFwd D hP (diagBalancedExtensionInv D hP x) +
          diagBalancedExtensionFwd D hP (diagBalancedExtensionInv D hP y) := map_add _ _ _
    rw [e1, e2, ihx, ihy]; rfl

omit [Finite G] in
/-- The inverse intertwining map is a left inverse of the forward intertwining map. -/
theorem diagBalancedExtensionInv_comp_diagBalancedExtensionFwd (D : Subgroup G) {P : Type u}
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
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
        (fun _ _ => rfl)
    ∀ z : BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N),
      diagBalancedExtensionInv D hP (diagBalancedExtensionFwd D hP z) = z) := by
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
  have h1 : ∀ z : diagModule (k := k) (G := ↥D) P N,
      diagBalancedExtensionInv D hP (diagBalancedExtensionPsi D hP z) =
        BalancedExtension.tmul (MonoidAlgebra.mapDomainRingHom k D.subtype) 1 z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p n =>
      rw [diagBalancedExtensionPsi_tmul, diagBalancedExtension_asModuleEquiv_symm_tmul D,
        diagBalancedExtensionInv_tmul,
        diagBalancedExtensionBilinInv_tmul,
        diagBalancedExtensionLambda_one, diagBalancedExtension_asModuleEquiv_symm_tmul' D hP]
    | add x y ihx ihy =>
      have e1 : diagBalancedExtensionPsi D hP (x + y) = diagBalancedExtensionPsi D hP x +
        diagBalancedExtensionPsi D hP y := map_add _ _ _
      have e2 : diagBalancedExtensionInv D hP (diagBalancedExtensionPsi D hP x +
          diagBalancedExtensionPsi D hP y) =
          diagBalancedExtensionInv D hP (diagBalancedExtensionPsi D hP x) +
          diagBalancedExtensionInv D hP (diagBalancedExtensionPsi D hP y) :=
        map_add _ _ _
      rw [e1, e2, ihx, ihy]
      exact (BalancedExtension.tmul_add _ _ _).symm
  intro z
  induction z using BalancedExtension.induction_on with
  | tmul s z' =>
    rw [diagBalancedExtensionFwd_tmul, map_smul, h1, BalancedExtension.smul_tmul, mul_one]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- **The balanced-extension/diagonal-tensor intertwining**: tensoring with a module
over the subgroup and then extending scalars to the ambient group is the same as
extending scalars of the diagonal tensor product. -/
noncomputable def diagBalancedExtensionEquiv (D : Subgroup G) {P : Type u}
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
    letI : IsScalarTower k k[G] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := P) (fun _ _ => rfl)
    letI : IsScalarTower k k[G]
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G])
        (M := BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N)
        (fun _ _ => rfl)
    diagModule (k := k) (G := G) P
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) N) ≃ₗ[k[G]]
      BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        (diagModule (k := k) (G := ↥D) P N)) :=
  LinearEquiv.ofLinearMap (diagBalancedExtensionInv D hP) (diagBalancedExtensionFwd D hP)
    (LinearMap.ext fun z => diagBalancedExtensionInv_comp_diagBalancedExtensionFwd D hP z)
    (LinearMap.ext fun y => diagBalancedExtensionFwd_comp_diagBalancedExtensionInv D hP y)

omit [Finite G] in
/-- The bilinear map underlying the identification of the diagonal tensor
product over the subgroup with the trivial module: a pure tensor `p ⊗ₜ t` is
sent to the scalar `t` times `p`. The first factor carries the `k`-structure
induced from `k[G]`. -/
noncomputable def diagModuleTrivBilin (D : Subgroup G) {P : Type u} [AddCommGroup P]
    [Module k[G] P] [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x) :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k (Representation.trivial k ↥D k).asModule :=
      Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
        (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
    P →ₗ[k] (Representation.trivial k ↥D k).asModule →ₗ[k] P :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k (Representation.trivial k ↥D k).asModule :=
    Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
      (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
  LinearMap.mk₂ k
    (fun (p : P) (t : (Representation.trivial k ↥D k).asModule) =>
      (Representation.trivial k ↥D k).asModuleEquiv t • p)
    (fun p t₁ t₂ => by rw [smul_add])
    (fun c p t => by exact smul_comm _ _ _)
    (fun p₁ p₂ t => by rw [map_add, add_smul])
    (fun c p t => by
      have h : (Representation.trivial k ↥D k).asModuleEquiv (c • t) =
          c • (Representation.trivial k ↥D k).asModuleEquiv t := by
        have key := Representation.asModuleEquiv_symm_map_smul
          (ρ := Representation.trivial k ↥D k) c
          ((Representation.trivial k ↥D k).asModuleEquiv t)
        rw [LinearEquiv.symm_apply_apply] at key
        have h3 : (Representation.trivial k ↥D k).asModuleEquiv
            ((algebraMap k k[↥D] c) • t) =
            c • (Representation.trivial k ↥D k).asModuleEquiv t := by
          rw [← key, LinearEquiv.apply_symm_apply]
        exact h3
      rw [h, smul_eq_mul, ← smul_smul])

omit [Finite G] in
/-- The forward map identifying the diagonal tensor product over the subgroup
with the trivial module with the first factor: `p ⊗ₜ t` is sent to the scalar
`t` times `p`. -/
noncomputable def diagModuleTrivFwd (D : Subgroup G) {P : Type u} [AddCommGroup P]
    [Module k[G] P] [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x) :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k (Representation.trivial k ↥D k).asModule :=
      Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
        (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
    diagModule (k := k) (G := ↥D) P (Representation.trivial k ↥D k).asModule
      →ₗ[k[↥D]] P :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k (Representation.trivial k ↥D k).asModule :=
    Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
      (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
  { toFun := fun z => TensorProduct.lift (diagModuleTrivBilin D hP)
      (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
        (Representation.ofModule' (k := k) (G := ↥D)
          (Representation.trivial k ↥D k).asModule)).asModuleEquiv z),
    map_add' := by
      intro x y
      rw [map_add, map_add],
    map_smul' := by
      intro r z
      have key : ∀ (r : k[↥D]) (w : P ⊗[k] (Representation.trivial k ↥D k).asModule),
          TensorProduct.lift (diagModuleTrivBilin D hP)
              (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
                (Representation.ofModule' (k := k) (G := ↥D)
                  (Representation.trivial k ↥D k).asModule)).asAlgebraHom r w) =
            r • TensorProduct.lift (diagModuleTrivBilin D hP) w := by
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
            change c • ((Representation.trivial k ↥D k).asModuleEquiv t •
              (MonoidAlgebra.single g (1 : k) • p)) =
              (MonoidAlgebra.single g c) • ((Representation.trivial k ↥D k).asModuleEquiv t • p)
            have h1 : ∀ s : k, algebraMap k k[↥D] s =
                MonoidAlgebra.single (1 : ↥D) s := fun s => by simp
            have hsm : ∀ (s : k) (y : P), s • y =
                (MonoidAlgebra.single (1 : ↥D) s) • y := fun s y =>
              (IsScalarTower.algebraMap_smul (A := k[↥D]) s y).symm.trans
                (congrArg (· • y) (h1 s))
            rw [smul_smul, hsm, ← mul_smul, MonoidAlgebra.single_mul_single, mul_one,
              one_mul, hsm, ← mul_smul, MonoidAlgebra.single_mul_single, mul_one]
          | add w₁ w₂ hw₁ hw₂ =>
            rw [map_add, map_add, hw₁, hw₂, map_add, smul_add]
      have e1 := Representation.asModuleEquiv_map_smul
        (ρ := ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D)
            (Representation.trivial k ↥D k).asModule))) r z
      change TensorProduct.lift (diagModuleTrivBilin D hP)
          (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
            (Representation.ofModule' (k := k) (G := ↥D)
              (Representation.trivial k ↥D k).asModule)).asModuleEquiv (r • z)) =
        r • TensorProduct.lift (diagModuleTrivBilin D hP)
          (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
            (Representation.ofModule' (k := k) (G := ↥D)
              (Representation.trivial k ↥D k).asModule)).asModuleEquiv z)
      rw [e1]
      exact key r _ }

omit [Finite G] in
/-- The inverse of the forward map identifying the diagonal tensor product over
the subgroup with the trivial module with the first factor: `p` is sent to
`p ⊗ₜ 1`. -/
noncomputable def diagModuleTrivInv (D : Subgroup G) {P : Type u} [AddCommGroup P]
    [Module k[G] P] [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x) :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k (Representation.trivial k ↥D k).asModule :=
      Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
        (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
    P →ₗ[k[↥D]] diagModule (k := k) (G := ↥D) P
      (Representation.trivial k ↥D k).asModule :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k (Representation.trivial k ↥D k).asModule :=
    Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
      (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
  { toFun := fun p => ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
      (Representation.ofModule' (k := k) (G := ↥D)
        (Representation.trivial k ↥D k).asModule)).asModuleEquiv.symm
        (p ⊗ₜ[k] (Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k)),
    map_add' := by
      intro x y
      rw [TensorProduct.add_tmul, map_add],
    map_smul' := by
      intro r p
      have key : ∀ (r : k[↥D]) (p : P),
          ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
            (Representation.ofModule' (k := k) (G := ↥D)
              (Representation.trivial k ↥D k).asModule)).asAlgebraHom r
            (p ⊗ₜ[k] (Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k)) =
          (r • p) ⊗ₜ[k] (Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k) := by
        intro r p
        induction r using MonoidAlgebra.induction_linear with
        | zero =>
          rw [map_zero, zero_smul]
          exact (TensorProduct.zero_tmul ..).symm
        | add a b ha hb =>
          rw [map_add, LinearMap.add_apply, ha, hb, add_smul,
            ← TensorProduct.add_tmul]
        | single g c =>
          rw [diagModule_asAlgebraHom_single_tmul, single_smul_trivial,
            show c • ((MonoidAlgebra.single g (1 : k) • p) ⊗ₜ[k]
                (Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k)) =
              (c • (MonoidAlgebra.single g (1 : k) • p)) ⊗ₜ[k]
                (Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k) from rfl]
          have h1 : ∀ s : k, algebraMap k k[↥D] s =
              MonoidAlgebra.single (1 : ↥D) s := fun s => by simp
          have hsm : ∀ (s : k) (y : P), s • y =
              (MonoidAlgebra.single (1 : ↥D) s) • y := fun s y =>
            (IsScalarTower.algebraMap_smul (A := k[↥D]) s y).symm.trans
              (congrArg (· • y) (h1 s))
          rw [hsm, ← mul_smul, MonoidAlgebra.single_mul_single, mul_one, one_mul]
      change ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
        (Representation.ofModule' (k := k) (G := ↥D)
          (Representation.trivial k ↥D k).asModule)).asModuleEquiv.symm
          ((r • p) ⊗ₜ[k] (Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k)) =
        r • ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D)
            (Representation.trivial k ↥D k).asModule)).asModuleEquiv.symm
          (p ⊗ₜ[k] (Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k))
      rw [LinearEquiv.symm_apply_eq, Representation.asModuleEquiv_map_smul,
        LinearEquiv.apply_symm_apply, key] }

omit [Finite G] in
/-- The forward diagonal-trivial map is a left inverse of its inverse. -/
theorem diagModuleTriv_fwd_inv (D : Subgroup G) {P : Type u} [AddCommGroup P]
    [Module k[G] P] [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x) :
    ∀ (p : P), diagModuleTrivFwd D hP (diagModuleTrivInv D hP p) = p := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k (Representation.trivial k ↥D k).asModule :=
    Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
      (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
  intro p
  change TensorProduct.lift (diagModuleTrivBilin D hP)
      (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
        (Representation.ofModule' (k := k) (G := ↥D)
          (Representation.trivial k ↥D k).asModule)).asModuleEquiv
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D)
            (Representation.trivial k ↥D k).asModule)).asModuleEquiv.symm
          (p ⊗ₜ[k] (Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k)))) = p
  rw [LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul]
  change (Representation.trivial k ↥D k).asModuleEquiv
    ((Representation.trivial k ↥D k).asModuleEquiv.symm (1 : k)) • p = p
  rw [LinearEquiv.apply_symm_apply, one_smul]

omit [Finite G] in
/-- The inverse diagonal-trivial map is a left inverse of the forward map. -/
theorem diagModuleTriv_inv_fwd (D : Subgroup G) {P : Type u} [AddCommGroup P]
    [Module k[G] P] [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x) :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k (Representation.trivial k ↥D k).asModule :=
      Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
        (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
    ∀ (z : diagModule (k := k) (G := ↥D) P (Representation.trivial k ↥D k).asModule),
      diagModuleTrivInv D hP (diagModuleTrivFwd D hP z) = z := by
  let : Module k P := Module.compHom P (algebraMap k k[G])
  let : Module k (Representation.trivial k ↥D k).asModule :=
    Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
  let : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  let : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
      (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
  have ht0 : ∀ s : k, s • ((Representation.trivial k ↥D k).asModuleEquiv).symm
        (1 : k) =
      ((Representation.trivial k ↥D k).asModuleEquiv).symm s := by
    intro s
    have h1 : algebraMap k k[↥D] s = MonoidAlgebra.single (1 : ↥D) s := by simp
    apply (Representation.trivial k ↥D k).asModuleEquiv.injective
    change (Representation.trivial k ↥D k).asModuleEquiv ((algebraMap k k[↥D] s) •
        ((Representation.trivial k ↥D k).asModuleEquiv).symm (1 : k)) =
      (Representation.trivial k ↥D k).asModuleEquiv
        (((Representation.trivial k ↥D k).asModuleEquiv).symm s)
    rw [Representation.asModuleEquiv_map_smul, h1, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, Representation.trivial_apply]
    simp only [LinearEquiv.apply_symm_apply]
    rw [smul_eq_mul, mul_one]
  intro z
  change ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
      (Representation.ofModule' (k := k) (G := ↥D)
        (Representation.trivial k ↥D k).asModule)).asModuleEquiv.symm
      (TensorProduct.lift (diagModuleTrivBilin D hP)
        (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
          (Representation.ofModule' (k := k) (G := ↥D)
            (Representation.trivial k ↥D k).asModule)).asModuleEquiv z) ⊗ₜ[k]
        ((Representation.trivial k ↥D k).asModuleEquiv).symm (1 : k)) = z
  apply ((Representation.ofModule' (k := k) (G := ↥D) P).tprod
    (Representation.ofModule' (k := k) (G := ↥D)
      (Representation.trivial k ↥D k).asModule)).asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  induction (((Representation.ofModule' (k := k) (G := ↥D) P).tprod
      (Representation.ofModule' (k := k) (G := ↥D)
        (Representation.trivial k ↥D k).asModule)).asModuleEquiv z)
        using TensorProduct.inductionOn with
  | tmul p t =>
    rw [TensorProduct.lift.tmul]
    change ((Representation.trivial k ↥D k).asModuleEquiv t • p) ⊗ₜ[k]
        ((Representation.trivial k ↥D k).asModuleEquiv).symm (1 : k) = p ⊗ₜ[k] t
    rw [TensorProduct.smul_tmul (R := k), ht0, LinearEquiv.symm_apply_apply]
  | add w₁ w₂ hw₁ hw₂ =>
    rw [map_add, TensorProduct.add_tmul, hw₁, hw₂]

omit [Finite G] in
/-- The diagonal tensor product over the subgroup with the trivial module,
formed with the `k`-structure on the first factor induced from `k[G]`, is the
first factor itself. -/
noncomputable def diagModuleTrivEquiv (D : Subgroup G) {P : Type u} [AddCommGroup P]
    [Module k[G] P] [Module k[↥D] P]
    (hP : ∀ (r : k[↥D]) (x : P), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x) :
    letI : Module k P := Module.compHom P (algebraMap k k[G])
    letI : Module k (Representation.trivial k ↥D k).asModule :=
      Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
    letI : IsScalarTower k k[↥D] P :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
        (fun c x => diagBalancedExtension_smul_eq D hP c x)
    letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
        (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
    diagModule (k := k) (G := ↥D) P (Representation.trivial k ↥D k).asModule
      ≃ₗ[k[↥D]] P :=
  letI : Module k P := Module.compHom P (algebraMap k k[G])
  letI : Module k (Representation.trivial k ↥D k).asModule :=
    Module.compHom (Representation.trivial k ↥D k).asModule (algebraMap k k[↥D])
  letI : IsScalarTower k k[↥D] P :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D]) (M := P)
      (fun c x => diagBalancedExtension_smul_eq D hP c x)
  letI : IsScalarTower k k[↥D] (Representation.trivial k ↥D k).asModule :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[↥D])
      (M := (Representation.trivial k ↥D k).asModule) (fun _ _ => rfl)
  LinearEquiv.ofLinearMap (diagModuleTrivFwd D hP) (diagModuleTrivInv D hP)
    (LinearMap.ext fun p => diagModuleTriv_fwd_inv D hP p)
    (LinearMap.ext fun z => diagModuleTriv_inv_fwd D hP z)

end DiagBalancedExtension

section Intertwining

variable (D : Subgroup G)

/-- The trivial representation is equivalent to the representation of its own underlying
module. -/
noncomputable def trivEquivOfModule' :
    (Representation.trivial k ↥D k).Equiv
      (Representation.ofModule' (k := k) (G := ↥D)
        (Representation.trivial k ↥D k).asModule) :=
  .mk (LinearEquiv.refl k k) fun g ↦ by
    ext
    simp only [LinearMap.comp_apply, Representation.ofModule'_apply,
      single_smul_trivial, Representation.trivial_apply]

/-- The diagonal tensor product with a fixed module, applied to an equivalence in the
second factor. -/
noncomputable def diagMapEquiv {Q M M' : Type u} [AddCommGroup Q] [Module k[G] Q]
    [AddCommGroup M] [Module k[G] M] [AddCommGroup M'] [Module k[G] M']
    (e : M ≃ₗ[k[G]] M') :
    (letI : Module k Q := Module.compHom Q (algebraMap k k[G])
    letI : Module k M := Module.compHom M (algebraMap k k[G])
    letI : Module k M' := Module.compHom M' (algebraMap k k[G])
    letI : IsScalarTower k k[G] Q :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := Q) (fun _ _ => rfl)
    letI : IsScalarTower k k[G] M :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := M) (fun _ _ => rfl)
    letI : IsScalarTower k k[G] M' :=
      IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := M') (fun _ _ => rfl)
    diagModule (k := k) (G := G) Q M ≃ₗ[k[G]] diagModule (k := k) (G := G) Q M') :=
  letI : Module k Q := Module.compHom Q (algebraMap k k[G])
  letI : Module k M := Module.compHom M (algebraMap k k[G])
  letI : Module k M' := Module.compHom M' (algebraMap k k[G])
  letI : IsScalarTower k k[G] Q :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := Q) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] M :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := M) (fun _ _ => rfl)
  letI : IsScalarTower k k[G] M' :=
    IsScalarTower.of_algebraMap_smul (R := k) (A := k[G]) (M := M') (fun _ _ => rfl)
  LinearEquiv.ofLinearMap (diagMap LinearMap.id e.toLinearMap)
    (diagMap LinearMap.id e.symm.toLinearMap)
    (by
      rw [← diagMap_comp, LinearMap.id_comp,
        show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id from
          LinearMap.ext fun z => LinearEquiv.apply_symm_apply e z, diagMap_id])
    (by
      rw [← diagMap_comp, LinearMap.id_comp,
        show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id from
          LinearMap.ext fun z => LinearEquiv.symm_apply_apply e z, diagMap_id])

/-- Extension of scalars along the inclusion, applied to an equivalence. -/
noncomputable def balancedExtensionMapEquiv {M M' : Type u} [AddCommGroup M]
    [Module k[↥D] M] [AddCommGroup M'] [Module k[↥D] M'] (e : M ≃ₗ[k[↥D]] M') :
    BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) M ≃ₗ[k[G]]
      BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype) M' :=
  LinearEquiv.ofLinearMap (BalancedExtension.map _ e.toLinearMap)
    (BalancedExtension.map _ e.symm.toLinearMap)
    (BalancedExtension.map_comp_map_of_comp_eq_id
      (LinearMap.ext fun z => LinearEquiv.apply_symm_apply e z))
    (BalancedExtension.map_comp_map_of_comp_eq_id
      (LinearMap.ext fun z => LinearEquiv.symm_apply_apply e z))

/-- **The intertwining identity.** Tensoring the class induced from the trivial module
of a subgroup `D` with a finite projective module `Ph` agrees with inducing the
restriction of `Ph` to `D`. -/
theorem diagTensorK0_indK0_of_trivial
    (Ph : (finiteProjectiveModules k[G]).FullSubcategory) :
    diagTensorK0 Ph (indK0 k D (ExactK0.of
        (FGModuleCat.of k[↥D] (Representation.trivial k ↥D k).asModule))) =
      projIndK0 D (resProjK0 D (ExactK0.of Ph)) := by
  classical
  let : Module k[↥D] ↥Ph.obj :=
    Module.compHom ↥Ph.obj (MonoidAlgebra.mapDomainRingHom k D.subtype)
  have hP : ∀ (r : k[↥D]) (x : ↥Ph.obj), r • x =
      (MonoidAlgebra.mapDomainRingHom k D.subtype) r • x := fun r x => rfl
  have θ : BalancedExtension (MonoidAlgebra.mapDomainRingHom k D.subtype)
        ↥((ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k D.subtype)).obj
          Ph.obj)
        ≃ₗ[k[G]]
      ↥((diagFunctor ↥Ph.obj).obj
        (FGModuleCat.of k[G] (Representation.ind D.subtype
          (Representation.ofModule' (k := k) (G := ↥D)
            (Representation.trivial k ↥D k).asModule)).asModule)).obj :=
    (((diagMapEquiv (balancedExtensionEquivIndAsModule D
        (M := (Representation.trivial k ↥D k).asModule))).trans
      (diagBalancedExtensionEquiv D hP)).trans
        (balancedExtensionMapEquiv D (diagModuleTrivEquiv D hP))).symm
  have h : indK0 k D (ExactK0.of
        (FGModuleCat.of k[↥D] (Representation.trivial k ↥D k).asModule)) =
      ExactK0.of (FGModuleCat.of k[G] (Representation.ind D.subtype
        (Representation.ofModule' (k := k) (G := ↥D)
          (Representation.trivial k ↥D k).asModule)).asModule) :=
    indK0_of_asModule_of_equiv k D _ _ ((trivEquivOfModule' D).ind D.subtype)
  have hres : resProjK0 D (ExactK0.of Ph) = ExactK0.of
      ⟨(ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k D.subtype)).obj
          Ph.obj,
        by
          exact (RingHom.finiteProjectiveModules_le_inverseImage_restrictScalars_iff
            (MonoidAlgebra.mapDomainRingHom k D.subtype)).mpr
            ⟨MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite D.subtype,
              letI := (MonoidAlgebra.mapDomainRingHom k D.subtype).toModule;
              Module.Projective.of_basis
                (MonoidAlgebra.basisCosets k D.subtype D.subtype_injective)⟩
            Ph.obj Ph.property⟩ :=
    resProjK0_of_linearEquiv D Ph _ (LinearEquiv.refl _ _)
  rw [h, diagTensorK0_of, hres]
  exact (projIndK0_of_linearEquiv D _ _ θ).symm

end Intertwining

end TauCeti
