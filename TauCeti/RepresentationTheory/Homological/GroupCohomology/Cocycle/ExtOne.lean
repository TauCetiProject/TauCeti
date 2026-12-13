/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient
public import TauCeti.RepresentationTheory.GroupAlgebra.Torsion
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Pushforward
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.RelationIdeal

import TauCeti.RepresentationTheory.Intertwining

/-!
# Ribet classes as `Ext¹` over a quotient of the group algebra

Let `u : G →* R` be a homomorphism to a `k`-algebra and `ρ` a representation of `G` on `V`.
Write `I = I_G` for the augmentation ideal of `k[G]` and `J = I ∩ ker u` for the elements of
`k[G]` with coefficient sum `0` killed by the algebra map of `u`. The Ribet cocycles relative to
`g ↦ u g - 1` (`TauCeti.ribetCocycles`) are the cocycles `c` whose map `φ_c : I → V`,
`φ_c ([g] - 1) = c g`, kills `J`. This file identifies their classes with `Ext¹` over `k[G] ⧸ J`.

A Ribet cocycle `c` gives the map `I/J → V[J]` induced by `φ_c`, where `V[J]` is the submodule of
the elements of `V` killed by `J` (`Representation.groupAlgebraTorsion`); this is a bijection onto
the maps of modules over `k[G] ⧸ J`. The coboundaries correspond to the maps `x ↦ x • w` that
extend to `k[G] ⧸ J`, so the Ribet classes are the cokernel of the restriction
`Hom(k[G] ⧸ J, V[J]) → Hom(I/J, V[J])`. As `k[G] ⧸ J` is projective, the presentation
`0 → I/J → k[G] ⧸ J → k → 0` (`MonoidAlgebra.quotientPresentation`) identifies that cokernel with
`Ext¹` (`TauCeti.homCokernelEquivExt`).

## Main definitions

* `TauCeti.ribetIdeal`: the ideal `J = I_G ∩ ker u` of `k[G]`.
* `TauCeti.ribetCocyclesLinearEquivHom`: the Ribet cocycles are the morphisms `I/J ⟶ V[J]`.
* `TauCeti.ribetClassesLinearEquivExt`: the Ribet classes are `Ext¹_{k[G] ⧸ J}(k, V[J])`.

## Main results

* `TauCeti.ribetClassesLinearEquivExt_mk`: the class of a Ribet cocycle `c` goes to the
  push-forward of the extension class of the presentation along the morphism of `c`.
-/

public section

open CategoryTheory groupCohomology Rep TauCeti.AugmentationIdeal
open MonoidAlgebra (quotientAugmentationLinearMap quotientPresentation quotientTrivial)
open scoped ModuleCat.Algebra

universe u

namespace TauCeti

variable {k G V : Type u} [CommRing k] [AddCommGroup V] [Module k V] {R : Type*} [Ring R]
  [Algebra k R]

section Monoid

variable [Monoid G] (u : G →* R)

variable (k) in
/-- The ideal `J = I_G ∩ ker u` of `k[G]`: the elements with coefficient sum `0` that are killed by
the algebra map `k[G] → R` of `u`. It is two-sided. -/
noncomputable def ribetIdeal : Ideal (MonoidAlgebra k G) :=
  RingHom.ker (MonoidAlgebra.augmentation k G) ⊓
    RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R)

variable (k) in
/-- An element lies in `J = I_G ∩ ker u` exactly when its coefficient sum is `0` and the algebra
map of `u` kills it. -/
theorem mem_ribetIdeal_iff {a : MonoidAlgebra k G} :
    a ∈ ribetIdeal k u ↔
      MonoidAlgebra.augmentation k G a = 0 ∧ MonoidAlgebra.lift k R G u a = 0 :=
  Submodule.mem_inf

variable (k) in
/-- `J = I_G ∩ ker u` lies in the augmentation ideal `I_G`. -/
theorem ribetIdeal_le_ker_augmentation :
    ribetIdeal k u ≤ RingHom.ker (MonoidAlgebra.augmentation k G) :=
  inf_le_left

instance : (ribetIdeal k u).IsTwoSided where
  mul_mem_of_left b ha := by
    rw [mem_ribetIdeal_iff] at ha ⊢
    simp [ha.1, ha.2]

end Monoid

variable [Group G] (u : G →* R)

section Hom

variable (k) in
/-- The map `I_G → I/J`, sending `y` to its class modulo `J = I_G ∩ ker u`, onto the kernel of the
augmentation of `k[G] ⧸ J`. -/
noncomputable def toRibetAugmentationKer :
    augmentationIdeal k G →ₗ[k] LinearMap.ker
      (quotientAugmentationLinearMap (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)) where
  toFun y := ⟨Ideal.Quotient.mk _ ((augmentationι k G).hom y), by
    rw [LinearMap.mem_ker, MonoidAlgebra.quotientAugmentationLinearMap_apply,
      MonoidAlgebra.quotientAugmentation_mk]
    exact augmentationι_hom_mem_ker k G y⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' c y := Subtype.ext <|
    (congrArg _ (map_smul _ c y)).trans (map_smul (Ideal.Quotient.mkₐ k (ribetIdeal k u)) c _)

/-- The class of `y ∈ I_G` modulo `J` is the class of its image in `k[G]`. -/
@[simp]
theorem coe_toRibetAugmentationKer (y : augmentationIdeal k G) :
    (toRibetAugmentationKer k u y : MonoidAlgebra k G ⧸ ribetIdeal k u) =
      Ideal.Quotient.mk _ ((augmentationι k G).hom y) :=
  (rfl)

theorem toRibetAugmentationKer_surjective : Function.Surjective (toRibetAugmentationKer k u) := by
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.mem_ker, MonoidAlgebra.quotientAugmentationLinearMap_apply,
    MonoidAlgebra.quotientAugmentation_mk] at hx
  obtain ⟨y, rfl⟩ := (exact_augmentationι_augmentation k G a).1
    (by rwa [augmentation_hom_apply])
  exact ⟨y, Subtype.ext (coe_toRibetAugmentationKer u y)⟩

/-- `I_G → I/J` is `k[G]`-linear: the class of `s • y` is the class of `s` times that of `y`. -/
theorem toRibetAugmentationKer_asAlgebraHom (s : MonoidAlgebra k G) (y : augmentationIdeal k G) :
    toRibetAugmentationKer k u ((augmentationIdeal k G).ρ.asAlgebraHom s y) =
      Ideal.Quotient.mk (ribetIdeal k u) s • toRibetAugmentationKer k u y := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_toRibetAugmentationKer, coe_toRibetAugmentationKer, smul_eq_mul,
    ← map_mul, Representation.IntertwiningMap.apply_asAlgebraHom]
  exact congrArg _ (Representation.asAlgebraHom_ofMulAction_smul_eq_mul s _)

/-- An element of `I_G` lies in `J` exactly when the algebra map of `u` kills it. -/
theorem toRibetAugmentationKer_eq_zero_iff {y : augmentationIdeal k G} :
    toRibetAugmentationKer k u y = 0 ↔ y ∈ LinearMap.ker (AugmentationIdeal.lift k u) := by
  rw [← Subtype.coe_inj, coe_toRibetAugmentationKer, ZeroMemClass.coe_zero,
    Ideal.Quotient.eq_zero_iff_mem, mem_ribetIdeal_iff, mem_ker_lift_iff, RingHom.mem_ker]
  exact and_iff_right (RingHom.mem_ker.1 (augmentationι_hom_mem_ker k G y))

variable (ρ : Representation k G V)
  (ψ : LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
      (ribetIdeal_le_ker_augmentation k u)) →ₗ[MonoidAlgebra k G ⧸ ribetIdeal k u]
    ρ.groupAlgebraTorsion (ribetIdeal k u))

/-- The morphism `I_G ⟶ V`, `y ↦ ψ (y mod J)`, of a map `ψ : I/J → V[J]` over `k[G] ⧸ J`. -/
private noncomputable def toAugmentationIdealHom : augmentationIdeal k G ⟶ Rep.of ρ :=
  ConcreteCategory.ofHom (C := Rep k G) <|
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      ((ρ.groupAlgebraTorsion (ribetIdeal k u)).subtype ∘ₗ ψ.restrictScalars k ∘ₗ
        toRibetAugmentationKer k u)
      fun g y ↦ by
        -- The action of `g` on `I_G` is that of `[g] ∈ k[G]`.
        rw [← Representation.asAlgebraHom_single_one (augmentationIdeal k G).ρ g]
        simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          toRibetAugmentationKer_asAlgebraHom, map_smul, Submodule.subtype_apply,
          Representation.coe_mk_smul_groupAlgebraTorsion]
        rw [Representation.asAlgebraHom_single_one]

private theorem toAugmentationIdealHom_apply (y : augmentationIdeal k G) :
    (toAugmentationIdealHom u ρ ψ).hom y = ψ (toRibetAugmentationKer k u y) :=
  (rfl)

private theorem toAugmentationIdealHom_add (ψ' : LinearMap.ker (quotientAugmentationLinearMap
      (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)) →ₗ[MonoidAlgebra k G ⧸ ribetIdeal k u]
      ρ.groupAlgebraTorsion (ribetIdeal k u)) :
    toAugmentationIdealHom u ρ (ψ + ψ') =
      toAugmentationIdealHom u ρ ψ + toAugmentationIdealHom u ρ ψ' := by
  ext y
  rw [Rep.add_hom]
  simp only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.add_toLinearMap, LinearMap.add_apply]
  rw [toAugmentationIdealHom_apply, toAugmentationIdealHom_apply, toAugmentationIdealHom_apply,
    LinearMap.add_apply, Submodule.coe_add]

private theorem toAugmentationIdealHom_smul (c : k) :
    toAugmentationIdealHom u ρ (c • ψ) = c • toAugmentationIdealHom u ρ ψ := by
  ext y
  rw [Rep.smul_hom]
  simp only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply]
  rw [toAugmentationIdealHom_apply, toAugmentationIdealHom_apply, LinearMap.smul_apply,
    Submodule.coe_smul]

/-- The cocycle `g ↦ ψ ([g] - 1 mod J)` of a map `ψ : I/J → V[J]` over `k[G] ⧸ J`. -/
private noncomputable def toCocycles :
    (LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
      (ribetIdeal_le_ker_augmentation k u)) →ₗ[MonoidAlgebra k G ⧸ ribetIdeal k u]
      ρ.groupAlgebraTorsion (ribetIdeal k u)) →ₗ[k] cocycles₁ (Rep.of ρ) where
  toFun ψ := (cocycles₁LinearEquivAugmentationIdealHom (Rep.of ρ)).symm
    (toAugmentationIdealHom u ρ ψ)
  map_add' ψ ψ' := by rw [toAugmentationIdealHom_add, map_add]
  map_smul' c ψ := by rw [toAugmentationIdealHom_smul, map_smul, RingHom.id_apply]

private theorem cocycles₁LinearEquivAugmentationIdealHom_toCocycles :
    cocycles₁LinearEquivAugmentationIdealHom (Rep.of ρ) (toCocycles u ρ ψ) =
      toAugmentationIdealHom u ρ ψ :=
  LinearEquiv.apply_symm_apply _ _

private theorem toCocycles_mem_ribetCocycles :
    ⇑(toCocycles u ρ ψ) ∈ ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅ := by
  rw [mem_ribetCocycles_iff_ker_lift_le, cocycles₁LinearEquivAugmentationIdealHom_toCocycles]
  intro y hy
  rw [LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply,
    toAugmentationIdealHom_apply, (toRibetAugmentationKer_eq_zero_iff u).2 hy, map_zero,
    ZeroMemClass.coe_zero]

private theorem toCocycles_injective : Function.Injective (toCocycles u ρ) := by
  refine (injective_iff_map_eq_zero _).2 fun ψ hψ ↦ LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := toRibetAugmentationKer_surjective u x
  have h : toAugmentationIdealHom u ρ ψ = 0 := by
    rw [← cocycles₁LinearEquivAugmentationIdealHom_toCocycles, hψ, map_zero]
  have hy := congrArg (fun f : augmentationIdeal k G ⟶ Rep.of ρ ↦ f.hom y) h
  simp only [Rep.zero_hom, Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at hy
  rw [toAugmentationIdealHom_apply] at hy
  rw [LinearMap.zero_apply, ← Subtype.coe_inj, hy, ZeroMemClass.coe_zero]

/-- The map `I/J → V` of a Ribet cocycle `c`: `φ_c (y) = ∑_g y_g • c g` on `I_G` vanishes on `J`,
so it descends to the quotient `I/J`. -/
private noncomputable def descend (φ : augmentationIdeal k G ⟶ Rep.of ρ)
    (hφ : LinearMap.ker (AugmentationIdeal.lift k u) ≤ LinearMap.ker φ.hom.toLinearMap) :
    LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
      (ribetIdeal_le_ker_augmentation k u)) →ₗ[k] V :=
  (LinearMap.ker (toRibetAugmentationKer k u)).liftQ φ.hom.toLinearMap
      (fun _ hy ↦ hφ ((toRibetAugmentationKer_eq_zero_iff u).1 hy)) ∘ₗ
    ((toRibetAugmentationKer k u).quotKerEquivOfSurjective
      (toRibetAugmentationKer_surjective u)).symm.toLinearMap

private theorem descend_apply (φ : augmentationIdeal k G ⟶ Rep.of ρ)
    (hφ : LinearMap.ker (AugmentationIdeal.lift k u) ≤ LinearMap.ker φ.hom.toLinearMap)
    (y : augmentationIdeal k G) :
    descend u ρ φ hφ (toRibetAugmentationKer k u y) = φ.hom y := by
  -- The inverse of `I_G ⧸ ker → I/J` sends the class of `y` back to the class of `y`.
  rw [descend, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← LinearMap.quotKerEquivOfSurjective_apply_mk _ (toRibetAugmentationKer_surjective u),
    LinearEquiv.symm_apply_apply]
  simp

private theorem descend_mem (φ : augmentationIdeal k G ⟶ Rep.of ρ)
    (hφ : LinearMap.ker (AugmentationIdeal.lift k u) ≤ LinearMap.ker φ.hom.toLinearMap)
    (x : LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
      (ribetIdeal_le_ker_augmentation k u))) :
    descend u ρ φ hφ x ∈ ρ.groupAlgebraTorsion (ribetIdeal k u) := by
  obtain ⟨y, rfl⟩ := toRibetAugmentationKer_surjective u x
  rw [descend_apply, Representation.mem_groupAlgebraTorsion_iff]
  intro a ha
  -- `a • y` lies in `J`, which `φ` kills.
  have hy : (augmentationIdeal k G).ρ.asAlgebraHom a y ∈
      LinearMap.ker (AugmentationIdeal.lift k u) := by
    rw [← toRibetAugmentationKer_eq_zero_iff, toRibetAugmentationKer_asAlgebraHom,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_smul]
  have h := hφ hy
  rw [LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.apply_asAlgebraHom] at h
  exact h

/-- The descended map `I/J → V[J]` of `φ : I_G ⟶ V` vanishing on `J`, over `k[G] ⧸ J`. -/
private noncomputable def descendHom (φ : augmentationIdeal k G ⟶ Rep.of ρ)
    (hφ : LinearMap.ker (AugmentationIdeal.lift k u) ≤ LinearMap.ker φ.hom.toLinearMap) :
    LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
      (ribetIdeal_le_ker_augmentation k u)) →ₗ[MonoidAlgebra k G ⧸ ribetIdeal k u]
      ρ.groupAlgebraTorsion (ribetIdeal k u) where
  toFun x := ⟨descend u ρ φ hφ x, descend_mem u ρ φ hφ x⟩
  map_add' x x' := Subtype.ext (map_add _ x x')
  map_smul' a x := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := toRibetAugmentationKer_surjective u x
    apply Subtype.ext
    rw [RingHom.id_apply, Representation.coe_mk_smul_groupAlgebraTorsion,
      ← toRibetAugmentationKer_asAlgebraHom]
    simp only [descend_apply, Representation.IntertwiningMap.apply_asAlgebraHom]

private theorem coe_descendHom_apply (φ : augmentationIdeal k G ⟶ Rep.of ρ)
    (hφ : LinearMap.ker (AugmentationIdeal.lift k u) ≤ LinearMap.ker φ.hom.toLinearMap)
    (x : LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
      (ribetIdeal_le_ker_augmentation k u))) :
    (descendHom u ρ φ hφ x : V) = descend u ρ φ hφ x :=
  (rfl)

private theorem toAugmentationIdealHom_descendHom (φ : augmentationIdeal k G ⟶ Rep.of ρ)
    (hφ : LinearMap.ker (AugmentationIdeal.lift k u) ≤ LinearMap.ker φ.hom.toLinearMap) :
    toAugmentationIdealHom u ρ (descendHom u ρ φ hφ) = φ := by
  ext y
  rw [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, toAugmentationIdealHom_apply,
    coe_descendHom_apply, descend_apply]

private theorem toCocycles_apply (g : G) :
    toCocycles u ρ ψ g = ψ (toRibetAugmentationKer k u (singleSub k G 1 g)) := by
  rw [← toAugmentationIdealHom_apply, ← cocycles₁LinearEquivAugmentationIdealHom_symm_apply,
    ← cocycles₁LinearEquivAugmentationIdealHom_toCocycles, LinearEquiv.symm_apply_apply]

/-- The map `x ↦ x • w` on `I/J` gives the coboundary of `w`. -/
private theorem toCocycles_toSpanSingleton (w : ρ.groupAlgebraTorsion (ribetIdeal k u)) :
    toCocycles u ρ (LinearMap.toSpanSingleton _ _ w ∘ₗ
      (LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
        (ribetIdeal_le_ker_augmentation k u))).subtype) =
      d₀₁ToCocycles₁ (Rep.of ρ) w := by
  ext g
  rw [toCocycles_apply, d₀₁ToCocycles₁_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    coe_toRibetAugmentationKer, ι_singleSub, LinearMap.toSpanSingleton_apply,
    Representation.coe_mk_smul_groupAlgebraTorsion]
  -- `[g] - [1]` acts on `w` as `ρ g w - w`.
  simp [← MonoidAlgebra.one_def]

variable (k) in
/-- The `k`-linear equivalence between the maps `I/J → V[J]` over `k[G] ⧸ J` and the Ribet
cocycles, `ψ ↦ (g ↦ ψ ([g] - 1 mod J))`. -/
private noncomputable def homEquivRibetCocycles :
    (LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
      (ribetIdeal_le_ker_augmentation k u)) →ₗ[MonoidAlgebra k G ⧸ ribetIdeal k u]
      ρ.groupAlgebraTorsion (ribetIdeal k u)) ≃ₗ[k]
      (ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅).comap (cocycles₁ (Rep.of ρ)).subtype :=
  LinearEquiv.ofBijective ((toCocycles u ρ).codRestrict _
      fun ψ ↦ Submodule.mem_comap.2 (toCocycles_mem_ribetCocycles u ρ ψ))
    ⟨fun _ _ h ↦ toCocycles_injective u ρ (congrArg Subtype.val h), fun ⟨c, hc⟩ ↦
      ⟨descendHom u ρ _ ((mem_ribetCocycles_iff_ker_lift_le c).1 (Submodule.mem_comap.1 hc)),
        Subtype.ext <| by
          rw [LinearMap.codRestrict_apply, toCocycles, LinearMap.coe_mk, AddHom.coe_mk,
            toAugmentationIdealHom_descendHom, LinearEquiv.symm_apply_apply]⟩⟩

private theorem coe_homEquivRibetCocycles :
    (homEquivRibetCocycles k u ρ ψ : cocycles₁ (Rep.of ρ)) = toCocycles u ρ ψ :=
  (rfl)

/-- The **Ribet cocycles as homomorphisms over `k[G] ⧸ J`**: for `J = I_G ∩ ker u`, the Ribet
cocycles relative to `g ↦ u g - 1` are `k`-linearly equivalent to the morphisms `I/J ⟶ V[J]` of
modules over `k[G] ⧸ J`, from the first term of `MonoidAlgebra.quotientPresentation`. A cocycle `c`
goes to the map induced by `φ_c : I_G → V`, `φ_c ([g] - 1) = c g`
(`TauCeti.ribetCocyclesLinearEquivHom_apply`). -/
noncomputable def ribetCocyclesLinearEquivHom :
    (ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅).comap (cocycles₁ (Rep.of ρ)).subtype ≃ₗ[k]
      ((quotientPresentation (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)).X₁ ⟶
        ρ.groupAlgebraTorsionModule (ribetIdeal k u)) :=
  (homEquivRibetCocycles k u ρ).symm.trans
    (ModuleCat.homLinearEquivOfLinearEquiv k (ρ.groupAlgebraTorsionModuleEquiv (ribetIdeal k u))
      (ModuleCat.of _ (LinearMap.ker (quotientAugmentationLinearMap (ribetIdeal k u)
        (ribetIdeal_le_ker_augmentation k u))))).symm

/-- The morphism `I/J ⟶ V[J]` of a Ribet cocycle `c` sends the class of `y ∈ I_G` to `φ_c y`,
where `φ_c ([g] - 1) = c g`. -/
theorem ribetCocyclesLinearEquivHom_apply
    (c : (ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅).comap (cocycles₁ (Rep.of ρ)).subtype)
    (y : augmentationIdeal k G) :
    ((ρ.groupAlgebraTorsionModuleEquiv (ribetIdeal k u)).symm
        ((ribetCocyclesLinearEquivHom u ρ c).hom (toRibetAugmentationKer k u y)) : V) =
      (cocycles₁LinearEquivAugmentationIdealHom (Rep.of ρ) c).hom y := by
  -- Write `c` as the cocycle of the map `ψ` it corresponds to.
  obtain ⟨ψ, rfl⟩ := (homEquivRibetCocycles k u ρ).surjective c
  rw [coe_homEquivRibetCocycles, cocycles₁LinearEquivAugmentationIdealHom_toCocycles,
    toAugmentationIdealHom_apply, ribetCocyclesLinearEquivHom, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, ModuleCat.homLinearEquivOfLinearEquiv_symm_apply]
  simp

/-- A map `ψ : I/J → V[J]` gives a cocycle of class `0` exactly when it is `x ↦ x • w` for some
`w ∈ V[J]`. -/
private theorem H1π_toCocycles_eq_zero_iff :
    (H1π (Rep.of ρ)).hom (toCocycles u ρ ψ) = 0 ↔ ∃ w : ρ.groupAlgebraTorsion (ribetIdeal k u),
      LinearMap.toSpanSingleton _ _ w ∘ₗ (LinearMap.ker (quotientAugmentationLinearMap
        (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u))).subtype = ψ := by
  rw [H1π_eq_zero_iff_of_mem_ribetCocycles (toCocycles_mem_ribetCocycles u ρ ψ)]
  constructor
  · rintro ⟨v, hv, hdv⟩
    refine ⟨⟨v, (ρ.mem_groupAlgebraTorsion_iff _).2 hv⟩, toCocycles_injective u ρ ?_⟩
    ext g
    rw [toCocycles_toSpanSingleton, d₀₁ToCocycles₁_apply, ← congrFun hdv g, d₀₁_hom_apply]
  · rintro ⟨w, rfl⟩
    refine ⟨w, (ρ.mem_groupAlgebraTorsion_iff _).1 w.prop, ?_⟩
    rw [toCocycles_toSpanSingleton, coe_d₀₁ToCocycles₁]

/-- A morphism `I/J ⟶ V[J]` extends to `k[G] ⧸ J` exactly when it is `x ↦ x • w` for some
`w ∈ V[J]`. -/
private theorem mem_range_leftComp_iff
    (f : (quotientPresentation (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)).X₁ ⟶
      ρ.groupAlgebraTorsionModule (ribetIdeal k u)) :
    f ∈ LinearMap.range (Linear.leftComp k (ρ.groupAlgebraTorsionModule (ribetIdeal k u))
        (quotientPresentation (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)).f) ↔
      ∃ w : ρ.groupAlgebraTorsion (ribetIdeal k u),
        LinearMap.toSpanSingleton _ _ w ∘ₗ (LinearMap.ker (quotientAugmentationLinearMap
            (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u))).subtype =
          ModuleCat.homLinearEquivOfLinearEquiv k
            (ρ.groupAlgebraTorsionModuleEquiv (ribetIdeal k u)) _ f := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨(ρ.groupAlgebraTorsionModuleEquiv (ribetIdeal k u)).symm (n.hom 1),
      LinearMap.ext fun x ↦ ?_⟩
    rw [ModuleCat.homLinearEquivOfLinearEquiv_apply, Linear.leftComp_apply,
      ConcreteCategory.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.toSpanSingleton_apply, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
    -- The first map of the presentation is the inclusion of `I/J` into `k[G] ⧸ J`.
    rfl
  · rintro ⟨w, hw⟩
    refine ⟨(ModuleCat.homLinearEquivOfLinearEquiv k
      (ρ.groupAlgebraTorsionModuleEquiv (ribetIdeal k u)) _).symm
        (LinearMap.toSpanSingleton _ _ w), ?_⟩
    have h := LinearMap.congr_fun (ModuleCat.homLinearEquivOfLinearEquiv_symm_comp_lcomp k
      (ρ.groupAlgebraTorsionModuleEquiv (ribetIdeal k u))
      (quotientPresentation (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)).f)
      (LinearMap.toSpanSingleton _ _ w)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, LinearMap.lcomp_apply'] at h
    rw [← h]
    exact ((ModuleCat.homLinearEquivOfLinearEquiv k
      (ρ.groupAlgebraTorsionModuleEquiv (ribetIdeal k u)) _).symm_apply_eq).2 hw

/-- The class map on the Ribet cocycles. -/
private noncomputable def ribetClassMap :
    (ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅).comap (cocycles₁ (Rep.of ρ)).subtype →ₗ[k]
      H1 (Rep.of ρ) :=
  (H1π (Rep.of ρ)).hom ∘ₗ Submodule.subtype _

private theorem ribetClassMap_apply
    (c : (ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅).comap
      (cocycles₁ (Rep.of ρ)).subtype) :
    ribetClassMap u ρ c = (H1π (Rep.of ρ)).hom c :=
  (rfl)

private theorem range_ribetClassMap :
    LinearMap.range (ribetClassMap u ρ) = ribetClasses (fun g ↦ u g - 1) ρ := by
  ext x
  rw [LinearMap.mem_range, mem_ribetClasses_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, Submodule.mem_comap.1 c.prop, (ribetClassMap_apply u ρ c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, Submodule.mem_comap.2 hc⟩, ribetClassMap_apply u ρ _⟩

/-- Under `TauCeti.ribetCocyclesLinearEquivHom`, the Ribet cocycles of class `0` are the morphisms
`I/J ⟶ V[J]` that extend to `k[G] ⧸ J`. -/
private theorem map_ker_ribetClassMap :
    (LinearMap.ker (ribetClassMap u ρ)).map (ribetCocyclesLinearEquivHom u ρ :
        _ →ₗ[k] ((quotientPresentation (ribetIdeal k u)
          (ribetIdeal_le_ker_augmentation k u)).X₁ ⟶ _)) =
      LinearMap.range (Linear.leftComp k (ρ.groupAlgebraTorsionModule (ribetIdeal k u))
        (quotientPresentation (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)).f) := by
  ext f
  -- Both sides are described through the map `ψ` of `f`.
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, mem_range_leftComp_iff,
    ← H1π_toCocycles_eq_zero_iff, ← coe_homEquivRibetCocycles]
  simp [ribetCocyclesLinearEquivHom, ribetClassMap_apply]

/-- The class map on the morphisms `I/J ⟶ V[J]`, through the Ribet cocycles. -/
private noncomputable def homClassMap :
    ((quotientPresentation (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)).X₁ ⟶
      ρ.groupAlgebraTorsionModule (ribetIdeal k u)) →ₗ[k] H1 (Rep.of ρ) :=
  ribetClassMap u ρ ∘ₗ (ribetCocyclesLinearEquivHom u ρ).symm.toLinearMap

private theorem range_homClassMap :
    LinearMap.range (homClassMap u ρ) = ribetClasses (fun g ↦ u g - 1) ρ := by
  rw [homClassMap, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    range_ribetClassMap]

private theorem ker_homClassMap :
    LinearMap.ker (homClassMap u ρ) =
      LinearMap.range (Linear.leftComp k (ρ.groupAlgebraTorsionModule (ribetIdeal k u))
        (quotientPresentation (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u)).f) := by
  rw [homClassMap, LinearMap.ker_comp, ← map_ker_ribetClassMap,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

end Hom

section Ext

variable (ρ : Representation k G V)

/-- **The Ribet classes as `Ext¹` over `k[G] ⧸ J`.** Let `u : G →* R` be a homomorphism to a
`k`-algebra, `J = I_G ∩ ker u` the elements of `k[G]` with coefficient sum `0` killed by the algebra
map of `u`, and `ρ` a representation of `G` on `V`. The Ribet classes relative to `g ↦ u g - 1` in
`H¹(G, V)` are `k`-linearly equivalent to `Ext¹_{k[G] ⧸ J}(k, V[J])`, for `k` with the action
through the augmentation and `V[J]` the elements of `V` killed by `J`. The class of a Ribet cocycle
`c` goes to the push-forward of the extension class of `0 → I/J → k[G] ⧸ J → k → 0` along the map
`I/J → V[J]` of `c` (`TauCeti.ribetClassesLinearEquivExt_mk`). -/
noncomputable def ribetClassesLinearEquivExt :
    ribetClasses (fun g ↦ u g - 1) ρ ≃ₗ[k]
      Abelian.Ext.{u} (quotientTrivial (ribetIdeal k u) (ribetIdeal_le_ker_augmentation k u))
        (ρ.groupAlgebraTorsionModule (ribetIdeal k u)) 1 :=
  ((LinearEquiv.ofEq _ _ (range_homClassMap u ρ).symm).trans
    (homClassMap u ρ).quotKerEquivRange.symm).trans <|
    (Submodule.quotEquivOfEq _ _ (ker_homClassMap u ρ)).trans <|
      homCokernelEquivExt k (MonoidAlgebra.quotientPresentation_shortExact _ _)
        (ρ.groupAlgebraTorsionModule (ribetIdeal k u))

/-- The class of a Ribet cocycle `c` goes to the push-forward along the map `I/J ⟶ V[J]` of `c`
(`TauCeti.ribetCocyclesLinearEquivHom`) of the extension class of the presentation
`0 → I/J → k[G] ⧸ J → k → 0`. -/
@[simp]
theorem ribetClassesLinearEquivExt_mk
    (c : (ribetCocycles k V (fun g ↦ u g - 1) (fun g ↦ ρ g) ∅).comap
      (cocycles₁ (Rep.of ρ)).subtype) :
    ribetClassesLinearEquivExt u ρ
        ⟨(H1π (Rep.of ρ)).hom c, mem_ribetClasses_iff.2 ⟨c, Submodule.mem_comap.1 c.prop, rfl⟩⟩ =
      (MonoidAlgebra.quotientPresentation_shortExact (ribetIdeal k u)
        (ribetIdeal_le_ker_augmentation k u)).extClass.comp
        (Abelian.Ext.mk₀ (ribetCocyclesLinearEquivHom u ρ c)) (add_zero 1) := by
  -- The class of `c` is the image of the morphism of `c` under the class map on morphisms.
  have h : LinearEquiv.ofEq _ _ (range_homClassMap u ρ).symm
      ⟨(H1π (Rep.of ρ)).hom c, mem_ribetClasses_iff.2 ⟨c, Submodule.mem_comap.1 c.prop, rfl⟩⟩ =
      ⟨homClassMap u ρ (ribetCocyclesLinearEquivHom u ρ c), LinearMap.mem_range_self _ _⟩ :=
    Subtype.ext <| by
      rw [LinearEquiv.coe_ofEq_apply]
      simp [homClassMap, ribetClassMap_apply]
  simp only [ribetClassesLinearEquivExt, LinearEquiv.trans_apply, h,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk]
  exact homCokernelEquivExt_mk _ _ _ _

end Ext

end TauCeti
