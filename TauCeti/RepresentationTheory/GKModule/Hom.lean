/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Basic

/-!
# Morphisms of `(𝔤, K)`-modules

A **morphism** of `(𝔤, K)`-modules `M → N` is a `𝔤`-module morphism commuting with the actions of
`K`. As for `TauCeti.GKModule`, only the monoid structure of `K` is used.

## Main definitions

* `TauCeti.GKModule.Hom M N`: the morphisms of `(𝔤, K)`-modules, with `id`, `comp` and
  `inverse` for bijections.
* `TauCeti.GKModule.Hom.toIntertwiningMap φ`: the underlying intertwining map of the actions of
  `K`.
* `TauCeti.GKModule.Hom.eigenspace f c`: the eigenspace of an endomorphism for the eigenvalue
  `c`, as a `(𝔤, K)`-submodule.
* `TauCeti.GKModule.Hom.ker φ`, `TauCeti.GKModule.Hom.range φ`: the kernel and the range of a
  morphism, as `(𝔤, K)`-submodules.
* `TauCeti.GKSubmodule.comap`, `TauCeti.GKSubmodule.incl` and `TauCeti.GKModule.Hom.codRestrict`
  for taking inverse images and restricting morphisms to submodules.

## Main statements

* `TauCeti.GKModule.Hom.id_comp`, `TauCeti.GKModule.Hom.comp_id`,
  `TauCeti.GKModule.Hom.comp_assoc`: the category laws.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {U : Type*} [AddCommGroup U] [Module k U] [LieRingModule 𝔤 U] [LieModule k 𝔤 U]
  {X : Type*} [AddCommGroup X] [Module k X] [LieRingModule 𝔤 X] [LieModule k 𝔤 X]

namespace GKModule

/-- A **morphism of `(𝔤, K)`-modules**: a `𝔤`-module morphism commuting with the actions of
`K`. -/
structure Hom (M : GKModule Ad V) (N : GKModule Ad W) extends V →ₗ⁅k,𝔤⁆ W where
  /-- The morphism commutes with the actions of `K`. -/
  map_ρ (g : K) (v : V) : toLieModuleHom (M.ρ g v) = N.ρ g (toLieModuleHom v)

namespace Hom

variable {M : GKModule Ad V} {N : GKModule Ad W} {P : GKModule Ad U} {Q : GKModule Ad X}

/-- A morphism of `(𝔤, K)`-modules is a function through its underlying `𝔤`-module morphism. -/
instance instFunLike : FunLike (Hom M N) V W where
  coe φ := φ.toLieModuleHom
  coe_injective φ ψ h := by
    obtain ⟨φ, _⟩ := φ
    obtain ⟨ψ, _⟩ := ψ
    congr
    exact LieModuleHom.coe_injective h

/-- A morphism of `(𝔤, K)`-modules is linear. -/
instance instLinearMapClass : LinearMapClass (Hom M N) k V W where
  map_add φ := map_add φ.toLieModuleHom
  map_smulₛₗ φ := map_smul φ.toLieModuleHom

@[simp]
theorem coe_toLieModuleHom (φ : Hom M N) : ⇑φ.toLieModuleHom = φ :=
  (rfl)

@[simp]
theorem coe_mk (f : V →ₗ⁅k,𝔤⁆ W) (h : ∀ (g : K) (v : V), f (M.ρ g v) = N.ρ g (f v)) :
    ⇑(⟨f, h⟩ : Hom M N) = f :=
  (rfl)

theorem toLieModuleHom_injective :
    Function.Injective (toLieModuleHom : Hom M N → V →ₗ⁅k,𝔤⁆ W) := fun _ _ h ↦
  DFunLike.ext _ _ (LieModuleHom.congr_fun h)

@[ext]
theorem ext {φ ψ : Hom M N} (h : ∀ v, φ v = ψ v) : φ = ψ :=
  DFunLike.ext _ _ h

@[simp]
theorem map_lie (φ : Hom M N) (x : 𝔤) (v : V) : φ ⁅x, v⁆ = ⁅x, φ v⁆ :=
  φ.toLieModuleHom.map_lie x v

@[simp]
theorem map_ρ_apply (φ : Hom M N) (g : K) (v : V) : φ (M.ρ g v) = N.ρ g (φ v) :=
  φ.map_ρ g v

/-- The underlying intertwining map `M.ρ → N.ρ` of the actions of `K`. -/
def toIntertwiningMap (φ : Hom M N) : IntertwiningMap M.ρ N.ρ :=
  φ.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap M.ρ N.ρ φ.map_ρ

@[simp]
theorem coe_toIntertwiningMap (φ : Hom M N) : ⇑φ.toIntertwiningMap = φ :=
  (rfl)

/-- The **eigenspace** of an endomorphism `f` of a `(𝔤, K)`-module for the eigenvalue `c`: the
kernel of `f - c`, a `(𝔤, K)`-submodule because `f` commutes with `𝔤` and `K`. -/
def eigenspace (f : Hom M M) (c : k) : GKSubmodule M where
  toLieSubmodule := (f.toLieModuleHom - c • LieModuleHom.id).ker
  apply_mem g v hv := by
    simp_all [LieModuleHom.mem_ker, sub_eq_zero]

@[simp]
theorem mem_eigenspace {f : Hom M M} {c : k} {v : V} : v ∈ f.eigenspace c ↔ f v = c • v := by
  simp [← GKSubmodule.mem_toLieSubmodule, eigenspace, LieModuleHom.mem_ker, sub_eq_zero]

/-- The **kernel** of a morphism of `(𝔤, K)`-modules, a `(𝔤, K)`-submodule. -/
def ker (φ : Hom M N) : GKSubmodule M where
  toLieSubmodule := φ.toLieModuleHom.ker
  apply_mem g v hv := by
    simp_all [LieModuleHom.mem_ker]

@[simp]
theorem mem_ker {φ : Hom M N} {v : V} : v ∈ φ.ker ↔ φ v = 0 :=
  LieModuleHom.mem_ker

/-- A morphism of `(𝔤, K)`-modules is injective exactly when its kernel is `⊥`. -/
theorem ker_eq_bot_iff {φ : Hom M N} : φ.ker = ⊥ ↔ Function.Injective φ := by
  rw [← GKSubmodule.toLieSubmodule_inj, GKSubmodule.toLieSubmodule_bot]
  exact LieModuleHom.ker_eq_bot (f := φ.toLieModuleHom)

/-- The **range** of a morphism of `(𝔤, K)`-modules, a `(𝔤, K)`-submodule. -/
def range (φ : Hom M N) : GKSubmodule N where
  toLieSubmodule := φ.toLieModuleHom.range
  apply_mem g w hw := by
    obtain ⟨v, rfl⟩ := (LieModuleHom.mem_range _ _).1 hw
    exact (LieModuleHom.mem_range _ _).2 ⟨M.ρ g v, φ.map_ρ g v⟩

@[simp]
theorem mem_range {φ : Hom M N} {w : W} : w ∈ φ.range ↔ ∃ v, φ v = w :=
  LieModuleHom.mem_range _ _

/-- A morphism of `(𝔤, K)`-modules is surjective exactly when its range is `⊤`. -/
theorem range_eq_top_iff {φ : Hom M N} : φ.range = ⊤ ↔ Function.Surjective φ := by
  rw [← GKSubmodule.toLieSubmodule_inj, GKSubmodule.toLieSubmodule_top]
  exact LieModuleHom.range_eq_top (f := φ.toLieModuleHom)

variable (M) in
/-- The identity morphism. -/
def id : Hom M M where
  toLieModuleHom := LieModuleHom.id
  map_ρ _ _ := rfl

@[simp]
theorem coe_id : ⇑(id M) = _root_.id :=
  (rfl)

theorem id_apply (v : V) : id M v = v :=
  (rfl)

/-- The composite of two morphisms. -/
def comp (ψ : Hom N P) (φ : Hom M N) : Hom M P where
  toLieModuleHom := ψ.toLieModuleHom.comp φ.toLieModuleHom
  map_ρ g v := (congrArg ψ (φ.map_ρ g v)).trans (ψ.map_ρ g (φ v))

@[simp]
theorem coe_comp (ψ : Hom N P) (φ : Hom M N) : ⇑(ψ.comp φ) = ψ ∘ φ :=
  (rfl)

@[simp]
theorem comp_apply (ψ : Hom N P) (φ : Hom M N) (v : V) : ψ.comp φ v = ψ (φ v) :=
  (rfl)

@[simp]
theorem id_comp (φ : Hom M N) : (id N).comp φ = φ :=
  ext fun _ ↦ rfl

@[simp]
theorem comp_id (φ : Hom M N) : φ.comp (id M) = φ :=
  ext fun _ ↦ rfl

theorem comp_assoc (χ : Hom P Q) (ψ : Hom N P) (φ : Hom M N) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  ext fun _ ↦ rfl

/-- The inverse morphism of a bijective morphism of `(𝔤, K)`-modules. -/
noncomputable def inverse (φ : Hom M N) (h : Function.Bijective φ) : Hom N M :=
  let e := Equiv.ofBijective φ h
  { toLieModuleHom := φ.toLieModuleHom.inverse e.symm e.symm_apply_apply e.apply_symm_apply
    map_ρ := fun a ↦
      Function.Semiconj.inverse_left (φ.map_ρ_apply a) e.symm_apply_apply e.apply_symm_apply }

@[simp]
theorem inverse_apply_apply (φ : Hom M N) (h : Function.Bijective φ) (v : V) :
    φ.inverse h (φ v) = v :=
  (Equiv.ofBijective φ h).symm_apply_apply v

@[simp]
theorem apply_inverse_apply (φ : Hom M N) (h : Function.Bijective φ) (w : W) :
    φ (φ.inverse h w) = w :=
  (Equiv.ofBijective φ h).apply_symm_apply w

theorem inverse_bijective (φ : Hom M N) (h : Function.Bijective φ) :
    Function.Bijective (φ.inverse h) :=
  (Equiv.ofBijective φ h).symm.bijective

/-- A morphism whose image lies in a submodule, with codomain restricted to that submodule. -/
def codRestrict (φ : Hom M N) (S : GKSubmodule N) (h : ∀ v, φ v ∈ S) :
    Hom M (N.submodule S) where
  toLieModuleHom := φ.toLieModuleHom.codRestrict S.toLieSubmodule h
  map_ρ a v := by
    apply Subtype.ext
    rw [submodule_ρ_apply_coe]
    exact φ.map_ρ_apply a v

@[simp]
theorem codRestrict_apply_coe (φ : Hom M N) (S : GKSubmodule N) (h : ∀ v, φ v ∈ S) (v : V) :
    (φ.codRestrict S h v : W) = φ v :=
  (rfl)

end Hom

end GKModule

namespace GKSubmodule

variable {M : GKModule Ad V} {N : GKModule Ad W}

/-- Inverse image of a `(𝔤, K)`-submodule along a morphism. -/
def comap (S : GKSubmodule N) (φ : M.Hom N) : GKSubmodule M where
  toLieSubmodule := S.toLieSubmodule.comap φ.toLieModuleHom
  apply_mem a v hv := by
    apply LieSubmodule.mem_comap.mpr
    rw [GKModule.Hom.coe_toLieModuleHom, φ.map_ρ_apply]
    exact S.apply_mem a (LieSubmodule.mem_comap.mp hv)

@[simp]
theorem mem_comap {S : GKSubmodule N} {φ : M.Hom N} {v : V} :
    v ∈ S.comap φ ↔ φ v ∈ S :=
  LieSubmodule.mem_comap

@[simp]
theorem toLieSubmodule_comap (S : GKSubmodule N) (φ : M.Hom N) :
    (S.comap φ).toLieSubmodule = S.toLieSubmodule.comap φ.toLieModuleHom :=
  (rfl)

/-- The inclusion of a `(𝔤, K)`-submodule into the ambient module. -/
def incl (S : GKSubmodule M) : (M.submodule S).Hom M where
  toLieModuleHom := S.toLieSubmodule.incl
  map_ρ a v := M.submodule_ρ_apply_coe S a v

@[simp]
theorem coe_incl (S : GKSubmodule M) : ⇑S.incl = Subtype.val :=
  (rfl)

theorem incl_injective (S : GKSubmodule M) : Function.Injective S.incl :=
  S.toLieSubmodule.injective_incl

@[simp]
theorem range_incl (S : GKSubmodule M) : S.incl.range = S :=
  toLieSubmodule_injective S.toLieSubmodule.range_incl

@[simp]
theorem incl_comp_codRestrict (S : GKSubmodule N) (φ : M.Hom N) (h : ∀ v, φ v ∈ S) :
    S.incl.comp (φ.codRestrict S h) = φ :=
  GKModule.Hom.ext fun _ ↦ rfl

end GKSubmodule

end TauCeti
