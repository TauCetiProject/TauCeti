/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Envelope

/-!
# Proper costandards inside injective envelopes

Take the inverse image of the largest strictly lower part of the envelope modulo
the given simple. This tests all labels outside the strict lower set, including
the other members of the same stratum. The construction and its lifting property
make sense for arbitrary maps and a strict relation.

For the support description see Frisk, *Two-step tilting for standardly stratified
algebras*, §2.1, p. 40, dual of (wPS3).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LT I] {L E : I → ModuleCat.{v} R}
  (ι : ∀ j, L j ⟶ E j) (i : I)

/-- The inverse image of the cotrace in the quotient by the distinguished submodule. -/
def properCostandardSubmodule : Submodule R (E i) :=
  let p := LinearMap.range (ι i).hom
  (Module.cotraceFamily R (fun j : {j // ¬j < i} ↦ ↥(E j)) (E i ⧸ p)).comap p.mkQ

/-- The proper costandard as a bundled module. -/
abbrev properCostandard : ModuleCat.{v} R :=
  ModuleCat.of R (properCostandardSubmodule ι i)

/-- The inclusion in the ambient module. -/
def properCostandardι : properCostandard ι i ⟶ E i :=
  ModuleCat.ofHom (properCostandardSubmodule ι i).subtype

instance : Mono (properCostandardι ι i) :=
  ModuleCat.mono_as_hom'_subtype _

@[simp]
theorem properCostandardι_hom :
    (properCostandardι ι i).hom = (properCostandardSubmodule ι i).subtype := (rfl)

/-- Test membership without referring to a quotient. -/
theorem mem_properCostandardSubmodule_iff (x : E i) :
    x ∈ properCostandardSubmodule ι i ↔
      ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → f.hom x = 0 := by
  let p := LinearMap.range (ι i).hom
  rw [properCostandardSubmodule, Submodule.mem_comap, Module.mem_cotraceFamily_iff]
  constructor
  · intro h j hj f hf
    have hk : p ≤ LinearMap.ker f.hom := LinearMap.range_le_ker_iff.mpr
      (by rw [← ModuleCat.hom_comp, hf, ModuleCat.hom_zero])
    exact h ⟨j, hj⟩ (p.liftQ f.hom hk)
  · intro h j f
    apply h j j.property (ModuleCat.ofHom (f.comp p.mkQ))
    apply ModuleCat.hom_ext
    have he : p.mkQ.comp (ι i).hom = 0 :=
      LinearMap.range_le_ker_iff.mp (by rw [Submodule.ker_mkQ])
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_assoc, he,
      LinearMap.comp_zero, ModuleCat.hom_zero]

variable {M : ModuleCat.{v} R}

/-- A map lands in the proper costandard iff it is killed by the tests killing the simple. -/
theorem range_le_properCostandardSubmodule_iff (g : M ⟶ E i) :
    LinearMap.range g.hom ≤ properCostandardSubmodule ι i ↔
      ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → g ≫ f = 0 := by
  constructor
  · intro h j hj f hf
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (mem_properCostandardSubmodule_iff ι i _).mp
        (h (LinearMap.mem_range_self g.hom x)) j hj f hf)
  · rintro h _ ⟨x, rfl⟩
    exact (mem_properCostandardSubmodule_iff ι i _).mpr fun j hj f hf ↦
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h j hj f hf)) x

/-- Restrict the codomain of a map satisfying the proper-costandard tests. -/
def properCostandardLift (g : M ⟶ E i)
    (h : ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → g ≫ f = 0) :
    M ⟶ properCostandard ι i :=
  ModuleCat.ofHom (g.hom.codRestrict _ fun x ↦
    (range_le_properCostandardSubmodule_iff ι i g).mpr h (LinearMap.mem_range_self _ x))

@[reassoc (attr := simp)]
theorem properCostandardLift_ι (g : M ⟶ E i)
    (h : ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → g ≫ f = 0) :
    properCostandardLift ι i g h ≫ properCostandardι ι i = g := by
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Each defining test kills the inclusion. -/
theorem properCostandardι_comp_eq_zero {j : I} (hj : ¬j < i)
    (f : E i ⟶ E j) (hf : ι i ≫ f = 0) : properCostandardι ι i ≫ f = 0 := by
  apply (range_le_properCostandardSubmodule_iff ι i _).mp _ j hj f hf
  rw [properCostandardι_hom, Submodule.range_subtype]

/-- The distinguished map into the proper costandard. -/
def properCostandardSocle : L i ⟶ properCostandard ι i :=
  properCostandardLift ι i (ι i) fun _ _ _ hf ↦ hf

@[reassoc (attr := simp)]
theorem properCostandardSocle_ι : properCostandardSocle ι i ≫ properCostandardι ι i = ι i :=
  properCostandardLift_ι _ _ _ _

/-- The simple remains essential in the proper costandard. -/
theorem isEssentialMono_properCostandardSocle (h : IsEssentialMono (ι i)) :
    IsEssentialMono (properCostandardSocle ι i) := by
  obtain ⟨hinj, hess⟩ := (ModuleCat.isEssentialMono_iff _).mp h
  apply (ModuleCat.isEssentialMono_iff _).mpr
  refine ⟨fun _ _ he ↦ hinj (congrArg Subtype.val he), ?_⟩
  rw [properCostandardSocle, properCostandardLift, ModuleCat.hom_ofHom,
    LinearMap.range_codRestrict]
  exact hess.comap _

/-- A semisimple essential image is the full socle. -/
theorem range_properCostandardSocle_eq_socle [IsSemisimpleModule R (L i)]
    (h : IsEssentialMono (ι i)) :
    LinearMap.range (properCostandardSocle ι i).hom = socle R (properCostandard ι i) :=
  ((ModuleCat.isEssentialMono_iff _).mp
    (isEssentialMono_properCostandardSocle ι i h)).2.eq_socle_of_isSemisimpleModule
      (IsSemisimpleModule.range _)

/-- Proper costandards with essential simple socle are indecomposable. -/
theorem isIndecomposableModule_properCostandard [Simple (L i)] (h : IsEssentialMono (ι i)) :
    IsIndecomposableModule R (properCostandard ι i) := by
  obtain ⟨hinj, hess⟩ := (ModuleCat.isEssentialMono_iff _).mp
    (isEssentialMono_properCostandardSocle ι i h)
  exact hess.isIndecomposableModule_of_isAtom (isSimpleModule_iff_isAtom.mp
    (IsSimpleModule.congr (LinearEquiv.ofInjective _ hinj).symm))

end TauCeti.StratifiedAlgebras
