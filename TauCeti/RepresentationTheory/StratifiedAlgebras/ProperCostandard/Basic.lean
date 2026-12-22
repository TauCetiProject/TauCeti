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

## References

* A. Frisk, [Two-step tilting for standardly stratified algebras](
  https://admjournal.luguniv.edu.ua/index.php/adm/article/view/998),
  Algebra and Discrete Mathematics 3 (2004), no. 3, 38–59, §2.1, p. 40, dual of (wPS3).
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

theorem properCostandardSubmodule_def :
    properCostandardSubmodule ι i =
      let p := LinearMap.range (ι i).hom
      (Module.cotraceFamily R (fun j : {j // ¬j < i} ↦ ↥(E j)) (E i ⧸ p)).comap p.mkQ :=
  (rfl)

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
    simp [p, LinearMap.comp_assoc, LinearMap.range_mkQ_comp]

variable {M : ModuleCat.{v} R}

/-- A map lands in the proper costandard iff all tests killing the marked image kill it. -/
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

/-- The lift restricts the codomain of the underlying linear map. -/
@[simp]
theorem properCostandardLift_hom (g : M ⟶ E i)
    (h : ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → g ≫ f = 0) :
    (properCostandardLift ι i g h).hom =
      g.hom.codRestrict (properCostandardSubmodule ι i) (fun x ↦
        (range_le_properCostandardSubmodule_iff ι i g).mpr h (LinearMap.mem_range_self _ x)) :=
  (rfl)

@[reassoc (attr := simp)]
theorem properCostandardLift_ι (g : M ⟶ E i)
    (h : ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → g ≫ f = 0) :
    properCostandardLift ι i g h ≫ properCostandardι ι i = g := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, properCostandardι_hom, properCostandardLift_hom,
    LinearMap.subtype_comp_codRestrict]

instance (g : M ⟶ E i) [Mono g]
    (h : ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → g ≫ f = 0) :
    Mono (properCostandardLift ι i g h) :=
  mono_of_mono_fac (properCostandardLift_ι ι i g h)

/-- Each defining test kills the inclusion. -/
theorem properCostandardι_comp_eq_zero {j : I} (hj : ¬j < i)
    (f : E i ⟶ E j) (hf : ι i ≫ f = 0) : properCostandardι ι i ≫ f = 0 := by
  apply (range_le_properCostandardSubmodule_iff ι i _).mp _ j hj f hf
  rw [properCostandardι_hom, Submodule.range_subtype]

/-- An ambient map preserving the marked images carries the proper costandard
into the proper costandard at a weakly higher label. -/
theorem properCostandardι_comp_comp_eq_zero
    {I : Type w} [Preorder I] {L E : I → ModuleCat.{v} R}
    {ι : ∀ j, L j ⟶ E j} {i j k : I} {g : E i ⟶ E j} {a : L i ⟶ L j}
    (hij : i ≤ j) (hg : ι i ≫ g = a ≫ ι j) (hk : ¬k < j) {f : E j ⟶ E k}
    (hf : ι j ≫ f = 0) : (properCostandardι ι i ≫ g) ≫ f = 0 := by
  rw [Category.assoc]
  apply properCostandardι_comp_eq_zero ι i (fun h ↦ hk (lt_of_lt_of_le h hij))
  rw [← Category.assoc, hg, Category.assoc, hf, Limits.comp_zero]

/-- A map factors uniquely through the proper costandard precisely when every test
that kills the distinguished map also kills it. -/
theorem existsUnique_comp_properCostandardι_iff (g : M ⟶ E i) :
    (∃! u : M ⟶ properCostandard ι i, u ≫ properCostandardι ι i = g) ↔
      ∀ j, ¬j < i → ∀ f : E i ⟶ E j, ι i ≫ f = 0 → g ≫ f = 0 := by
  constructor
  · rintro ⟨u, rfl, -⟩ j hj f hf
    rw [Category.assoc, properCostandardι_comp_eq_zero ι i hj f hf, Limits.comp_zero]
  · intro h
    exact ⟨properCostandardLift ι i g h, properCostandardLift_ι ι i g h, fun u hu ↦
      (cancel_mono (properCostandardι ι i)).mp (hu.trans (properCostandardLift_ι ι i g h).symm)⟩

/-- The distinguished map into the proper costandard. -/
def properCostandardSocle : L i ⟶ properCostandard ι i :=
  properCostandardLift ι i (ι i) fun _ _ _ hf ↦ hf

/-- The underlying map is the codomain restriction of the distinguished map. -/
@[simp]
theorem properCostandardSocle_hom :
    (properCostandardSocle ι i).hom =
      (ι i).hom.codRestrict (properCostandardSubmodule ι i) (fun x ↦
        (range_le_properCostandardSubmodule_iff ι i (ι i)).mpr (fun _ _ _ hf ↦ hf)
          (LinearMap.mem_range_self _ x)) :=
  properCostandardLift_hom ι i (ι i) _

@[reassoc (attr := simp)]
theorem properCostandardSocle_ι : properCostandardSocle ι i ≫ properCostandardι ι i = ι i :=
  properCostandardLift_ι _ _ _ _

instance [Mono (ι i)] : Mono (properCostandardSocle ι i) :=
  mono_of_mono_fac (properCostandardSocle_ι ι i)

/-- An essential image remains essential in the proper costandard. -/
theorem isEssential_range_properCostandardSocle (h : IsEssential (LinearMap.range (ι i).hom)) :
    IsEssential (LinearMap.range (properCostandardSocle ι i).hom) := by
  rw [properCostandardSocle_hom, LinearMap.range_codRestrict]
  exact h.comap _

/-- An essential embedding remains essential in the proper costandard. -/
theorem isEssentialMono_properCostandardSocle (h : IsEssentialMono (ι i)) :
    IsEssentialMono (properCostandardSocle ι i) := by
  have := h.mono
  apply (ModuleCat.isEssentialMono_iff _).mpr
  refine ⟨(ModuleCat.mono_iff_injective _).mp inferInstance, ?_⟩
  exact isEssential_range_properCostandardSocle ι i ((ModuleCat.isEssentialMono_iff _).mp h).2

/-- A semisimple essential image is the full socle. -/
theorem range_properCostandardSocle_eq_socle [IsSemisimpleModule R (L i)]
    (h : IsEssential (LinearMap.range (ι i).hom)) :
    LinearMap.range (properCostandardSocle ι i).hom = socle R (properCostandard ι i) :=
  (isEssential_range_properCostandardSocle ι i h).eq_socle_of_isSemisimpleModule
    (IsSemisimpleModule.range _)

/-- Proper costandards with essential simple socle are indecomposable. -/
theorem isIndecomposableModule_properCostandard [Simple (L i)] (h : IsEssentialMono (ι i)) :
    IsIndecomposableModule R (properCostandard ι i) := by
  obtain ⟨hinj, hess⟩ := (ModuleCat.isEssentialMono_iff _).mp
    (isEssentialMono_properCostandardSocle ι i h)
  exact hess.isIndecomposableModule_of_isAtom (isSimpleModule_iff_isAtom.mp
    (IsSimpleModule.congr (LinearEquiv.ofInjective _ hinj).symm))

end TauCeti.StratifiedAlgebras
