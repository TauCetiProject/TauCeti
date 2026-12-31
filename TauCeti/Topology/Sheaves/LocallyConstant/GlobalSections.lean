/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Smooth.LocallyConstant
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Projection
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.DisjointGluing
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Global sections as a complete module over locally constant functions

Restriction to a clopen subset identifies its sections with the image of its characteristic
function acting on global sections. The inverse extends a section by zero. On a Hausdorff space
with a basis of compact opens, the sheaf gluing law then identifies the global sections with the
complete part of that module.

## Main results

* `TopCat.Sheaf.charFnRangeEquivSections`: restriction identifies the characteristic-function
  summand with sections over a clopen.
* `TopCat.Sheaf.extendByZero`: extension by zero from a clopen, inverse to restriction on the
  global sections fixed by the clopen's characteristic function.
* `TopCat.Sheaf.ker_restrictLocallyConstantSections_clopen`: the kernel of restriction to a
  clopen is the complementary summand.
* `TopCat.Sheaf.existsUnique_gluing_compactOpens`: compatible sections over the compact opens
  inside an open that they cover glue to a unique section over it.
* `TopCat.Sheaf.completeModules_globalSections` and `TopCat.Sheaf.globalSectionsToCompleteModules`:
  global sections form a complete module, functorially in the sheaf.

## References

* David Hansen, Tasho Kaletha and Jared Weinstein, *On the Kottwitz conjecture for local shtuka
  spaces*, Forum of Mathematics, Pi 10 (2022), p. 74. Lemma B.2.4 gives the restriction
  isomorphism and the inverse-limit formula for global sections, which gives the identification
  with the complete part. The functor to complete modules is the global-sections direction of
  Lemma B.2.5.
* [TauCeti PR #49415](https://github.com/TauCetiProject/TauCeti/pull/49415) at
  `639bc4fd401e26b5f6b74b6976da19c5a1af9884` supplies statements and proof arguments for extension
  by zero, restriction after characteristic-function multiplication, and completeness by gluing.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {R : Type u}

section Ring

variable [Ring R] (F : X.Sheaf (ModuleCat.{u} R))

/-- Sections over an open as a module over the global ring of locally constant functions.
A scalar acts through its restriction to the open. -/
abbrev sectionsLocallyConstantModule (U : Opens X) : ModuleCat.{u} (LocallyConstant X R) :=
  @ModuleCat.of (LocallyConstant X R) _ (F.presheaf.obj (op U)) inferInstance
    (Module.compHom _ (LocallyConstant.comapRingHom
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))))

/-- The action of a global scalar on sections over an open is the action of its restriction. -/
theorem sectionsLocallyConstantModule_smul {U : Opens X} (f : LocallyConstant X R)
    (s : F.sectionsLocallyConstantModule U) :
    f • s = (f.comap ⟨Subtype.val, continuous_subtypeVal⟩ : LocallyConstant U R) •
      (s : F.presheaf.obj (op U)) :=
  (rfl)

/-- Restriction of sections as a linear map over the global ring of locally constant functions. -/
def restrictLocallyConstantSections {U V : Opens X} (i : U ⟶ V) :
    F.sectionsLocallyConstantModule V →ₗ[LocallyConstant X R]
      F.sectionsLocallyConstantModule U where
  toFun s := F.presheaf.map i.op s
  map_add' := map_add _
  map_smul' f s := by
    have hcomp : (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, X)).comp
        ⟨Set.inclusion i.le, continuous_inclusion i.le⟩ =
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)) :=
      ContinuousMap.ext fun _ ↦ rfl
    simp only [F.sectionsLocallyConstantModule_smul, F.map_smul_locallyConstant,
      LocallyConstant.comap_comap, hcomp, RingHom.id_apply]

/-- The linear restriction acts by the sheaf restriction on native sections. -/
@[simp]
theorem restrictLocallyConstantSections_apply {U V : Opens X} (i : U ⟶ V)
    (s : F.presheaf.obj (op V)) :
    F.restrictLocallyConstantSections i s = F.presheaf.map i.op s :=
  (rfl)

/-- Restricting twice is restricting once. -/
theorem restrictLocallyConstantSections_restrictLocallyConstantSections {U V W : Opens X}
    (i : U ⟶ V) (j : V ⟶ W) (s : F.sectionsLocallyConstantModule W) :
    F.restrictLocallyConstantSections i (F.restrictLocallyConstantSections j s) =
      F.restrictLocallyConstantSections (i ≫ j) s := by
  rw [F.restrictLocallyConstantSections_apply, F.restrictLocallyConstantSections_apply,
    F.restrictLocallyConstantSections_apply, op_comp, Functor.map_comp,
    ConcreteCategory.comp_apply]

/-- Taking a germ commutes with the action of a globally defined locally constant function. -/
@[simp]
theorem germ_sectionsLocallyConstantModule_smul {U : Opens X} (f : LocallyConstant X R)
    (s : F.sectionsLocallyConstantModule U) (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx (f • s) = f x • F.presheaf.germ U x hx s := by
  simp only [F.sectionsLocallyConstantModule_smul, F.germ_smul, LocallyConstant.coe_comap_apply,
    ContinuousMap.coe_mk]

/-- Multiplication by a clopen characteristic function kills germs outside the clopen. -/
@[simp]
theorem germ_charFn_smul_of_notMem {U : Opens X} {K : Set X} (hK : IsClopen K)
    (s : F.sectionsLocallyConstantModule U) (x : X) (hx : x ∈ U) (hxK : x ∉ K) :
    F.presheaf.germ U x hx (LocallyConstant.charFn R hK • s) = 0 := by
  simp only [F.germ_sectionsLocallyConstantModule_smul, LocallyConstant.coe_charFn,
    Set.indicator_of_notMem hxK, zero_smul]

/-- Restriction of global sections to a clopen subset is surjective. -/
theorem surjective_restrictLocallyConstantSections_clopen {U : Opens X}
    (hU : IsClosed (U : Set X)) :
    Function.Surjective (F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤))) := by
  intro s
  let V : Opens X := ⟨(U : Set X)ᶜ, hU.isOpen_compl⟩
  have hd : Disjoint U V := disjoint_iff.mpr (Opens.ext (Set.inter_compl_self _))
  have hc : U ⊔ V = ⊤ := Opens.ext (Set.union_compl_self _)
  obtain ⟨t, ht, _⟩ := F.exists_section_sup_of_disjoint hd s 0
  refine ⟨F.presheaf.map (eqToHom hc.symm).op t, ?_⟩
  rw [restrictLocallyConstantSections_apply]
  exact (F.presheaf.map_map_apply _ _ _ _).trans ht

/-- Restriction to an open contained in a clopen forgets multiplication by the clopen's
characteristic function. -/
theorem restrictLocallyConstantSections_charFn_smul {U : Opens X} {K : Set X}
    (hK : IsClopen K) (hU : (U : Set X) ⊆ K) (s : F.sectionsLocallyConstantModule ⊤) :
    F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤))
      (LocallyConstant.charFn R hK • s) =
      F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤)) s := by
  apply Presheaf.section_ext F U
  intro x hx
  simp only [F.restrictLocallyConstantSections_apply, Presheaf.germ_res_apply,
    F.germ_sectionsLocallyConstantModule_smul, LocallyConstant.coe_charFn,
    Set.indicator_of_mem (hU hx), Pi.one_apply, one_smul]

private theorem restrictLocallyConstantSections_charFn_smul_self {U : Opens X}
    (hU : IsClopen (U : Set X)) (s : F.sectionsLocallyConstantModule ⊤) :
    F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤))
      (LocallyConstant.charFn R hU • s) =
      F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤)) s :=
  F.restrictLocallyConstantSections_charFn_smul hU Set.Subset.rfl s

/-- Two global sections have the same characteristic-function cutoff on a clopen exactly when
their restrictions to the clopen agree. -/
theorem charFn_smul_eq_iff_restrictLocallyConstantSections_eq {U : Opens X}
    (hU : IsClopen (U : Set X)) (s t : F.sectionsLocallyConstantModule ⊤) :
    LocallyConstant.charFn R hU • s = LocallyConstant.charFn R hU • t ↔
      F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤)) s =
        F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤)) t := by
  let i : U ⟶ ⊤ := homOfLE le_top
  let restrict_cutoff := F.restrictLocallyConstantSections_charFn_smul_self hU
  constructor
  · intro h
    exact (restrict_cutoff s).symm.trans
      ((congrArg (F.restrictLocallyConstantSections i) h).trans (restrict_cutoff t))
  · intro h
    apply Presheaf.section_ext F (⊤ : Opens X)
    intro x hx
    by_cases hxU : x ∈ (U : Set X)
    · have hGerm : F.presheaf.germ ⊤ x hx s = F.presheaf.germ ⊤ x hx t := by
        simpa only [F.restrictLocallyConstantSections_apply, Presheaf.germ_res_apply] using
          congrArg (fun z ↦ F.presheaf.germ U x hxU z) h
      simp only [F.germ_sectionsLocallyConstantModule_smul, hGerm]
    · simp only [F.germ_charFn_smul_of_notMem hU _ x hx hxU]

variable (X R)

/-- Global sections as a functor to modules over the global ring of locally constant functions.
The definition is exposed so that the functor can act directly on the sheaf's native sections. -/
@[expose] def globalSectionsLocallyConstant :
    X.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} (LocallyConstant X R) where
  obj F := F.sectionsLocallyConstantModule ⊤
  map {F G} φ := ModuleCat.ofHom (X := F.sectionsLocallyConstantModule ⊤)
    (Y := G.sectionsLocallyConstantModule ⊤)
    { toFun := fun s ↦ φ.hom.app (op ⊤) s
      map_add' := map_add _
      map_smul' f s := by
        simp only [F.sectionsLocallyConstantModule_smul, G.sectionsLocallyConstantModule_smul,
          hom_app_smul φ, RingHom.id_apply] }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- The value of the global-sections functor at a sheaf is its module of global sections. -/
@[simp]
theorem globalSectionsLocallyConstant_obj :
    (globalSectionsLocallyConstant X R).obj F = F.sectionsLocallyConstantModule ⊤ :=
  (rfl)

/-- On a sheaf morphism, the global-sections functor acts by its component over the whole space. -/
@[simp]
theorem globalSectionsLocallyConstant_map_apply {F G : X.Sheaf (ModuleCat.{u} R)} (φ : F ⟶ G)
    (s : F.presheaf.obj (op ⊤)) :
    (globalSectionsLocallyConstant X R).map φ s = φ.hom.app (op ⊤) s :=
  (rfl)

variable {X R}

/-- If the compact opens inside an open `U` cover it, any family of sections over them compatible
under compact-open restrictions is the restriction of a unique section over `U`. -/
theorem existsUnique_gluing_compactOpens {U : Opens X}
    (hcover : U ≤ ⨆ W : {W : CompactOpens X // (W : Set X) ⊆ U}, W.val.toOpens)
    (s : ∀ W : {W : CompactOpens X // (W : Set X) ⊆ U},
      F.sectionsLocallyConstantModule W.val.toOpens)
    (hs : ∀ {V W : {W : CompactOpens X // (W : Set X) ⊆ U}} (h : V.val ≤ W.val),
      F.restrictLocallyConstantSections (homOfLE (X := Opens X) h) (s W) = s V) :
    ∃! t : F.sectionsLocallyConstantModule U, ∀ W : {W : CompactOpens X // (W : Set X) ⊆ U},
      F.restrictLocallyConstantSections (homOfLE (X := Opens X) W.property) t = s W := by
  simp only [F.restrictLocallyConstantSections_apply] at hs ⊢
  refine F.existsUnique_gluing' (fun W : {W : CompactOpens X // (W : Set X) ⊆ U} ↦ W.val.toOpens)
    U (fun W ↦ homOfLE (X := Opens X) W.property) hcover s ?_
  exact Presheaf.isCompatible_of_forall_exists_map_eq (F := F.presheaf) fun V W ↦
    ⟨(V.val ⊔ W.val).toOpens, s ⟨V.val ⊔ W.val, Set.union_subset V.property W.property⟩,
      le_sup_left (α := CompactOpens X), le_sup_right (α := CompactOpens X),
      hs (W := ⟨_, _⟩) le_sup_left, hs (W := ⟨_, _⟩) le_sup_right⟩

end Ring

variable [CommRing R] (F : X.Sheaf (ModuleCat.{u} R))

/-- The kernel of restriction to a clopen is the image of the complementary idempotent on
global sections. -/
theorem ker_restrictLocallyConstantSections_clopen {U : Opens X} (hU : IsClopen (U : Set X)) :
    (F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤))).ker =
      (LinearMap.lsmul (LocallyConstant X R) (F.sectionsLocallyConstantModule ⊤)
        (1 - LocallyConstant.charFn R hU)).range := by
  let action : LocallyConstant X R →ₐ[LocallyConstant X R]
      Module.End (LocallyConstant X R) (F.sectionsLocallyConstantModule ⊤) :=
    Algebra.lsmul _ _ _
  let p := action (LocallyConstant.charFn R hU)
  have hp : IsIdempotentElem p := (LocallyConstant.isIdempotentElem_charFn R hU).map action
  have hker : (F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤))).ker = p.ker := by
    ext s
    simpa only [LinearMap.mem_ker, Algebra.lsmul_apply, smul_zero, map_zero, p, action] using
      (F.charFn_smul_eq_iff_restrictLocallyConstantSections_eq hU s 0).symm
  rw [hker, LinearMap.IsIdempotentElem.ker_eq_range_one_sub hp]
  have complement : 1 - p = action (1 - LocallyConstant.charFn R hU) := by
    rw [map_sub, map_one]
  rw [complement]
  exact congrArg LinearMap.range (LinearMap.ext fun s ↦ by
    simp only [action, Algebra.lsmul_apply, LinearMap.lsmul_apply])

/-- Restriction identifies sections in the image of a clopen characteristic function with all
sections over that clopen. Both sides are modules over the global locally constant functions. -/
def charFnRangeEquivSections {U : Opens X} (hU : IsClosed (U : Set X)) :
    LinearMap.range (LinearMap.lsmul (LocallyConstant X R) (F.sectionsLocallyConstantModule ⊤)
      (LocallyConstant.charFn R ⟨hU, U.isOpen⟩)) ≃ₗ[LocallyConstant X R]
        F.sectionsLocallyConstantModule U := by
  let e := LocallyConstant.charFn R ⟨hU, U.isOpen⟩
  let p := LinearMap.lsmul (LocallyConstant X R) (F.sectionsLocallyConstantModule ⊤) e
  have he : e * e = e := (LocallyConstant.isIdempotentElem_charFn R ⟨hU, U.isOpen⟩).eq
  have hp : IsIdempotentElem p := by
    rw [isIdempotentElem_iff]
    ext s
    simp only [p, mul_apply_eq_comp, LinearMap.lsmul_apply, ← mul_smul, he]
  let restrict_cutoff := F.restrictLocallyConstantSections_charFn_smul_self ⟨hU, U.isOpen⟩
  refine LinearEquiv.ofBijective ((F.restrictLocallyConstantSections (homOfLE le_top)).comp
    p.range.subtype) ?_
  constructor
  · intro s t hst
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hst
    have hcut := (F.charFn_smul_eq_iff_restrictLocallyConstantSections_eq
      ⟨hU, U.isOpen⟩ s.val t.val).2 hst
    have hs := (LinearMap.IsIdempotentElem.mem_range_iff hp).mp s.property
    have ht := (LinearMap.IsIdempotentElem.mem_range_iff hp).mp t.property
    apply Subtype.ext
    simp only [p, LinearMap.lsmul_apply] at hs ht
    exact hs.symm.trans (hcut.trans ht)
  · intro s
    obtain ⟨t, ht⟩ := F.surjective_restrictLocallyConstantSections_clopen hU s
    refine ⟨⟨p t, LinearMap.mem_range_self p t⟩, ?_⟩
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, p, LinearMap.lsmul_apply] using
      (restrict_cutoff t).trans ht

/-- The characteristic-function summand isomorphism sends a global section to its restriction. -/
@[simp]
theorem charFnRangeEquivSections_apply {U : Opens X} (hU : IsClosed (U : Set X))
    (s : LinearMap.range (LinearMap.lsmul (LocallyConstant X R) (F.sectionsLocallyConstantModule ⊤)
      (LocallyConstant.charFn R ⟨hU, U.isOpen⟩))) :
    F.charFnRangeEquivSections hU s =
      F.restrictLocallyConstantSections (homOfLE (le_top : U ≤ ⊤)) s.val :=
  (rfl)

/-- The extension from a clopen given by the inverse equivalence has zero germ off the clopen. -/
@[simp]
-- The source carrier and coerced subtype value have different definitional forms in simp keys.
theorem germ_charFnRangeEquivSections_symm_eq_zero {U : Opens X} (hU : IsClosed (U : Set X))
    (s : F.sectionsLocallyConstantModule U) (x : X) (hx : x ∉ (U : Set X)) :
    DFunLike.coe (α := no_index _) (ConcreteCategory.hom (F.presheaf.germ ⊤ x (by trivial)))
      (no_index ((F.charFnRangeEquivSections hU).symm s).val) = 0 := by
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp ((F.charFnRangeEquivSections hU).symm s).property
  rw [← ht, LinearMap.lsmul_apply]
  exact F.germ_charFn_smul_of_notMem ⟨hU, U.isOpen⟩ t x (by trivial) hx

/-! ### Extension by zero from a clopen -/

/-- Extension by zero from a clopen `U`: the global section that restricts to `s` on `U` and is
fixed by `1_U` (`TopCat.Sheaf.eq_extendByZero_iff`), so that it vanishes off `U`. -/
def extendByZero {U : Opens X} (hU : IsClosed (U : Set X)) :
    F.sectionsLocallyConstantModule U →ₗ[LocallyConstant X R]
      F.sectionsLocallyConstantModule ⊤ :=
  Submodule.subtype _ ∘ₗ (F.charFnRangeEquivSections hU).symm.toLinearMap

/-- Extension by zero followed by restriction is the identity. -/
@[simp]
theorem restrictLocallyConstantSections_extendByZero {U : Opens X} (hU : IsClosed (U : Set X))
    (s : F.sectionsLocallyConstantModule U) :
    F.restrictLocallyConstantSections (homOfLE le_top) (F.extendByZero hU s) = s :=
  (F.charFnRangeEquivSections_apply hU _).symm.trans
    ((F.charFnRangeEquivSections hU).apply_symm_apply s)

/-- An extension by zero from `U` is fixed by `1_U`. -/
@[simp]
theorem charFn_smul_extendByZero {U : Opens X} (hU : IsClosed (U : Set X))
    (s : F.sectionsLocallyConstantModule U) :
    LocallyConstant.charFn R ⟨hU, U.isOpen⟩ • F.extendByZero hU s = F.extendByZero hU s := by
  obtain ⟨t, ht⟩ := ((F.charFnRangeEquivSections hU).symm s).property
  simp only [extendByZero, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Submodule.subtype_apply, ← ht, LinearMap.lsmul_apply, smul_smul,
    (LocallyConstant.isIdempotentElem_charFn R ⟨hU, U.isOpen⟩).eq]

/-- The extension by zero of `s` is the global section that is fixed by `1_U` and restricts to
`s` on `U`. -/
theorem eq_extendByZero_iff {U : Opens X} (hU : IsClosed (U : Set X))
    (s : F.sectionsLocallyConstantModule U) (t : F.sectionsLocallyConstantModule ⊤) :
    t = F.extendByZero hU s ↔ LocallyConstant.charFn R ⟨hU, U.isOpen⟩ • t = t ∧
      F.restrictLocallyConstantSections (homOfLE le_top) t = s := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨F.charFn_smul_extendByZero hU s, F.restrictLocallyConstantSections_extendByZero hU s⟩
  · have ht : (⟨t, t, h₁⟩ : LinearMap.range _) = (F.charFnRangeEquivSections hU).symm s :=
      (F.charFnRangeEquivSections hU).eq_symm_apply.2
        ((F.charFnRangeEquivSections_apply hU _).trans h₂)
    exact congrArg Subtype.val ht

/-- Extension by zero commutes with morphisms of sheaves. -/
theorem hom_app_extendByZero {G : X.Sheaf (ModuleCat.{u} R)} (φ : F ⟶ G) {U : Opens X}
    (hU : IsClosed (U : Set X)) (s : F.sectionsLocallyConstantModule U) :
    φ.hom.app (op ⊤) (F.extendByZero hU s) = G.extendByZero hU (φ.hom.app (op U) s) := by
  refine (G.eq_extendByZero_iff hU _ _).2 ⟨?_, ?_⟩
  · -- Intended defeq: `(globalSectionsLocallyConstant X R).map φ` acts by `φ.hom.app (op ⊤)`
    -- (`globalSectionsLocallyConstant_map_apply`), so its `C(X, R)`-linearity is the commutation
    -- of `φ.hom.app (op ⊤)` with `1_U`. The goal states it on native sections, where that simp
    -- lemma cannot rewrite.
    exact (map_smul ((globalSectionsLocallyConstant X R).map φ).hom _ _).symm.trans
      (congrArg _ (F.charFn_smul_extendByZero hU s))
  · rw [restrictLocallyConstantSections_apply, ← ConcreteCategory.comp_apply,
      ← φ.hom.naturality, ConcreteCategory.comp_apply]
    exact congrArg _ ((F.restrictLocallyConstantSections_apply _ _).symm.trans
      (F.restrictLocallyConstantSections_extendByZero hU s))

/-- Restricting an extension by zero from `U` to an open `V ⊆ U` restricts the original section. -/
theorem restrictLocallyConstantSections_extendByZero_of_le {U V : Opens X}
    (hU : IsClosed (U : Set X)) (h : V ≤ U)
    (s : F.sectionsLocallyConstantModule U) :
    F.restrictLocallyConstantSections (homOfLE (le_top : V ≤ ⊤)) (F.extendByZero hU s) =
      F.restrictLocallyConstantSections (homOfLE h) s :=
  (F.restrictLocallyConstantSections_restrictLocallyConstantSections (homOfLE h)
    (homOfLE le_top) _).symm.trans
      (congrArg _ (F.restrictLocallyConstantSections_extendByZero hU s))

/-- Restriction to a clopen `U` followed by extension by zero is multiplication by `1_U`. -/
@[simp]
theorem extendByZero_restrictLocallyConstantSections {U : Opens X} (hU : IsClosed (U : Set X))
    (t : F.sectionsLocallyConstantModule ⊤) :
    F.extendByZero hU (F.restrictLocallyConstantSections (homOfLE le_top) t) =
      LocallyConstant.charFn R ⟨hU, U.isOpen⟩ • t :=
  ((F.eq_extendByZero_iff hU _ _).2
    ⟨by rw [smul_smul, (LocallyConstant.isIdempotentElem_charFn R ⟨hU, U.isOpen⟩).eq],
      F.restrictLocallyConstantSections_charFn_smul _ subset_rfl t⟩).symm

/-- An extension by zero from `U` has zero germ at every point outside `U`. -/
theorem germ_extendByZero_of_notMem {U : Opens X} (hU : IsClosed (U : Set X))
    (s : F.sectionsLocallyConstantModule U) (x : X) (hx : x ∉ (U : Set X)) :
    F.presheaf.germ ⊤ x True.intro (F.extendByZero hU s) = 0 :=
  F.germ_charFnRangeEquivSections_symm_eq_zero hU s x hx

variable [T2Space X]

/-- Extension by zero from a compact open `W` is fixed by `1_W`. -/
@[simp]
theorem compactOpens_charFn_smul_extendByZero (W : CompactOpens X)
    (s : F.sectionsLocallyConstantModule W.toOpens) :
    W.charFn R • F.extendByZero W.isClosed_toOpens s = F.extendByZero W.isClosed_toOpens s := by
  rw [CompactOpens.charFn_def]
  exact F.charFn_smul_extendByZero _ s

/-- `TopCat.Sheaf.eq_extendByZero_iff` for a compact open `W`, with `1_W = W.charFn R`. -/
theorem compactOpens_eq_extendByZero_iff (W : CompactOpens X)
    (s : F.sectionsLocallyConstantModule W.toOpens) (t : F.sectionsLocallyConstantModule ⊤) :
    t = F.extendByZero W.isClosed_toOpens s ↔ W.charFn R • t = t ∧
      F.restrictLocallyConstantSections (homOfLE le_top) t = s := by
  rw [CompactOpens.charFn_def]
  exact F.eq_extendByZero_iff _ s t

/-- Global sections form a complete module if the space is covered by its compact opens. -/
theorem completeModules_globalSections_of_cover
    (hcover : (⊤ : Opens X) ≤ ⨆ U : CompactOpens X, U.toOpens) :
    TauCeti.completeModules X R (F.sectionsLocallyConstantModule ⊤) := by
  rw [TauCeti.completeModules_iff]
  let res (U : CompactOpens X) := F.restrictLocallyConstantSections
    (homOfLE (le_top : U.toOpens ≤ ⊤))
  have hcut (U : CompactOpens X) (s t : F.sectionsLocallyConstantModule ⊤) :
      U.charFn R • s = U.charFn R • t ↔ res U s = res U t := by
    rw [CompactOpens.charFn_def]
    exact F.charFn_smul_eq_iff_restrictLocallyConstantSections_eq
      (U := U.toOpens) U.toClopens.isClopen s t
  constructor
  · intro s t h
    apply F.eq_of_locally_eq' (fun U : CompactOpens X ↦ U.toOpens) ⊤
      (fun _ ↦ homOfLE le_top) hcover
    intro U
    apply (hcut U s t).1
    simpa only [TauCeti.toCompletePart_apply_coe] using TauCeti.completePart.ext_iff.1 h U
  · intro a
    let s (U : CompactOpens X) := res U (a.val U)
    have hs {V U : CompactOpens X} (h : V ≤ U) :
        F.restrictLocallyConstantSections (homOfLE (X := Opens X) h) (s U) = s V := by
      have hres : res V (a.val U) = s V := by
        apply (hcut V _ _).1
        rw [TauCeti.charFn_smul_apply_of_le_of_mem_completePart a.property h,
          TauCeti.charFn_smul_apply_self_of_mem_completePart a.property V]
      simpa only [s, res, F.restrictLocallyConstantSections_apply,
        F.presheaf.map_map_apply _ _ (homOfLE (le_top : V.toOpens ≤ ⊤)).op] using hres
    obtain ⟨t, ht, -⟩ := F.existsUnique_gluing_compactOpens
      (hcover.trans (iSup_le fun W ↦ le_iSup_of_le ⟨W, Set.subset_univ _⟩ le_rfl))
      (fun W ↦ s W.val) fun h ↦ hs h
    refine ⟨t, TauCeti.completePart.ext fun U ↦ ?_⟩
    rw [TauCeti.toCompletePart_apply_coe,
      ← TauCeti.charFn_smul_apply_self_of_mem_completePart a.property U]
    exact (hcut U t (a.val U)).2 (ht ⟨U, Set.subset_univ _⟩)

variable [PrespectralSpace X]

/-- On a Hausdorff space with a basis of compact opens, global sections form a complete module
over the global ring of locally constant functions. -/
theorem completeModules_globalSections :
    TauCeti.completeModules X R (F.sectionsLocallyConstantModule ⊤) := by
  exact F.completeModules_globalSections_of_cover ((CompactOpens.le_iSup_toOpens ⊤).trans
    (iSup_le fun W ↦ le_iSup (fun V : CompactOpens X ↦ V.toOpens) W.val))

variable (X R)

/-- The global-sections functor with codomain the full subcategory of complete modules. The
definition is exposed so that the functor can act directly on the sheaf's native sections. -/
@[expose] def globalSectionsToCompleteModules :
    X.Sheaf (ModuleCat.{u} R) ⥤ (TauCeti.completeModules X R).FullSubcategory :=
  (TauCeti.completeModules X R).lift (globalSectionsLocallyConstant X R)
    fun F ↦ F.completeModules_globalSections

/-- Forgetting completeness recovers the global-sections functor with its action by locally
constant functions. -/
@[simp]
theorem globalSectionsToCompleteModules_comp_ι :
    globalSectionsToCompleteModules X R ⋙ (TauCeti.completeModules X R).ι =
      globalSectionsLocallyConstant X R :=
  (rfl)

/-- The complete module attached to a sheaf is its module of global sections. -/
@[simp]
theorem globalSectionsToCompleteModules_obj_obj (F : X.Sheaf (ModuleCat.{u} R)) :
    ((globalSectionsToCompleteModules X R).obj F).obj = F.sectionsLocallyConstantModule ⊤ :=
  (rfl)

/-- On a sheaf morphism, the functor to complete modules acts by its component over the whole
space. -/
@[simp]
theorem globalSectionsToCompleteModules_map_hom_apply {F G : X.Sheaf (ModuleCat.{u} R)}
    (φ : F ⟶ G) (s : F.presheaf.obj (op ⊤)) :
    ((globalSectionsToCompleteModules X R).map φ).hom s = φ.hom.app (op ⊤) s :=
  (rfl)

end TopCat.Sheaf
