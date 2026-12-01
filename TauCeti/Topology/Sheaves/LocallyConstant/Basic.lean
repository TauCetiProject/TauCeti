/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks

import TauCeti.Topology.LocallyConstant.Algebra
import TauCeti.Topology.LocallyConstant.CharFn
import TauCeti.Topology.Sets.Clopens
import TauCeti.Topology.Sheaves.DisjointGluing
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Sheaves of `R`-modules as modules over the sheaf of locally constant functions

For a ring `R` and a topological space `X`, the locally constant `R`-valued functions form a sheaf
of rings `R_X` on `X`, the constant sheaf of rings with value `R`. Its ring of sections over an open
`U` is `LocallyConstant U R`; its ring of global sections is in general larger than `R` (on two
discrete points it is `R × R`). When `R` is commutative, `R_X` is a sheaf of commutative rings.

This file shows that sheaves of `R`-modules on `X` are the same as sheaves of modules over `R_X`.
A locally constant function `f` on `U` acts on a section `s` of a sheaf of `R`-modules `F` over `U`
by gluing the sections `r • s` over the open subsets `f⁻¹(r)`; on germs, `f • s` has germ
`f x • sₓ` at `x` (`TopCat.Sheaf.germ_smul`). Conversely, `R` acts on a sheaf of `R_X`-modules
through the constant functions. These constructions are inverse to each other.

For any clopen subset `U ⊆ X`, extension by zero `TopCat.Sheaf.extendByZeroToTop F U` glues a
section on `U` with `0` on `Uᶜ`, showing that restriction `F(X) → F(U)` is surjective with kernel
`(1 - 1_U) • F(X)` and identifies `{s ∈ F(X) | 1_U • s = s}` (and `1_U • F(X)` when `R` is
commutative) with `F(U)`.

## Main definitions

* `TopCat.locallyConstantRingCatSheaf X R`: the sheaf of rings of locally constant `R`-valued
  functions on `X`, and, for commutative `R`, `TopCat.locallyConstantSheaf X R`, the same sheaf as
  a sheaf of commutative rings.
* `TopCat.locallyConstantModuleSheaf X R`: the same sheaf viewed as a sheaf of `R`-modules.
* `TopCat.Sheaf.instModuleLocallyConstant`: the module structure over `LocallyConstant U R` on the
  sections over `U` of a sheaf of `R`-modules.
* `TopCat.Sheaf.toLocallyConstantModule F`: a sheaf of `R`-modules as a sheaf of `R_X`-modules.
* `SheafOfModules.restrictToConstants M`: a sheaf of `R_X`-modules as a sheaf of `R`-modules, via
  `SheafOfModules.forgetToSheafModuleCat` and restriction of scalars along the constant functions.
* `TopCat.sheafModuleCatEquivLocallyConstant X R`: the equivalence between sheaves of `R`-modules
  on `X` and sheaves of `R_X`-modules.
* `TopCat.globalSectionsFunctor X R`: the functor taking a sheaf of `R`-modules on `X` to its
  global sections viewed as a `LocallyConstant X R`-module.
* `TopCat.globalSectionsLocallyConstantEquiv X R`: the `LocallyConstant X R`-linear
  identification of global sections of `locallyConstantModuleSheaf X R` with `LocallyConstant X R`.
* `TopCat.Sheaf.extendByZeroToTop`, `TopCat.Sheaf.charFnSubmoduleEquivSections`,
  `TopCat.Sheaf.charFnRangeEquivSections`: extension by zero from a clopen `U` to `X` and the
  identification of `{s ∈ F(X) | 1_U • s = s}` (and `1_U • F(X)`) with `F(U)`.

## Main results

* `TopCat.isSheaf_locallyConstantRingCatPresheaf`,
  `TopCat.isSheaf_locallyConstantModulePresheaf`: locally constant functions glue.
* `TopCat.Sheaf.germ_smul`, `TopCat.Sheaf.eq_smul_iff`: the action of locally constant functions
  on sections, characterised on germs and by restriction to the opens where the function is
  constant.
* `TopCat.Sheaf.const_smul`: constant functions act through the `R`-module structure.
* `TopCat.Sheaf.surjective_map_clopens`, `TopCat.Sheaf.mem_ker_map_clopens_iff`: restriction of
  global sections to a clopen `U` is surjective with kernel `(1 - 1_U) • F(X)`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace TopCat

variable (X : TopCat.{u}) (R : Type u)

section Ring

variable [Ring R]

/-- The presheaf of rings of locally constant `R`-valued functions on `X`. -/
@[expose] def locallyConstantRingCatPresheaf : X.Presheaf RingCat.{u} where
  obj U := RingCat.of (LocallyConstant U.unop R)
  map i := RingCat.ofHom
    (LocallyConstant.comapRingHom ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩)

@[simp]
theorem locallyConstantRingCatPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (locallyConstantRingCatPresheaf X R).obj U = RingCat.of (LocallyConstant U.unop R) :=
  (rfl)

variable {X R}

@[simp]
theorem locallyConstantRingCatPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop R) :
    (locallyConstantRingCatPresheaf X R).map i f =
      f.comap ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ := (rfl)

variable (X R)

/-- Locally constant functions glue: the presheaf of locally constant `R`-valued functions is a
sheaf. -/
theorem isSheaf_locallyConstantRingCatPresheaf : (locallyConstantRingCatPresheaf X R).IsSheaf := by
  refine (Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
  -- The sections of `locallyConstantRingCatPresheaf X R` over `U i` are `LocallyConstant (U i) R`,
  -- but only up to unfolding `RingCat.of`; restate `sf` so that its members coerce to functions.
  change ∀ i, LocallyConstant (U i) R at sf
  have hmem (x : ↥(iSup U)) : ∃ i, x.val ∈ U i := Opens.mem_iSup.mp x.property
  let g : ↥(iSup U) → R := fun x ↦ sf (hmem x).choose ⟨x, (hmem x).choose_spec⟩
  have hg (i : ι) (x : ↥(iSup U)) (hx : x.val ∈ U i) : g x = sf i ⟨x, hx⟩ := by
    have h := hsf (hmem x).choose i
    simp only [locallyConstantRingCatPresheaf_map_apply] at h
    exact DFunLike.congr_fun (F := LocallyConstant ↥(U (hmem x).choose ⊓ U i) R) h
      ⟨x, (hmem x).choose_spec, hx⟩
  have hj (i : ι) : Topology.IsOpenEmbedding
      (Set.inclusion (Opens.leSupr U i).le : U i → ↥(iSup U)) :=
    .inclusion _ ((U i).isOpen.preimage continuous_subtypeVal)
  have hgc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).mpr fun x ↦ ?_
    obtain ⟨i, hx⟩ := hmem x
    -- Write `x` as the image of the point `⟨x, hx⟩` of `U i`, to transport neighbourhoods along
    -- the open embedding `hj i`.
    rw [← Set.inclusion_right (Opens.leSupr U i).le x hx, ← (hj i).map_nhds_eq,
      Filter.eventually_map]
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sf i).isLocallyConstant
      ⟨x, hx⟩] with z hz
    rw [hg i _ z.property, hg i _ hx]
    exact hz
  refine ⟨(⟨g, hgc⟩ : LocallyConstant ↥(iSup U) R), fun i ↦ ?_, fun t ht ↦ ?_⟩
  · refine LocallyConstant.ext fun x ↦ ?_
    exact hg i ⟨x.val, (Opens.leSupr U i).le x.property⟩ x.property
  · refine LocallyConstant.ext fun x ↦ ?_
    obtain ⟨i, hx⟩ := hmem x
    have h := DFunLike.congr_fun (F := LocallyConstant (U i) R) (ht i) ⟨x, hx⟩
    exact h.trans (hg i x hx).symm

/-- The sheaf `R_X` of rings of locally constant `R`-valued functions on `X`. Its sheaves of
modules are equivalent to sheaves of `R`-modules on `X`. -/
@[expose] def locallyConstantRingCatSheaf :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u} :=
  ⟨locallyConstantRingCatPresheaf X R, isSheaf_locallyConstantRingCatPresheaf X R⟩

@[simp]
theorem locallyConstantRingCatSheaf_obj :
    (locallyConstantRingCatSheaf X R).obj = locallyConstantRingCatPresheaf X R :=
  (rfl)

variable {R} {S T : Type u} [Ring S] [Ring T]

/-- Applying a ring homomorphism to the values of locally constant functions, as a morphism of
sheaves of rings. -/
def locallyConstantRingCatSheafMap (φ : R →+* S) :
    locallyConstantRingCatSheaf X R ⟶ locallyConstantRingCatSheaf X S where
  hom :=
    { app := fun U ↦ RingCat.ofHom (LocallyConstant.mapRingHom φ)
      naturality := fun {_ _} _ ↦ by ext; rfl }

@[simp]
lemma locallyConstantRingCatSheafMap_app_apply (φ : R →+* S) (U : (Opens X)ᵒᵖ)
    (f : LocallyConstant U.unop R) :
    (locallyConstantRingCatSheafMap X φ).hom.app U f = f.map φ :=
  (rfl)

@[simp]
lemma locallyConstantRingCatSheafMap_id :
    locallyConstantRingCatSheafMap X (RingHom.id R) = 𝟙 _ := by
  ext
  rfl

@[simp]
lemma locallyConstantRingCatSheafMap_comp (φ : R →+* S) (ψ : S →+* T) :
    locallyConstantRingCatSheafMap X (ψ.comp φ) =
      locallyConstantRingCatSheafMap X φ ≫ locallyConstantRingCatSheafMap X ψ := by
  ext
  rfl

variable (R) in
/-- The presheaf of `R`-modules of locally constant `R`-valued functions on `X`. -/
@[expose]
def locallyConstantModulePresheaf : X.Presheaf (ModuleCat.{u} R) where
  obj U := ModuleCat.of R (LocallyConstant U.unop R)
  map i := ModuleCat.ofHom
    (LocallyConstant.comapₗ R ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩)

@[simp]
theorem locallyConstantModulePresheaf_obj (U : (Opens X)ᵒᵖ) :
    (locallyConstantModulePresheaf X R).obj U = ModuleCat.of R (LocallyConstant U.unop R) :=
  (rfl)

variable {X} in
@[simp]
theorem locallyConstantModulePresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop R) :
    (locallyConstantModulePresheaf X R).map i f =
      f.comap ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ :=
  (rfl)

variable (R) in
/-- Locally constant `R`-valued functions form a sheaf of `R`-modules on `X`. -/
theorem isSheaf_locallyConstantModulePresheaf :
    (locallyConstantModulePresheaf X R).IsSheaf :=
  (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp _ _
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).mpr
    ((CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ RingCat.{u} AddCommGrpCat.{u})).mp
      (isSheaf_locallyConstantRingCatPresheaf X R))

variable (R) in
/-- The sheaf of `R`-modules of locally constant `R`-valued functions on `X`. -/
@[expose]
def locallyConstantModuleSheaf : X.Sheaf (ModuleCat.{u} R) :=
  ⟨locallyConstantModulePresheaf X R, isSheaf_locallyConstantModulePresheaf X R⟩

@[simp]
theorem locallyConstantModuleSheaf_presheaf :
    (locallyConstantModuleSheaf X R).presheaf = locallyConstantModulePresheaf X R :=
  (rfl)

end Ring

section CommRing

variable [CommRing R]

/-- The presheaf of commutative rings of locally constant `R`-valued functions on `X`. -/
@[expose] def locallyConstantPresheaf : X.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of (LocallyConstant U.unop R)
  map i := CommRingCat.ofHom
    (LocallyConstant.comapRingHom ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩)

@[simp]
theorem locallyConstantPresheaf_obj (U : (Opens X)ᵒᵖ) :
    (locallyConstantPresheaf X R).obj U = CommRingCat.of (LocallyConstant U.unop R) :=
  (rfl)

variable {X R}

@[simp]
theorem locallyConstantPresheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (f : LocallyConstant U.unop R) :
    (locallyConstantPresheaf X R).map i f =
      f.comap ⟨Set.inclusion i.unop.le, continuous_inclusion i.unop.le⟩ := (rfl)

variable (X R)

/-- Forgetting commutativity, the presheaf of commutative rings of locally constant functions is
the presheaf of rings of locally constant functions. -/
theorem locallyConstantPresheaf_comp_forget₂ :
    locallyConstantPresheaf X R ⋙ forget₂ CommRingCat RingCat.{u} =
      locallyConstantRingCatPresheaf X R :=
  (rfl)

/-- Locally constant functions glue: the presheaf of commutative rings of locally constant
`R`-valued functions is a sheaf. -/
theorem isSheaf_locallyConstantPresheaf : (locallyConstantPresheaf X R).IsSheaf :=
  (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u})).mpr
    ((locallyConstantPresheaf_comp_forget₂ X R).symm ▸ isSheaf_locallyConstantRingCatPresheaf X R)

/-- The sheaf of commutative rings of locally constant `R`-valued functions on `X`. -/
@[expose] def locallyConstantSheaf : X.Sheaf CommRingCat.{u} :=
  ⟨locallyConstantPresheaf X R, isSheaf_locallyConstantPresheaf X R⟩

@[simp]
theorem locallyConstantSheaf_presheaf :
    (locallyConstantSheaf X R).presheaf = locallyConstantPresheaf X R :=
  (rfl)

/-- Forgetting commutativity, the sheaf of commutative rings of locally constant functions is the
sheaf `R_X` of rings of locally constant functions. -/
theorem sheafCompose_forget₂_obj_locallyConstantSheaf :
    (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj (locallyConstantSheaf X R) =
      locallyConstantRingCatSheaf X R :=
  (rfl)

end CommRing

namespace Sheaf

variable {X R} [Ring R]

/-- The fiber of a locally constant function on an open `U` over `r`, as an open subset of `X`. -/
private def fiberOpen {U : Opens X} (f : LocallyConstant U R) (r : R) : Opens X :=
  ⟨Subtype.val '' {x | f x = r},
    U.isOpen.isOpenMap_subtypeVal _ (f.isLocallyConstant.isOpen_fiber r)⟩

omit [Ring R] in
private lemma fiberOpen_le {U : Opens X} (f : LocallyConstant U R) (r : R) :
    fiberOpen f r ≤ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

omit [Ring R] in
private lemma mem_fiberOpen {U : Opens X} (f : LocallyConstant U R) {x : X} (hx : x ∈ U) :
    x ∈ fiberOpen f (f ⟨x, hx⟩) :=
  ⟨⟨x, hx⟩, rfl, rfl⟩

omit [Ring R] in
private lemma apply_eq_of_mem_fiberOpen {U : Opens X} (f : LocallyConstant U R) {r : R} {x : X}
    (h : x ∈ fiberOpen f r) (hx : x ∈ U) : f ⟨x, hx⟩ = r := by
  obtain ⟨y, hy, rfl⟩ := h
  exact hy

variable (F : X.Sheaf (ModuleCat.{u} R))

private lemma isCompatible_smul {U : Opens X} (f : LocallyConstant U R)
    (s : F.presheaf.obj (op U)) :
    F.presheaf.IsCompatible (fiberOpen f)
      (fun r ↦ r • F.presheaf.map (homOfLE (fiberOpen_le f r)).op s) := by
  intro r r'
  refine Presheaf.section_ext F _ _ _ fun x hx ↦ ?_
  simp only [Presheaf.germ_res_apply, map_smul]
  congr 1
  exact (apply_eq_of_mem_fiberOpen f hx.1 (fiberOpen_le f r hx.1)).symm.trans
    (apply_eq_of_mem_fiberOpen f hx.2 (fiberOpen_le f r' hx.2))

private lemma existsUnique_smul {U : Opens X} (f : LocallyConstant U R)
    (s : F.presheaf.obj (op U)) :
    ∃! t : F.presheaf.obj (op U), ∀ r : R,
      F.presheaf.map (homOfLE (fiberOpen_le f r)).op t =
        r • F.presheaf.map (homOfLE (fiberOpen_le f r)).op s :=
  F.existsUnique_gluing' _ U (fun r ↦ homOfLE (fiberOpen_le f r))
    (fun _ hx ↦ Opens.mem_iSup.mpr ⟨_, mem_fiberOpen f hx⟩) _ (isCompatible_smul F f s)

/-- The action of a locally constant function `f` on `U` on a section `s` of a sheaf of
`R`-modules over `U`: the section that agrees with `r • s` on the open subset where `f` takes the
value `r`. -/
private def locallyConstantSMul {U : Opens X} (f : LocallyConstant U R)
    (s : F.presheaf.obj (op U)) : F.presheaf.obj (op U) :=
  (existsUnique_smul F f s).exists.choose

@[no_expose] instance instSMulLocallyConstant (U : Opens X) :
    SMul (LocallyConstant U R) (F.presheaf.obj (op U)) where
  smul := locallyConstantSMul F

/-- The germ of a section at a point `x` of `U` is the germ of its restriction to the open subset
where `f` takes the value `f x`. -/
private lemma germ_eq_germ_res_fiberOpen {U : Opens X} (f : LocallyConstant U R)
    (s : F.presheaf.obj (op U)) {x : X} (hx : x ∈ U) :
    F.presheaf.germ U x hx s = F.presheaf.germ (fiberOpen f (f ⟨x, hx⟩)) x (mem_fiberOpen f hx)
      (F.presheaf.map (homOfLE (fiberOpen_le f (f ⟨x, hx⟩))).op s) :=
  (Presheaf.germ_res_apply F.presheaf _ x _ s).symm

/-- The germ of `f • s` at `x` is the value of `f` at `x` acting on the germ of `s`. -/
@[simp]
theorem germ_smul {U : Opens X} (f : LocallyConstant U R) (s : F.presheaf.obj (op U)) (x : X)
    (hx : x ∈ U) :
    F.presheaf.germ U x hx (f • s) = f ⟨x, hx⟩ • F.presheaf.germ U x hx s := by
  have h : F.presheaf.map (homOfLE (fiberOpen_le f (f ⟨x, hx⟩))).op (f • s) = _ :=
    (existsUnique_smul F f s).exists.choose_spec (f ⟨x, hx⟩)
  rw [germ_eq_germ_res_fiberOpen F f (f • s), h, map_smul, ← germ_eq_germ_res_fiberOpen]

/-- The sections over `U` of a sheaf of `R`-modules form a module over the ring of locally
constant `R`-valued functions on `U`: `f • s` agrees with `r • s` where `f` takes the value `r`. -/
instance instModuleLocallyConstant (U : Opens X) :
    Module (LocallyConstant U R) (F.presheaf.obj (op U)) where
  one_smul s := Presheaf.section_ext F _ _ _ fun x hx ↦ by simp
  mul_smul f g s := Presheaf.section_ext F _ _ _ fun x hx ↦ by simp [mul_smul]
  smul_zero f := Presheaf.section_ext F _ _ _ fun x hx ↦ by simp
  smul_add f s t := Presheaf.section_ext F _ _ _ fun x hx ↦ by simp
  add_smul f g s := Presheaf.section_ext F _ _ _ fun x hx ↦ by simp [add_smul]
  zero_smul s := Presheaf.section_ext F _ _ _ fun x hx ↦ by simp

/-- A constant function acts on sections through the `R`-module structure. -/
@[simp]
theorem const_smul {U : Opens X} (r : R) (s : F.presheaf.obj (op U)) :
    LocallyConstant.const U r • s = r • s :=
  Presheaf.section_ext F _ _ _ fun x hx ↦ by simp [map_smul]

/-- Restriction of sections is semilinear for the action of locally constant functions. -/
theorem map_smul_locallyConstant {U V : Opens X} (i : V ⟶ U) (f : LocallyConstant U R)
    (s : F.presheaf.obj (op U)) :
    F.presheaf.map i.op (f • s) =
      (f.comap ⟨Set.inclusion i.le, continuous_inclusion i.le⟩ : LocallyConstant V R) •
        F.presheaf.map i.op s :=
  Presheaf.section_ext F _ _ _ fun x hx ↦ by simp

/-- `f • s` is characterised by its restrictions: it is the section whose restriction to any open
`V ⊆ U` on which `f` is constant with value `r` is the restriction of `r • s`. -/
theorem eq_smul_iff {U : Opens X} (f : LocallyConstant U R) (s t : F.presheaf.obj (op U)) :
    t = f • s ↔ ∀ (V : Opens X) (i : V ⟶ U) (r : R), (∀ x : V, f ⟨x.val, i.le x.property⟩ = r) →
      F.presheaf.map i.op t = r • F.presheaf.map i.op s := by
  refine ⟨?_, fun h ↦ Presheaf.section_ext F _ _ _ fun x hx ↦ ?_⟩
  · rintro rfl V i r hr
    rw [map_smul_locallyConstant, ← const_smul]
    congr 1
    exact LocallyConstant.ext hr
  · have hV := h _ (homOfLE (fiberOpen_le f (f ⟨x, hx⟩))) _
      fun y ↦ apply_eq_of_mem_fiberOpen f y.property _
    rw [germ_smul, germ_eq_germ_res_fiberOpen F f t, hV, map_smul, ← germ_eq_germ_res_fiberOpen]

variable {F} in
/-- Morphisms of sheaves of `R`-modules commute with the action of locally constant functions. -/
theorem hom_app_smul {G : X.Sheaf (ModuleCat.{u} R)} (φ : F ⟶ G) {U : Opens X}
    (f : LocallyConstant U R) (s : F.presheaf.obj (op U)) :
    φ.hom.app (op U) (f • s) = f • φ.hom.app (op U) s :=
  Presheaf.section_ext G _ _ _ fun x hx ↦ by
    rw [germ_smul, ← Presheaf.stalkFunctor_map_germ_apply, ← Presheaf.stalkFunctor_map_germ_apply,
      germ_smul]
    exact map_smul ((Presheaf.stalkFunctor (ModuleCat R) x).map φ.hom).hom _ _

/-- A sheaf of `R`-modules `F` as a sheaf of modules over the sheaf `R_X` of locally constant
`R`-valued functions: a locally constant function `f` acts on a section `s` by `f • s`, which
agrees with `r • s` where `f` takes the value `r`. Its underlying sheaf of abelian groups is that
of `F`. -/
@[expose] def toLocallyConstantModule : SheafOfModules.{u} (locallyConstantRingCatSheaf X R) where
  val :=
    letI (U : (Opens X)ᵒᵖ) : Module ((locallyConstantRingCatSheaf X R).obj.obj U)
        ((F.presheaf ⋙ forget₂ (ModuleCat R) Ab).obj U) :=
      instModuleLocallyConstant F U.unop
    PresheafOfModules.ofPresheaf (F.presheaf ⋙ forget₂ _ _)
      fun _ _ i f s ↦ map_smul_locallyConstant F i.unop f s
  isSheaf :=
    ((sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat R) Ab)).obj F).property

/-- The sections of `F.toLocallyConstantModule` are those of `F`, with the same restrictions. -/
@[simp]
theorem toLocallyConstantModule_val_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (s : F.toLocallyConstantModule.val.obj U) :
    F.toLocallyConstantModule.val.map i s = F.presheaf.map i s :=
  (rfl)

/-- A locally constant function acts on the sections of `F.toLocallyConstantModule` by
`TopCat.Sheaf.instModuleLocallyConstant`. -/
@[simp]
theorem toLocallyConstantModule_smul {U : Opens X} (f : LocallyConstant U R)
    (s : F.toLocallyConstantModule.val.obj (op U)) :
    @HSMul.hSMul ((locallyConstantRingCatSheaf X R).obj.obj (op U))
        (F.toLocallyConstantModule.val.obj (op U)) _ _ f s =
      @HSMul.hSMul (LocallyConstant U R) (F.presheaf.obj (op U)) _ _ f s :=
  (rfl)

variable (X R) in
/-- Sheaves of `R`-modules on `X` as sheaves of modules over the sheaf `R_X` of locally constant
`R`-valued functions. -/
@[expose, simps]
def toLocallyConstantModuleFunctor :
    X.Sheaf (ModuleCat.{u} R) ⥤ SheafOfModules.{u} (locallyConstantRingCatSheaf X R) where
  obj F := F.toLocallyConstantModule
  map φ := ⟨PresheafOfModules.homMk (Functor.whiskerRight φ.hom (forget₂ _ _))
    fun U f s ↦ hom_app_smul φ (U := U.unop) f s⟩

end Sheaf

end TopCat

namespace SheafOfModules

open TopCat

variable (X : TopCat.{u}) (R : Type u) [Ring R]

/-- Sheaves of modules over the sheaf `R_X` of locally constant `R`-valued functions as sheaves of
`R`-modules: the forgetful functor to sheaves of modules over the ring `R_X(X)` of global sections,
followed by restriction of scalars along the constant functions. -/
@[expose] def restrictToConstantsFunctor :
    SheafOfModules.{u} (locallyConstantRingCatSheaf X R) ⥤ X.Sheaf (ModuleCat.{u} R) :=
  forgetToSheafModuleCat _ (op ⊤) (initialOpOfTerminal isTerminalTop) ⋙
    -- Elaborated without an expected type: unifying with the codomain of the first factor would
    -- replace the ring structure carried by the ring hom, and `HasSheafCompose` is then not found.
    (sheafCompose (Opens.grothendieckTopology X) (ModuleCat.restrictScalars.{u}
      (LocallyConstant.constRingHom : R →+* (locallyConstantRingCatSheaf X R).obj.obj (op ⊤))) : _)

variable {X R} (M : SheafOfModules.{u} (locallyConstantRingCatSheaf X R))

/-- A sheaf of modules over `R_X`, the sheaf of locally constant `R`-valued functions, as a sheaf of
`R`-modules: `r : R` acts through the constant function with value `r`. -/
@[expose] def restrictToConstants : X.Sheaf (ModuleCat.{u} R) :=
  (restrictToConstantsFunctor X R).obj M

@[simp]
theorem restrictToConstantsFunctor_obj :
    (restrictToConstantsFunctor X R).obj M = M.restrictToConstants :=
  (rfl)

/-- The sections of `M.restrictToConstants` are those of `M`, with the same restrictions. -/
@[simp]
theorem restrictToConstants_presheaf_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (m : M.restrictToConstants.presheaf.obj U) :
    M.restrictToConstants.presheaf.map i m = M.val.map i m :=
  (rfl)

/-- In `M.restrictToConstants`, `r : R` acts through the constant function with value `r`. -/
theorem restrictToConstants_smul {U : Opens X} (r : R)
    (m : M.restrictToConstants.presheaf.obj (op U)) :
    r • m = @HSMul.hSMul ((locallyConstantRingCatSheaf X R).obj.obj (op U)) (M.val.obj (op U)) _ _
      (LocallyConstant.const U r) m :=
  (rfl)

/-- The morphism of sheaves of `R`-modules induced by a morphism of sheaves of `R_X`-modules has the
same components. -/
@[simp]
theorem restrictToConstantsFunctor_map_hom_app_apply {N : SheafOfModules.{u}
    (locallyConstantRingCatSheaf X R)} (φ : M ⟶ N) (U : (Opens X)ᵒᵖ)
    (m : M.restrictToConstants.presheaf.obj U) :
    ((restrictToConstantsFunctor X R).map φ).hom.app U m = φ.val.app U m :=
  (rfl)

/-- The sheaf of `R_X`-modules obtained from `M.restrictToConstants` is `M`: the action of locally
constant functions glued from the action of constants is the given action. Both sheaves have the
same sections by construction, and the isomorphism is the identity on them. -/
@[expose] def restrictToConstantsToLocallyConstantModuleIso :
    M.restrictToConstants.toLocallyConstantModule ≅ M :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦
      letI : Module ((locallyConstantRingCatSheaf X R).obj.obj U)
          ((M.restrictToConstants.presheaf ⋙ forget₂ (ModuleCat R) Ab).obj U) :=
        Sheaf.instModuleLocallyConstant _ U.unop
      LinearEquiv.toModuleIso
      { toFun := fun m ↦ m
        invFun := fun m ↦ m
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun f m ↦ by
          refine ((Sheaf.eq_smul_iff M.restrictToConstants (U := U.unop) f m _).mpr
            fun V i r hr ↦ ?_).symm
          have hf : (locallyConstantRingCatSheaf X R).obj.map i.op f = LocallyConstant.const V r :=
            LocallyConstant.ext hr
          -- In `M.restrictToConstants`, `r` acts by the constant function `r`, which is the
          -- restriction of `f` to `V`.
          exact (M.val.map_smul i.op f m).trans (congrArg (· • M.val.map i.op m) hf)
        -- The sections of the two sheaves coincide by construction.
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) fun _ _ _ ↦ rfl)

@[simp]
theorem restrictToConstantsToLocallyConstantModuleIso_hom_val_app_apply (U : (Opens X)ᵒᵖ)
    (m : M.restrictToConstants.toLocallyConstantModule.val.obj U) :
    (M.restrictToConstantsToLocallyConstantModuleIso.hom.val.app U) m = m :=
  (rfl)

@[simp]
theorem restrictToConstantsToLocallyConstantModuleIso_inv_val_app_apply (U : (Opens X)ᵒᵖ)
    (m : M.val.obj U) :
    (M.restrictToConstantsToLocallyConstantModuleIso.inv.val.app U) m = m :=
  (rfl)

end SheafOfModules

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {R : Type u} [Ring R] (F : X.Sheaf (ModuleCat.{u} R))

/-- Restricting the action of locally constant functions on a sheaf of `R`-modules `F` to the
constant functions recovers `F`. Both sheaves have the same sections by construction, and the
isomorphism is the identity on them. -/
@[expose] def toLocallyConstantModuleRestrictToConstantsIso :
    F ≅ F.toLocallyConstantModule.restrictToConstants :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun U ↦ ModuleCat.isoMk (Iso.refl _) fun r ↦ by
    ext s
    exact (SheafOfModules.restrictToConstants_smul F.toLocallyConstantModule (U := U.unop) r
      s).trans (const_smul F (U := U.unop) r s))
    fun _ ↦ rfl)

@[simp]
theorem toLocallyConstantModuleRestrictToConstantsIso_hom_hom_app_apply (U : (Opens X)ᵒᵖ)
    (s : F.presheaf.obj U) :
    (F.toLocallyConstantModuleRestrictToConstantsIso.hom.hom.app U) s = s :=
  (rfl)

@[simp]
theorem toLocallyConstantModuleRestrictToConstantsIso_inv_hom_app_apply (U : (Opens X)ᵒᵖ)
    (s : F.toLocallyConstantModule.restrictToConstants.presheaf.obj U) :
    (F.toLocallyConstantModuleRestrictToConstantsIso.inv.hom.app U) s = s :=
  (rfl)

end TopCat.Sheaf

namespace TopCat

variable (X : TopCat.{u}) (R : Type u) [Ring R]

/-- Sheaves of `R`-modules on `X` are equivalent to sheaves of modules over the sheaf `R_X` of
locally constant `R`-valued functions. A locally constant function acts on a section by gluing the
actions of its values on the open subsets where it is constant; conversely, `R` acts on a sheaf of
`R_X`-modules through the constant functions. The unit and counit are the identity on sections. -/
@[expose] def sheafModuleCatEquivLocallyConstant :
    X.Sheaf (ModuleCat.{u} R) ≌ SheafOfModules.{u} (locallyConstantRingCatSheaf X R) :=
  -- Naturality holds componentwise because all components are the identity on sections.
  .mk (Sheaf.toLocallyConstantModuleFunctor X R) (SheafOfModules.restrictToConstantsFunctor X R)
    (NatIso.ofComponents Sheaf.toLocallyConstantModuleRestrictToConstantsIso fun _ ↦
      ObjectProperty.hom_ext _ (by ext; rfl))
    (NatIso.ofComponents SheafOfModules.restrictToConstantsToLocallyConstantModuleIso
      fun _ ↦ rfl)

@[simp]
theorem sheafModuleCatEquivLocallyConstant_functor :
    (sheafModuleCatEquivLocallyConstant X R).functor = Sheaf.toLocallyConstantModuleFunctor X R :=
  (rfl)

@[simp]
theorem sheafModuleCatEquivLocallyConstant_inverse :
    (sheafModuleCatEquivLocallyConstant X R).inverse =
      SheafOfModules.restrictToConstantsFunctor X R :=
  (rfl)

@[simp]
theorem sheafModuleCatEquivLocallyConstant_unitIso_app (F : X.Sheaf (ModuleCat.{u} R)) :
    (sheafModuleCatEquivLocallyConstant X R).unitIso.app F =
      F.toLocallyConstantModuleRestrictToConstantsIso :=
  (rfl)

@[simp]
theorem sheafModuleCatEquivLocallyConstant_counitIso_app
    (M : SheafOfModules.{u} (locallyConstantRingCatSheaf X R)) :
    (sheafModuleCatEquivLocallyConstant X R).counitIso.app M =
      M.restrictToConstantsToLocallyConstantModuleIso :=
  (rfl)

section GlobalSections

/-- Identification of locally constant functions on `X` with locally constant functions on
`(⊤ : Opens X)`. -/
def locallyConstantTopRingEquiv :
    LocallyConstant X R ≃+* LocallyConstant (⊤ : Opens X) R :=
  (LocallyConstant.congrLeftRingEquiv (Homeomorph.Set.univ X)).symm

@[simp]
theorem locallyConstantTopRingEquiv_apply (f : LocallyConstant X R) (x : (⊤ : Opens X)) :
    locallyConstantTopRingEquiv X R f x = f x.val :=
  (rfl)

@[simp]
theorem locallyConstantTopRingEquiv_symm_apply (f : LocallyConstant (⊤ : Opens X) R) (x : X) :
    (locallyConstantTopRingEquiv X R).symm f x = f ⟨x, Opens.mem_top x⟩ :=
  (rfl)

@[simp]
theorem locallyConstantTopRingEquiv_const (r : R) :
    locallyConstantTopRingEquiv X R (LocallyConstant.const X r) =
      LocallyConstant.const (⊤ : Opens X) r :=
  LocallyConstant.ext fun _ ↦ rfl

/-- The functor taking a sheaf of `R`-modules on `X` to its global sections viewed as a module
over `LocallyConstant X R`. -/
@[expose]
def globalSectionsFunctor :
    X.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} (LocallyConstant X R) where
  obj F :=
    letI : Module (LocallyConstant (⊤ : Opens X) R) (F.presheaf.obj (op ⊤)) :=
      Sheaf.instModuleLocallyConstant F ⊤
    (ModuleCat.restrictScalars (locallyConstantTopRingEquiv X R).toRingHom).obj
      (ModuleCat.of (LocallyConstant (⊤ : Opens X) R) (F.presheaf.obj (op ⊤)))
  map {F G} φ :=
    letI : Module (LocallyConstant (⊤ : Opens X) R) (F.presheaf.obj (op ⊤)) :=
      Sheaf.instModuleLocallyConstant F ⊤
    letI : Module (LocallyConstant (⊤ : Opens X) R) (G.presheaf.obj (op ⊤)) :=
      Sheaf.instModuleLocallyConstant G ⊤
    (ModuleCat.restrictScalars (locallyConstantTopRingEquiv X R).toRingHom).map
      (ModuleCat.ofHom
        { toFun := φ.hom.app (op ⊤)
          map_add' := fun _ _ ↦ map_add (φ.hom.app (op ⊤)).hom _ _
          map_smul' := fun f s ↦ Sheaf.hom_app_smul φ f s })
  map_id F := by
    ext s
    rfl
  map_comp {F G H} φ ψ := by
    ext s
    rfl

namespace Sheaf

variable {X R}

/-- The canonical additive equivalence identifying `(globalSectionsFunctor X R).obj F` with
`F.presheaf.obj (op ⊤)`. -/
@[expose]
def globalSectionsAddEquiv (F : X.Sheaf (ModuleCat.{u} R)) :
    (globalSectionsFunctor X R).obj F ≃+ F.presheaf.obj (op ⊤) :=
  AddEquiv.refl _

@[simp]
theorem globalSectionsAddEquiv_smul (F : X.Sheaf (ModuleCat.{u} R))
    (f : LocallyConstant X R) (s : (globalSectionsFunctor X R).obj F) :
    globalSectionsAddEquiv F (f • s) =
      letI := Sheaf.instModuleLocallyConstant F ⊤
      locallyConstantTopRingEquiv X R f • globalSectionsAddEquiv F s :=
  (rfl)

@[simp]
theorem globalSectionsAddEquiv_symm_smul (F : X.Sheaf (ModuleCat.{u} R))
    (f : LocallyConstant (⊤ : Opens X) R) (s : F.presheaf.obj (op ⊤)) :
    letI := Sheaf.instModuleLocallyConstant F ⊤
    (globalSectionsAddEquiv F).symm (f • s) =
      (locallyConstantTopRingEquiv X R).symm f • (globalSectionsAddEquiv F).symm s := by
  apply (globalSectionsAddEquiv F).injective
  rw [AddEquiv.apply_symm_apply, globalSectionsAddEquiv_smul, AddEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

@[simp]
theorem globalSectionsAddEquiv_symm_const_smul (F : X.Sheaf (ModuleCat.{u} R))
    (r : R) (s : F.presheaf.obj (op ⊤)) :
    (globalSectionsAddEquiv F).symm (r • s) =
      LocallyConstant.const X r • (globalSectionsAddEquiv F).symm s := by
  apply (globalSectionsAddEquiv F).injective
  rw [AddEquiv.apply_symm_apply, globalSectionsAddEquiv_smul, AddEquiv.apply_symm_apply,
    locallyConstantTopRingEquiv_const, Sheaf.const_smul]

@[simp]
theorem globalSectionsAddEquiv_map (F G : X.Sheaf (ModuleCat.{u} R)) (φ : F ⟶ G)
    (s : (globalSectionsFunctor X R).obj F) :
    globalSectionsAddEquiv G ((globalSectionsFunctor X R).map φ s) =
      φ.hom.app (op ⊤) (globalSectionsAddEquiv F s) :=
  (rfl)

end Sheaf

private lemma globalSectionsLocallyConstantEquiv_smul (f : LocallyConstant X R)
    (s : (globalSectionsFunctor X R).obj (locallyConstantModuleSheaf X R)) :
    (locallyConstantTopRingEquiv X R).symm
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R) (f • s)) =
      f * (locallyConstantTopRingEquiv X R).symm
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R) s) := by
  let s₀ : LocallyConstant (⊤ : Opens X) R :=
    Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R) s
  have hsmul :
      letI := Sheaf.instModuleLocallyConstant (locallyConstantModuleSheaf X R) ⊤
      locallyConstantTopRingEquiv X R f •
          Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R) s =
        locallyConstantTopRingEquiv X R f * s₀ := by
    refine ((Sheaf.eq_smul_iff (locallyConstantModuleSheaf X R)
      (locallyConstantTopRingEquiv X R f)
      (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R) s)
      (locallyConstantTopRingEquiv X R f * s₀)).mpr
      fun V i r hr ↦ LocallyConstant.ext fun y ↦ ?_).symm
    let gL : LocallyConstant V R := (locallyConstantModulePresheaf X R).map i.op
      (locallyConstantTopRingEquiv X R f * s₀)
    let gR : LocallyConstant V R := r • (locallyConstantModulePresheaf X R).map i.op
      (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R) s)
    have hL : gL y =
        locallyConstantTopRingEquiv X R f ⟨y.val, i.le y.property⟩ *
          s₀ ⟨y.val, i.le y.property⟩ :=
      rfl
    have hR : gR y = r * s₀ ⟨y.val, i.le y.property⟩ :=
      smul_eq_mul r _
    exact hL.trans ((congrArg (· * _) (hr y)).trans hR.symm)
  ext x
  rw [Sheaf.globalSectionsAddEquiv_smul, hsmul, map_mul, RingEquiv.symm_apply_apply]

/-- The global sections of `locallyConstantModuleSheaf X R` identify `C(X, R)`-linearly with
`C(X, R)` itself. -/
def globalSectionsLocallyConstantEquiv :
    (globalSectionsFunctor X R).obj (locallyConstantModuleSheaf X R) ≃ₗ[LocallyConstant X R]
      LocallyConstant X R where
  toFun s := (locallyConstantTopRingEquiv X R).symm
    (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R) s)
  map_add' _ _ := map_add _ _ _
  map_smul' f s := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact globalSectionsLocallyConstantEquiv_smul X R f s
  invFun f := (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R)).symm
    (locallyConstantTopRingEquiv X R f)
  left_inv s := by
    apply (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R)).injective
    exact (AddEquiv.apply_symm_apply
      (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R)) _).trans
      (RingEquiv.apply_symm_apply (locallyConstantTopRingEquiv X R) _)
  right_inv f :=
    (congrArg (locallyConstantTopRingEquiv X R).symm
      (AddEquiv.apply_symm_apply
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R)) _)).trans
      (RingEquiv.symm_apply_apply (locallyConstantTopRingEquiv X R) f)

/-- Evaluating `globalSectionsLocallyConstantEquiv` restricts a global section along
`(locallyConstantTopRingEquiv X R).symm`. -/
@[simp]
theorem globalSectionsLocallyConstantEquiv_apply
    (s : (globalSectionsFunctor X R).obj (locallyConstantModuleSheaf X R)) :
    globalSectionsLocallyConstantEquiv X R s =
      (locallyConstantTopRingEquiv X R).symm
        (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R) s) :=
  (rfl)

/-- The inverse of `globalSectionsLocallyConstantEquiv` views `f : C(X, R)` as a global section
of `locallyConstantModuleSheaf X R`. -/
@[simp]
theorem globalSectionsLocallyConstantEquiv_symm_apply (f : LocallyConstant X R) :
    (globalSectionsLocallyConstantEquiv X R).symm f =
      (Sheaf.globalSectionsAddEquiv (locallyConstantModuleSheaf X R)).symm
        (locallyConstantTopRingEquiv X R f) :=
  (rfl)

end GlobalSections

namespace Sheaf

section Clopens

section charFn_Ring

variable {X : TopCat.{u}} {R : Type u} [Ring R] (F : X.Sheaf (ModuleCat.{u} R))

/-- The germ of `1_U • s` at `x` is `(1_U x) • s_x`. -/
theorem germ_charFn_smul (U : Clopens X) (s : (globalSectionsFunctor X R).obj F) (x : X) :
    F.presheaf.germ ⊤ x (Opens.mem_top x)
        (globalSectionsAddEquiv F (LocallyConstant.charFn R U.isClopen • s)) =
      LocallyConstant.charFn R U.isClopen x •
        F.presheaf.germ ⊤ x (Opens.mem_top x) (globalSectionsAddEquiv F s) := by
  rw [globalSectionsAddEquiv_smul, germ_smul, locallyConstantTopRingEquiv_apply]

/-- Multiplying a global section by `1_U` does not change its restriction to any clopen `V ≤ U`. -/
theorem map_toOpens_charFn_smul_of_le {U V : Clopens X} (h : V ≤ U)
    (s : (globalSectionsFunctor X R).obj F) :
    F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F (LocallyConstant.charFn R U.isClopen • s)) =
      F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s) := by
  refine Presheaf.section_ext F V.toOpens _ _ fun x hx ↦ ?_
  rw [Presheaf.germ_res_apply, Presheaf.germ_res_apply, germ_charFn_smul,
    LocallyConstant.coe_charFn, Set.indicator_of_mem (h hx), Pi.one_apply, one_smul]

/-- Multiplying a global section by `1_U` does not change its restriction to `U`. -/
theorem map_toOpens_charFn_smul (U : Clopens X) (s : (globalSectionsFunctor X R).obj F) :
    F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F (LocallyConstant.charFn R U.isClopen • s)) =
      F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s) :=
  map_toOpens_charFn_smul_of_le F (le_refl U) s

/-- Multiplying a global section by `1_U` kills its restriction to `Uᶜ`. -/
theorem map_compl_charFn_smul (U : Clopens X) (s : (globalSectionsFunctor X R).obj F) :
    F.presheaf.map (homOfLE (le_top : Uᶜ.toOpens ≤ ⊤)).op
      (globalSectionsAddEquiv F (LocallyConstant.charFn R U.isClopen • s)) = 0 := by
  refine Presheaf.section_ext F Uᶜ.toOpens _ _ fun x hx ↦ ?_
  rw [Presheaf.germ_res_apply, germ_charFn_smul, LocallyConstant.coe_charFn,
    Set.indicator_of_notMem hx, zero_smul, map_zero]

/-- A global section vanishes on a clopen `U` iff it is killed by `1_U`. -/
theorem map_toOpens_eq_zero_iff (U : Clopens X) (s : (globalSectionsFunctor X R).obj F) :
    F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s) = 0 ↔
      LocallyConstant.charFn R U.isClopen • s = 0 := by
  refine ⟨fun h ↦ (globalSectionsAddEquiv F).injective ?_, fun h ↦ ?_⟩
  · refine Presheaf.section_ext F ⊤ _ _ fun x _ ↦ ?_
    rw [germ_charFn_smul, map_zero, map_zero]
    by_cases hx : x ∈ U
    · rw [← Presheaf.germ_res_apply F.presheaf (homOfLE (le_top : U.toOpens ≤ ⊤)) x hx, h,
        map_zero, smul_zero]
    · rw [LocallyConstant.coe_charFn, Set.indicator_of_notMem hx, zero_smul]
  · rw [← map_toOpens_charFn_smul F U s, h, map_zero, map_zero]

/-- A global section vanishes outside a clopen `U` iff it is fixed by `1_U`. -/
theorem map_compl_eq_zero_iff (U : Clopens X) (s : (globalSectionsFunctor X R).obj F) :
    F.presheaf.map (homOfLE (le_top : Uᶜ.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F s) = 0 ↔
      LocallyConstant.charFn R U.isClopen • s = s := by
  refine ⟨fun h ↦ (globalSectionsAddEquiv F).injective ?_, fun h ↦ ?_⟩
  · refine Presheaf.section_ext F ⊤ _ _ fun x _ ↦ ?_
    rw [germ_charFn_smul]
    by_cases hx : x ∈ U
    · rw [LocallyConstant.coe_charFn, Set.indicator_of_mem hx, Pi.one_apply, one_smul]
    · rw [← Presheaf.germ_res_apply F.presheaf
          (homOfLE (le_top : Uᶜ.toOpens ≤ ⊤)) x hx,
        h, map_zero, smul_zero]
  · rw [← h]
    exact map_compl_charFn_smul F U s

private lemma existsUnique_extendByZeroToTop (U : Clopens X) (s : F.presheaf.obj (op U.toOpens)) :
    ∃! t : F.presheaf.obj (op ⊤),
      F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op t = s ∧
        F.presheaf.map (homOfLE (le_top : Uᶜ.toOpens ≤ ⊤)).op t = 0 := by
  obtain ⟨τ, hτ₁, hτ₂⟩ :=
    exists_section_sup_of_disjoint F (Clopens.disjoint_toOpens_compl U) s (0 : F.presheaf.obj _)
  let t : F.presheaf.obj (op ⊤) :=
    F.presheaf.map (eqToHom (Clopens.toOpens_sup_compl U).symm).op τ
  have hres (V : Opens X) (hV : V ≤ U.toOpens ⊔ Uᶜ.toOpens) :
      F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t = F.presheaf.map (homOfLE hV).op τ := by
    dsimp only [t]
    exact TopCat.Presheaf.map_map_apply F.presheaf _ _ _ τ
  refine ⟨t, ⟨(hres U.toOpens le_sup_left).trans hτ₁,
      (hres Uᶜ.toOpens le_sup_right).trans hτ₂⟩, fun t' ⟨ht'₁, ht'₂⟩ ↦
      Presheaf.section_ext F ⊤ _ _ fun x _ ↦ ?_⟩
  have h3 : F.presheaf.germ (U.toOpens ⊔ Uᶜ.toOpens) x
      ((Clopens.toOpens_sup_compl U).symm ▸ Opens.mem_top x) τ =
      F.presheaf.germ ⊤ x (Opens.mem_top x) t :=
    (Presheaf.germ_res_apply F.presheaf
      (eqToHom (Clopens.toOpens_sup_compl U).symm) x (Opens.mem_top x) τ).symm
  by_cases hx : x ∈ U
  · rw [← Presheaf.germ_res_apply F.presheaf (homOfLE (le_top : U.toOpens ≤ ⊤)) x hx t',
      ht'₁, ← hτ₁, Presheaf.germ_res_apply F.presheaf (homOfLE le_sup_left) x hx τ, h3]
  · have hx' : x ∈ Uᶜ.toOpens := hx
    rw [← Presheaf.germ_res_apply F.presheaf (homOfLE (le_top : Uᶜ.toOpens ≤ ⊤)) x hx' t',
      ht'₂, ← hτ₂, Presheaf.germ_res_apply F.presheaf (homOfLE le_sup_right) x hx' τ, h3]

/-- Extension by zero from a clopen `U` to global sections, obtained by gluing with `0` on `Uᶜ`. -/
def extendByZeroToTop (U : Clopens X) :
    F.presheaf.obj (op U.toOpens) →ₗ[R] F.presheaf.obj (op ⊤) where
  toFun s := (existsUnique_extendByZeroToTop F U s).exists.choose
  map_add' s t := by
    obtain ⟨hs₁, hs₂⟩ := (existsUnique_extendByZeroToTop F U s).exists.choose_spec
    obtain ⟨ht₁, ht₂⟩ := (existsUnique_extendByZeroToTop F U t).exists.choose_spec
    refine (existsUnique_extendByZeroToTop F U (s + t)).unique
      (existsUnique_extendByZeroToTop F U (s + t)).exists.choose_spec ⟨?_, ?_⟩
    · rw [map_add, hs₁, ht₁]
    · rw [map_add, hs₂, ht₂, add_zero]
  map_smul' r s := by
    refine (existsUnique_extendByZeroToTop F U (r • s)).unique
      (existsUnique_extendByZeroToTop F U (r • s)).exists.choose_spec ⟨?_, ?_⟩
    · have hs := (existsUnique_extendByZeroToTop F U s).exists.choose_spec
      rw [RingHom.id_apply, map_smul, hs.1]
    · have hs := (existsUnique_extendByZeroToTop F U s).exists.choose_spec
      rw [RingHom.id_apply, map_smul, hs.2, smul_zero]

/-- A global section restricting to `s` on `U` and `0` on `Uᶜ` equals `extendByZeroToTop F U s`. -/
theorem eq_extendByZeroToTop {U : Clopens X} {s : F.presheaf.obj (op U.toOpens)}
    {t : F.presheaf.obj (op ⊤)}
    (h₁ : F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op t = s)
    (h₂ : F.presheaf.map (homOfLE (le_top : Uᶜ.toOpens ≤ ⊤)).op t = 0) :
    t = extendByZeroToTop F U s :=
  (existsUnique_extendByZeroToTop F U s).unique ⟨h₁, h₂⟩
    (existsUnique_extendByZeroToTop F U s).exists.choose_spec

@[simp]
theorem map_toOpens_extendByZeroToTop (U : Clopens X) (s : F.presheaf.obj (op U.toOpens)) :
    F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (extendByZeroToTop F U s) = s :=
  (existsUnique_extendByZeroToTop F U s).exists.choose_spec.1

@[simp]
theorem map_compl_extendByZeroToTop (U : Clopens X) (s : F.presheaf.obj (op U.toOpens)) :
    F.presheaf.map (homOfLE (le_top : Uᶜ.toOpens ≤ ⊤)).op (extendByZeroToTop F U s) = 0 :=
  (existsUnique_extendByZeroToTop F U s).exists.choose_spec.2

@[simp]
theorem charFn_smul_extendByZeroToTop (U : Clopens X) (s : F.presheaf.obj (op U.toOpens)) :
    LocallyConstant.charFn R U.isClopen •
        (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) =
      (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) :=
  (map_compl_eq_zero_iff F U _).mp (by
    simpa only [AddEquiv.apply_symm_apply] using map_compl_extendByZeroToTop F U s)

@[simp]
theorem extendByZeroToTop_map_toOpens (U : Clopens X) (s : (globalSectionsFunctor X R).obj F) :
    extendByZeroToTop F U
        (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (globalSectionsAddEquiv F s)) =
      globalSectionsAddEquiv F (LocallyConstant.charFn R U.isClopen • s) :=
  (eq_extendByZeroToTop F (map_toOpens_charFn_smul F U s) (map_compl_charFn_smul F U s)).symm

@[simp]
theorem charFn_smul_extendByZeroToTop_of_le {U V : Clopens X} (h : V ≤ U)
    (s : F.presheaf.obj (op U.toOpens)) :
    LocallyConstant.charFn R V.isClopen •
        (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) =
      (globalSectionsAddEquiv F).symm
        (extendByZeroToTop F V (F.presheaf.map (homOfLE (X := Opens X) h).op s)) := by
  apply (globalSectionsAddEquiv F).injective
  rw [AddEquiv.apply_symm_apply, ← extendByZeroToTop_map_toOpens, AddEquiv.apply_symm_apply]
  have hcomp : F.presheaf.map (homOfLE (le_top : V.toOpens ≤ ⊤)).op (extendByZeroToTop F U s) =
      F.presheaf.map (homOfLE (X := Opens X) h).op
        (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op (extendByZeroToTop F U s)) :=
    (TopCat.Presheaf.map_map_apply F.presheaf _ _ _ _).symm
  rw [hcomp, map_toOpens_extendByZeroToTop]

@[simp]
theorem extendByZeroToTop_naturality {F G : X.Sheaf (ModuleCat.{u} R)} (φ : F ⟶ G)
    (U : Clopens X) (s : F.presheaf.obj (op U.toOpens)) :
    extendByZeroToTop G U (φ.hom.app (op U.toOpens) s) =
      φ.hom.app (op ⊤) (extendByZeroToTop F U s) := by
  refine (eq_extendByZeroToTop G ?_ ?_).symm
  · have hnat := ConcreteCategory.congr_hom
      (φ.hom.naturality (homOfLE (le_top : U.toOpens ≤ ⊤)).op) (extendByZeroToTop F U s)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      map_toOpens_extendByZeroToTop] at hnat
    exact hnat.symm
  · have hnat := ConcreteCategory.congr_hom
      (φ.hom.naturality (homOfLE (le_top : Uᶜ.toOpens ≤ ⊤)).op) (extendByZeroToTop F U s)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      map_compl_extendByZeroToTop, map_zero] at hnat
    exact hnat.symm

/-- Restriction of global sections to any clopen `U` is surjective. -/
theorem surjective_map_clopens (U : Clopens X) :
    Function.Surjective (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op) :=
  fun s ↦ ⟨extendByZeroToTop F U s, map_toOpens_extendByZeroToTop F U s⟩

/-- The kernel of restriction `F(X) → F(U)` to a clopen `U` is `(1 - 1_U) • F(X)`. -/
theorem mem_ker_map_clopens_iff (U : Clopens X) (s : F.presheaf.obj (op ⊤)) :
    s ∈ LinearMap.ker (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op).hom ↔
      ∃ t : (globalSectionsFunctor X R).obj F,
        globalSectionsAddEquiv F ((1 - LocallyConstant.charFn R U.isClopen) • t) = s := by
  rw [LinearMap.mem_ker]
  have h0 : (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op).hom s =
      F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F ((globalSectionsAddEquiv F).symm s)) := by
    rw [AddEquiv.apply_symm_apply]
  rw [h0, map_toOpens_eq_zero_iff]
  refine ⟨fun h ↦ ⟨(globalSectionsAddEquiv F).symm s, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  · rw [sub_smul, one_smul, h, sub_zero, AddEquiv.apply_symm_apply]
  · rw [← ht, AddEquiv.symm_apply_apply, ← mul_smul, mul_sub, mul_one,
      (LocallyConstant.isIdempotentElem_charFn R U.isClopen).eq, sub_self, zero_smul]

/-- The `R`-submodule `{s ∈ F(X) | 1_U • s = s}` of global sections supported in a clopen `U`. -/
def charFnSubmodule (U : Clopens X) : Submodule R (F.presheaf.obj (op ⊤)) where
  carrier := {s : F.presheaf.obj (op ⊤) |
    LocallyConstant.charFn R U.isClopen • (globalSectionsAddEquiv F).symm s =
      (globalSectionsAddEquiv F).symm s}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, smul_add] at ha hb ⊢
    rw [ha, hb]
  zero_mem' := by simp
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq, globalSectionsAddEquiv_symm_const_smul] at ha ⊢
    rw [← mul_smul, show LocallyConstant.charFn R U.isClopen * LocallyConstant.const X r =
        LocallyConstant.const X r * LocallyConstant.charFn R U.isClopen from
      LocallyConstant.ext fun x ↦ by
        by_cases hx : x ∈ U <;> simp [LocallyConstant.coe_charFn, hx],
      mul_smul, ha]

@[simp]
theorem mem_charFnSubmodule_iff (U : Clopens X) (s : F.presheaf.obj (op ⊤)) :
    s ∈ charFnSubmodule F U ↔
      LocallyConstant.charFn R U.isClopen • (globalSectionsAddEquiv F).symm s =
        (globalSectionsAddEquiv F).symm s :=
  Iff.rfl

/-- Restriction to a clopen `U` identifies `{s ∈ F(X) | 1_U • s = s}` (which equals `1_U • F(X)`)
with `F(U)`. -/
def charFnSubmoduleEquivSections (U : Clopens X) :
    charFnSubmodule F U ≃ₗ[R] F.presheaf.obj (op U.toOpens) where
  toFun s := F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op s.val
  map_add' _ _ := map_add _ _ _
  map_smul' r s := map_smul _ r s.val
  invFun s := ⟨extendByZeroToTop F U s, charFn_smul_extendByZeroToTop F U s⟩
  left_inv s := by
    ext1
    have hs : F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op
        (globalSectionsAddEquiv F ((globalSectionsAddEquiv F).symm s.val)) =
        F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op s.val := by
      rw [AddEquiv.apply_symm_apply]
    dsimp only
    rw [← hs, extendByZeroToTop_map_toOpens, s.property, AddEquiv.apply_symm_apply]
  right_inv s := map_toOpens_extendByZeroToTop F U s

@[simp]
theorem charFnSubmoduleEquivSections_apply (U : Clopens X) (s : charFnSubmodule F U) :
    charFnSubmoduleEquivSections F U s =
      F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op s.val :=
  (rfl)

@[simp]
theorem charFnSubmoduleEquivSections_symm_apply_coe (U : Clopens X)
    (s : F.presheaf.obj (op U.toOpens)) :
    ((charFnSubmoduleEquivSections F U).symm s : F.presheaf.obj (op ⊤)) =
      extendByZeroToTop F U s :=
  (rfl)

end charFn_Ring

section CommRing

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

/-- For a commutative ring `R`, a global section lies in the kernel of `F(X) → F(U)` iff it lies
in the range of multiplication by `1 - 1_U` on `F(X)`. -/
theorem mem_ker_map_clopens_iff_mem_range
    (F : X.Sheaf (ModuleCat.{u} R)) (U : Clopens X) (s : (globalSectionsFunctor X R).obj F) :
    globalSectionsAddEquiv F s ∈
        LinearMap.ker (F.presheaf.map (homOfLE (le_top : U.toOpens ≤ ⊤)).op).hom ↔
      s ∈ LinearMap.range (LinearMap.lsmul (LocallyConstant X R)
        ((globalSectionsFunctor X R).obj F) (1 - LocallyConstant.charFn R U.isClopen)) := by
  rw [mem_ker_map_clopens_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, (globalSectionsAddEquiv F).injective ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, congrArg (globalSectionsAddEquiv F) ht⟩⟩

/-- For a commutative ring `R`, a global section lies in the range of multiplication by `1_U` on
`F(X)` iff its underlying section belongs to `charFnSubmodule F U`. -/
theorem mem_range_lsmul_charFn_iff
    (F : X.Sheaf (ModuleCat.{u} R)) (U : Clopens X) (s : (globalSectionsFunctor X R).obj F) :
    s ∈ LinearMap.range (LinearMap.lsmul (LocallyConstant X R)
        ((globalSectionsFunctor X R).obj F) (LocallyConstant.charFn R U.isClopen)) ↔
      globalSectionsAddEquiv F s ∈ charFnSubmodule F U := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨s, ?_⟩⟩
  · rw [mem_charFnSubmodule_iff, AddEquiv.symm_apply_apply, ← ht, LinearMap.lsmul_apply,
      ← mul_smul, (LocallyConstant.isIdempotentElem_charFn R U.isClopen).eq]
  · simpa [LinearMap.lsmul_apply] using h

private def charFnRangeEquivCharFnSubmodule
    (F : X.Sheaf (ModuleCat.{u} R)) (U : Clopens X) :
    RestrictScalars R (LocallyConstant X R)
        (LinearMap.range (LinearMap.lsmul (LocallyConstant X R)
          ((globalSectionsFunctor X R).obj F) (LocallyConstant.charFn R U.isClopen))) ≃ₗ[R]
      charFnSubmodule F U where
  toFun s := ⟨globalSectionsAddEquiv F (RestrictScalars.addEquiv _ _ _ s).val,
    (mem_range_lsmul_charFn_iff F U _).1 (RestrictScalars.addEquiv _ _ _ s).property⟩
  map_add' _ _ := by
    ext1
    simp only [map_add, Submodule.coe_add]
  map_smul' r s := by
    ext1
    simp [RestrictScalars.addEquiv_map_smul, LocallyConstant.algebraMap_eq_const,
      globalSectionsAddEquiv_smul]
  invFun s := (RestrictScalars.addEquiv _ _ _).symm
    ⟨(globalSectionsAddEquiv F).symm s.val,
      (mem_range_lsmul_charFn_iff F U _).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact s.property)⟩
  left_inv s := by
    apply (RestrictScalars.addEquiv _ _ _).injective
    ext1
    simp only [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  right_inv s := by
    ext1
    simp only [AddEquiv.apply_symm_apply]

/-- For a commutative ring `R`, `1_U • F(X)` is `R`-linearly isomorphic to `F(U)`. -/
def charFnRangeEquivSections
    (F : X.Sheaf (ModuleCat.{u} R)) (U : Clopens X) :
    RestrictScalars R (LocallyConstant X R)
        (LinearMap.range (LinearMap.lsmul (LocallyConstant X R)
          ((globalSectionsFunctor X R).obj F) (LocallyConstant.charFn R U.isClopen))) ≃ₗ[R]
      F.presheaf.obj (op U.toOpens) :=
  (charFnRangeEquivCharFnSubmodule F U).trans (charFnSubmoduleEquivSections F U)

@[simp]
theorem charFnRangeEquivSections_symm_apply_coe
    (F : X.Sheaf (ModuleCat.{u} R)) (U : Clopens X) (s : F.presheaf.obj (op U.toOpens)) :
    (RestrictScalars.addEquiv _ _ _ ((charFnRangeEquivSections F U).symm s)).val =
      (globalSectionsAddEquiv F).symm (extendByZeroToTop F U s) := by
  simp [charFnRangeEquivSections, charFnRangeEquivCharFnSubmodule]

end CommRing

end Clopens

end Sheaf

end TopCat
