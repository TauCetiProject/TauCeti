/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.KSheaf
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sets.BaseChangeNhds
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Topology.Sets.Compacts
import TauCeti.Topology.Sheaves.KSheaf.Basic
import TauCeti.Topology.Sheaves.KSheaf.Gluing

/-!
# The presheaf of a K-presheaf

A K-presheaf on a topological space `X` is a presheaf on the compact subsets of `X`
(`TopCat.KPresheaf`). Pardon's construction of virtual fundamental cycles passes between
K-presheaves and presheaves on the open sets in both directions; on a locally compact Hausdorff
space the two passages are inverse equivalences between K-sheaves and sheaves (Pardon,
Lemma A.1.8). The passage from presheaves to K-presheaves, by germs along compact sets, is
`TopCat.Presheaf.toKPresheaf`. The reverse passage is Mathlib's `TopCat.KPresheaf.toPresheaf`;
this file develops its API and proves that it sends K-sheaves to sheaves.

The presheaf `F.toPresheaf` of a K-presheaf `F` takes an open set `U` to the limit of the values
of `F` on the compact subsets of `U`: for a K-presheaf of types its elements are the families
`(x_K)_{K ⊆ U}` of elements `x_K ∈ F(K)` compatible under restriction. The component `x_K` of a
section over `U` is `F.kRestrict U K h x`, and `F.isLimitKRestrictCone U` is the universal property
of the limit. The construction is functorial in `F` (`TopCat.KPresheaf.toPresheafFunctor`).

The main theorem is that on a Hausdorff space the presheaf of a K-sheaf of types is a sheaf
(`TopCat.KPresheaf.IsKSheaf.isSheaf_toPresheaf_types`). The key step is a gluing statement for
compact sets: if `U` is a family of open sets covering a compact set `K`, an element of `F(K)` is
the same thing as a compatible family of elements of `F(L)` for the compact sets `L ⊆ K` contained
in a single member of `U` (`TopCat.KPresheaf.IsKSheaf.existsUnique_forall_map_eq_types`). Indeed,
`K` is covered by finitely many members of `U`, and in a Hausdorff space it is then covered by
finitely many compact sets, each inside one of these members (`IsCompact.finite_compact_cover`);
finite gluing along compact sets (`TopCat.KPresheaf.eq_of_forall_map_eq_of_finset` and
`TopCat.KPresheaf.exists_forall_map_eq_of_finset`) concludes.

Taking presheaves commutes with every functor preserving limits
(`TopCat.KPresheaf.toPresheafCompIso`), and on a locally compact Hausdorff space a functor
preserving finite limits and filtered colimits sends K-sheaves to K-sheaves
(`TopCat.KPresheaf.IsKSheaf.comp`). Applied to the forgetful functor, these give the main theorem
for K-sheaves with values in a concrete category whose forgetful functor reflects isomorphisms and
preserves limits and filtered colimits, such as modules over a ring, on a locally compact Hausdorff
space (`TopCat.KPresheaf.IsKSheaf.isSheaf_toPresheaf`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.1, Definitions A.1.4 and A.1.6
  and Lemma A.1.8.
* J. Lurie, *Higher Topos Theory*, Section 7.3.4.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Set Topology TopologicalSpace

namespace TopCat.KPresheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} [HasLimitsOfSize.{w, w} C]

/-- The diagram of the values of a K-presheaf `F` on the compact subsets of an open set `U`,
indexed by these compact sets ordered by reverse inclusion. -/
abbrev compactsInsideDiagram (F : KPresheaf C X) (U : Opens X) : (↥U.compactsInside)ᵒᵖ ⥤ C :=
  (Set.subtypeVal_monotone U.compactsInside).functor.op ⋙ F

/-- The component on a compact set `K` of a section of `F.toPresheaf` over an open set `U ⊇ K`. -/
noncomputable def kRestrict (F : KPresheaf C X) (U : Opens X) (K : Compacts X)
    (h : (K : Set X) ⊆ U) : F.toPresheafObj U ⟶ F.obj (op K) :=
  F.πToPresheafObj (U := U) ⟨K, h⟩

/-- Restricting a section of `F.toPresheaf` to a smaller open set does not change its components on
the compact subsets of the smaller open set. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem toPresheaf_map_kRestrict (F : KPresheaf C X) {U V : Opens X} (i : V ⟶ U) (K : Compacts X)
    (h : (K : Set X) ⊆ V) :
    F.toPresheafMap i ≫ F.kRestrict V K h = F.kRestrict U K (h.trans i.le) :=
  F.toPresheafMap_π i ⟨K, h⟩

/-- The restriction maps of `F` send the component of a section on `K` to its component on a
smaller compact set. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem kRestrict_map (F : KPresheaf C X) (U : Opens X) {K L : Compacts X} (f : op K ⟶ op L)
    (h : (K : Set X) ⊆ U) :
    F.kRestrict U K h ≫ F.map f =
      F.kRestrict U L ((show (L : Set X) ⊆ K from f.unop.le).trans h) :=
  F.toPresheafObj_w
    (homOfLE (show (⟨L, (show (L : Set X) ⊆ K from f.unop.le).trans h⟩ : ↥U.compactsInside) ≤
      ⟨K, h⟩ from f.unop.le)).op

/-- The cone of components on the compact subsets of `U` over the values of `F` on these compact
sets. -/
@[expose, simps]
noncomputable def kRestrictCone (F : KPresheaf C X) (U : Opens X) :
    Cone (F.compactsInsideDiagram U) where
  pt := F.toPresheaf.obj (op U)
  π :=
    { app K := F.kRestrict U K.unop.val K.unop.property
      naturality K _ i := (Category.id_comp _).trans
        (F.kRestrict_map U i.unop.le.hom.op K.unop.property).symm }

/-- The value of `F.toPresheaf` on an open set `U` is the limit of the values of `F` on the compact
subsets of `U`, with the components as limit projections. -/
noncomputable def isLimitKRestrictCone (F : KPresheaf C X) (U : Opens X) :
    IsLimit (F.kRestrictCone U) :=
  F.isLimitToPresheafObjCone U

/-- Morphisms into a value of `F.toPresheaf` agreeing on all components are equal. -/
@[ext]
theorem toPresheaf_hom_ext (F : KPresheaf C X) {U : Opens X} {Z : C}
    {f g : Z ⟶ F.toPresheaf.obj (op U)}
    (h : ∀ (K : Compacts X) (hK : (K : Set X) ⊆ U),
      f ≫ F.kRestrict U K hK = g ≫ F.kRestrict U K hK) :
    f = g :=
  (F.isLimitKRestrictCone U).hom_ext fun K ↦ h K.unop.val K.unop.property

/-- `toPresheafFunctorMap φ` sends a section to the section whose components are the images under
`φ`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem toPresheafFunctorMap_app_kRestrict {F G : KPresheaf C X} (φ : F ⟶ G) (U : Opens X)
    (K : Compacts X) (h : (K : Set X) ⊆ U) :
    toPresheafFunctorMapApp φ U ≫ G.kRestrict U K h = F.kRestrict U K h ≫ φ.app (op K) :=
  toPresheafFunctorMapApp_π φ ⟨K, h⟩

section Functor

variable {D : Type*} [Category* D] [HasLimitsOfSize.{w, w} D] (G : C ⥤ D)
  [PreservesLimitsOfSize.{w, w} G] (F : KPresheaf C X)

/-- Taking presheaves commutes with a functor that preserves limits. -/
noncomputable def toPresheafCompIso : F.toPresheaf ⋙ G ≅ toPresheaf (F ⋙ G) :=
  NatIso.ofComponents (fun U ↦ IsLimit.conePointUniqueUpToIso
      (isLimitOfPreserves G (F.isLimitKRestrictCone U.unop))
      (isLimitKRestrictCone (F ⋙ G) U.unop)) <| by
    rintro ⟨U⟩ ⟨V⟩ i
    refine toPresheaf_hom_ext _ fun K hK ↦ ?_
    -- The components of the comparison isomorphisms are the images under `G` of the components.
    -- The isomorphism is stated between the objects of `F.toPresheaf ⋙ G` and `(F ⋙ G).toPresheaf`,
    -- as in the goal, so that `rw` can match it.
    have h (W : Opens X) (hW : (K : Set X) ⊆ W) :
        Iso.hom (X := (F.toPresheaf ⋙ G).obj (op W)) (Y := (toPresheaf (F ⋙ G)).obj (op W))
          (IsLimit.conePointUniqueUpToIso (isLimitOfPreserves G (F.isLimitKRestrictCone W))
            (isLimitKRestrictCone (F ⋙ G) W)) ≫ kRestrict (F ⋙ G) W K hW =
          G.map (F.kRestrict W K hW) :=
      IsLimit.conePointUniqueUpToIso_hom_comp (isLimitOfPreserves G (F.isLimitKRestrictCone W))
        (isLimitKRestrictCone (F ⋙ G) W) (op ⟨K, hW⟩)
    rw [← Quiver.Hom.op_unop i, Category.assoc, Category.assoc, h V hK, toPresheaf_map,
      Quiver.Hom.unop_op, toPresheaf_map_kRestrict, h U, Functor.comp_map, toPresheaf_map,
      Quiver.Hom.unop_op, ← G.map_comp, toPresheaf_map_kRestrict]

/-- `F.toPresheafCompIso G` sends the image under `G` of a section of `F.toPresheaf` to the section
of `(F ⋙ G).toPresheaf` whose components are the images under `G` of its components. -/
@[reassoc (attr := simp)]
theorem toPresheafCompIso_hom_app_kRestrict (U : Opens X) (K : Compacts X)
    (h : (K : Set X) ⊆ U) :
    (F.toPresheafCompIso G).hom.app (op U) ≫ kRestrict (F ⋙ G) U K h = G.map (F.kRestrict U K h) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitOfPreserves G (F.isLimitKRestrictCone U))
    (isLimitKRestrictCone (F ⋙ G) U) (op ⟨K, h⟩)

/-- `(F.toPresheafCompIso G).inv` sends a section of `(F ⋙ G).toPresheaf` to the image under `G` of
the section of `F.toPresheaf` with the corresponding components. -/
@[reassoc (attr := simp)]
theorem toPresheafCompIso_inv_app_kRestrict (U : Opens X) (K : Compacts X)
    (h : (K : Set X) ⊆ U) :
    (F.toPresheafCompIso G).inv.app (op U) ≫ G.map (F.kRestrict U K h) = kRestrict (F ⋙ G) U K h :=
  IsLimit.conePointUniqueUpToIso_inv_comp (isLimitOfPreserves G (F.isLimitKRestrictCone U))
    (isLimitKRestrictCone (F ⋙ G) U) (op ⟨K, h⟩)

omit [HasLimitsOfSize.{w, w} C] [HasLimitsOfSize.{w, w} D] [PreservesLimitsOfSize.{w, w} G] in
/-- On a locally compact Hausdorff space, a functor preserving finite limits and filtered colimits
sends K-sheaves to K-sheaves. -/
theorem IsKSheaf.comp [T2Space X] [LocallyCompactSpace X] {F : KPresheaf C X} (hF : F.IsKSheaf)
    [PreservesFiniteLimits G] [PreservesFilteredColimitsOfSize.{w, w} G] :
    KPresheaf.IsKSheaf (F ⋙ G) where
  nonempty_isTerminal := ⟨IsTerminal.isTerminalObj G _ hF.nonempty_isTerminal.some⟩
  isPullback sq := (hF.isPullback sq).map G
  nonempty_isColimit_coconeOfCompacts K :=
    ⟨isColimitOfPreserves G (hF.nonempty_isColimit_coconeOfCompacts K).some⟩

end Functor

section Types

variable {F : KPresheaf (Type w) X}

/-- Two sections of the presheaf of a K-presheaf of types are equal when all their components
are. -/
theorem toPresheaf_ext {U : Opens X} {s t : F.toPresheaf.obj (op U)}
    (h : ∀ (K : Compacts X) (hK : (K : Set X) ⊆ U), F.kRestrict U K hK s = F.kRestrict U K hK t) :
    s = t :=
  (Types.isLimitEquivSections (F.isLimitKRestrictCone U)).injective <|
    Subtype.ext <| funext fun K ↦ h K.unop.val K.unop.property

/-- A section of the presheaf of a K-presheaf of types over `U`, from a family of elements of the
values of `F` on the compact subsets of `U` which is compatible under restriction. -/
noncomputable def toPresheafMk (U : Opens X)
    (x : ∀ (K : Compacts X), (K : Set X) ⊆ U → F.obj (op K))
    (hx : ∀ (K L : Compacts X) (hK : (K : Set X) ⊆ U) (hL : (L : Set X) ⊆ U) (h : L ≤ K),
      F.map (opHomOfLE h) (x K hK) = x L hL) :
    F.toPresheafObj U :=
  (Types.isLimitEquivSections (F.isLimitKRestrictCone U)).symm
    ⟨fun K ↦ x K.unop.val K.unop.property, fun {K L} i ↦ hx K.unop.val L.unop.val _ _ i.unop.le⟩

/-- The components of `toPresheafMk U x hx` are the elements `x K`. -/
@[simp]
theorem kRestrict_toPresheafMk (U : Opens X)
    (x : ∀ (K : Compacts X), (K : Set X) ⊆ U → F.obj (op K))
    (hx : ∀ (K L : Compacts X) (hK : (K : Set X) ⊆ U) (hL : (L : Set X) ⊆ U) (h : L ≤ K),
      F.map (opHomOfLE h) (x K hK) = x L hL)
    (K : Compacts X) (hK : (K : Set X) ⊆ U) :
    F.kRestrict U K hK (toPresheafMk U x hx) = x K hK :=
  congrFun (congrArg Subtype.val
    ((Types.isLimitEquivSections (F.isLimitKRestrictCone U)).apply_symm_apply _)) (op ⟨K, hK⟩)

variable [T2Space X]

variable {ι : Type*} (U : ι → Opens X)

/-- **Locality on compact sets.** Let `F` be a K-sheaf of types on a Hausdorff space and let `K` be
a compact set covered by a family `U` of open sets. Two elements of `F(K)` are equal if their
restrictions to every compact subset of `K` lying in a single member of `U` are. -/
theorem IsKSheaf.eq_of_forall_map_eq_types (hF : F.IsKSheaf) {K : Compacts X}
    (hK : (K : Set X) ⊆ ⋃ i, (U i : Set X)) {y y' : F.obj (op K)}
    (h : ∀ (L : Compacts X) (hLK : L ≤ K), (∃ i, (L : Set X) ⊆ U i) →
      F.map (opHomOfLE hLK) y = F.map (opHomOfLE hLK) y') :
    y = y' := by
  obtain ⟨t, L, hLU, hKL⟩ := Compacts.exists_finset_le_sup_of_subset_iUnion hK
  exact eq_of_forall_map_eq_of_finset hF.nonempty_isTerminal hF.isPullback L t hKL
    fun i _ M hM hMi ↦ h M hM ⟨i, (SetLike.coe_subset_coe.2 hMi).trans (hLU i)⟩

/-- **Gluing on compact sets.** Let `F` be a K-sheaf of types on a Hausdorff space, let `U` be a
family of open sets and let `K` be a compact set covered by `U`. A family of elements of the values
of `F` on the compact sets lying in a single member of `U`, compatible under restriction, is the
family of restrictions of a unique element of `F(K)`. -/
theorem IsKSheaf.existsUnique_forall_map_eq_types (hF : F.IsKSheaf)
    (x : ∀ (L : Compacts X), (∃ i, (L : Set X) ⊆ U i) → F.obj (op L))
    (hx : ∀ (L M : Compacts X) (hL : ∃ i, (L : Set X) ⊆ U i) (hM : ∃ i, (M : Set X) ⊆ U i)
      (h : M ≤ L), F.map (opHomOfLE h) (x L hL) = x M hM)
    {K : Compacts X} (hK : (K : Set X) ⊆ ⋃ i, (U i : Set X)) :
    ∃! y : F.obj (op K), ∀ (L : Compacts X) (h : L ≤ K) (hL : ∃ i, (L : Set X) ⊆ U i),
      F.map (opHomOfLE h) y = x L hL := by
  obtain ⟨t, L, hLU, hKL⟩ := Compacts.exists_finset_le_sup_of_subset_iUnion hK
  have hLU' (i : ι) (M : Compacts X) (hM : M ≤ L i) : ∃ i, (M : Set X) ⊆ U i :=
    ⟨i, (SetLike.coe_subset_coe.2 hM).trans (hLU i)⟩
  obtain ⟨y, hy⟩ := exists_forall_map_eq_of_finset hF.nonempty_isTerminal hF.isPullback L
    (fun i ↦ x (L i) (hLU' i _ le_rfl))
    (fun i j M hi hj ↦ (hx _ _ _ (hLU' i M hi) hi).trans (hx _ _ _ _ hj).symm) t hKL
  -- `y` restricts to `x M` on every compact `M ⊆ K` in a member of `U`, as both sides restrict to
  -- the values of `x` on the compact subsets of `M` in a single `L i`.
  have hyx (M : Compacts X) (hM : M ≤ K) (hMU : ∃ i, (M : Set X) ⊆ U i) :
      F.map (opHomOfLE hM) y = x M hMU :=
    eq_of_forall_map_eq_of_finset hF.nonempty_isTerminal hF.isPullback L t (hM.trans hKL)
      fun i hi N hN hNi ↦ by
        rw [map_opHomOfLE_comp_map_opHomOfLE_apply, hy i hi N _ hNi, hx _ _ _ (hLU' i N hNi),
          hx _ _ _ (hLU' i N hNi)]
  exact ⟨y, hyx, fun y' hy' ↦ hF.eq_of_forall_map_eq_types U hK fun M h hM ↦
    (hy' M h hM).trans (hyx M h hM).symm⟩

/-- On a Hausdorff space, the presheaf of a K-sheaf of types is a sheaf. -/
theorem IsKSheaf.isSheaf_toPresheaf_types (hF : F.IsKSheaf) : F.toPresheaf.IsSheaf := by
  refine (Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).2 fun ι U sf hsf ↦ ?_
  -- The component of `sf i` on a compact set `L ⊆ U i` does not depend on `i`.
  have key (L : Compacts X) (i j : ι) (hi : (L : Set X) ⊆ U i) (hj : (L : Set X) ⊆ U j) :
      F.kRestrict (U i) L hi (sf i) = F.kRestrict (U j) L hj (sf j) := by
    simpa using congrArg (F.kRestrict (U i ⊓ U j) L (subset_inter hi hj)) (hsf i j)
  let x (L : Compacts X) (hL : ∃ i, (L : Set X) ⊆ U i) : F.obj (op L) :=
    F.kRestrict (U hL.choose) L hL.choose_spec (sf hL.choose)
  have hx (L : Compacts X) (hL) (i : ι) (hi : (L : Set X) ⊆ U i) :
      x L hL = F.kRestrict (U i) L hi (sf i) := key _ _ _ _ _
  have hxc (L M : Compacts X) (hL hM) (h : M ≤ L) : F.map (opHomOfLE h) (x L hL) = x M hM := by
    obtain ⟨i, hi⟩ := hL
    rw [hx L _ i hi, hx M _ i ((show (M : Set X) ⊆ L from h).trans hi), kRestrict_map_apply]
  have hcov (K : Compacts X) (hK : (K : Set X) ⊆ (iSup U : Opens X)) :
      (K : Set X) ⊆ ⋃ i, (U i : Set X) := by
    rwa [← Opens.coe_iSup]
  choose y hy hyu using fun (K : Compacts X) (hK : (K : Set X) ⊆ (iSup U : Opens X)) ↦
    hF.existsUnique_forall_map_eq_types U x hxc (hcov K hK)
  have hyc (K L : Compacts X) (hK hL) (h : L ≤ K) : F.map (opHomOfLE h) (y K hK) = y L hL :=
    hyu L hL _ fun M hM hMU ↦ by
      rw [map_opHomOfLE_comp_map_opHomOfLE_apply]
      exact hy K hK M _ hMU
  refine ⟨toPresheafMk (iSup U) y hyc, fun i ↦ toPresheaf_ext fun K hK ↦ ?_, fun s hs ↦ ?_⟩
  · rw [toPresheaf_map, toPresheaf_map_kRestrict_apply, kRestrict_toPresheafMk, ← hx K ⟨i, hK⟩ i hK,
      ← hy K (hK.trans (show ((U i : Opens X) : Set X) ⊆ (iSup U : Opens X) from le_iSup U i))
        K le_rfl ⟨i, hK⟩, map_opHomOfLE_refl_apply]
  · refine toPresheaf_ext fun K hK ↦ ?_
    rw [kRestrict_toPresheafMk]
    refine hyu K hK _ fun L h ⟨i, hi⟩ ↦ ?_
    rw [kRestrict_map_apply, hx L _ i hi, ← hs i, toPresheaf_map, toPresheaf_map_kRestrict_apply]

end Types

/-- On a locally compact Hausdorff space, the presheaf of a K-sheaf is a sheaf, for K-sheaves with
values in a concrete category whose forgetful functor reflects isomorphisms and preserves limits
and filtered colimits, such as modules over a ring. -/
theorem IsKSheaf.isSheaf_toPresheaf [T2Space X] [LocallyCompactSpace X]
    {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms]
    [PreservesLimitsOfSize.{w, w} (forget C)] [PreservesFilteredColimitsOfSize.{w, w} (forget C)]
    {F : KPresheaf C X} (hF : F.IsKSheaf) : F.toPresheaf.IsSheaf := by
  have := PreservesLimitsOfSize.preservesFiniteLimits (forget C)
  exact (Presheaf.isSheaf_iff_isSheaf_comp' (forget C) F.toPresheaf).2 <| Presheaf.isSheaf_of_iso
    (F.toPresheafCompIso (forget C)).symm ((hF.comp (forget C)).isSheaf_toPresheaf_types)

end TopCat.KPresheaf
