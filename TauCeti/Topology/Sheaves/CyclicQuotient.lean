/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Topology.Category.TopCat.CyclicQuotient
public import TauCeti.Topology.Sets.OpensTranslate
public import TauCeti.Topology.Sheaves.Pushforward.End

import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import TauCeti.CategoryTheory.Sites.IsSheafForTrans
import TauCeti.CategoryTheory.Sites.Preadditive
import TauCeti.CategoryTheory.Thin
import TauCeti.Data.Int.Recursion
import TauCeti.Topology.Sheaves.DisjointGluing
import TauCeti.Topology.Sheaves.Exact

/-!
# Sheaves on the quotient by a homeomorphism

Let `φ` be a homeomorphism of a topological space `X`, let `q : X ⟶ Z` be the quotient by `φ`, a
coequalizer of `𝟙 X` and `φ`, and let `F` be a sheaf on `X` with an isomorphism `Φ : F ≅ φ_* F`. On
the sections of `F` over `φ`-stable opens `Φ` is an endomorphism, so it gives an endomorphism of
the direct image `q_* F`, `TopCat.Sheaf.pushforwardEnd`. The kernel `V` of `Φ - 1` on `q_* F` is the
*invariant direct image*.

Suppose that every point of `X` lies in a wandering open, an open disjoint from its images under the
positive iterates of `φ`. Then `V` is the sheaf on `Z` descended from `(F, Φ)`; without this
hypothesis its stalks can be smaller than those of `F`, for instance at the image of a fixed point
of `φ`. Moreover `Φ - 1` is then an epimorphism of sheaves, so that there is a short exact sequence

```text
0 ⟶ V ⟶ q_* F ⟶ q_* F ⟶ 0
```

with second map `Φ - 1`. Indeed, if `W` is the union of the translates of a wandering open `V₀`,
then the translates are disjoint, a section over `W` is a family of sections `s k` over the
translates `φ⁻ᵏ V₀`, and the equation `Φ s - s = t` says `s (k + 1) = Φ (s k) - t`. As `Φ` is
invertible, it is solved by recursion in both directions, starting from any `s 0`.

The facts on the translates of an open that sheaves need, that `φ` permutes them and that they cover
their union, are at the beginning of the file.

## Main results

* `Homeomorph.ofArrows_opensTranslate_mem`: the translates of an open cover their union.
* `TopCat.Presheaf.IsSheaf.exists_map_app_sub_eq_of_isWanderingOpen`: `Φ - 1` is surjective on the
  sections over the union of the translates of a wandering open.
* `TopCat.Sheaf.epi_pushforwardEnd_sub_id`: `Φ - 1` is an epimorphism of sheaves of abelian groups
  on the quotient, and `TopCat.Sheaf.epi_pushforwardEnd_sub_id_moduleCat` is the version for sheaves
  of modules.
* `TopCat.Sheaf.shortExact_pushforwardEnd_sub_id`: the short exact sequence above.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2, where this sequence computes the
  cohomology of vector bundles on the Fargues–Fontaine curve.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TauCeti

universe w v u

/-! ### Translates of an open -/

/-- The translates of `V` cover their union `W`. -/
theorem Homeomorph.ofArrows_opensTranslate_mem {X : Type u} [TopologicalSpace X] {e : X ≃ₜ X}
    {V W : Opens X} (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    Sieve.ofArrows _ (fun k ↦ homOfLE (Homeomorph.opensTranslate_le hW k)) ∈
      Opens.grothendieckTopology _ W :=
  (TauCeti.TopologicalSpace.Opens.ofArrows_mem_grothendieckTopology_iff _).mpr fun _ hx ↦
    Opens.mem_iSup.mp ((Homeomorph.iSup_opensTranslate_eq hW).ge hx)

namespace TopCat

variable {X Z : TopCat.{u}} {φ : X ⟶ X} {q : X ⟶ Z}

variable {e : X ≃ₜ X} {V W : Opens X}

/-- The preimage of `e⁻ᵏ V` under `e` is `e⁻⁽ᵏ⁺¹⁾ V`. -/
theorem opensMap_obj_opensTranslate (he : ⇑φ = e) (k : ℤ) :
    (Opens.map φ).obj (e.opensTranslate V k) = e.opensTranslate V (k + 1) := by
  ext x
  simp [he, zpow_add_one]

/-! ### Surjectivity of `Φ - 1` -/

/-- **`Φ - 1` is surjective over the translates of a wandering open.** Let `F` be a sheaf of abelian
groups with an isomorphism `Φ : F ≅ φ_* F` and let `W` be the union of the translates of a wandering
open `V` by the integer powers of the homeomorphism `φ`. Then every section `t` of `F` over `W` is
of the form `Φ s - s`. -/
theorem Presheaf.IsSheaf.exists_map_app_sub_eq_of_isWanderingOpen
    {F : X.Presheaf AddCommGrpCat.{v}} (hF : F.IsSheaf) (Φ : F ⟶ (Presheaf.pushforward _ φ).obj F)
    [IsIso Φ] (he : ⇑φ = e) (hV : IsWanderingOpen e V)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hφW : W ≤ (Opens.map φ).obj W)
    (t : F.obj (op W)) :
    ∃ s : F.obj (op W), F.map (homOfLE hφW).op (Φ.app (op W) s) - s = t := by
  have hT := Homeomorph.opensTranslate_le hW
  have hφT (k : ℤ) := (TopCat.opensMap_obj_opensTranslate (V := V) he k).ge
  let T (k : ℤ) : F.obj (op (e.opensTranslate V k)) ⟶ F.obj (op (e.opensTranslate V (k + 1))) :=
    Φ.app (op (e.opensTranslate V k)) ≫ F.map (homOfLE (hφT k)).op
  -- the equation on the translates is the recursion `s (k + 1) = T k (s k) - t`
  have hTi (k : ℤ) : IsIso (T k) := by
    have : IsIso (homOfLE (hφT k)) := ⟨homOfLE (TopCat.opensMap_obj_opensTranslate he k).le,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    infer_instance
  obtain ⟨s, -, hs⟩ := Int.exists_forall_add_one_eq
    (A := fun k ↦ F.obj (op (e.opensTranslate V k))) 0
    fun k ↦ (asIso (T k)).addCommGroupIsoToAddEquiv.toEquiv.trans
      (Equiv.subRight (F.map (homOfLE (hT (k + 1))).op t))
  have hWT : W ≤ iSup (e.opensTranslate V) := (Homeomorph.iSup_opensTranslate_eq hW).ge
  have hF' : IsSheaf (F ⋙ CategoryTheory.forget AddCommGrpCat.{v}) :=
    GrothendieckTopology.HasSheafCompose.isSheaf F hF
  obtain ⟨r, hr⟩ := hF'.exists_isGluing_of_pairwise_disjoint
    (fun _ _ hij ↦ hV.disjoint_opensTranslate hij) s
  -- `r` glues the sections `s k`; over `φ⁻⁽ᵏ⁺¹⁾ V` the equation is the recursion for `s`
  let r' : F.obj (op W) := F.map (homOfLE hWT).op r
  have hr' (k : ℤ) : F.map (homOfLE (hT k)).op r' = s k := by
    -- `hr` is about `F ⋙ forget`, whose restriction maps are those of `F` by definition
    exact (F.map_map_apply _ _ (Opens.leISup (e.opensTranslate V) k).op r).trans (hr k)
  refine ⟨r', CategoryTheory.Presheaf.IsSheaf.isSeparated hF W
    (Sieve.ofArrows _ fun k ↦ homOfLE (hT (k + 1))) (fun x hx ↦ ?_) _ _ ?_⟩
  · obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hWT hx)
    exact ⟨_, homOfLE (hT (k - 1 + 1)), Sieve.ofArrows_mk _ _ _, by rwa [sub_add_cancel]⟩
  · rintro _ _ ⟨_, g, _, ⟨k⟩, rfl⟩
    rw [op_comp, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine congrArg _ ?_
    have h₁ : F.map (homOfLE (hT (k + 1))).op (F.map (homOfLE hφW).op (Φ.app (op W) r')) =
        T k (F.map (homOfLE (hT k)).op r') := by
      have h := congr($(Φ.naturality (homOfLE (hT k)).op) r')
      refine .trans ?_ (congrArg (F.map (homOfLE (hφT k)).op) h).symm
      exact F.map_map_apply_eq_map_map_apply _ _ _ _ _
    have h₂ : s (k + 1) = T k (s k) - F.map (homOfLE (hT (k + 1))).op t := hs k
    exact (map_sub _ _ _).trans (by rw [h₁, hr', hr', h₂, sub_sub_cancel])

/-! ### The quotient by a homeomorphism without non-wandering points -/

section Epi

variable {w : 𝟙 X ≫ q = φ ≫ q} (hq : IsColimit (Cofork.ofπ q w))
include hq

/-- If `q : X ⟶ Z` is the quotient by a homeomorphism `φ` without non-wandering points, then the
opens `U` of `Z` such that every section of `F` over `q⁻¹ U` is of the form `Φ s - s` are a basis of
the topology: they contain the images of the wandering opens. -/
theorem Presheaf.IsSheaf.isBasis_setOf_forall_exists_map_app_sub_eq
    {F : X.Presheaf AddCommGrpCat.{v}} (hF : F.IsSheaf) (Φ : F ⟶ (Presheaf.pushforward _ φ).obj F)
    [IsIso φ] [IsIso Φ] (hφ : nonwanderingSet φ = ∅) :
    Opens.IsBasis {U : Opens Z | ∀ t : F.obj (op ((Opens.map q).obj U)), ∃ s,
      F.map (homOfLE (opensMap_obj_le_of_comp_eq w U)).op (Φ.app _ s) - s = t} := by
  -- the homeomorphism underlying `φ`, whose underlying function is `φ` by definition
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ)
  have he : ⇑φ = e := rfl
  have hopen := isOpenQuotientMap_of_isColimit_cyclicQuotient hq he
  refine Opens.isBasis_iff_nbhd.mpr fun {U z} hz ↦ ?_
  obtain ⟨x, rfl⟩ := hopen.surjective z
  obtain ⟨V, hV, hx⟩ := notMem_nonwanderingSet_iff.mp (hφ ▸ Set.notMem_empty x)
  have hVU : IsOpen (V ∩ q ⁻¹' U) := hV.isOpen.inter (U.isOpen.preimage hopen.continuous)
  exact ⟨⟨_, hopen.isOpenMap _ hVU⟩,
    hF.exists_map_app_sub_eq_of_isWanderingOpen Φ he (V := ⟨_, hVU⟩)
      (hV.mono hVU Set.inter_subset_left) (e.preimage_eq_iUnion_preimage_zpow
        (fun _ _ ↦ apply_eq_apply_iff_of_isColimit_cyclicQuotient hq he)
        (Set.subset_preimage_image _ _) subset_rfl) _,
    ⟨x, ⟨hx, hz⟩, rfl⟩, Set.image_subset_iff.mpr Set.inter_subset_right⟩

/-- **`Φ - 1` is an epimorphism on the quotient.** Let `q : X ⟶ Z` be the quotient by a
homeomorphism `φ` without non-wandering points, and let `F` be a sheaf of abelian groups with an
isomorphism `Φ : F ≅ φ_* F`. Then the endomorphism `Φ - 1` of `q_* F` is an epimorphism of
sheaves. -/
theorem Sheaf.epi_pushforwardEnd_sub_id {F : X.Sheaf AddCommGrpCat.{v}}
    (Φ : F ⟶ (Sheaf.pushforward _ φ).obj F) [IsIso φ] [IsIso Φ] (hφ : nonwanderingSet φ = ∅) :
    Epi (pushforwardEnd w Φ - 𝟙 _) := by
  let Ψ : F.obj ⟶ (Presheaf.pushforward _ φ).obj F.obj := Φ.hom
  have : IsIso Ψ := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map Φ))
  have hB := Presheaf.IsSheaf.isBasis_setOf_forall_exists_map_app_sub_eq hq F.property Ψ hφ
  have : CategoryTheory.Sheaf.IsLocallySurjective (pushforwardEnd w Φ - 𝟙 _) := ⟨fun t x hx ↦ by
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp hB hx
    obtain ⟨s, hs⟩ := hV (((Sheaf.pushforward _ q).obj F).obj.map (homOfLE hVU).op t)
    -- the sections of `q_* F` over `V` are those of `F` over `q⁻¹ V`, by definition
    have h := ConcreteCategory.congr_hom (pushforwardEnd_hom_app w Φ (op V)) s
    exact ⟨V, homOfLE hVU, ⟨s, (congrArg (fun r : F.obj.obj (op ((Opens.map q).obj V)) ↦ r - s)
      h).trans hs⟩, hxV⟩⟩
  infer_instance

variable {R : Type w} [Ring R]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [(Opens.grothendieckTopology Z).HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  {F : X.Sheaf (ModuleCat.{v} R)} (Φ : F ⟶ (Sheaf.pushforward _ φ).obj F)

/-- `TopCat.Sheaf.epi_pushforwardEnd_sub_id` for sheaves of modules over a ring. -/
theorem Sheaf.epi_pushforwardEnd_sub_id_moduleCat [IsIso φ] [IsIso Φ]
    (hφ : nonwanderingSet φ = ∅) : Epi (pushforwardEnd w Φ - 𝟙 _) := by
  let G := forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}
  have : (sheafCompose (Opens.grothendieckTopology Z) G).Faithful := inferInstance
  have := (sheafCompose (Opens.grothendieckTopology Z) G).reflectsEpimorphisms_of_faithful
  -- direct images commute with forgetting the module structures, by definition
  let Ψ : (sheafCompose _ G).obj F ⟶ (Sheaf.pushforward _ φ).obj ((sheafCompose _ G).obj F) :=
    (sheafCompose (Opens.grothendieckTopology X) G).map Φ
  have : IsIso Ψ := inferInstanceAs (IsIso ((sheafCompose _ G).map Φ))
  have h : (sheafCompose (Opens.grothendieckTopology Z) G).map (pushforwardEnd w Φ) =
      pushforwardEnd w Ψ := sheafCompose_map_pushforwardEnd w G Φ
  refine (sheafCompose (Opens.grothendieckTopology Z) G).epi_of_epi_map ?_
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, h]
  exact epi_pushforwardEnd_sub_id hq Ψ hφ

/-- **The descent sequence.** Let `q : X ⟶ Z` be the quotient by a homeomorphism `φ` without
non-wandering points, let `F` be a sheaf of modules over a ring with an isomorphism `Φ : F ≅ φ_* F`,
and let `i : V ⟶ q_* F` be the kernel of `Φ - 1`, the sheaf on `Z` descended from `(F, Φ)`. Then the
sequence `0 ⟶ V ⟶ q_* F ⟶ q_* F ⟶ 0` with second map `Φ - 1` is exact. -/
theorem Sheaf.shortExact_pushforwardEnd_sub_id
    [HasSheafify (Opens.grothendieckTopology Z) (ModuleCat.{v} R)] [IsIso φ] [IsIso Φ]
    (hφ : nonwanderingSet φ = ∅) {V : Z.Sheaf (ModuleCat.{v} R)}
    {i : V ⟶ (Sheaf.pushforward _ q).obj F} {hi : i ≫ (pushforwardEnd w Φ - 𝟙 _) = 0}
    (hV : IsLimit (KernelFork.ofι i hi)) :
    (ShortComplex.mk i (pushforwardEnd w Φ - 𝟙 _) hi).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ hV
  mono_f := mono_of_isLimit_fork hV
  epi_g := epi_pushforwardEnd_sub_id_moduleCat hq Φ hφ

end Epi

end TopCat
