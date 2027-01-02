/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Topology.Category.TopCat.CyclicQuotient
public import TauCeti.Topology.Sets.Opens.Translate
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
coequalizer of `𝟙 X` and `φ`, and let `F` be a sheaf on `X` with a morphism `Φ : F ⟶ φ_* F`. On
the sections of `F` over `φ`-stable opens `Φ` is an endomorphism, so it gives an endomorphism of
the direct image `q_* F`, `TopCat.Sheaf.pushforwardEnd`. The kernel `V` of `Φ - 1` on `q_* F` is the
*invariant direct image*.

Suppose that every point of `X` lies in a wandering open, an open disjoint from its images under the
positive iterates of `φ`, and that `Φ` is surjective on the sections over the wandering opens, for
instance an isomorphism. Then `Φ - 1` is an epimorphism of sheaves, so that there is a short exact
sequence

```text
0 ⟶ V ⟶ q_* F ⟶ q_* F ⟶ 0
```

with second map `Φ - 1`. Indeed, if `W` is the union of the translates of a wandering open `V₀`,
then the translates are disjoint, a section over `W` is a family of sections `s k` over the
translates `φ⁻ᵏ V₀`, and the equation `Φ s - s = t` says `s (k + 1) = Φ (s k) - t`. It is solved by
recursion in both directions, starting from any `s 0`; going down uses that `Φ` is surjective on the
sections over the translates, which are wandering.

## Main results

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

namespace TopCat

variable {X Z : TopCat.{u}} {φ : X ⟶ X} {q : X ⟶ Z}

variable {e : X ≃ₜ X} {V W : Opens X}

/-! ### Surjectivity of `Φ - 1` -/

/-- **`Φ - 1` is surjective over the translates of a wandering open.** Let `F` be a sheaf of abelian
groups with a morphism `Φ : F ⟶ φ_* F`, and let `W` be the union of the translates `φ⁻ᵏ V` of a
wandering open `V` by the integer powers of the homeomorphism `φ`. If `Φ` is surjective on the
sections over the translates with `k < 0`, for instance if it is an isomorphism, then every section
`t` of `F` over `W` is of the form `Φ s - s`. -/
theorem Presheaf.IsSheaf.exists_map_app_sub_eq_of_isWanderingOpen
    {F : X.Presheaf AddCommGrpCat.{v}} (hF : F.IsSheaf) (Φ : F ⟶ (Presheaf.pushforward _ φ).obj F)
    (he : ⇑φ = e) (hΦ : ∀ k < 0, Function.Surjective (Φ.app (op (e.opensTranslate V k))))
    (hV : IsWanderingOpen e V) (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (hφW : W ≤ (Opens.map φ).obj W) (t : F.obj (op W)) :
    ∃ s : F.obj (op W), F.map (homOfLE hφW).op (Φ.app (op W) s) - s = t := by
  have hT := Homeomorph.opensTranslate_le hW
  have hφT (k : ℤ) := TopCat.opensMap_obj_opensTranslate (V := V) he k
  let T (k : ℤ) : F.obj (op (e.opensTranslate V k)) ⟶ F.obj (op (e.opensTranslate V (k + 1))) :=
    Φ.app (op (e.opensTranslate V k)) ≫ F.map (homOfLE (hφT k).ge).op
  have hTs (k : ℤ) (hk : k < 0) : Function.Surjective (T k) := by
    have := homOfLE_isIso_of_eq (hφT k).ge (hφT k).symm
    rw [ConcreteCategory.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso _).surjective.comp (hΦ k hk)
  -- the equation on the translates is the recursion `s (k + 1) = T k (s k) - t`
  obtain ⟨s, -, hs⟩ := Int.exists_forall_add_one_eq
    (A := fun k ↦ F.obj (op (e.opensTranslate V k))) 0
    (fun k x ↦ T k x - F.map (homOfLE (hT (k + 1))).op t)
    fun k hk y ↦ (hTs k hk (y + F.map (homOfLE (hT (k + 1))).op t)).imp fun _ ↦ sub_eq_of_eq_add
  have hF' : IsSheaf (F ⋙ CategoryTheory.forget AddCommGrpCat.{v}) :=
    GrothendieckTopology.HasSheafCompose.isSheaf F hF
  -- `r` glues the sections `s k`; over `φ⁻⁽ᵏ⁺¹⁾ V` the equation is the recursion for `s`
  obtain ⟨r, hr⟩ : ∃ r : F.obj (op W), ∀ k, F.map (homOfLE (hT k)).op r = s k := by
    obtain rfl := Homeomorph.iSup_opensTranslate_eq hW
    -- the restriction maps of `F ⋙ forget` are those of `F` by definition
    exact hF'.exists_isGluing_of_pairwise_disjoint
      (fun _ _ hij ↦ hV.disjoint_opensTranslate hij) s
  -- the translates cover `W`
  have hcover : Sieve.ofArrows _ (fun k ↦ homOfLE (hT k)) ∈ Opens.grothendieckTopology _ W :=
    (TauCeti.TopologicalSpace.Opens.ofArrows_mem_grothendieckTopology_iff _).mpr fun _ hx ↦
      Opens.mem_iSup.mp ((Homeomorph.iSup_opensTranslate_eq hW).ge hx)
  refine ⟨r, (((isSheaf_iff_isSheaf_of_type _ _).mp hF').isSheafFor _
    hcover).isSeparatedFor.ext ?_⟩
  rintro _ _ ⟨j⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by lia⟩
  -- by definition, `T k` is evaluated one map at a time, and the restriction maps of `φ_* F` are
  -- those of `F`
  have h₁ : F.map (homOfLE (hT (k + 1))).op (F.map (homOfLE hφW).op (Φ.app (op W) r)) =
      T k (F.map (homOfLE (hT k)).op r) := by
    have h := congr($(Φ.naturality (homOfLE (hT k)).op) r)
    refine .trans ?_ (congrArg (F.map (homOfLE (hφT k).ge).op) h).symm
    exact F.map_map_apply_eq_map_map_apply _ _ _ _ _
  -- the restriction maps of `F ⋙ forget` are those of `F` by definition
  exact (map_sub (F.map (homOfLE (hT (k + 1))).op).hom _ _).trans
    ((congrArg₂ (· - ·) (h₁.trans (congrArg (T k) (hr k))) ((hr (k + 1)).trans (hs k))).trans
      (sub_sub_cancel _ _))

/-! ### The quotient by a homeomorphism without non-wandering points -/

section Epi

variable {w : 𝟙 X ≫ q = φ ≫ q} (hq : IsColimit (Cofork.ofπ q w))
include hq

/-- If `q : X ⟶ Z` is the quotient by a homeomorphism `φ` without non-wandering points and `Φ` is
surjective on the sections over the wandering opens, then the opens `U` of `Z` such that every
section of `F` over `q⁻¹ U` is of the form `Φ s - s` are a basis of the topology: they contain the
images of the wandering opens. -/
theorem Presheaf.IsSheaf.isBasis_setOf_forall_exists_map_app_sub_eq
    {F : X.Presheaf AddCommGrpCat.{v}} (hF : F.IsSheaf) (Φ : F ⟶ (Presheaf.pushforward _ φ).obj F)
    (hΦ : ∀ U : Opens X, IsWanderingOpen φ U → Function.Surjective (Φ.app (op U))) [IsIso φ]
    (hφ : nonwanderingSet φ = ∅) :
    Opens.IsBasis {U : Opens Z | ∀ t : F.obj (op ((Opens.map q).obj U)), ∃ s,
      F.map (homOfLE (Opens.map_obj_le_of_comp_eq w U)).op (Φ.app _ s) - s = t} := by
  -- the homeomorphism underlying `φ`, whose underlying function is `φ` by definition
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ)
  have he : ⇑φ = e := rfl
  refine Opens.isBasis_iff_nbhd.mpr fun hz ↦ ?_
  obtain ⟨V, W, hV, hzW, hWU, -, hW⟩ :=
    exists_isWanderingOpen_of_isColimit_cyclicQuotient hq he hφ hz
  exact ⟨W, hF.exists_map_app_sub_eq_of_isWanderingOpen Φ he
    (fun k _ ↦ hΦ _ (hV.opensTranslate k)) hV hW _, hzW, hWU⟩

/-- **`Φ - 1` is an epimorphism on the quotient.** Let `q : X ⟶ Z` be the quotient by a
homeomorphism `φ` without non-wandering points, and let `F` be a sheaf of abelian groups with a
morphism `Φ : F ⟶ φ_* F` that is surjective on the sections over the wandering opens, for instance
an isomorphism. Then the endomorphism `Φ - 1` of `q_* F` is an epimorphism of sheaves. -/
theorem Sheaf.epi_pushforwardEnd_sub_id {F : X.Sheaf AddCommGrpCat.{v}}
    (Φ : F ⟶ (Sheaf.pushforward _ φ).obj F)
    (hΦ : ∀ U : Opens X, IsWanderingOpen φ U → Function.Surjective (Φ.hom.app (op U))) [IsIso φ]
    (hφ : nonwanderingSet φ = ∅) : Epi (pushforwardEnd w Φ - 𝟙 _) := by
  refine epi_of_isBasis (Presheaf.IsSheaf.isBasis_setOf_forall_exists_map_app_sub_eq hq F.property
    Φ.hom hΦ hφ) _ fun V hV t ↦ ?_
  obtain ⟨s, hs⟩ := hV t
  -- the sections of `q_* F` over `V` are those of `F` over `q⁻¹ V`, by definition
  have h := ConcreteCategory.congr_hom (pushforwardEnd_hom_app w Φ (op V)) s
  exact ⟨s, (congrArg (fun r : F.obj.obj (op ((Opens.map q).obj V)) ↦ r - s) h).trans hs⟩

variable {R : Type w} [Ring R]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  {F : X.Sheaf (ModuleCat.{v} R)} (Φ : F ⟶ (Sheaf.pushforward _ φ).obj F)
  (hΦ : ∀ U : Opens X, IsWanderingOpen φ U → Function.Surjective (Φ.hom.app (op U)))
include hΦ

/-- `TopCat.Sheaf.epi_pushforwardEnd_sub_id` for sheaves of modules over a ring. -/
theorem Sheaf.epi_pushforwardEnd_sub_id_moduleCat [IsIso φ] (hφ : nonwanderingSet φ = ∅) :
    Epi (pushforwardEnd w Φ - 𝟙 _) := by
  let G := forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}
  -- forgetting the module structures changes neither the sections nor the maps on them, and it
  -- commutes with direct images, by definition
  let Ψ : F.obj ⋙ G ⟶ (Presheaf.pushforward _ φ).obj (F.obj ⋙ G) := Functor.whiskerRight Φ.hom G
  have hB := Presheaf.IsSheaf.isBasis_setOf_forall_exists_map_app_sub_eq hq
    ((sheafCompose _ G).obj F).property Ψ hΦ hφ
  refine epi_of_isBasis hB _ fun V hV t ↦ ?_
  obtain ⟨(s : F.obj.obj (op ((Opens.map q).obj V))), hs⟩ := hV t
  have h := ConcreteCategory.congr_hom (pushforwardEnd_hom_app w Φ (op V)) s
  exact ⟨s, (congrArg (fun r : F.obj.obj (op ((Opens.map q).obj V)) ↦ r - s) h).trans hs⟩

/-- **The sequence of the invariant direct image.** Let `q : X ⟶ Z` be the quotient by a
homeomorphism `φ` without non-wandering points, let `F` be a sheaf of modules over a ring with a
morphism `Φ : F ⟶ φ_* F` that is surjective on the sections over the wandering opens, for instance
an isomorphism, and let `i : V ⟶ q_* F` be the kernel of `Φ - 1`. Then the sequence
`0 ⟶ V ⟶ q_* F ⟶ q_* F ⟶ 0` with second map `Φ - 1` is exact. Its homology is assumed to exist, as
it does if sheaves of modules on `Z` have a sheafification. -/
theorem Sheaf.shortExact_pushforwardEnd_sub_id [IsIso φ] (hφ : nonwanderingSet φ = ∅)
    {V : Z.Sheaf (ModuleCat.{v} R)} {i : V ⟶ (Sheaf.pushforward _ q).obj F}
    {hi : i ≫ (pushforwardEnd w Φ - 𝟙 _) = 0} (hV : IsLimit (KernelFork.ofι i hi))
    [(ShortComplex.mk i (pushforwardEnd w Φ - 𝟙 _) hi).HasHomology] :
    (ShortComplex.mk i (pushforwardEnd w Φ - 𝟙 _) hi).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ hV
  mono_f := mono_of_isLimit_fork hV
  epi_g := epi_pushforwardEnd_sub_id_moduleCat hq Φ hΦ hφ

end Epi

end TopCat
