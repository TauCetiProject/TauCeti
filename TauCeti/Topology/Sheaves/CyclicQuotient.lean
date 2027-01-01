/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Topology.Category.TopCat.CyclicQuotient

import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.DisjointGluing
import TauCeti.Topology.Sheaves.Exact

/-!
# Sheaves on the quotient by a homeomorphism

Let `φ` be a homeomorphism of a topological space `X`, let `q : X ⟶ Z` be the quotient by `φ`, a
coequalizer of `𝟙 X` and `φ`, and let `F` be a sheaf on `X` with an isomorphism `Φ : F ≅ φ_* F`. On
the sections of `F` over `φ`-stable opens `Φ` is an endomorphism, so it gives an endomorphism of
the direct image `q_* F`. The kernel `V` of `Φ - 1` on `q_* F` is the *invariant direct image*.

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

## Main definitions

* `TopCat.Sheaf.pushforwardEnd`: the endomorphism of `q_* F` given by `Φ : F ⟶ φ_* F`, for any map
  `q` with `q ∘ φ = q`. It is natural in `F` by `TopCat.Sheaf.pushforward_map_comp_pushforwardEnd`.

## Main results

* `TopCat.Presheaf.IsSheaf.exists_map_app_sub_eq_of_isWanderingOpen`: `Φ - 1` is surjective on the
  sections over the union of the translates of a wandering open.
* `TopCat.Sheaf.epi_pushforwardEnd_sub_id`: `Φ - 1` is an epimorphism of sheaves on the quotient.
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

/-! ### The endomorphism of a direct image -/

section PushforwardEnd

variable {C : Type*} [Category* C] (w : 𝟙 X ≫ q = φ ≫ q) {F G : X.Sheaf C}

include w in
/-- The preimage under `q` of an open is stable under `φ`. -/
theorem map_obj_le_map_obj_map_obj (U : Opens Z) :
    (Opens.map q).obj U ≤ (Opens.map φ).obj ((Opens.map q).obj U) :=
  (congrArg (fun f ↦ (Opens.map f).obj U) w).le

/-- The endomorphism of the direct image `q_* F` given by a morphism `Φ : F ⟶ φ_* F`, where
`q ∘ φ = q`: on the sections over `U`, which are those of `F` over the `φ`-stable open `q⁻¹ U`, it
is `Φ`. For the structure sheaf of a ringed space this is
`AlgebraicGeometry.SheafedSpace.pushforwardSheafEnd`. -/
def Sheaf.pushforwardEnd (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) :
    (Sheaf.pushforward C q).obj F ⟶ (Sheaf.pushforward C q).obj F :=
  ⟨{  app U := Φ.hom.app (op ((Opens.map q).obj U.unop)) ≫
        F.obj.map (homOfLE (map_obj_le_map_obj_map_obj w U.unop)).op
      naturality U V i := by
        have := Φ.hom.naturality ((Opens.map q).map i.unop).op
        dsimp at this ⊢
        rw [reassoc_of% this, Category.assoc, ← F.obj.map_comp, ← F.obj.map_comp]
        rfl }⟩

/-- On sections over `U`, `pushforwardEnd` is `Φ` followed by the restriction from `φ⁻¹ (q⁻¹ U)` to
`q⁻¹ U`. -/
theorem Sheaf.pushforwardEnd_hom_app (Φ : F ⟶ (Sheaf.pushforward C φ).obj F) (U : (Opens Z)ᵒᵖ) :
    (pushforwardEnd w Φ).hom.app U = Φ.hom.app (op ((Opens.map q).obj U.unop)) ≫
        F.obj.map (homOfLE (map_obj_le_map_obj_map_obj w U.unop)).op :=
  (rfl)

/-- `pushforwardEnd` is natural: a morphism `f : F ⟶ G` that intertwines `Φ` with `Ψ` induces a
morphism of direct images that intertwines the induced endomorphisms. -/
@[reassoc]
theorem Sheaf.pushforward_map_comp_pushforwardEnd {Φ : F ⟶ (Sheaf.pushforward C φ).obj F}
    {Ψ : G ⟶ (Sheaf.pushforward C φ).obj G} (f : F ⟶ G)
    (hf : Φ ≫ (Sheaf.pushforward C φ).map f = f ≫ Ψ) :
    (Sheaf.pushforward C q).map f ≫ pushforwardEnd w Ψ =
      pushforwardEnd w Φ ≫ (Sheaf.pushforward C q).map f := by
  ext U : 3
  have h : Φ.hom.app (op ((Opens.map q).obj U.unop)) ≫
      f.hom.app (op ((Opens.map φ).obj ((Opens.map q).obj U.unop))) =
        f.hom.app (op ((Opens.map q).obj U.unop)) ≫ Ψ.hom.app (op ((Opens.map q).obj U.unop)) :=
    congr(($hf).hom.app (op ((Opens.map q).obj U.unop)))
  -- on sections over `U` both composites are evaluated by definition, by `pushforwardEnd_hom_app`
  refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ _) h.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (f.hom.naturality _).symm)

end PushforwardEnd

/-! ### Surjectivity of `Φ - 1` -/

variable {e : X ≃ₜ X} {V W : Opens X}

/-- The translate `φ⁻ᵏ V` of an open `V`, where `e` is the homeomorphism underlying `φ`. -/
private abbrev translate (e : X ≃ₜ X) (V : Opens X) (k : ℤ) : Opens X :=
  ⟨⇑(e ^ k) ⁻¹' V, V.isOpen.preimage (e ^ k).continuous⟩

private theorem map_obj_translate (he : ⇑φ = e) (k : ℤ) :
    (Opens.map φ).obj (translate e V k) = translate e V (k + 1) := by
  ext x
  simp [he, zpow_add_one]

/-- A recursion `s (k + 1) = E k (s k)` over the integers with invertible steps has a solution with
values in any family of types, starting from any element in degree `0`. -/
private theorem exists_forall_add_one_eq {A : ℤ → Type*} (a : A 0) (E : ∀ k, A k ≃ A (k + 1)) :
    ∃ s : ∀ k, A k, ∀ k, s (k + 1) = E k (s k) := by
  have h (k : ℤ) : k - 1 + 1 = k := sub_add_cancel k 1
  let s (k : ℤ) : A k := Int.inductionOn' k 0 a (fun k _ x ↦ E k x)
    fun k _ x ↦ (E (k - 1)).symm (cast (congrArg A (h k).symm) x)
  refine ⟨s, fun k ↦ ?_⟩
  rcases le_or_gt 0 k with hk | hk
  · exact Int.inductionOn'_add_one hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = j - 1 := ⟨k + 1, by lia⟩
    have hj : s (j - 1) = (E (j - 1)).symm (cast (congrArg A (h j).symm) (s j)) :=
      Int.inductionOn'_sub_one (by lia)
    rw [hj, Equiv.apply_symm_apply]
    exact eq_cast_iff_heq.mpr (by rw [h])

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
  have hT (k : ℤ) : translate e V k ≤ W :=
    (Set.subset_iUnion (fun k : ℤ ↦ ⇑(e ^ k) ⁻¹' (V : Set X)) k).trans hW.ge
  have hφT (k : ℤ) : translate e V (k + 1) ≤ (Opens.map φ).obj (translate e V k) :=
    (map_obj_translate he k).ge
  let T (k : ℤ) : F.obj (op (translate e V k)) ⟶ F.obj (op (translate e V (k + 1))) :=
    Φ.app (op (translate e V k)) ≫ F.map (homOfLE (hφT k)).op
  -- the equation on the translates is the recursion `s (k + 1) = T k (s k) - t`
  have hTi (k : ℤ) : IsIso (T k) := by
    have : IsIso (homOfLE (hφT k)) :=
      ⟨homOfLE (map_obj_translate he k).le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    infer_instance
  obtain ⟨s, hs⟩ := exists_forall_add_one_eq (A := fun k ↦ F.obj (op (translate e V k))) 0
    fun k ↦ (asIso (T k)).addCommGroupIsoToAddEquiv.toEquiv.trans
      (Equiv.subRight (F.map (homOfLE (hT (k + 1))).op t))
  have hdisj : Pairwise (Function.onFun Disjoint (translate e V)) := fun i j hij ↦ by
    have := (e.isWanderingOpen_iff_pairwise_disjoint_zpow.mp hV).2 (neg_injective.ne hij)
    rw [Function.onFun, ← Opens.coe_disjoint]
    simpa [Function.onFun, zpow_neg, ← Homeomorph.inv_def, Homeomorph.image_symm] using this
  have hWT : W ≤ iSup (translate e V) := fun x hx ↦ by
    simpa using hW.le hx
  have hF' : IsSheaf (F ⋙ CategoryTheory.forget AddCommGrpCat.{v}) :=
    GrothendieckTopology.HasSheafCompose.isSheaf F hF
  obtain ⟨r, hr⟩ := hF'.exists_isGluing_of_pairwise_disjoint hdisj s
  -- `r` glues the sections `s k`; over `φ⁻⁽ᵏ⁺¹⁾ V` the equation is the recursion for `s`
  let r' : F.obj (op W) := F.map (homOfLE hWT).op r
  have hr' (k : ℤ) : F.map (homOfLE (hT k)).op r' = s k := by
    rw [← hr k, ← ConcreteCategory.comp_apply, ← F.map_comp]
    rfl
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
      F.map (homOfLE (map_obj_le_map_obj_map_obj w U)).op (Φ.app _ s) - s = t} := by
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

variable {R : Type w} [Ring R] [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{v}]
  [(Opens.grothendieckTopology Z).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [(Opens.grothendieckTopology Z).HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  {F : X.Sheaf (ModuleCat.{v} R)} (Φ : F ⟶ (Sheaf.pushforward _ φ).obj F)

/-- **`Φ - 1` is an epimorphism on the quotient.** Let `q : X ⟶ Z` be the quotient by a
homeomorphism `φ` without non-wandering points, and let `F` be a sheaf of modules over a ring with
an isomorphism `Φ : F ≅ φ_* F`. Then the endomorphism `Φ - 1` of `q_* F` is an epimorphism of
sheaves. -/
theorem Sheaf.epi_pushforwardEnd_sub_id [IsIso φ] [IsIso Φ] (hφ : nonwanderingSet φ = ∅) :
    Epi (pushforwardEnd w Φ - 𝟙 _) := by
  let G := forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}
  have : IsIso Φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map Φ))
  let Ψ : F.obj ⋙ G ⟶ (Presheaf.pushforward _ φ).obj (F.obj ⋙ G) := Functor.whiskerRight Φ.hom G
  have : IsIso Ψ :=
    inferInstanceAs (IsIso (((Functor.whiskeringRight _ _ _).obj G).map Φ.hom))
  have : (sheafCompose (Opens.grothendieckTopology Z) G).Faithful := inferInstance
  have := (sheafCompose (Opens.grothendieckTopology Z) G).reflectsEpimorphisms_of_faithful
  refine (sheafCompose (Opens.grothendieckTopology Z) G).epi_of_epi_map ?_
  -- the sections and their restriction maps are the same before and after forgetting
  exact epi_of_isBasis (Presheaf.IsSheaf.isBasis_setOf_forall_exists_map_app_sub_eq hq
    (F := F.obj ⋙ G) ((sheafCompose _ G).obj F).property Ψ hφ) _ fun U hU t ↦
      let ⟨s, hs⟩ := hU t
      ⟨s, hs⟩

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
  epi_g := epi_pushforwardEnd_sub_id hq Φ hφ

end Epi

end TopCat
