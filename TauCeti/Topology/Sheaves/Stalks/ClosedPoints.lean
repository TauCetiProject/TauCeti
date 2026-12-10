/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Points
public import TauCeti.Topology.JacobsonSpace
public import TauCeti.Topology.Sheaves.Stalks

/-!
# Sheaves on Jacobson spaces are detected at closed points

On a Jacobson space every nonempty locally closed subset contains a closed point. Since a germ
property that holds at a point holds on a neighbourhood of it, stalkwise statements about
(pre)sheaves valued in a concrete category, whose forgetful functor preserves filtered colimits,
propagate from the closed points to all points. This file proves the closed-point versions of the
stalkwise criteria of Mathlib's `Mathlib.Topology.Sheaves.Stalks` and
`Mathlib.Topology.Sheaves.Abelian`.

For presheaves, on an open set `U` of a Jacobson space:

* `TopCat.Presheaf.germ_eq_of_closedPoints`: two sections over `U` with the same germs at the
  closed points of `U` have the same germs at every point of `U`;
* `TopCat.Presheaf.isZero_stalk_of_closedPoints`: if the stalks vanish at the closed points of
  `U`, they vanish at every point of `U`;
* `TopCat.Presheaf.stalkFunctor_map_injective_of_closedPoints`: if a morphism is injective on the
  stalks at the closed points of `U`, it is injective on the stalks at every point of `U`.

For sheaves:

* `Opens.isConservativeFamilyOfPoints_closedPoints`: the points of the site of open sets given by
  the closed points form a conservative family of points, in the sense of Mathlib's
  `CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints`;
* `TopCat.Presheaf.section_ext_closedPoints`: sections are determined by their germs at closed
  points;
* `TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective_closedPoints` and
  `TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso_closedPoints`: a morphism of sheaves is an
  isomorphism if and only if its stalk maps at the closed points are;
* `TopCat.Sheaf.isZero_iff_forall_isZero_stalk_closedPoints`: a sheaf vanishes if and only if its
  stalks at the closed points do;
* `TopCat.Sheaf.exact_iff_stalkFunctor_map_exact_closedPoints`: a short complex of sheaves valued
  in a concrete abelian category is exact if and only if it is exact on the stalks at the closed
  points;
* `TopCat.Sheaf.acyclic_iff_isZero_stalk_homology_closedPoints`: a complex of such sheaves is
  acyclic if and only if its cohomology sheaves vanish at the closed points.

The hypothesis that the space is Jacobson cannot be dropped. On the Sierpiński space with open
point `η` and closed point `s`, the extension by zero of a nonzero module from `{η}` is a nonzero
sheaf whose stalk at the only closed point `s` vanishes.

These criteria detect the vanishing of complexes of sheaves on Jacobson spaces such as
Zariski–Riemann spaces of valuation rings of a field, or the underlying spaces of proper perfectoid
spaces over `Spa(C, O_C)`, where only the closed points are accessible to a direct computation.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Proposition 25.4.
* [Stacks Project, Tag 005T](https://stacks.math.columbia.edu/tag/005T) for Jacobson spaces.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Opens

variable (X : Type u) [TopologicalSpace X] [JacobsonSpace X]

/-- On a Jacobson space, the points of the site of open sets given by the closed points form a
conservative family of points. -/
theorem isConservativeFamilyOfPoints_closedPoints :
    (ObjectProperty.ofObj fun x : closedPoints X ↦
      pointGrothendieckTopology x.val).IsConservativeFamilyOfPoints := by
  refine .mk' fun U S hS ↦ ?_
  -- the points lying in some member of `S` form an open set containing the closed points of `U`
  let L : Set X := {y | ∃ (V : Opens X) (f : V ⟶ U), S f ∧ y ∈ V}
  have hL : IsOpen L := isOpen_iff_forall_mem_open.2 fun y ⟨V, f, hf, hyV⟩ ↦
    ⟨V, fun z hz ↦ ⟨V, f, hf, hz⟩, V.isOpen, hyV⟩
  refine (U.isOpen.isLocallyClosed.subset_iff_inter_closedPoints_subset hL).2
    fun y ⟨hyU, hyc⟩ ↦ ?_
  obtain ⟨V, f, hf, ⟨⟨hyV⟩⟩, _⟩ := hS ⟨_, ⟨⟨y, hyc⟩⟩⟩ ⟨⟨hyU⟩⟩
  exact ⟨V, f, hf, hyV⟩

end Opens

namespace TopCat.Presheaf

variable {C : Type*} [Category.{u} C] [HasColimits C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [instCC : ConcreteCategory.{u} C FC]
  [PreservesFilteredColimits (forget C)] {X : TopCat.{u}} [JacobsonSpace X]

section Presheaf

/-- On a Jacobson space, two sections over `U` whose germs agree at the closed points of `U` have
the same germ at every point of `U`. -/
theorem germ_eq_of_closedPoints (P : X.Presheaf C) {U : Opens X} {s t : ToType (P.obj (op U))}
    (h : ∀ (y : X) (hy : y ∈ U), y ∈ closedPoints X → P.germ U y hy s = P.germ U y hy t)
    {x : X} (hx : x ∈ U) : P.germ U x hx s = P.germ U x hx t := by
  obtain ⟨_, hst⟩ := ((U.isOpen.isLocallyClosed.subset_iff_inter_closedPoints_subset
    (P.isOpen_setOf_germ_eq s t)).2 fun y ⟨hyU, hyc⟩ ↦ ⟨hyU, h y hyU hyc⟩) hx
  exact hst

/-- On a Jacobson space, if the stalks of a presheaf vanish at the closed points of an open set
`U`, they vanish at every point of `U`. -/
theorem isZero_stalk_of_closedPoints [HasZeroMorphisms C]
    [PreservesLimit (Functor.empty.{0} C) (forget C)] (P : X.Presheaf C) {U : Opens X}
    (h : ∀ y ∈ U, y ∈ closedPoints X → IsZero (P.stalk y)) {x : X} (hx : x ∈ U) :
    IsZero (P.stalk x) := by
  simp_rw [ConcreteCategory.isZero_iff_subsingleton] at h ⊢
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨V, hVU, hxV, s, rfl⟩ := P.exists_le_germ_eq a hx
  obtain ⟨W, hWV, hxW, t, rfl⟩ := P.exists_le_germ_eq b hxV
  rw [← P.germ_res_apply (homOfLE hWV) x hxW s]
  exact P.germ_eq_of_closedPoints
    (fun y hy hyc ↦ (h y (hVU (hWV hy)) hyc).elim _ _) hxW

/-- On a Jacobson space, if a morphism of presheaves is injective on the stalks at the closed
points of an open set `U`, it is injective on the stalks at every point of `U`. -/
theorem stalkFunctor_map_injective_of_closedPoints {F G : X.Presheaf C} (f : F ⟶ G)
    {U : Opens X}
    (h : ∀ y ∈ U, y ∈ closedPoints X → Function.Injective ((stalkFunctor C y).map f))
    {x : X} (hx : x ∈ U) : Function.Injective ((stalkFunctor C x).map f) := by
  intro a b hab
  obtain ⟨V, hVU, hxV, s, rfl⟩ := F.exists_le_germ_eq a hx
  obtain ⟨W, hWV, hxW, t, rfl⟩ := F.exists_le_germ_eq b hxV
  rw [← F.germ_res_apply (homOfLE hWV) x hxW s] at hab ⊢
  rw [stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply] at hab
  -- the images of the two sections agree on a neighbourhood `W'` of `x` inside `W`
  obtain ⟨W', hxW', iW', iW'', e⟩ := G.germ_eq x hxW hxW _ _ hab
  rw [Subsingleton.elim iW'' iW'] at e
  simp only [← NatTrans.naturality_apply] at e
  rw [← F.germ_res_apply iW' x hxW', ← F.germ_res_apply iW' x hxW' t]
  -- so the restrictions of the two sections to `W'` have equal germs at the closed points of `W'`
  refine F.germ_eq_of_closedPoints (fun y hy hyc ↦ h y (hVU (hWV (iW'.le hy))) hyc ?_) hxW'
  rw [stalkFunctor_map_germ_apply, stalkFunctor_map_germ_apply, e]

end Presheaf

section Sheaf

variable [HasLimits C] [PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms]

/-- **Sections of a sheaf on a Jacobson space are determined by their germs at closed points.** -/
theorem section_ext_closedPoints (F : Sheaf C X) (U : Opens X) (s t : ToType (F.obj.obj (op U)))
    (h : ∀ (x : X) (hx : x ∈ U), x ∈ closedPoints X →
      F.presheaf.germ U x hx s = F.presheaf.germ U x hx t) :
    s = t :=
  section_ext F U s t fun _ hx ↦ F.presheaf.germ_eq_of_closedPoints h hx

/-- On a Jacobson space, a morphism from a sheaf which is injective on the stalks at the closed
points of `U` is injective on sections over `U`. -/
theorem app_injective_of_stalkFunctor_map_injective_closedPoints {F : Sheaf C X}
    {G : Presheaf C X} (f : F.obj ⟶ G) (U : Opens X)
    (h : ∀ x ∈ U, x ∈ closedPoints X → Function.Injective ((stalkFunctor C x).map f)) :
    Function.Injective (f.app (op U)) :=
  app_injective_of_stalkFunctor_map_injective f U fun _ hx ↦
    stalkFunctor_map_injective_of_closedPoints f h hx

/-- On a Jacobson space, a morphism of sheaves which is bijective on the stalks at the closed
points of `U` is surjective on sections over `U`. -/
theorem app_surjective_of_stalkFunctor_map_bijective_closedPoints {F G : Sheaf C X} (f : F ⟶ G)
    (U : Opens X)
    (h : ∀ x ∈ U, x ∈ closedPoints X → Function.Bijective ((stalkFunctor C x).map f.hom)) :
    Function.Surjective (f.hom.app (op U)) := by
  refine app_surjective_of_injective_of_locally_surjective f U
    (fun _ hx ↦ stalkFunctor_map_injective_of_closedPoints f.hom (fun y hy hyc ↦ (h y hy hyc).1)
      hx) fun t x hx ↦ ?_
  -- the points near which `t` lifts along `f` form an open set
  let L : Set X := {y | ∃ (V : Opens X) (_ : y ∈ V) (iVU : V ⟶ U) (s : ToType (F.obj.obj (op V))),
    f.hom.app (op V) s = G.obj.map iVU.op t}
  have hL : IsOpen L := isOpen_iff_forall_mem_open.2 fun y ⟨V, hyV, iVU, s, e⟩ ↦
    ⟨V, fun z hz ↦ ⟨V, hz, iVU, s, e⟩, V.isOpen, hyV⟩
  refine (U.isOpen.isLocallyClosed.subset_iff_inter_closedPoints_subset hL).2
    (fun y ⟨hyU, hyc⟩ ↦ ?_) hx
  -- at a closed point `y`, the germ of `t` is the stalk image of the germ of a section `s₁`
  obtain ⟨s₀, hs₀⟩ := (h y hyU hyc).2 (G.presheaf.germ U y hyU t)
  obtain ⟨V₁, hyV₁, s₁, rfl⟩ := F.presheaf.exists_germ_eq s₀
  rw [stalkFunctor_map_germ_apply V₁ y hyV₁ f.hom s₁] at hs₀
  -- so `f s₁` and `t` agree near `y`
  obtain ⟨V₂, hyV₂, iV₂V₁, iV₂U, heq⟩ := G.presheaf.germ_eq y hyV₁ hyU _ _ hs₀
  refine ⟨V₂, hyV₂, iV₂U, F.obj.map iV₂V₁.op s₁, ?_⟩
  rw [← ConcreteCategory.comp_apply, f.hom.naturality, ConcreteCategory.comp_apply, heq]

/-- On a Jacobson space, a morphism of sheaves which is bijective on the stalks at the closed
points of `U` is bijective on sections over `U`. -/
theorem app_bijective_of_stalkFunctor_map_bijective_closedPoints {F G : Sheaf C X} (f : F ⟶ G)
    (U : Opens X)
    (h : ∀ x ∈ U, x ∈ closedPoints X → Function.Bijective ((stalkFunctor C x).map f.hom)) :
    Function.Bijective (f.hom.app (op U)) :=
  ⟨app_injective_of_stalkFunctor_map_injective_closedPoints f.hom U fun x hx hxc ↦
      (h x hx hxc).1,
    app_surjective_of_stalkFunctor_map_bijective_closedPoints f U h⟩

include instCC in
/-- **A morphism of sheaves on a Jacobson space is an isomorphism if and only if its stalk maps at
the closed points are.** -/
theorem isIso_iff_stalkFunctor_map_iso_closedPoints {F G : Sheaf C X} (f : F ⟶ G) :
    IsIso f ↔ ∀ x ∈ closedPoints X, IsIso ((stalkFunctor C x).map f.hom) := by
  refine ⟨fun hf x _ ↦ (isIso_iff_stalkFunctor_map_iso f).1 hf x, fun h ↦ ?_⟩
  -- it suffices that every component of the underlying morphism of presheaves is bijective
  suffices IsIso ((Sheaf.forget C X).map f) from isIso_of_fully_faithful (Sheaf.forget C X) f
  refine @NatIso.isIso_of_isIso_app _ _ _ _ F.obj G.obj f.hom fun U ↦ ?_
  suffices IsIso ((forget C).map (f.hom.app U)) from isIso_of_reflects_iso _ (forget C)
  rw [isIso_iff_bijective]
  refine app_bijective_of_stalkFunctor_map_bijective_closedPoints f U.unop fun x _ hxc ↦ ?_
  have := h x hxc
  exact (bijective_iff_isIso_ofHom _).mpr (Functor.map_isIso (forget C) _)

end Sheaf

end TopCat.Presheaf

namespace TopCat.Sheaf

open Presheaf

variable {C : Type*} [Category.{u} C] [HasColimits C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [instCC : ConcreteCategory.{u} C FC]
  [PreservesFilteredColimits (CategoryTheory.forget C)] {X : TopCat.{u}} [JacobsonSpace X]

/-- **A sheaf on a Jacobson space vanishes if and only if its stalks at the closed points do.**
The coefficient category is a concrete category with zero morphisms whose forgetful functor
preserves limits and filtered colimits. -/
theorem isZero_iff_forall_isZero_stalk_closedPoints [HasZeroMorphisms C]
    [PreservesLimits (CategoryTheory.forget C)] (Q : Sheaf C X) :
    IsZero Q ↔ ∀ x ∈ closedPoints X, IsZero (Q.presheaf.stalk x) := by
  rw [isZero_iff_forall_isZero_stalk]
  exact ⟨fun h x _ ↦ h x, fun h x ↦
    Q.presheaf.isZero_stalk_of_closedPoints (U := ⊤) (fun y _ hyc ↦ h y hyc) (Set.mem_univ x)⟩

variable [HasLimits C] [PreservesLimits (CategoryTheory.forget C)] [Abelian C]

include instCC in
/-- **Exactness of a short complex of sheaves on a Jacobson space can be checked on the stalks at
the closed points.** The sheaves are valued in a concrete abelian category whose forgetful functor
preserves limits and filtered colimits. -/
theorem exact_iff_stalkFunctor_map_exact_closedPoints (S : ShortComplex (Sheaf C X)) :
    S.Exact ↔ ∀ x ∈ closedPoints X, (S.map (forget C X ⋙ stalkFunctor C x)).Exact := by
  refine ⟨fun h x _ ↦ (exact_iff_stalkFunctor_map_exact S).1 h x, fun h ↦ ?_⟩
  simp_rw [ShortComplex.exact_iff_isZero_homology] at h
  rw [ShortComplex.exact_iff_isZero_homology, isZero_iff_forall_isZero_stalk_closedPoints]
  exact fun x hx ↦ (h x hx).of_iso
    (ShortComplex.mapHomologyIso S (forget C X ⋙ stalkFunctor C x)).symm

include instCC in
/-- A complex of sheaves on a Jacobson space is exact in degree `i` if and only if its `i`-th
homology sheaf vanishes at the closed points. -/
theorem exactAt_iff_isZero_stalk_homology_closedPoints {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (Sheaf C X) c) (i : ι) :
    K.ExactAt i ↔ ∀ x ∈ closedPoints X, IsZero ((K.homology i).presheaf.stalk x) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, isZero_iff_forall_isZero_stalk_closedPoints]

include instCC in
/-- **A complex of sheaves on a Jacobson space is acyclic if and only if its homology sheaves
vanish at the closed points.** -/
theorem acyclic_iff_isZero_stalk_homology_closedPoints {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (Sheaf C X) c) :
    K.Acyclic ↔ ∀ i, ∀ x ∈ closedPoints X, IsZero ((K.homology i).presheaf.stalk x) :=
  forall_congr' fun i ↦ exactAt_iff_isZero_stalk_homology_closedPoints K i

end TopCat.Sheaf
