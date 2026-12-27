/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Topology.Sheaves.Stalks
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
import TauCeti.Topology.Sheaves.Stalks.Support

/-!
# Exactness of presheaves on stalks and sheaves on a basis

A short complex of presheaves of abelian groups is exact on the stalk at a point if
every section over a neighbourhood of that point killed by the second map lifts along the
first map after restricting to a smaller neighbourhood
(`CategoryTheory.ShortComplex.stalkFunctor_map_exact_of_locally_exact`).

A sequence `F₁ ⟶ F₂ ⟶ F₃` of sheaves of abelian groups on a topological space is exact as soon as
the sequences of sections `F₁(V) ⟶ F₂(V) ⟶ F₃(V)` are exact for the members `V` of a basis of the
topology (`TopCat.Sheaf.exact_of_isBasis`). Exactness of sheaves is exactness on stalks
(`TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`), and every stalk is a filtered colimit of
sections over basic open neighbourhoods. The converse fails in general: exactness of sheaves only
says that a section of `F₂` killed by `F₂ ⟶ F₃` comes from `F₁` locally. It does hold when
`F₁ ⟶ F₂` is a monomorphism: then the sections of `F₁` over every open are exactly the sections of
`F₂` killed by `F₂ ⟶ F₃` (`TopCat.Sheaf.range_app_eq_ker_app`), and a map `F ⟶ F₂` is killed by
`F₂ ⟶ F₃` exactly when its sections over every open are sections of `F₁`
(`TopCat.Sheaf.comp_eq_zero_iff_range_le`).

This is how a sheaf defined as the homology of a complex of sheaves is shown to vanish, for
instance a higher direct image computed from an injective resolution: it suffices that the
complexes of sections are exact over a basis, where they compute sheaf cohomology.

For short complexes of presheaves of `k`-modules, if every section over a neighbourhood of `x`
killed by the second map lifts along the first map after restriction to a smaller neighbourhood,
then the stalk complex at `x` is exact
(`CategoryTheory.ShortComplex.stalkFunctor_map_exact_of_locally_exact_moduleCat`). For
presheaves valued in a concrete abelian category with limits and colimits, if the forgetful functor
preserves limits and filtered colimits and sheafification exists, exactness after sheafification is
equivalent to exactness on every stalk
(`CategoryTheory.ShortComplex.presheafToSheaf_map_exact_iff_stalkFunctor_map_exact`).

In the other direction, an epimorphism of sheaves is only locally surjective on sections: a section
of the target over an open `Y` lifts near every point, on a member of any set of opens which
contains a basis of the topology of `Y` (`TopCat.Sheaf.exists_mem_lift_of_epi`). This holds for
sheaves valued in any concrete category satisfying the hypotheses of Mathlib's
`CategoryTheory.Sheaf.isLocallySurjective_iff_epi'`, such as sets, abelian groups or modules.
Conversely, a map of such sheaves which is surjective on the sections over the members of a basis
is an epimorphism (`TopCat.Sheaf.epi_of_isBasis`).

For sheaves valued in a preadditive category with colimits, the stalk at `x` of the cokernel of a
map is zero exactly when the map is an epimorphism on the stalks at `x`
(`TopCat.Sheaf.isZero_stalk_cokernel_iff_epi`).

For sheaves of modules, a map `F ⟶ G` which is injective over every open, with image the kernel
of `G ⟶ H` over every open, is a kernel of `G ⟶ H` (`TopCat.Sheaf.isLimitKernelForkOfApp`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise II.1.2.
* The local lifting criterion is adapted from
  [Paul-Lez/HodgeConjecture, StalkExact.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/Topology/Sheaves/StalkExact.lean).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u u' v' w

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category.{u} C] [Abelian C] [HasColimits C]
  {X : TopCat.{u}} [HasSheafify (Opens.grothendieckTopology X) C]

/-- Sheafification does not change the stalk complex of a short complex of presheaves. -/
noncomputable def stalkSheafificationIso (S : ShortComplex (X.Presheaf C)) (x : X) :
    S.map (TopCat.Presheaf.stalkFunctor C x) ≅
      (S.map (presheafToSheaf (Opens.grothendieckTopology X) C)).map
        (TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x) := by
  let stalk := TopCat.Presheaf.stalkFunctor C x
  let T := (S.map (presheafToSheaf (Opens.grothendieckTopology X) C)).map
    (TopCat.Sheaf.forget C X ⋙ stalk)
  let η : S.map stalk ⟶ T := (stalk.mapShortComplex).map
    (S.mapNatTrans (sheafificationAdjunction (Opens.grothendieckTopology X) C).unit)
  -- Each component of η is the stalk map of the sheafification unit toSheafify.
  let : IsIso η.τ₁ := TopCat.Presheaf.isIso_stalkFunctor_map_toSheafify _ _
  let : IsIso η.τ₂ := TopCat.Presheaf.isIso_stalkFunctor_map_toSheafify _ _
  let : IsIso η.τ₃ := TopCat.Presheaf.isIso_stalkFunctor_map_toSheafify _ _
  let : IsIso η := ShortComplex.isIso_of_isIso η
  exact asIso η

/-- The first comparison component is the stalk map of the sheafification unit. -/
@[simp]
lemma stalkSheafificationIso_hom_τ₁ (S : ShortComplex (X.Presheaf C)) (x : X) :
    (S.stalkSheafificationIso x).hom.τ₁ =
      (TopCat.Presheaf.stalkFunctor C x).map (toSheafify (Opens.grothendieckTopology X) S.X₁) := by
  rfl

/-- The second comparison component is the stalk map of the sheafification unit. -/
@[simp]
lemma stalkSheafificationIso_hom_τ₂ (S : ShortComplex (X.Presheaf C)) (x : X) :
    (S.stalkSheafificationIso x).hom.τ₂ =
      (TopCat.Presheaf.stalkFunctor C x).map (toSheafify (Opens.grothendieckTopology X) S.X₂) := by
  rfl

/-- The third comparison component is the stalk map of the sheafification unit. -/
@[simp]
lemma stalkSheafificationIso_hom_τ₃ (S : ShortComplex (X.Presheaf C)) (x : X) :
    (S.stalkSheafificationIso x).hom.τ₃ =
      (TopCat.Presheaf.stalkFunctor C x).map (toSheafify (Opens.grothendieckTopology X) S.X₃) := by
  rfl

end CategoryTheory.ShortComplex


namespace CategoryTheory.ShortComplex

open TopCat.Presheaf

/-- For a short complex of presheaves of abelian groups, exactness on the stalk at `x` follows
if every section killed by the second map over a neighbourhood of `x` lifts along the first
map after restricting to a smaller neighbourhood of `x`. -/
theorem stalkFunctor_map_exact_of_locally_exact {X : TopCat.{u}}
    (S : ShortComplex (X.Presheaf AddCommGrpCat.{u})) (x : X)
    (hlocal : ∀ (U : Opens X), x ∈ U →
      ∀ s : S.X₂.obj (Opposite.op U), S.g.app (Opposite.op U) s = 0 →
        ∃ (V : Opens X), x ∈ V ∧ ∃ (i : V ⟶ U) (t : S.X₁.obj (Opposite.op V)),
          S.f.app (Opposite.op V) t = S.X₂.map i.op s) :
    (S.map (stalkFunctor AddCommGrpCat.{u} x)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_f, ShortComplex.map_g,
    stalkFunctor_obj]
  intro z hz
  obtain ⟨U, hxU, s, rfl⟩ := S.X₂.exists_germ_eq z
  rw [stalkFunctor_map_germ_apply] at hz
  obtain ⟨W, iWU, hxW, hW⟩ :=
    (germ_eq_zero_iff (F := S.X₃) (S.g.app (Opposite.op U) s) hxU).mp hz
  have hWs : S.g.app (Opposite.op W) (S.X₂.map iWU.op s) = 0 := by
    exact (S.g.naturality_apply iWU.op s).trans hW
  obtain ⟨V, hxV, iVW, t, ht⟩ := hlocal W hxW (S.X₂.map iWU.op s) hWs
  refine ⟨S.X₁.germ V x hxV t, ?_⟩
  rw [stalkFunctor_map_germ_apply, ht, S.X₂.germ_res_apply iVW x hxV,
    S.X₂.germ_res_apply iWU x hxW]

end CategoryTheory.ShortComplex

namespace TopCat.Sheaf

/-- For a map `φ` of sheaves valued in a preadditive category with colimits, the stalk at `x` of the
cokernel of `φ` is zero if and only if `φ` induces an epimorphism on the stalks at `x`. -/
theorem isZero_stalk_cokernel_iff_epi {C : Type u'} [Category.{u} C] [Preadditive C]
    [HasColimits C] {X : TopCat.{u}} {F G : TopCat.Sheaf C X} (φ : F ⟶ G) [HasCokernel φ] (x : X) :
    IsZero ((cokernel φ).presheaf.stalk x) ↔
      Epi ((TopCat.Presheaf.stalkFunctor C x).map φ.hom) :=
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  let Φ := TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x
  -- taking the stalk is left adjoint to the skyscraper sheaf
  have : Φ.IsLeftAdjoint := by classical exact (stalkSkyscraperSheafAdjunction x).isLeftAdjoint
  have : Φ.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint Φ
  (PreservesCokernel.iso Φ φ).isZero_iff.trans (Preadditive.epi_iff_isZero_cokernel (Φ.map φ)).symm

section Abelian

variable {X : TopCat.{u}}
  {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  {B : Set (Opens X)}

/-- A sequence of sheaves of abelian groups is exact when the sequences of its sections over the
members of a basis of the topology are exact: every section of `F₂` over a basic open killed by
`F₂ ⟶ F₃` comes from a section of `F₁`. -/
theorem exact_of_isBasis (hB : Opens.IsBasis B)
    (h : ∀ V ∈ B, ∀ s : S.X₂.obj.obj (op V), S.g.hom.app (op V) s = 0 →
      ∃ t : S.X₁.obj.obj (op V), S.f.hom.app (op V) t = s) :
    S.Exact := by
  refine (exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u}) (X := X) S).2 fun x ↦ ?_
  rw [ShortComplex.map_comp]
  apply ShortComplex.stalkFunctor_map_exact_of_locally_exact
  intro U hxU s hs
  simp only [ShortComplex.map_X₂, TopCat.Sheaf.forget, sheafToPresheaf, ObjectProperty.ι_obj] at s
  -- The differential application still has the mapped presheaf objects as dependent types;
  -- its projection lemma does not match under the transparency used by rewriting.
  change S.g.hom.app (op U) s = 0 at hs
  obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.1 hB) hxU
  obtain ⟨t, ht⟩ := h V hV (S.X₂.obj.map (homOfLE hVU).op s) <| by
    rw [S.g.hom.naturality_apply, hs, map_zero]
  exact ⟨V, hxV, homOfLE hVU, t, ht⟩

/-- In an exact sequence `F₁ ⟶ F₂ ⟶ F₃` of sheaves of abelian groups whose first map is a
monomorphism, the sections of `F₁` are the sections of `F₂` killed by `F₂ ⟶ F₃`: over every open
`U`, the image of `F₁(U) → F₂(U)` is the kernel of `F₂(U) → F₃(U)`. -/
theorem range_app_eq_ker_app (hS : S.Exact) [Mono S.f] (U : Opens X) :
    (S.f.hom.app (op U)).hom.range = (S.g.hom.app (op U)).hom.ker := by
  ext s
  refine ⟨?_, fun hs ↦ Sheaf.sections_exact_of_left_exact hS inferInstance s hs⟩
  rintro ⟨t, rfl⟩
  rw [AddMonoidHom.mem_ker, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, S.zero]
  -- the zero morphism of sheaves has the zero map of abelian groups as its components
  rfl

/-- In an exact sequence `F₁ ⟶ F₂ ⟶ F₃` of sheaves of abelian groups whose first map is a
monomorphism, a map `F ⟶ F₂` is killed by `F₂ ⟶ F₃` exactly when, over every open, its sections
are sections of `F₁`. This is the sectionwise way to lift a map through `F₁`, the kernel of
`F₂ ⟶ F₃`. -/
theorem comp_eq_zero_iff_range_le (hS : S.Exact) [Mono S.f]
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (f : F ⟶ S.X₂) :
    f ≫ S.g = 0 ↔
      ∀ U : Opens X, (f.hom.app (op U)).hom.range ≤ (S.f.hom.app (op U)).hom.range := by
  simp_rw [range_app_eq_ker_app hS]
  refine ⟨fun h U _ ⟨x, hx⟩ ↦ hx ▸ congr(($h).hom.app (op U) x), fun h ↦ ?_⟩
  ext ⟨U⟩ x
  exact h U ⟨x, rfl⟩

end Abelian

section ConcreteCategory

variable {X : TopCat.{u}} {B : Set (Opens X)}
  {A : Type u'} [Category.{v'} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory.{w} A FA]
  [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective A]
  [HasSheafify (Opens.grothendieckTopology X) A]
  [(Opens.grothendieckTopology X).HasSheafCompose (CategoryTheory.forget A)]
  [Balanced (CategoryTheory.Sheaf (Opens.grothendieckTopology X) A)]

/-- Let `B` be a set of opens containing a basis of the topology of an open `Y`. Along an
epimorphism of sheaves `π : F ⟶ G` valued in a concrete category `A` satisfying the hypotheses of
`CategoryTheory.Sheaf.isLocallySurjective_iff_epi'` (for instance sets, abelian groups or modules),
a section of `G` over `Y` lifts, near every point of `Y`, on a member of `B` contained in `Y`. -/
theorem exists_mem_lift_of_epi {Y : Opens X}
    (hbasis : ∀ V : Opens X, V ≤ Y → ∀ x ∈ V, ∃ W ∈ B, x ∈ W ∧ W ≤ V)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) A} (π : F ⟶ G) [Epi π]
    (s : ToType (G.obj.obj (op Y))) (x : X) (hx : x ∈ Y) :
    ∃ V ∈ B, x ∈ V ∧ ∃ h : V ≤ Y, ∃ t : ToType (F.obj.obj (op V)),
      π.hom.app (op V) t = G.obj.map (homOfLE h).op s := by
  have : CategoryTheory.Sheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ π).2 inferInstance
  obtain ⟨V, f, ⟨t, ht⟩, hxV⟩ :=
    CategoryTheory.Presheaf.imageSieve_mem (Opens.grothendieckTopology X) π.hom s x hx
  obtain ⟨W, hW, hxW, hWV⟩ := hbasis V f.le x hxV
  refine ⟨W, hW, hxW, hWV.trans f.le, F.obj.map (homOfLE hWV).op t, ?_⟩
  rw [← ConcreteCategory.comp_apply, π.hom.naturality, ConcreteCategory.comp_apply, ht,
    ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
  rfl

/-- Conversely to `TopCat.Sheaf.exists_mem_lift_of_epi`, a map `π : F ⟶ G` of sheaves valued in a
concrete category `A` as above (for instance sets, abelian groups or modules) is an epimorphism as
soon as it is surjective on the sections over the members of a basis `B` of the topology. -/
theorem epi_of_isBasis (hB : Opens.IsBasis B)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) A} (π : F ⟶ G)
    (h : ∀ V ∈ B, Function.Surjective (π.hom.app (op V))) : Epi π := by
  have : CategoryTheory.Sheaf.IsLocallySurjective π := ⟨fun {U} s x hx ↦ by
    obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.1 hB) hx
    obtain ⟨t, ht⟩ := h V hV (G.obj.map (homOfLE hVU).op s)
    exact ⟨V, homOfLE hVU, ⟨t, ht⟩, hxV⟩⟩
  exact (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ π).1 this

end ConcreteCategory

section Modules

variable {X : TopCat.{u}} {R : Type v'} [Ring R] {F G H : TopCat.Sheaf (ModuleCat.{w} R) X}

/-- A map `f : F ⟶ G` of sheaves of modules with `f ≫ g = 0` is a kernel of `g : G ⟶ H` as soon
as, over every open `U`, the map `F(U) → G(U)` is injective with image the kernel of
`G(U) → H(U)`. Limits of sheaves are computed sectionwise, where this is
`ModuleCat.isLimitKernelFork`. -/
noncomputable def isLimitKernelForkOfApp (f : F ⟶ G) (g : G ⟶ H) (w : f ≫ g = 0)
    (hex : ∀ U : Opens X, Function.Exact (f.hom.app (op U)) (g.hom.app (op U)))
    (hinj : ∀ U : Opens X, Function.Injective (f.hom.app (op U))) :
    IsLimit (KernelFork.ofι f w) := by
  let T := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{w} R)
  apply isLimitOfReflects T
  apply evaluationJointlyReflectsLimits
  intro U
  -- Select the functor-category zero instance explicitly across the presheaf wrapper.
  letI := Functor.preservesZeroMorphisms_evaluation_obj (C := ModuleCat.{w} R) U
  have : (T ⋙ (evaluation _ (ModuleCat.{w} R)).obj U).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_comp T _
  exact (KernelFork.isLimitMapConeEquiv (KernelFork.ofι f w) (T ⋙ (evaluation _ _).obj U)).symm <|
    ModuleCat.isLimitKernelFork _ _ (hex U.unop) (hinj U.unop)

end Modules

end TopCat.Sheaf


namespace CategoryTheory.ShortComplex

/-- For a short complex of presheaves of `k`-modules, if every section killed by the second map
over a neighbourhood of `x` lifts along the first map after restriction to a smaller neighbourhood,
then the stalk complex at `x` is exact. -/
theorem stalkFunctor_map_exact_of_locally_exact_moduleCat
    {X : TopCat.{u}} {k : Type*} [Ring k]
    (S : ShortComplex (X.Presheaf (ModuleCat.{u} k))) (x : X)
    (hlocal : ∀ (U : Opens X), x ∈ U →
      ∀ s : S.X₂.obj (Opposite.op U), S.g.app (Opposite.op U) s = 0 →
        ∃ (V : Opens X), x ∈ V ∧ ∃ (i : V ⟶ U) (t : S.X₁.obj (Opposite.op V)),
          S.f.app (Opposite.op V) t = S.X₂.map i.op s) :
    (S.map (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x)).Exact := by
  let G := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let F := (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj G
  have h : ((S.map F).map (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).Exact := by
    apply ShortComplex.stalkFunctor_map_exact_of_locally_exact
    intro U hxU φ hφ
    -- Forgetting scalars preserves the underlying sections and restriction functions.
    exact hlocal U hxU φ hφ
  let e : TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x ⋙ G ≅
      F ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
    Functor.isoWhiskerLeft ((Functor.whiskeringLeft _ _ _).obj (OpenNhds.inclusion x).op)
      (preservesColimitNatIso G)
  apply ((S.map (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x)).exact_map_iff_of_faithful G).1
  exact ShortComplex.exact_of_iso (S.mapNatIso e).symm h


/-- Exactness after sheafification is equivalent to stalkwise exactness. -/
theorem presheafToSheaf_map_exact_iff_stalkFunctor_map_exact
    {C : Type*} [Category.{u} C] [HasColimits C] [HasLimits C]
    {FC : C → C → Type*} {CC : C → Type u}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesFilteredColimits (CategoryTheory.forget C)]
    [PreservesLimits (CategoryTheory.forget C)] [Abelian C]
    {X : TopCat.{u}} [HasSheafify (Opens.grothendieckTopology X) C]
    (S : ShortComplex (X.Presheaf C)) :
    (S.map (presheafToSheaf (Opens.grothendieckTopology X) C)).Exact ↔
      ∀ x : X, (S.map (TopCat.Presheaf.stalkFunctor C x)).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  constructor
  · intro h x
    exact ShortComplex.exact_of_iso (S.stalkSheafificationIso x).symm (h x)
  · intro h x
    exact ShortComplex.exact_of_iso (S.stalkSheafificationIso x) (h x)

end CategoryTheory.ShortComplex
