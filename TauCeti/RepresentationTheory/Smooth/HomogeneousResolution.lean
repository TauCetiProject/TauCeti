/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.FullSubcategory
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Smooth.DiscreteComparison
public import TauCeti.RepresentationTheory.Smooth.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic

/-!
# The homogeneous resolution of a smooth representation

Let `G` be a compact topological group, `A` a discrete ring and `V` a smooth representation of `G`
over `A`. With the discrete topology on `V`, all terms of the homogeneous resolution
`V ⟶ C(G, V) ⟶ C(G, C(G, V)) ⟶ ⋯` of continuous cohomology are smooth and discrete. This file
gives this resolution in the category of smooth representations, and proves that it is exact.

## Main definitions

Under the hypotheses above:

* `TauCeti.SmoothRep.homogeneousResolutionFunctor A G`: the functor that sends `V` to the complex of
  smooth representations whose term in degree `n` is `C(G, -)` applied `n + 1` times to `V`.
* `TauCeti.SmoothRep.homogeneousResolutionι V`: the augmentation `V ⟶ C(G, V)` of this complex. It
  sends a vector `x` to the constant function with value `x`.

## Main results

Under the same hypotheses:

* `TauCeti.SmoothRep.homogeneousResolution_exact_zero` and
  `TauCeti.SmoothRep.homogeneousResolution_exactAt_succ`: the augmented complex is exact, and the
  augmentation is a monomorphism.
* `TauCeti.SmoothRep.homogeneousResolutionι_comp_map`: the augmentation is natural.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §2
  (the standard resolution).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace TauCeti.SmoothRep

variable {A : Type u} [Ring A] [TopologicalSpace A] [DiscreteTopology A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- `V` with the discrete topology, as a smooth discrete topological representation. -/
local notation "δ" V:max => Functor.obj (Equivalence.functor (equivSmoothDiscreteTopRep A G)) V

variable (A G) in
/-- **The homogeneous resolution of smooth representations** of a compact group, as a functor to
complexes of smooth representations. It is Mathlib's functor
`ContinuousCohomology.resolution'Functor`, restricted to smooth discrete topological
representations and transported along `equivSmoothDiscreteTopRep`. The term in degree `n` of the
complex of `V` is `C(G, -)` applied `n + 1` times to `V`. -/
-- Exposed, because `homogeneousResolutionFunctor_obj_d_apply` and the lemmas after it apply the
-- morphisms of this complex to elements of `TopRep.resolutionX V (n + 1)`, also in the files that
-- use them.
@[expose]
noncomputable def homogeneousResolutionFunctor :
    SmoothRep.{max v w} A G ⥤ CochainComplex (SmoothRep.{max v w} A G) ℕ :=
  (equivSmoothDiscreteTopRep A G).functor ⋙
    HomologicalComplex.liftFunctorObjectProperty _
      (smoothDiscreteι A G ⋙ ContinuousCohomology.resolution'Functor A G)
      (fun X n ↦ X.property.resolutionX (n + 1)) ⋙
    (equivSmoothDiscreteTopRep A G).inverse.mapHomologicalComplex (.up ℕ)

/-- The term in degree `n` of the homogeneous resolution of `V` is `C(G, -)` applied `n + 1` times
to `V`. The proof is `rfl`, because each functor in the definition acts on complexes term by
term. -/
theorem homogeneousResolutionFunctor_obj_X (V : SmoothRep.{max v w} A G) (n : ℕ) :
    ((homogeneousResolutionFunctor.{u, v, w} A G).obj V).X n =
      (equivSmoothDiscreteTopRep A G).inverse.obj
        ⟨TopRep.resolutionX (δ V).obj (n + 1), (δ V).property.resolutionX (n + 1)⟩ :=
  rfl

/-- The differential of the homogeneous resolution of `V` is `TopRep.d` on elements, under the
identification `homogeneousResolutionFunctor_obj_X`. -/
theorem homogeneousResolutionFunctor_obj_d_apply (V : SmoothRep.{max v w} A G) (n : ℕ)
    (x : (TopRep.resolutionX (δ V).obj (n + 1)).V) :
    (((homogeneousResolutionFunctor.{u, v, w} A G).obj V).d n (n + 1)).hom.hom x =
      (TopRep.d (δ V).obj (n + 1)).hom x := by
  have h : (TopRep.resolution' (δ V).obj).d n (n + 1) = TopRep.d (δ V).obj (n + 1) :=
    (CochainComplex.of_d ..).trans (TopRep.resolution'd_eq (δ V).obj n)
  -- the lift to smooth discrete objects and `equivSmoothDiscreteTopRep` keep the underlying map
  exact congrArg (fun f ↦ f.hom x) h

/-- On elements, the morphism of homogeneous resolutions induced by `f` is
`ContinuousCohomology.resolutionMap`, under the identification
`homogeneousResolutionFunctor_obj_X`. This holds by `rfl`, because each functor in the definition
keeps the underlying map of a morphism. -/
theorem homogeneousResolutionFunctor_map_f_apply {V W : SmoothRep.{max v w} A G} (f : V ⟶ W) (n : ℕ)
    (x : (TopRep.resolutionX (δ V).obj (n + 1)).V) :
    (((homogeneousResolutionFunctor.{u, v, w} A G).map f).f n).hom.hom x =
      (ContinuousCohomology.resolutionMap
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom (n + 1)).hom x :=
  (rfl)

/-- The augmentation `V ⟶ C(G, V)` of the homogeneous resolution. It sends a vector `x` to
the constant function `G → V` with value `x`. -/
noncomputable def homogeneousResolutionι (V : SmoothRep.{max v w} A G) :
    V ⟶ ((homogeneousResolutionFunctor.{u, v, w} A G).obj V).X 0 :=
  (equivSmoothDiscreteTopRep A G).unitIso.hom.app V ≫
    (equivSmoothDiscreteTopRep A G).inverse.map (X := δ V)
      (Y := ⟨TopRep.resolutionX (δ V).obj 1, (δ V).property.resolutionX 1⟩)
      (ObjectProperty.homMk (TopRep.d (δ V).obj 0))

/-- The augmentation is the differential `TopRep.d` in degree `0` on elements. For its values see
`homogeneousResolutionι_apply_apply`. This holds by `rfl`: the unit of `equivSmoothDiscreteTopRep`
is the identity on elements, and its inverse keeps the underlying map of a morphism. -/
theorem homogeneousResolutionι_apply (V : SmoothRep.{max v w} A G) (x : V.obj) :
    (homogeneousResolutionι.{u, v, w} V).hom.hom x = (TopRep.d (δ V).obj 0).hom x :=
  (rfl)

/-- The augmentation sends a vector `x` to the constant function with value `x`. -/
@[simp]
theorem homogeneousResolutionι_apply_apply (V : SmoothRep.{max v w} A G) (x : V.obj) (g : G) :
    DFunLike.coe (F := C(G, (δ V).obj.V)) ((homogeneousResolutionι.{u, v, w} V).hom.hom x) g =
      x := by
  have h (z : (δ V).obj.V) :
      DFunLike.coe (F := C(G, (δ V).obj.V)) ((TopRep.d (δ V).obj 0).hom z) g = z := by
    simp only [TopRep.d_zero, TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun,
      ContinuousMap.const_apply]
  exact (congrArg (fun F : C(G, (δ V).obj.V) ↦ F g) (homogeneousResolutionι_apply V x)).trans (h x)

/-- The augmentation of the homogeneous resolution is a monomorphism. -/
instance mono_homogeneousResolutionι (V : SmoothRep.{max v w} A G) :
    Mono (homogeneousResolutionι.{u, v, w} V) :=
  (mono_iff_injective _).2 fun x y h ↦
    (homogeneousResolutionι_apply_apply V x 1).symm.trans <|
      (congrArg (fun F : C(G, (δ V).obj.V) ↦ F 1) h).trans <|
        homogeneousResolutionι_apply_apply V y 1

/-- The augmentation followed by the first differential is zero. -/
@[reassoc (attr := simp)]
theorem homogeneousResolutionι_d (V : SmoothRep.{max v w} A G) :
    homogeneousResolutionι.{u, v, w} V ≫
      ((homogeneousResolutionFunctor.{u, v, w} A G).obj V).d 0 1 = 0 := by
  ext x
  have h : (TopRep.d (δ V).obj 1).hom ((TopRep.d (δ V).obj 0).hom x) = 0 :=
    congrArg (fun f ↦ f.hom x) (TopRep.d_comp_d (δ V).obj 0)
  have hι := congrArg (((homogeneousResolutionFunctor.{u, v, w} A G).obj V).d 0 1).hom.hom
    (homogeneousResolutionι_apply V x)
  exact hι.trans ((homogeneousResolutionFunctor_obj_d_apply V 0 _).trans h)

/-- The augmented homogeneous resolution is exact in degree zero. -/
theorem homogeneousResolution_exact_zero (V : SmoothRep.{max v w} A G) :
    (ShortComplex.mk (homogeneousResolutionι.{u, v, w} V)
      (((homogeneousResolutionFunctor.{u, v, w} A G).obj V).d 0 1)
      (homogeneousResolutionι_d V)).Exact := by
  rw [exact_iff_function_exact]
  refine fun x ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (TopRep.exact_hom_d (δ V).obj 0 x).1
      ((homogeneousResolutionFunctor_obj_d_apply V 0 x).symm.trans h)
    exact ⟨y, (homogeneousResolutionι_apply V y).trans hy⟩
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f ↦ f.hom.hom y) (homogeneousResolutionι_d V)

/-- The homogeneous resolution is exact in positive degrees. -/
theorem homogeneousResolution_exactAt_succ (V : SmoothRep.{max v w} A G) (j : ℕ) :
    ((homogeneousResolutionFunctor.{u, v, w} A G).obj V).ExactAt (j + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 1 + 1) (by simp) (by simp),
    exact_iff_function_exact]
  refine fun x ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (TopRep.exact_hom_d (δ V).obj (j + 1) x).1
      ((homogeneousResolutionFunctor_obj_d_apply V (j + 1) x).symm.trans h)
    exact ⟨y, (homogeneousResolutionFunctor_obj_d_apply V j y).trans hy⟩
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f ↦ f.hom.hom y)
      (((homogeneousResolutionFunctor.{u, v, w} A G).obj V).d_comp_d j (j + 1) (j + 1 + 1))

/-- The augmentation of the homogeneous resolution is natural. -/
@[reassoc]
theorem homogeneousResolutionι_comp_map {V W : SmoothRep.{max v w} A G} (f : V ⟶ W) :
    homogeneousResolutionι.{u, v, w} V ≫
        ((homogeneousResolutionFunctor.{u, v, w} A G).map f).f 0 =
      f ≫ homogeneousResolutionι.{u, v, w} W := by
  ext x
  let φ := ((equivSmoothDiscreteTopRep A G).functor.map f).hom
  have h₁ := congrArg (((homogeneousResolutionFunctor.{u, v, w} A G).map f).f 0).hom.hom
    (homogeneousResolutionι_apply V x)
  have h₂ := homogeneousResolutionFunctor_map_f_apply f 0 ((TopRep.d (δ V).obj 0).hom x)
  -- `resolutionMap φ 0` is `φ` by definition, and `φ` acts on elements as `f`
  have h₃ : (ContinuousCohomology.resolutionMap φ 1).hom ((TopRep.d (δ V).obj 0).hom x) =
      (TopRep.d (δ W).obj 0).hom (f.hom.hom x) :=
    (congrArg (fun h ↦ h.hom x) (ContinuousCohomology.resolutionMap_comp_d φ 0)).symm
  exact h₁.trans (h₂.trans (h₃.trans (homogeneousResolutionι_apply W (f.hom.hom x)).symm))

end TauCeti.SmoothRep
