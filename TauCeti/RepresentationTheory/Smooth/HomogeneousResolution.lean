/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

* `TauCeti.SmoothRep.homogeneousResolution V`: the complex of smooth representations whose term in
  degree `n` is `C(G, -)` applied `n + 1` times to `V`.
* `TauCeti.SmoothRep.homogeneousResolutionι V`: its augmentation `V ⟶ C(G, V)`.
* `TauCeti.SmoothRep.homogeneousResolutionMap f`: the morphism of complexes induced by `f : V ⟶ W`.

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

/-- **The homogeneous resolution of a smooth representation** `V` of a compact group, in smooth
representations. Its term in degree `n` is the smooth representation underlying
`TopRep.resolutionX V (n + 1)`, that is `C(G, -)` applied `n + 1` times to `V`, and its differential
is `TopRep.d`. -/
-- Exposed, because `homogeneousResolution_d_apply` and the lemmas after it apply the morphisms of
-- this complex to elements of `TopRep.resolutionX V (n + 1)`, also in the files that use them.
@[expose]
noncomputable def homogeneousResolution (V : SmoothRep.{max v w} A G) :
    CochainComplex (SmoothRep.{max v w} A G) ℕ :=
  CochainComplex.of
    (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.obj
      ⟨TopRep.resolutionX (δ V).obj (n + 1), (δ V).property.resolutionX (n + 1)⟩)
    (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.map
      (ObjectProperty.homMk (TopRep.d (δ V).obj (n + 1))))
    fun n ↦ by
      rw [← Functor.map_comp]
      exact (congrArg (equivSmoothDiscreteTopRep A G).inverse.map (ObjectProperty.hom_ext _
        (TopRep.d_comp_d (δ V).obj (n + 1)))).trans (Functor.map_zero _ _ _)

/-- The term of `homogeneousResolution V` in degree `n` is `C(G, -)` applied `n + 1` times to `V`.
The proof is `rfl`, because `CochainComplex.of` takes its terms from the given family. -/
theorem homogeneousResolution_X (V : SmoothRep.{max v w} A G) (n : ℕ) :
    (homogeneousResolution.{u, v, w} V).X n = (equivSmoothDiscreteTopRep A G).inverse.obj
      ⟨TopRep.resolutionX (δ V).obj (n + 1), (δ V).property.resolutionX (n + 1)⟩ :=
  rfl

/-- The differential of `homogeneousResolution V` is `TopRep.d` on elements, under the
identification `homogeneousResolution_X`. -/
theorem homogeneousResolution_d_apply (V : SmoothRep.{max v w} A G) (n : ℕ)
    (x : (TopRep.resolutionX (δ V).obj (n + 1)).V) :
    ((homogeneousResolution.{u, v, w} V).d n (n + 1)).hom.hom x =
      (TopRep.d (δ V).obj (n + 1)).hom x := by
  have h := CochainComplex.of_d
    (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.obj
      ⟨TopRep.resolutionX (δ V).obj (n + 1), (δ V).property.resolutionX (n + 1)⟩)
    (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.map
      (ObjectProperty.homMk (TopRep.d (δ V).obj (n + 1)))) n
  exact congrArg (fun f : (homogeneousResolution.{u, v, w} V).X n ⟶
    (homogeneousResolution.{u, v, w} V).X (n + 1) ↦ f.hom.hom x) h

/-- The augmentation `V ⟶ C(G, V)` of the homogeneous resolution. It sends a vector to its orbit
map `TopRep.d V 0`. -/
noncomputable def homogeneousResolutionι (V : SmoothRep.{max v w} A G) :
    V ⟶ (homogeneousResolution.{u, v, w} V).X 0 :=
  (equivSmoothDiscreteTopRep A G).unitIso.hom.app V ≫
    (equivSmoothDiscreteTopRep A G).inverse.map (X := δ V)
      (Y := ⟨TopRep.resolutionX (δ V).obj 1, (δ V).property.resolutionX 1⟩)
      (ObjectProperty.homMk (TopRep.d (δ V).obj 0))

/-- The augmentation is `TopRep.d` in degree `0` on elements. This holds by `rfl`: the unit of
`equivSmoothDiscreteTopRep` is the identity on elements, and its inverse keeps the underlying map
of a morphism. -/
theorem homogeneousResolutionι_apply (V : SmoothRep.{max v w} A G) (x : V.obj) :
    (homogeneousResolutionι.{u, v, w} V).hom.hom x = (TopRep.d (δ V).obj 0).hom x :=
  (rfl)

/-- The augmentation of the homogeneous resolution is a monomorphism. -/
instance mono_homogeneousResolutionι (V : SmoothRep.{max v w} A G) :
    Mono (homogeneousResolutionι.{u, v, w} V) :=
  (mono_iff_injective _).2 fun x y h ↦ by
    -- the value at `1` of the orbit map of `z` is `z`
    have h₁ (z : (δ V).obj.V) :
        DFunLike.coe (F := C(G, (δ V).obj.V)) ((TopRep.d (δ V).obj 0).hom z) 1 = z := by
      simp only [TopRep.d_zero, TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun,
        ContinuousMap.const_apply]
    have h₂ := congrArg (fun F : C(G, (δ V).obj.V) ↦ F 1)
      ((homogeneousResolutionι_apply V x).symm.trans (h.trans (homogeneousResolutionι_apply V y)))
    exact (h₁ x).symm.trans (h₂.trans (h₁ y))

/-- The augmentation followed by the first differential is zero. -/
@[reassoc (attr := simp)]
theorem homogeneousResolutionι_d (V : SmoothRep.{max v w} A G) :
    homogeneousResolutionι.{u, v, w} V ≫ (homogeneousResolution.{u, v, w} V).d 0 1 = 0 := by
  ext x
  have h : (TopRep.d (δ V).obj 1).hom ((TopRep.d (δ V).obj 0).hom x) = 0 :=
    congrArg (fun f ↦ f.hom x) (TopRep.d_comp_d (δ V).obj 0)
  have hι := congrArg ((homogeneousResolution V).d 0 1).hom.hom (homogeneousResolutionι_apply V x)
  exact hι.trans ((homogeneousResolution_d_apply V 0 _).trans h)

/-- The augmented homogeneous resolution is exact in degree zero. -/
theorem homogeneousResolution_exact_zero (V : SmoothRep.{max v w} A G) :
    (ShortComplex.mk (homogeneousResolutionι.{u, v, w} V)
      ((homogeneousResolution.{u, v, w} V).d 0 1) (homogeneousResolutionι_d V)).Exact := by
  rw [exact_iff_function_exact]
  refine fun x ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (TopRep.exact_hom_d (δ V).obj 0 x).1
      ((homogeneousResolution_d_apply V 0 x).symm.trans h)
    exact ⟨y, (homogeneousResolutionι_apply V y).trans hy⟩
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f ↦ f.hom.hom y) (homogeneousResolutionι_d V)

/-- The homogeneous resolution is exact in positive degrees. -/
theorem homogeneousResolution_exactAt_succ (V : SmoothRep.{max v w} A G) (j : ℕ) :
    (homogeneousResolution.{u, v, w} V).ExactAt (j + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 1 + 1) (by simp) (by simp),
    exact_iff_function_exact]
  refine fun x ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (TopRep.exact_hom_d (δ V).obj (j + 1) x).1
      ((homogeneousResolution_d_apply V (j + 1) x).symm.trans h)
    exact ⟨y, (homogeneousResolution_d_apply V j y).trans hy⟩
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f ↦ f.hom.hom y)
      ((homogeneousResolution V).d_comp_d j (j + 1) (j + 1 + 1))

/-- The morphism of homogeneous resolutions induced by a morphism of smooth representations. -/
noncomputable def homogeneousResolutionMap {V W : SmoothRep.{max v w} A G} (f : V ⟶ W) :
    homogeneousResolution.{u, v, w} V ⟶ homogeneousResolution.{u, v, w} W :=
  CochainComplex.ofHom
    (fun n ↦ (equivSmoothDiscreteTopRep A G).inverse.map (ObjectProperty.homMk
      (ContinuousCohomology.resolutionMap
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom (n + 1))))
    fun n ↦ by
      ext x
      let φ := ((equivSmoothDiscreteTopRep A G).functor.map f).hom
      have h₁ := homogeneousResolution_d_apply W n
        ((ContinuousCohomology.resolutionMap φ (n + 1)).hom x)
      have h₂ := congrArg (fun h ↦ h.hom x) (ContinuousCohomology.resolutionMap_comp_d φ (n + 1))
      have h₃ := congrArg (ContinuousCohomology.resolutionMap φ (n + 1 + 1)).hom
        (homogeneousResolution_d_apply V n x)
      exact (h₁.trans (h₂.trans h₃.symm)).symm

/-- On elements, `homogeneousResolutionMap f` is `ContinuousCohomology.resolutionMap`, under the
identification `homogeneousResolution_X`. This holds by `rfl`, because `CochainComplex.ofHom` takes
its components from the given family. -/
theorem homogeneousResolutionMap_f_apply {V W : SmoothRep.{max v w} A G} (f : V ⟶ W) (n : ℕ)
    (x : (TopRep.resolutionX (δ V).obj (n + 1)).V) :
    ((homogeneousResolutionMap.{u, v, w} f).f n).hom.hom x = (ContinuousCohomology.resolutionMap
      ((equivSmoothDiscreteTopRep A G).functor.map f).hom (n + 1)).hom x :=
  (rfl)

/-- The identity induces the identity of the homogeneous resolution. -/
@[simp]
theorem homogeneousResolutionMap_id (V : SmoothRep.{max v w} A G) :
    homogeneousResolutionMap.{u, v, w} (𝟙 V) = 𝟙 _ := by
  ext n x
  have h : ContinuousCohomology.resolutionMap
      ((equivSmoothDiscreteTopRep A G).functor.map (𝟙 V)).hom (n + 1) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id]
    exact ContinuousCohomology.resolutionMap_id (n + 1)
  exact (homogeneousResolutionMap_f_apply (𝟙 V) n x).trans (congrArg (fun h ↦ h.hom x) h)

/-- The maps of homogeneous resolutions compose. -/
@[simp, reassoc]
theorem homogeneousResolutionMap_comp {V W Z : SmoothRep.{max v w} A G} (f : V ⟶ W) (g : W ⟶ Z) :
    homogeneousResolutionMap.{u, v, w} (f ≫ g) =
      homogeneousResolutionMap f ≫ homogeneousResolutionMap g := by
  ext n x
  have h : ContinuousCohomology.resolutionMap
      ((equivSmoothDiscreteTopRep A G).functor.map (f ≫ g)).hom (n + 1) =
        ContinuousCohomology.resolutionMap
          ((equivSmoothDiscreteTopRep A G).functor.map f).hom (n + 1) ≫
        ContinuousCohomology.resolutionMap
          ((equivSmoothDiscreteTopRep A G).functor.map g).hom (n + 1) := by
    rw [CategoryTheory.Functor.map_comp]
    exact ContinuousCohomology.resolutionMap_comp _ _ (n + 1)
  exact (homogeneousResolutionMap_f_apply (f ≫ g) n x).trans (congrArg (fun h ↦ h.hom x) h)

/-- The augmentation of the homogeneous resolution is natural. -/
@[reassoc]
theorem homogeneousResolutionι_comp_map {V W : SmoothRep.{max v w} A G} (f : V ⟶ W) :
    homogeneousResolutionι.{u, v, w} V ≫ (homogeneousResolutionMap f).f 0 =
      f ≫ homogeneousResolutionι W := by
  ext x
  let φ := ((equivSmoothDiscreteTopRep A G).functor.map f).hom
  have h₁ := congrArg ((homogeneousResolutionMap f).f 0).hom.hom (homogeneousResolutionι_apply V x)
  have h₂ := homogeneousResolutionMap_f_apply f 0 ((TopRep.d (δ V).obj 0).hom x)
  -- `resolutionMap φ 0` is `φ` by definition, and `φ` acts on elements as `f`
  have h₃ : (ContinuousCohomology.resolutionMap φ 1).hom ((TopRep.d (δ V).obj 0).hom x) =
      (TopRep.d (δ W).obj 0).hom (f.hom.hom x) :=
    (congrArg (fun h ↦ h.hom x) (ContinuousCohomology.resolutionMap_comp_d φ 0)).symm
  exact h₁.trans (h₂.trans (h₃.trans (homogeneousResolutionι_apply W (f.hom.hom x)).symm))

end TauCeti.SmoothRep
