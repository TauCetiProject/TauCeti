/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Topology.Category.TopCat.Compact
public import TauCeti.Topology.Category.TopCat.Fiber
public import TauCeti.Topology.Homotopy.Homotopic.PathComponent
public import TauCeti.Topology.PathComponent
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.Topology.Homotopy.Path

/-!
# Homotopy classes of maps into a space approximated on compact sets

Let `F` be a diagram of spaces with a cocone `gⱼ : Fⱼ → X`, for instance the spaces `𝓛ʳQ` of
closed broken geodesics with `r` breaks in a closed Riemannian manifold `Q`, mapped into the free
loop space `X = 𝓛Q` by the broken-geodesic maps `geoʳ`. Suppose that the diagram approximates `X`
on compact sets, up to homotopy, in the two senses of
`TauCeti.isColimitMapCoconeSingularHomologyOfCompactApprox`:

* every compact subset `K` of `X` maps to some `Fⱼ` by a map `e : K → Fⱼ` with `gⱼ ∘ e` homotopic
  to the inclusion of `K`;
* for every compact subset `K` of some `Fⱼ` and every compact subset `L` of `X` containing
  `gⱼ(K)`, there are `f : j ⟶ k` and a map `e : L → Fₖ` with `e ∘ gⱼ` homotopic on `K` to the map
  `F.map f` of the diagram.

Then, for every compact space `T`, the free homotopy classes `[T, X]` of maps `T → X` and the
classes `[T, Fⱼ]` are related in the following two ways. When the index category is filtered, as
for the sequences indexed by `ℕ` of the applications, these are the two halves that make `[T, X]`
the colimit of the sets `[T, Fⱼ]`:

* every map `φ : T → X` is homotopic to `gⱼ ∘ ψ` for some `j` and some `ψ : T → Fⱼ`
  (`TauCeti.exists_ι_app_comp_homotopic`), since the image of `φ` is a compact subset of `X`;
* if `gⱼ ∘ ψ₀` and `gⱼ ∘ ψ₁` are homotopic, then so are `F.map f ∘ ψ₀` and `F.map f ∘ ψ₁` for some
  `f : j ⟶ k` (`TauCeti.exists_map_comp_homotopic_map_comp`): the images of `ψ₀` and `ψ₁` form a
  compact subset `K` of `Fⱼ`, the image of a homotopy between `gⱼ ∘ ψ₀` and `gⱼ ∘ ψ₁` is a
  compact subset `L` of `X` containing `gⱼ(K)`, and `e` carries that homotopy into `Fₖ`.

This is the homotopical form of the compact-family approximation argument, of which
`TauCeti.isColimitMapCoconeSingularHomologyOfCompactApprox` is the homological form. Taking for
`T` the spheres, it says that the approximations see every free homotopy class of spheres in `X`,
and that two spheres in some `Fⱼ` which become freely homotopic in `X` are already freely homotopic
in some `Fₖ`. The homotopies of the two conditions are free, so nothing is said about homotopy
groups at a chosen basepoint, and no topology is put on a colimit of spaces.

Base points are controlled by a stronger form of the two conditions, a single map `e` with both
homotopies whose traces at each point agree up to homotopy
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`). Its consequences for homotopy groups are
in `TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation`.

The simplest coherent approximation is a colimit approximating itself. In a sequential colimit of
`T1` spaces in `TopCat` whose maps from the stages are embeddings, every compact subset lies in a
single stage (`TauCeti.TopCat.exists_subset_range_ι_of_isCompact`), and reading it back there gives
both homotopies as constant ones (`TauCeti.TopCat.isCoherentCompactApprox_of_isColimit`). This
is what compares such a colimit, with its final topology, with another coherently approximated
space.

A coherent approximation restricts to every union `S` of path components of the apex, with the
parts of the diagram over `S` (`CategoryTheory.Limits.Cocone.restrictPreimage`)
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.restrictPreimage`). Homotopies do not
leave path components, so the map `e` and its two homotopies restrict to the parts over `S`
(`CategoryTheory.Limits.Cocone.exists_restrictPreimage_homotopy`), and two paths in `S` that are
homotopic in the apex are homotopic in `S`. For the free loop space this gives the approximation
of the contractible loops, and of the loops in one free homotopy class.

A coherent approximation also passes to a subdiagram into which the diagram deforms, by a
deformation which keeps the subdiagram in itself
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.precompose`). So the closed broken geodesics
below an energy bound approximate the free loop space as those with short edges do.

## Main results

* `TauCeti.exists_ι_app_comp_homotopic`: every map of a compact space into the apex factors
  through the diagram up to homotopy.
* `TauCeti.exists_map_comp_homotopic_map_comp`: two maps of a compact space into the diagram that
  become homotopic in the apex become homotopic further along the diagram.
* `TauCeti.exists_map_homOfLE_comp_homotopic_map_homOfLE_comp`: the same for a diagram indexed by
  a preorder, with the later index given by an inequality.
* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`: approximation on compact sets by
  homotopies whose traces agree, which controls base points.
* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.of_exists_comp_eq`: an approximation on
  compact sets by maps which agree strictly with the diagram is coherent.
* `TauCeti.TopCat.isCoherentCompactApprox_of_isEmbedding`: a space whose compact subsets lie in the
  stages of a directed diagram of subspaces is approximated coherently.
* `TauCeti.TopCat.isCoherentCompactApprox_of_isColimit`: a sequential colimit of `T1` spaces whose
  maps from the stages to the colimit are embeddings approximates itself coherently.
* `TauCeti.TopCat.map_homOfLE_apply_eq_of_succ`: points carried to one another by the one-step
  maps of a sequence are carried to one another by all its maps.
* `CategoryTheory.Limits.Cocone.exists_restrictPreimage_homotopy`: a map `e` with the two
  homotopies of the approximation restricts to a union of path components of the apex.
* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.restrictPreimage`: a coherent
  approximation restricts to a coherent approximation of a union of path components of the apex.
* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.precompose`: a coherent approximation passes
  to a subdiagram into which the diagram deforms.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry
  and topology*, IRMA Lect. Math. Theor. Phys. 24 (2015), §11.2, Proposition 11.2.4.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton, 1963, §16.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open CategoryTheory Limits Set

universe w

namespace TauCeti

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

section Category

variable {J : Type*} [Category J] {F : J ⥤ TopCat.{w}} {c : Cocone F}

/-- **Maps of a compact space into an approximated space factor through the approximations up
to homotopy.** Let `c` be a cocone over a diagram of spaces such that every compact subset `K` of
its apex maps to some space `F j` of the diagram by a map `e` whose composite with the leg
`c.ι.app j` is homotopic to the inclusion of `K`. Then every map `φ` of a compact space into the
apex is homotopic to the composite of the leg `c.ι.app j` with a map `ψ` into some `F j`. -/
theorem exists_ι_app_comp_homotopic
    (happrox : ∀ K : Set c.pt, IsCompact K → ∃ (j : J) (e : C(K, F.obj j)),
      ((c.ι.app j).hom.comp e).Homotopic (ContinuousMap.subtypeVal K))
    (φ : C(T, c.pt)) :
    ∃ (j : J) (ψ : C(T, F.obj j)), ((c.ι.app j).hom.comp ψ).Homotopic φ := by
  obtain ⟨j, e, he⟩ := happrox (range φ) (isCompact_range φ.continuous)
  -- `φ` is its corestriction `φ'` to its range followed by the inclusion of the range.
  let φ' : C(T, range φ) := ⟨fun s ↦ ⟨φ s, mem_range_self s⟩, φ.continuous.subtype_mk _⟩
  have hφ : (ContinuousMap.subtypeVal (range φ)).comp φ' = φ := ContinuousMap.ext fun _ ↦ rfl
  have h := he.comp (ContinuousMap.Homotopic.refl φ')
  rw [hφ] at h
  exact ⟨j, e.comp φ', h⟩

/-- **Maps of a compact space into the approximations which become homotopic in the approximated
space are already homotopic in a later approximation.** Let `c` be a cocone over a diagram of
spaces such that, for every compact subset `K` of a space `F j` of the diagram and every compact
subset `L` of the apex containing the image of `K` under the leg `c.ι.app j`, there are a morphism
`f : j ⟶ k` and a map `e : L → F k` with `e ∘ c.ι.app j` homotopic on `K` to `F.map f`. If two maps
`ψ₀` and `ψ₁` of a compact space into `F j` become homotopic after composing with the leg
`c.ι.app j`, then they become homotopic after composing with `F.map f` for some `f : j ⟶ k`. -/
theorem exists_map_comp_homotopic_map_comp
    (hcompat : ∀ (j : J) (K : Set (F.obj j)) (L : Set c.pt), IsCompact K → IsCompact L →
      ∀ hKL : MapsTo (c.ι.app j) K L, ∃ (k : J) (f : j ⟶ k) (e : C(L, F.obj k)),
        (e.comp ⟨hKL.restrict, (c.ι.app j).hom.continuous.restrict hKL⟩).Homotopic
          ((F.map f).hom.comp (ContinuousMap.subtypeVal K)))
    {j : J} {ψ₀ ψ₁ : C(T, F.obj j)}
    (h : ((c.ι.app j).hom.comp ψ₀).Homotopic ((c.ι.app j).hom.comp ψ₁)) :
    ∃ (k : J) (f : j ⟶ k), ((F.map f).hom.comp ψ₀).Homotopic ((F.map f).hom.comp ψ₁) := by
  obtain ⟨H⟩ := h
  -- The images of `ψ₀` and `ψ₁` form a compact set `K`, sent into the compact image `L` of `H`.
  have hKL : MapsTo (c.ι.app j) (range ψ₀ ∪ range ψ₁) (range H) := by
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨(0, s), H.apply_zero s⟩
    · exact ⟨(1, s), H.apply_one s⟩
  obtain ⟨k, f, e, he⟩ := hcompat j _ _
    ((isCompact_range ψ₀.continuous).union (isCompact_range ψ₁.continuous))
    (isCompact_range (map_continuous H)) hKL
  let r : C(↥(range ψ₀ ∪ range ψ₁), range H) :=
    ⟨hKL.restrict, (c.ι.app j).hom.continuous.restrict hKL⟩
  let ψ₀' : C(T, ↥(range ψ₀ ∪ range ψ₁)) :=
    ⟨fun s ↦ ⟨ψ₀ s, Or.inl ⟨s, rfl⟩⟩, ψ₀.continuous.subtype_mk _⟩
  let ψ₁' : C(T, ↥(range ψ₀ ∪ range ψ₁)) :=
    ⟨fun s ↦ ⟨ψ₁ s, Or.inr ⟨s, rfl⟩⟩, ψ₁.continuous.subtype_mk _⟩
  -- Read in `L`, the homotopy `H` joins `r ∘ ψ₀'` to `r ∘ ψ₁'`.
  have hH : (r.comp ψ₀').Homotopic (r.comp ψ₁') :=
    ⟨{ toFun := fun x ↦ ⟨H x, mem_range_self x⟩
       continuous_toFun := (map_continuous H).subtype_mk _
       map_zero_left := fun s ↦ Subtype.ext (H.apply_zero s)
       map_one_left := fun s ↦ Subtype.ext (H.apply_one s) }⟩
  have hψ₀ : (F.map f).hom.comp ψ₀ = ((F.map f).hom.comp (ContinuousMap.subtypeVal _)).comp ψ₀' :=
    ContinuousMap.ext fun _ ↦ rfl
  have hψ₁ : (F.map f).hom.comp ψ₁ = ((F.map f).hom.comp (ContinuousMap.subtypeVal _)).comp ψ₁' :=
    ContinuousMap.ext fun _ ↦ rfl
  refine ⟨k, f, ?_⟩
  rw [hψ₀, hψ₁]
  -- Compare both maps with `e ∘ r` on the images, and carry the homotopy `H` along `e`.
  exact (he.symm.comp (ContinuousMap.Homotopic.refl ψ₀')).trans
    (((ContinuousMap.Homotopic.refl e).comp hH).trans
      (he.comp (ContinuousMap.Homotopic.refl ψ₁')))

end Category

section Preorder

variable {J : Type*} [Preorder J] {F : J ⥤ TopCat.{w}} {c : Cocone F}

/-- **Maps of a compact space into a diagram indexed by a preorder which become homotopic in the
approximated space are already homotopic at a later index.** This is
`TauCeti.exists_map_comp_homotopic_map_comp` for a diagram indexed by a preorder, such as `ℕ`, with
the morphism `j ⟶ k` of its conclusion given by an inequality `j ≤ k`. -/
theorem exists_map_homOfLE_comp_homotopic_map_homOfLE_comp
    (hcompat : ∀ (j : J) (K : Set (F.obj j)) (L : Set c.pt), IsCompact K → IsCompact L →
      ∀ hKL : MapsTo (c.ι.app j) K L, ∃ (k : J) (f : j ⟶ k) (e : C(L, F.obj k)),
        (e.comp ⟨hKL.restrict, (c.ι.app j).hom.continuous.restrict hKL⟩).Homotopic
          ((F.map f).hom.comp (ContinuousMap.subtypeVal K)))
    {j : J} {ψ₀ ψ₁ : C(T, F.obj j)}
    (h : ((c.ι.app j).hom.comp ψ₀).Homotopic ((c.ι.app j).hom.comp ψ₁)) :
    ∃ (k : J) (hjk : j ≤ k),
      ((F.map (homOfLE hjk)).hom.comp ψ₀).Homotopic ((F.map (homOfLE hjk)).hom.comp ψ₁) := by
  obtain ⟨k, f, hf⟩ := exists_map_comp_homotopic_map_comp hcompat h
  -- Morphisms of a preorder are inequalities: `f` is `homOfLE (leOfHom f)`.
  rw [← homOfLE_leOfHom f] at hf
  exact ⟨k, leOfHom f, hf⟩

end Preorder

end TauCeti

namespace CategoryTheory.Limits.Cocone

variable {J : Type*} [Category J] {F : J ⥤ TopCat.{w}}

/-- A cocone `c` over a diagram of spaces **approximates its apex coherently on compact sets** if,
for every compact subset `K` of a space `F j` of the diagram and every compact subset `K'` of the
apex containing the image of `K` under the leg `c.ι.app j`, there are a morphism `f : j ⟶ i`, a map
`e : K' → F i`, a homotopy `G` from `c.ι.app i ∘ e` to the inclusion of `K'` and a homotopy `H` on
`K` from `e ∘ c.ι.app j` to `F.map f`, which agree over the apex: at every point `x` of `K` the
image under `c.ι.app i` of the path traced by `H` is homotopic, with fixed end points, to the path
traced by `G` at `c.ι.app j x`.

The homotopy `H` alone is the hypothesis of `TauCeti.exists_map_comp_homotopic_map_comp`
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_comp_ι_app_homotopic_map`), and
`G` alone, for `K` empty, is the hypothesis of `TauCeti.exists_ι_app_comp_homotopic`
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_ι_app_comp_homotopic`). The
agreement of the traces is what controls base points, so that the approximation sees homotopy
groups and not only free homotopy classes. For the broken-geodesic approximation of the free loop
space, `e` samples loops at equally spaced times, `G` straightens their arcs into geodesic segments
and `H` slides the vertices of a broken geodesic along it. -/
structure IsCoherentCompactApprox (c : Cocone F) : Prop where
  /-- Every compact `K ⊆ F j` and compact `K' ⊆ c.pt` containing its image have a map
  `e : K' → F i` with homotopies `G : c.ι.app i ∘ e ≃ incl` and `H : e ∘ c.ι.app j ≃ F.map f` on
  `K` whose traces agree over the apex up to homotopy with fixed end points. -/
  exists_homotopies (j : J) (K : Set (F.obj j)) (K' : Set c.pt) (hK : IsCompact K)
    (hK' : IsCompact K') (hKK' : MapsTo (c.ι.app j) K K') :
    ∃ (i : J) (f : j ⟶ i) (e : C(K', F.obj i))
      (G : ((c.ι.app i).hom.comp e).Homotopy (ContinuousMap.subtypeVal K'))
      (H : (e.comp ⟨hKK'.restrict, (c.ι.app j).hom.continuous.restrict hKK'⟩).Homotopy
        ((F.map f).hom.comp (ContinuousMap.subtypeVal K))),
      ∀ x : K, ((H.evalAt x).map (c.ι.app i).hom.continuous).Homotopic
        ((G.evalAt ⟨c.ι.app j x, hKK' x.property⟩).cast rfl
          (ConcreteCategory.congr_hom (c.w f) x.val))

namespace IsCoherentCompactApprox

variable {c : Cocone F}

/-- A coherent approximation satisfies the approximation hypothesis of
`TauCeti.exists_map_comp_homotopic_map_comp`: the homotopy `H` alone. -/
theorem exists_comp_ι_app_homotopic_map (hc : c.IsCoherentCompactApprox) (j : J)
    (K : Set (F.obj j)) (L : Set c.pt) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : MapsTo (c.ι.app j) K L) :
    ∃ (k : J) (f : j ⟶ k) (e : C(L, F.obj k)),
      (e.comp ⟨hKL.restrict, (c.ι.app j).hom.continuous.restrict hKL⟩).Homotopic
        ((F.map f).hom.comp (ContinuousMap.subtypeVal K)) :=
  let ⟨k, f, e, _, H, _⟩ := hc.exists_homotopies j K L hK hL hKL
  ⟨k, f, e, ⟨H⟩⟩

/-- A coherent approximation over a nonempty index category satisfies the approximation hypothesis
of `TauCeti.exists_ι_app_comp_homotopic`: the homotopy `G` alone, for `K` empty. -/
theorem exists_ι_app_comp_homotopic [Nonempty J] (hc : c.IsCoherentCompactApprox) (K : Set c.pt)
    (hK : IsCompact K) :
    ∃ (j : J) (e : C(K, F.obj j)),
      ((c.ι.app j).hom.comp e).Homotopic (ContinuousMap.subtypeVal K) :=
  let ⟨j⟩ := ‹Nonempty J›
  let ⟨i, _, e, G, _, _⟩ := hc.exists_homotopies j ∅ K isCompact_empty hK (mapsTo_empty _ _)
  ⟨i, e, ⟨G⟩⟩

/-- **Strict approximations are coherent.** Suppose that, for compact subsets `K` of a space `F j`
of the diagram and `K'` of the apex with `c.ι.app j` mapping `K` to `K'`, there are a morphism
`f : j ⟶ i` and a map `e : K' → F i` such that `c.ι.app i ∘ e` is the inclusion of `K'` and
`e ∘ c.ι.app j` is equal to `F.map f` on `K`. Then `c` approximates its apex coherently on compact
sets, with constant homotopies. -/
theorem of_exists_comp_eq
    (h : ∀ (j : J) (K : Set (F.obj j)) (K' : Set c.pt), IsCompact K → IsCompact K' →
      ∀ hKK' : MapsTo (c.ι.app j) K K', ∃ (i : J) (f : j ⟶ i) (e : C(K', F.obj i)),
        (c.ι.app i).hom.comp e = ContinuousMap.subtypeVal K' ∧
          e.comp ⟨hKK'.restrict, (c.ι.app j).hom.continuous.restrict hKK'⟩ =
            (F.map f).hom.comp (ContinuousMap.subtypeVal K)) :
    c.IsCoherentCompactApprox := by
  refine ⟨fun j K K' hK hK' hKK' ↦ ?_⟩
  obtain ⟨i, f, e, he, hH⟩ := h j K K' hK hK' hKK'
  refine ⟨i, f, e, (ContinuousMap.Homotopy.refl _).cast rfl he,
    (ContinuousMap.Homotopy.refl _).cast rfl hH, fun x ↦ ?_⟩
  -- Both homotopies are constant, so both traces are the constant path at
  -- `c.ι.app i (e (c.ι.app j x))`, and they are equal by definition.
  exact Path.Homotopic.refl _

end IsCoherentCompactApprox

end CategoryTheory.Limits.Cocone

namespace TauCeti.TopCat

open Topology

/-- **A space whose compact subsets lie in the stages of a directed diagram of subspaces is
approximated coherently on compact sets**, with constant homotopies. The legs of the cocone `c` are
embeddings, and every compact subset of the apex lies in the image of a leg, from where it is read
back through the embedding. No topology on the apex is prescribed: it need not be the colimit. -/
theorem isCoherentCompactApprox_of_isEmbedding {J : Type*} [Preorder J] [IsDirectedOrder J]
    {F : J ⥤ TopCat.{w}} {c : Cocone F} (hι : ∀ j, IsEmbedding (c.ι.app j))
    (hc : ∀ K : Set c.pt, IsCompact K → ∃ j, K ⊆ range (c.ι.app j)) :
    c.IsCoherentCompactApprox := by
  refine .of_exists_comp_eq fun j K K' _ hK' hKK' ↦ ?_
  -- `K'` lies in the image of a stage `i`, hence of a stage `m` after `i` and `j`; read back in
  -- the stage `m` it gives `e`, with `c.ι.app m ∘ e` the inclusion of `K'`.
  obtain ⟨i, hi⟩ := hc K' hK'
  obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
  have hm : K' ⊆ range (c.ι.app m) := by
    refine hi.trans ?_
    rw [← c.w (homOfLE him), TopCat.coe_comp]
    exact range_comp_subset_range _ _
  let e : C(K', F.obj m) :=
    (hι m).toHomeomorph.symm.toContinuousMap.comp (ContinuousMap.inclusion hm)
  have he : (c.ι.app m).hom.comp e = ContinuousMap.subtypeVal K' := ContinuousMap.ext fun x ↦
    congrArg Subtype.val ((hι m).toHomeomorph.apply_symm_apply ⟨x.val, hm x.property⟩)
  -- On `K`, reading back in `F m` is the map of the diagram, by injectivity of `c.ι.app m`.
  have hH : e.comp ⟨hKK'.restrict, (c.ι.app j).hom.continuous.restrict hKK'⟩ =
      (F.map (homOfLE hjm)).hom.comp (ContinuousMap.subtypeVal K) :=
    ContinuousMap.ext fun x ↦ (hι _).injective <|
      (ContinuousMap.congr_fun he _).trans
        (ConcreteCategory.congr_hom (c.w (homOfLE hjm)) x.val).symm
  exact ⟨m, homOfLE hjm, e, he, hH⟩

variable {F : ℕ ⥤ TopCat.{w}} {c : Cocone F}

/-- **Points carried along the one-step maps of a sequence are carried along all its maps.** If
the one-step maps `F i → F (i + 1)` carry `b i` to `b (i + 1)`, then the maps `F i → F j` for
`i ≤ j` carry `b i` to `b j`. -/
theorem map_homOfLE_apply_eq_of_succ {b : ∀ i, F.obj i}
    (hb : ∀ i, F.map (homOfLE (i.le_add_right 1)) (b i) = b (i + 1)) {i j : ℕ} (hij : i ≤ j) :
    F.map (homOfLE hij) (b i) = b j := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim (homOfLE _ : i ⟶ i) (𝟙 i), F.map_id, TopCat.id_app]
  | succ j hij ih =>
    rw [Subsingleton.elim (homOfLE _ : i ⟶ j + 1) (homOfLE hij ≫ homOfLE (j.le_add_right 1)),
      F.map_comp, TopCat.comp_app, ih, hb]

/-- **A sequential colimit of `T1` spaces whose maps from the stages to the colimit are
embeddings approximates itself coherently on compact sets**, with constant homotopies: every
compact subset of the colimit lies in the image of a single stage, and is read back there through
the embedding from that stage. -/
theorem isCoherentCompactApprox_of_isColimit [∀ n, T1Space (F.obj n)] (hc : IsColimit c)
    (hι : ∀ n, IsEmbedding (c.ι.app n)) : c.IsCoherentCompactApprox :=
  isCoherentCompactApprox_of_isEmbedding hι fun _ ↦ exists_subset_range_ι_of_isCompact
    (fun _ _ hij ↦ injective_map_of_injective_ι_app (fun n ↦ (hι n).injective) (homOfLE hij)) hc

end TauCeti.TopCat

namespace CategoryTheory.Limits.Cocone

variable {J : Type*} [Category J] {F : J ⥤ TopCat.{w}} (c : Cocone F) {S : Set c.pt}

/-- **Restricting a map into the diagram and its two homotopies to a union of path components.**
Let `S` be a union of path components of the apex of a cocone `c`, `K` a family of points of the
part over `S` of the space `F j` and `L` a family of points of `S` containing their images. A map
`e₀` from `L` to a space `F i`, a homotopy `G₀` from `c.ι.app i ∘ e₀` to the inclusion of `L` and a
homotopy `H₀` on `K` from `e₀ ∘ c.ι.app j` to the map `F.map f` of the diagram, all read in the
unrestricted diagram, restrict to the parts over `S`: `G₀` ends in `S`, so it runs in `S`, hence
`e₀` lands in the part over `S`, where `H₀` then stays. The restrictions agree with `e₀`, `G₀` and
`H₀` on points. -/
theorem exists_restrictPreimage_homotopy (hS : ∀ y ∈ S, pathComponent y ⊆ S) {j i : J}
    (f : j ⟶ i) {K : Set ((c.preimageFunctor S).obj j)} {L : Set S}
    (hKL : MapsTo ((c.restrictPreimage S).ι.app j) K L)
    (hKL₀ : MapsTo (c.ι.app j) (Subtype.val '' K) (Subtype.val '' L))
    (e₀ : C(Subtype.val '' L, F.obj i))
    (G₀ : ((c.ι.app i).hom.comp e₀).Homotopy (ContinuousMap.subtypeVal (Subtype.val '' L)))
    (H₀ : (e₀.comp ⟨hKL₀.restrict, (c.ι.app j).hom.continuous.restrict hKL₀⟩).Homotopy
      ((F.map f).hom.comp (ContinuousMap.subtypeVal (Subtype.val '' K)))) :
    ∃ (e : C(L, (c.preimageFunctor S).obj i))
      (G : (((c.restrictPreimage S).ι.app i).hom.comp e).Homotopy (ContinuousMap.subtypeVal L))
      (H : (e.comp ⟨hKL.restrict,
        ((c.restrictPreimage S).ι.app j).hom.continuous.restrict hKL⟩).Homotopy
          (((c.preimageFunctor S).map f).hom.comp (ContinuousMap.subtypeVal K))),
      (∀ y, (e y).val = e₀ ⟨y.val, mem_image_of_mem _ y.property⟩) ∧
      (∀ p : unitInterval × L,
        (G.toContinuousMap p).val =
          G₀.toContinuousMap (p.1, ⟨p.2.val.val, mem_image_of_mem _ p.2.property⟩)) ∧
      -- `toContinuousMap`: the targets of `G₀`, `G` and `H` are the apex, `S` and the part of the
      -- diagram over `S` only up to unfolding `CategoryTheory.Limits.Cocone.restrictPreimage` and
      -- `CategoryTheory.Limits.Cocone.preimageFunctor`.
      ∀ p : unitInterval × K,
        (H.toContinuousMap p).val = H₀ (p.1, ⟨p.2.val.val, mem_image_of_mem _ p.2.property⟩) := by
  let φ : C(L, Subtype.val '' L) := ⟨(mapsTo_image _ L).restrict, continuous_subtypeVal.restrict _⟩
  let ψ : C(K, Subtype.val '' K) := ⟨(mapsTo_image _ K).restrict, continuous_subtypeVal.restrict _⟩
  -- The images under `c.ι.app i` of the points `e₀ y` lie in `S`.
  have hmem (y : L) : c.ι.app i (e₀ (φ y)) ∈ S :=
    (ContinuousMap.Homotopic.symm ⟨G₀⟩).apply_mem hS y.val.property
  refine ⟨⟨fun y ↦ ⟨e₀ (φ y), hmem y⟩, ((map_continuous e₀).comp (map_continuous φ)).subtype_mk _⟩,
    ContinuousMap.Homotopy.codRestrict hS ((G₀.compContinuousMap φ).cast
      (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)),
    ContinuousMap.Homotopy.codRestrict
      (fun _ hq ↦ (map_continuous _).pathComponent_subset_preimage hS hq)
      ((H₀.compContinuousMap ψ).cast (ContinuousMap.ext fun _ ↦ rfl)
        (ContinuousMap.ext fun q ↦ (c.coe_preimageFunctor_map_apply S f q.val).symm)),
    fun _ ↦ rfl, fun p ↦ ?_, fun p ↦ ?_⟩
  -- The restricted homotopies are the corestrictions of casts of `G₀` and `H₀` precomposed with
  -- `φ` and `ψ`, which send a point to itself, read in the image.
  all_goals exact (ContinuousMap.Homotopy.coe_codRestrict_apply _ _ p).trans <|
    (ContinuousMap.Homotopy.cast_apply _ _ _ p).trans <|
      ContinuousMap.Homotopy.compContinuousMap_apply _ _ p

variable {c}

/-- **A coherent approximation restricts to unions of path components.** If a cocone `c`
approximates its apex coherently on compact sets, then for every union `S` of path components of
the apex the restriction of `c` to the parts of the diagram over `S`
(`CategoryTheory.Limits.Cocone.restrictPreimage`) approximates `S` coherently on compact sets. -/
theorem IsCoherentCompactApprox.restrictPreimage (hc : c.IsCoherentCompactApprox)
    (hS : ∀ y ∈ S, pathComponent y ⊆ S) : (c.restrictPreimage S).IsCoherentCompactApprox := by
  refine ⟨fun j K K' hK hK' hKK' ↦ ?_⟩
  -- Run the approximation of `c` on the images of `K` and `K'`, and restrict it.
  have hKK₀ : MapsTo (c.ι.app j) (Subtype.val '' K) (Subtype.val '' K') := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hKK' hq, rfl⟩
  obtain ⟨i, f, e₀, G₀, H₀, h⟩ := hc.exists_homotopies j _ _ (hK.image continuous_subtypeVal)
    (hK'.image continuous_subtypeVal) hKK₀
  obtain ⟨e, G, H, -, hG, hH⟩ := c.exists_restrictPreimage_homotopy hS f hKK' hKK₀ e₀ G₀ H₀
  refine ⟨i, f, e, G, H, fun x ↦ ?_⟩
  -- The two paths lie in `S`, and their images in the apex are the coherent paths of the
  -- unrestricted approximation at the image of `x`.
  refine TauCeti.homotopic_of_map_subtypeVal_homotopic_of_pathComponent_subset
    (hS _ (Subtype.property _)) (Path.Homotopic.of_coe_eq (funext fun t ↦ ?_)
      (funext fun t ↦ ?_) (h ⟨x.val.val, mem_image_of_mem _ x.property⟩))
  -- Pointwise, `Path.map` is composition, `Path.cast` does not change the path and
  -- `ContinuousMap.Homotopy.evalAt` evaluates the homotopy at time `t`; the legs of the
  -- restricted cocone are those of `c` on the underlying points.
  · exact congrArg (c.ι.app i) (hH (t, x))
  · exact hG (t, _)

/-- **A coherent approximation passes to a subdiagram into which the diagram deforms.** Let the
cocone `c` over `F` approximate its apex coherently on compact sets, and let `ι : F' ⟶ F` be a
morphism of diagrams of spaces, such as the inclusion of a subdiagram. Suppose that for every `j`
some map `F.map f : F j → F k` of the diagram deforms into `F' k`: there are a map
`s : F j → F' k`, a homotopy `S` from `ι ∘ s` to `F.map f`, and a homotopy `S'` from `s ∘ ι` to
`F'.map f` which is `S` read in `F'`. Then the cocone over `F'` with the same apex and the legs
`c.ι.app j ∘ ι.app j` approximates the apex coherently on compact sets. -/
theorem IsCoherentCompactApprox.precompose {F' : J ⥤ TopCat.{w}} (hc : c.IsCoherentCompactApprox)
    (ι : F' ⟶ F)
    (h : ∀ j, ∃ (k : J) (f : j ⟶ k) (s : C(F.obj j, F'.obj k))
      (S : ((ι.app k).hom.comp s).Homotopy (F.map f).hom)
      (S' : (s.comp (ι.app j).hom).Homotopy (F'.map f).hom),
      ∀ p : unitInterval × F'.obj j, ι.app k (S' p) = S (p.1, ι.app j p.2)) :
    ((Cocone.precompose ι).obj c).IsCoherentCompactApprox := by
  refine ⟨fun j K K' hK hK' hKK' ↦ ?_⟩
  -- Approximate `K'` along `c`, starting from the image of `K`, and deform the result into `F'`.
  have hKK₀ : MapsTo (c.ι.app j) (ι.app j '' K) K' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKK' hx
  obtain ⟨i, f, e, G, H, hGH⟩ :=
    hc.exists_homotopies j _ K' (hK.image (ι.app j).hom.continuous) hK' hKK₀
  obtain ⟨k, g, s, S, S', hS⟩ := h i
  let ρ : C(K, ι.app j '' K) :=
    ⟨(mapsTo_image (ι.app j) K).restrict, (ι.app j).hom.continuous.restrict _⟩
  -- `S` read in the apex runs from `c.ι.app k ∘ ι ∘ s` to `c.ι.app i`.
  have hw : (c.ι.app k).hom.comp (F.map g).hom = (c.ι.app i).hom := by
    rw [← TopCat.hom_comp, c.w]
  let T : ((c.ι.app k).hom.comp ((ι.app k).hom.comp s)).Homotopy (c.ι.app i).hom :=
    ((ContinuousMap.Homotopy.refl _).comp S).cast rfl hw
  let G' : (((c.ι.app k).hom.comp ((ι.app k).hom.comp s)).comp e).Homotopy
    (ContinuousMap.subtypeVal K') := (T.compContinuousMap e).trans G
  -- `H` followed by `s`, and then `S'`, which starts where it ends since `ι` is natural.
  have hι (x : K) : (F.map f).hom (ι.app j x) = ι.app i (F'.map f x) :=
    (ConcreteCategory.congr_hom (ι.naturality f) x.val).symm
  let H₁ := ((ContinuousMap.Homotopy.refl s).comp H).compContinuousMap ρ
  let H₂ := S'.compContinuousMap ((F'.map f).hom.comp (ContinuousMap.subtypeVal K))
  refine ⟨k, f ≫ g, s.comp e, G', H₁.trans (H₂.cast
    (ContinuousMap.ext fun x ↦ congrArg s (hι x).symm) (by rw [F'.map_comp]; rfl)), fun x ↦ ?_⟩
  -- Both paths are sides of the square of `T` along the path traced by `H` at `x`.
  refine Path.Homotopic.of_coe_eq ?_ ?_
    ((Path.Homotopic.map_trans_evalAt T (H.evalAt (ρ x))).trans
      ((Path.Homotopic.refl _).hcomp (hGH (ρ x))))
  -- The legs of the new cocone are `c.ι.app k ∘ ι.app k` by definition. The trace of `H₁` is that
  -- of `H`, and the trace of `H₂` is that of `T` since `ι` is natural.
  · exact (congrArg DFunLike.coe ((congrArg (Path.map · _) (H₁.evalAt_trans _ x)).trans
      (Path.map_trans _ _ _))).trans (Path.coe_trans_congr rfl (funext fun t ↦
        congrArg (c.ι.app k) ((hS _).trans (congrArg (fun y ↦ S (_, y)) (hι x).symm))))
  · exact (Path.cast_coe _ _ _).trans
      (congrArg DFunLike.coe ((T.compContinuousMap e).evalAt_trans G _))

end CategoryTheory.Limits.Cocone
