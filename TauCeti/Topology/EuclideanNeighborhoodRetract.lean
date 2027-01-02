/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Topology.Homeomorph.IsEmbedding
import TauCeti.Topology.Sets.Opens

/-!
# Euclidean neighbourhood retracts

A *neighbourhood retraction* of a space `X` into a space `E` (`TauCeti.NeighborhoodRetraction`)
is an open set `W ⊆ E` with continuous maps `i : X → W` and `r : W → X` such that `r ∘ i = id`.
Then `i`, as a map `X → E` (the coercion of a neighbourhood retraction to a function), is an
embedding (`TauCeti.NeighborhoodRetraction.isEmbedding`) and `X` is a retract of the open
neighbourhood `W` of its image. The composite `i ∘ r` and the retraction `r` extend to maps on all
of `E`, `TauCeti.NeighborhoodRetraction.projection` and
`TauCeti.NeighborhoodRetraction.retractExtend`. For an open set `U ⊆ X`, the points of `W` that `r`
sends into `U` form an open set `r⁻¹(U)` of `E` (`TauCeti.NeighborhoodRetraction.preimage`), on
which `r` restricts to a map into `U` (`TauCeti.NeighborhoodRetraction.retractRestrict`).

A space is a *Euclidean neighbourhood retract* (`TauCeti.IsEuclideanNeighborhoodRetract`) when it
has a neighbourhood retraction into some `ℝⁿ`, or equivalently into some finite-dimensional real
vector space (`TauCeti.NeighborhoodRetraction.isEuclideanNeighborhoodRetract`). Finite-dimensional
real vector spaces are Euclidean neighbourhood retracts, and so are open subsets of Euclidean
neighbourhood retracts, spaces homeomorphic to them
(`TauCeti.IsEuclideanNeighborhoodRetract.of_homeomorph`) and their retracts
(`TauCeti.IsEuclideanNeighborhoodRetract.of_retract`). These follow from the constructions
`TauCeti.NeighborhoodRetraction.refl`, `TauCeti.NeighborhoodRetraction.restrict`,
`TauCeti.NeighborhoodRetraction.transHomeomorph` and `TauCeti.NeighborhoodRetraction.ofRetract`.
A neighbourhood retraction also moves along an open embedding of the ambient spaces
(`TauCeti.NeighborhoodRetraction.transIsOpenEmbedding`).
Empty spaces are Euclidean neighbourhood retracts
(`TauCeti.IsEuclideanNeighborhoodRetract.of_isEmpty`), and every Euclidean neighbourhood retract
is Hausdorff (`TauCeti.IsEuclideanNeighborhoodRetract.t2Space`), since it embeds in `ℝⁿ`.

## Main definitions

* `TauCeti.NeighborhoodRetraction`: a retraction of an open subset of `E` onto a copy of `X`.
* `TauCeti.NeighborhoodRetraction.projection`: the map `i ∘ r`, extended by the identity to `E`.
* `TauCeti.NeighborhoodRetraction.retractExtend`: the retraction as a map on all of `E`, with a junk
  value off the neighbourhood.
* `TauCeti.IsEuclideanNeighborhoodRetract`: the spaces with a neighbourhood retraction into some
  `ℝⁿ`.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter IV, §8 (Euclidean
  neighbourhood retracts).
-/

public section

noncomputable section

open Function Module Set Topology TopologicalSpace

namespace TauCeti

/-- A **neighbourhood retraction** of a space `X` into a space `E`: an open set `W ⊆ E`, a
continuous map `i : X → W` and a continuous retraction `r : W → X` with `r ∘ i = id`. Then `i` is
an embedding and `X` is a retract of the open neighbourhood `W` of its image. When `E` is a
finite-dimensional real vector space, `X` is a Euclidean neighbourhood retract. -/
structure NeighborhoodRetraction (X : Type*) [TopologicalSpace X] (E : Type*)
    [TopologicalSpace E] where
  /-- The open neighbourhood of the image of `X`. -/
  nhd : Opens E
  /-- The inclusion of `X` into the neighbourhood. -/
  incl : C(X, nhd)
  /-- The retraction of the neighbourhood onto `X`. -/
  retract : C(nhd, X)
  retract_incl (x : X) : retract (incl x) = x

namespace NeighborhoodRetraction

attribute [simp] retract_incl

variable {X : Type*} [TopologicalSpace X] {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- The map `X → E` underlying a neighbourhood retraction: the inclusion of `X` into the
neighbourhood, as a map into the ambient space. -/
@[coe, expose]
def toFun (ρ : NeighborhoodRetraction X E) (x : X) : E :=
  ρ.incl x

instance instCoeFun : CoeFun (NeighborhoodRetraction X E) fun _ ↦ X → E :=
  ⟨toFun⟩

/-- The inclusion into the neighbourhood is the underlying map. -/
@[simp]
theorem coe_incl (ρ : NeighborhoodRetraction X E) (x : X) : (ρ.incl x : E) = ρ x :=
  rfl

/-- The underlying map of a neighbourhood retraction is an embedding. -/
theorem isEmbedding (ρ : NeighborhoodRetraction X E) : IsEmbedding ρ :=
  IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding (f := ρ.retract) ρ.retract_incl
    ρ.retract.continuous ρ.incl.continuous)

/-- The underlying map of a neighbourhood retraction is continuous. -/
@[continuity, fun_prop]
theorem continuous (ρ : NeighborhoodRetraction X E) : Continuous ρ :=
  ρ.isEmbedding.continuous

/-- The underlying map of a neighbourhood retraction is injective. -/
theorem injective (ρ : NeighborhoodRetraction X E) : Injective ρ :=
  ρ.isEmbedding.injective

/-- The image of the underlying map lies in the neighbourhood. -/
@[simp]
theorem apply_mem_nhd (ρ : NeighborhoodRetraction X E) (x : X) : ρ x ∈ ρ.nhd :=
  (ρ.incl x).property

/-- The image of the underlying map lies in the neighbourhood. -/
theorem range_subset_nhd (ρ : NeighborhoodRetraction X E) : range ρ ⊆ ρ.nhd :=
  range_subset_iff.2 ρ.apply_mem_nhd

/-- The retraction is a left inverse of the underlying map. -/
@[simp]
theorem retract_apply (ρ : NeighborhoodRetraction X E) (x : X) (h : ρ x ∈ ρ.nhd) :
    ρ.retract ⟨ρ x, h⟩ = x :=
  ρ.retract_incl x

/-- Two neighbourhood retractions are equal when the neighbourhoods, the underlying maps and the
retractions agree. -/
@[ext]
theorem ext {ρ ρ' : NeighborhoodRetraction X E} (hnhd : ρ.nhd = ρ'.nhd) (hcoe : ∀ x, ρ x = ρ' x)
    (h : ∀ z hz hz', ρ.retract ⟨z, hz⟩ = ρ'.retract ⟨z, hz'⟩) : ρ = ρ' := by
  obtain ⟨U, i, r, hri⟩ := ρ
  obtain ⟨V, j, s, hsj⟩ := ρ'
  obtain rfl : U = V := hnhd
  obtain rfl : i = j := ContinuousMap.ext fun x ↦ Subtype.ext (hcoe x)
  obtain rfl : r = s := ContinuousMap.ext fun z ↦ h z z.property z.property
  rfl

/-! ### The composite of the retraction and the inclusion -/

section Projection

variable (ρ : NeighborhoodRetraction X E)

open Classical in
/-- The composite `i ∘ r` of the retraction `r` with the inclusion `i`, extended by the
identity to a map `E → E`. -/
def projection (z : E) : E :=
  if h : z ∈ ρ.nhd then ρ (ρ.retract ⟨z, h⟩) else z

/-- On the domain of the retraction, `projection` is `i ∘ r`. -/
theorem projection_of_mem {z : E} (h : z ∈ ρ.nhd) : ρ.projection z = ρ (ρ.retract ⟨z, h⟩) :=
  dite_eq_left h

/-- On the domain of the retraction, `projection` is `i ∘ r`. -/
@[simp]
theorem projection_coe (z : ρ.nhd) : ρ.projection z = ρ (ρ.retract z) :=
  ρ.projection_of_mem z.property

/-- Off the domain of the retraction, `projection` is the identity. -/
theorem projection_of_notMem {z : E} (h : z ∉ ρ.nhd) : ρ.projection z = z :=
  dite_eq_right h

/-- The projection fixes the points of the image. -/
@[simp]
theorem projection_apply (x : X) : ρ.projection (ρ x) = ρ x := by
  rw [ρ.projection_of_mem (ρ.apply_mem_nhd x), ρ.retract_apply]

/-- The projection sends the domain of the retraction into the image of `X`. -/
theorem projection_mem_range {z : E} (h : z ∈ ρ.nhd) : ρ.projection z ∈ range ρ :=
  ρ.projection_of_mem h ▸ mem_range_self _

/-- The projection is idempotent. -/
@[simp]
theorem projection_projection (z : E) : ρ.projection (ρ.projection z) = ρ.projection z := by
  by_cases h : z ∈ ρ.nhd
  · rw [ρ.projection_of_mem h, ρ.projection_apply]
  · rw [ρ.projection_of_notMem h, ρ.projection_of_notMem h]

/-- On the domain of the retraction, the image of `X` is the fixed-point set of the
projection. -/
theorem projection_eq_self_iff {z : E} (h : z ∈ ρ.nhd) : ρ.projection z = z ↔ z ∈ range ρ := by
  refine ⟨fun hz ↦ hz ▸ ρ.projection_mem_range h, ?_⟩
  rintro ⟨x, rfl⟩
  exact ρ.projection_apply x

end Projection

/-! ### The retraction as a map on the ambient space -/

section Extend

variable (ρ : NeighborhoodRetraction X E) [Nonempty X]

open Classical in
/-- The retraction, extended to a map on `E` by a constant junk value off its domain. -/
def retractExtend (z : E) : X :=
  if h : z ∈ ρ.nhd then ρ.retract ⟨z, h⟩ else Classical.arbitrary X

/-- On its domain, the extended retraction is the retraction. -/
theorem retractExtend_of_mem {z : E} (h : z ∈ ρ.nhd) : ρ.retractExtend z = ρ.retract ⟨z, h⟩ :=
  dite_eq_left h

/-- On its domain, the extended retraction is the retraction. -/
@[simp]
theorem retractExtend_coe (z : ρ.nhd) : ρ.retractExtend z = ρ.retract z :=
  ρ.retractExtend_of_mem z.property

/-- The extended retraction is a left inverse of the underlying map. -/
@[simp]
theorem retractExtend_apply (x : X) : ρ.retractExtend (ρ x) = x := by
  rw [ρ.retractExtend_of_mem (ρ.apply_mem_nhd x), ρ.retract_apply]

/-- On the domain of the retraction, the projection is the extended retraction followed by the
underlying map. -/
theorem apply_retractExtend {z : E} (h : z ∈ ρ.nhd) : ρ (ρ.retractExtend z) = ρ.projection z := by
  rw [ρ.retractExtend_of_mem h, ρ.projection_of_mem h]

end Extend

/-! ### Preimages of open sets -/

/-- The open set of points of the neighbourhood that the retraction sends into `U`. -/
def preimage (ρ : NeighborhoodRetraction X E) (U : Opens X) : Opens E :=
  ⟨Subtype.val '' (ρ.retract ⁻¹' U),
    ρ.nhd.isOpenEmbedding'.isOpenMap _ (U.isOpen.preimage ρ.retract.continuous)⟩

/-- A point of `E` lies in `ρ.preimage U` when it lies in the neighbourhood and retracts into
`U`. -/
theorem mem_preimage {ρ : NeighborhoodRetraction X E} {U : Opens X} {z : E} :
    z ∈ ρ.preimage U ↔ ∃ h : z ∈ ρ.nhd, ρ.retract ⟨z, h⟩ ∈ U := by
  simp [preimage]

/-- The image of `x` lies in `ρ.preimage U` exactly when `x ∈ U`. -/
@[simp]
theorem apply_mem_preimage {ρ : NeighborhoodRetraction X E} {U : Opens X} {x : X} :
    ρ x ∈ ρ.preimage U ↔ x ∈ U := by
  simp [mem_preimage]

theorem preimage_le_nhd (ρ : NeighborhoodRetraction X E) (U : Opens X) : ρ.preimage U ≤ ρ.nhd :=
  fun _ hz ↦ (mem_preimage.1 hz).1

theorem preimage_mono (ρ : NeighborhoodRetraction X E) {U V : Opens X} (h : U ≤ V) :
    ρ.preimage U ≤ ρ.preimage V :=
  fun _ hz ↦ have ⟨hz, hU⟩ := mem_preimage.1 hz; mem_preimage.2 ⟨hz, h hU⟩

/-- The retraction, restricted to the points it sends into `U`. -/
def retractRestrict (ρ : NeighborhoodRetraction X E) (U : Opens X) : C(ρ.preimage U, U) where
  toFun z := ⟨ρ.retract ⟨z, ρ.preimage_le_nhd U z.property⟩, (mem_preimage.1 z.property).2⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_retractRestrict_apply (ρ : NeighborhoodRetraction X E) (U : Opens X)
    (z : ρ.preimage U) :
    (ρ.retractRestrict U z : X) = ρ.retract ⟨z, ρ.preimage_le_nhd U z.property⟩ :=
  (rfl)

/-- Restricting the retraction commutes with the inclusion of a smaller open set. -/
theorem retractRestrict_inclusion (ρ : NeighborhoodRetraction X E) {U V : Opens X} (h : V ≤ U)
    (z : ρ.preimage V) :
    ρ.retractRestrict U (ContinuousMap.inclusion (ρ.preimage_mono h) z) =
      ContinuousMap.inclusion h (ρ.retractRestrict V z) :=
  (rfl)

/-! ### Constructions -/

/-- The identity neighbourhood retraction of a space onto itself, with neighbourhood the whole
space. -/
def refl (E : Type*) [TopologicalSpace E] : NeighborhoodRetraction E E where
  nhd := ⊤
  incl := ⟨fun z ↦ ⟨z, trivial⟩, by fun_prop⟩
  retract := ⟨Subtype.val, continuous_subtypeVal⟩
  retract_incl _ := rfl

@[simp]
theorem refl_nhd (E : Type*) [TopologicalSpace E] : (refl E).nhd = ⊤ :=
  (rfl)

@[simp]
theorem refl_apply (E : Type*) [TopologicalSpace E] (z : E) : refl E z = z :=
  (rfl)

@[simp]
theorem refl_retract_apply (E : Type*) [TopologicalSpace E] (z : (refl E).nhd) :
    (refl E).retract z = z :=
  (rfl)

/-- Every point of an open set `U ⊆ E` retracts into `U` under the identity neighbourhood
retraction. -/
@[simp]
theorem refl_preimage (E : Type*) [TopologicalSpace E] (U : Opens E) : (refl E).preimage U = U :=
  Opens.ext (by ext z; simp [mem_preimage])

/-- The identity neighbourhood retraction, restricted to an open set `U`, is the inclusion of its
preimage into `U`. -/
theorem refl_retractRestrict (E : Type*) [TopologicalSpace E] (U : Opens E)
    (z : (refl E).preimage U) :
    (refl E).retractRestrict U z = ContinuousMap.inclusion (refl_preimage E U).le z :=
  (rfl)

/-- A neighbourhood retraction moved along a homeomorphism `e : E ≃ₜ E'` of the ambient spaces,
with neighbourhood the image of that of `ρ`. -/
@[expose] def transHomeomorph (ρ : NeighborhoodRetraction X E) (e : E ≃ₜ E') :
    NeighborhoodRetraction X E' where
  nhd := ⟨e.symm ⁻¹' ρ.nhd, ρ.nhd.isOpen.preimage e.symm.continuous⟩
  incl := ⟨fun x ↦ ⟨e (ρ.incl x), by simp⟩, by fun_prop⟩
  retract := ⟨fun w ↦ ρ.retract ⟨e.symm w, w.property⟩, by fun_prop⟩
  retract_incl x := by simp

@[simp]
theorem coe_transHomeomorph_nhd (ρ : NeighborhoodRetraction X E) (e : E ≃ₜ E') :
    ((ρ.transHomeomorph e).nhd : Set E') = e.symm ⁻¹' ρ.nhd :=
  (rfl)

@[simp]
theorem transHomeomorph_apply (ρ : NeighborhoodRetraction X E) (e : E ≃ₜ E') (x : X) :
    ρ.transHomeomorph e x = e (ρ x) :=
  (rfl)

@[simp]
theorem transHomeomorph_retract_apply (ρ : NeighborhoodRetraction X E) (e : E ≃ₜ E')
    (w : (ρ.transHomeomorph e).nhd) :
    (ρ.transHomeomorph e).retract w = ρ.retract ⟨e.symm w, w.property⟩ :=
  (rfl)

/-- A neighbourhood retraction moved along an open embedding `j : E → E'` of the ambient spaces,
with neighbourhood the image of that of `ρ`. -/
def transIsOpenEmbedding (ρ : NeighborhoodRetraction X E) {j : E → E'}
    (hj : IsOpenEmbedding j) : NeighborhoodRetraction X E' where
  nhd := ⟨j '' ρ.nhd, hj.isOpenMap _ ρ.nhd.isOpen⟩
  incl := (hj.isEmbedding.homeomorphImage ρ.nhd).toContinuousMap.comp ρ.incl
  retract := ρ.retract.comp (hj.isEmbedding.homeomorphImage ρ.nhd).symm.toContinuousMap
  retract_incl x := by simp

@[simp]
theorem coe_transIsOpenEmbedding_nhd (ρ : NeighborhoodRetraction X E) {j : E → E'}
    (hj : IsOpenEmbedding j) : ((ρ.transIsOpenEmbedding hj).nhd : Set E') = j '' ρ.nhd :=
  (rfl)

@[simp]
theorem transIsOpenEmbedding_apply (ρ : NeighborhoodRetraction X E) {j : E → E'}
    (hj : IsOpenEmbedding j) (x : X) :
    ρ.transIsOpenEmbedding hj x = j (ρ x) :=
  hj.isEmbedding.homeomorphImage_apply_coe ρ.nhd (ρ.incl x)

/-- The moved retraction at `j z` is the original retraction at `z`; membership of `z` in the
original neighbourhood follows from injectivity of `j`. -/
@[simp]
theorem transIsOpenEmbedding_retract_mk (ρ : NeighborhoodRetraction X E) {j : E → E'}
    (hj : IsOpenEmbedding j) {z : E} (h : j z ∈ (ρ.transIsOpenEmbedding hj).nhd) :
    (ρ.transIsOpenEmbedding hj).retract ⟨j z, h⟩ =
      ρ.retract ⟨z, hj.injective.mem_set_image.1 ((ρ.coe_transIsOpenEmbedding_nhd hj).subset h)⟩ :=
  congrArg ρ.retract <| (hj.isEmbedding.homeomorphImage ρ.nhd).symm_apply_eq.2 <|
    Subtype.ext (hj.isEmbedding.homeomorphImage_apply_coe (ρ.nhd : Set E) ⟨z, _⟩).symm

/-- The restriction of a neighbourhood retraction of `X` to an open subset `V ⊆ X`, with the
neighbourhood `ρ.preimage V`. -/
@[expose] def restrict (ρ : NeighborhoodRetraction X E) (V : Opens X) :
    NeighborhoodRetraction V E where
  nhd := ρ.preimage V
  incl := ⟨fun x ↦ ⟨ρ.incl x, apply_mem_preimage.2 x.property⟩, by fun_prop⟩
  retract := ρ.retractRestrict V
  retract_incl x := Subtype.ext (by simp)

@[simp]
theorem restrict_nhd (ρ : NeighborhoodRetraction X E) (V : Opens X) :
    (ρ.restrict V).nhd = ρ.preimage V :=
  (rfl)

@[simp]
theorem restrict_apply (ρ : NeighborhoodRetraction X E) (V : Opens X) (x : V) :
    ρ.restrict V x = ρ x :=
  (rfl)

@[simp]
theorem restrict_retract_apply (ρ : NeighborhoodRetraction X E) (V : Opens X)
    (w : (ρ.restrict V).nhd) : (ρ.restrict V).retract w = ρ.retractRestrict V w :=
  (rfl)

section OfRetract

variable {Y : Type*} [TopologicalSpace Y]

/-- A neighbourhood retraction of a retract: for continuous maps `i : X → Y` and `r : Y → X` with
`r ∘ i = id`, a neighbourhood retraction of `Y` gives one of `X`, with the same neighbourhood, the
inclusion through `i` and the retraction followed by `r`. -/
@[expose] def ofRetract (ρ : NeighborhoodRetraction Y E) (i : C(X, Y)) (r : C(Y, X))
    (hri : ∀ x, r (i x) = x) : NeighborhoodRetraction X E where
  nhd := ρ.nhd
  incl := ρ.incl.comp i
  retract := r.comp ρ.retract
  retract_incl x := by simp [hri]

@[simp]
theorem ofRetract_nhd (ρ : NeighborhoodRetraction Y E) (i : C(X, Y)) (r : C(Y, X))
    (hri : ∀ x, r (i x) = x) : (ρ.ofRetract i r hri).nhd = ρ.nhd :=
  (rfl)

@[simp]
theorem ofRetract_incl_apply (ρ : NeighborhoodRetraction Y E) (i : C(X, Y)) (r : C(Y, X))
    (hri : ∀ x, r (i x) = x) (x : X) : (ρ.ofRetract i r hri).incl x = ρ.incl (i x) :=
  (rfl)

@[simp]
theorem ofRetract_apply (ρ : NeighborhoodRetraction Y E) (i : C(X, Y)) (r : C(Y, X))
    (hri : ∀ x, r (i x) = x) (x : X) : ρ.ofRetract i r hri x = ρ (i x) :=
  (rfl)

@[simp]
theorem ofRetract_retract_apply (ρ : NeighborhoodRetraction Y E) (i : C(X, Y)) (r : C(Y, X))
    (hri : ∀ x, r (i x) = x) (w : (ρ.ofRetract i r hri).nhd) :
    (ρ.ofRetract i r hri).retract w = r (ρ.retract w) :=
  (rfl)

end OfRetract

end NeighborhoodRetraction

end TauCeti

namespace TauCeti

/-- A space `X` is a **Euclidean neighbourhood retract** when it admits a neighbourhood retraction
into some `ℝⁿ`: it is homeomorphic to a retract of an open subset of `ℝⁿ`. -/
class IsEuclideanNeighborhoodRetract (X : Type*) [TopologicalSpace X] : Prop where
  exists_neighborhoodRetraction :
    ∃ n : ℕ, Nonempty (NeighborhoodRetraction X (EuclideanSpace ℝ (Fin n)))

namespace NeighborhoodRetraction

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A space with a neighbourhood retraction into a finite-dimensional real vector space is a
Euclidean neighbourhood retract. -/
theorem isEuclideanNeighborhoodRetract (ρ : NeighborhoodRetraction X E) :
    IsEuclideanNeighborhoodRetract X :=
  ⟨⟨_, ⟨ρ.transHomeomorph toEuclidean.toHomeomorph⟩⟩⟩

end NeighborhoodRetraction

namespace IsEuclideanNeighborhoodRetract

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite-dimensional real vector space is a Euclidean neighbourhood retract. -/
instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsEuclideanNeighborhoodRetract E :=
  (NeighborhoodRetraction.refl E).isEuclideanNeighborhoodRetract

/-- An open subset of a Euclidean neighbourhood retract is a Euclidean neighbourhood retract. -/
instance [h : IsEuclideanNeighborhoodRetract X] (V : Opens X) :
    IsEuclideanNeighborhoodRetract V :=
  have ⟨_, ⟨ρ⟩⟩ := h.exists_neighborhoodRetraction
  (ρ.restrict V).isEuclideanNeighborhoodRetract

/-- A retract of a Euclidean neighbourhood retract is a Euclidean neighbourhood retract: if
`i : X → Y` and `r : Y → X` are continuous with `r ∘ i = id`, and `Y` is a Euclidean neighbourhood
retract, then so is `X`. -/
theorem of_retract [h : IsEuclideanNeighborhoodRetract Y] (i : C(X, Y)) (r : C(Y, X))
    (hri : ∀ x, r (i x) = x) : IsEuclideanNeighborhoodRetract X :=
  have ⟨_, ⟨ρ⟩⟩ := h.exists_neighborhoodRetraction
  (ρ.ofRetract i r hri).isEuclideanNeighborhoodRetract

/-- Being a Euclidean neighbourhood retract is invariant under homeomorphisms. -/
theorem of_homeomorph [IsEuclideanNeighborhoodRetract X] (e : X ≃ₜ Y) :
    IsEuclideanNeighborhoodRetract Y :=
  of_retract e.symm.toContinuousMap e.toContinuousMap e.apply_symm_apply

/-- An empty space is a Euclidean neighbourhood retract: it is homeomorphic to the empty open
subset of `ℝ`. -/
instance of_isEmpty [IsEmpty X] : IsEuclideanNeighborhoodRetract X :=
  of_homeomorph (Homeomorph.empty (X := (⊥ : Opens ℝ)))

/-- A Euclidean neighbourhood retract is Hausdorff, since it embeds in some `ℝⁿ`. -/
instance (priority := 100) t2Space [h : IsEuclideanNeighborhoodRetract X] : T2Space X :=
  have ⟨_, ⟨ρ⟩⟩ := h.exists_neighborhoodRetraction
  ρ.isEmbedding.t2Space

end IsEuclideanNeighborhoodRetract

end TauCeti
