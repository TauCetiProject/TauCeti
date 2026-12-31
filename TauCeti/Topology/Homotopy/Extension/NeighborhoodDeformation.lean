/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Extension.NDRPair
public import TauCeti.Topology.Homotopy.OfApplyZero

/-!
# Deformations of a neighbourhood into a subspace

A **neighbourhood deformation** of a subset `A` of a space `X` (`TauCeti.NeighborhoodDeformation`)
is a homotopy `H : I × X → X` starting at the identity which carries `A` into itself at every time
and carries a neighbourhood of `A` into `A` at time `1`. It is what homological arguments use of an
NDR pair (`TauCeti.NDRPair`): the points of `A` may move inside `A`, and no control function is
kept. So it passes to constructions that do not fix the subspace pointwise. For instance, a
deformation of a neighbourhood of the basepoint of `X`, applied to every letter of a word, deforms
the words with a letter near the basepoint into shorter words, but moves the shorter words.

An NDR pair gives a neighbourhood deformation (`TauCeti.NDRPair.neighborhoodDeformation`), and so
does every subset with the homotopy extension property, closed or not
(`TauCeti.HasHomotopyExtensionProperty.nonempty_neighborhoodDeformation`).

## Main declarations

* `TauCeti.NeighborhoodDeformation A`: the deformations of a neighbourhood of `A` into `A`.
* `TauCeti.NeighborhoodDeformation.endpoint`, `TauCeti.NeighborhoodDeformation.homotopy`: the map at
  time `1` and the homotopy to it from the identity.
* `TauCeti.NeighborhoodDeformation.homotopyRel`: for a point, that homotopy as one relative to the
  point.
* `TauCeti.NeighborhoodDeformation.preimageSnd`: the product with a space.
* `TauCeti.NDRPair.neighborhoodDeformation`: the neighbourhood deformation of an NDR pair.

## References

* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. (2) 78 (1963), 223–255.
* T. tom Dieck, *Algebraic Topology*, European Mathematical Society, 2008, Section 5.4.
-/

public section

noncomputable section

open Set Topology unitInterval

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- A **neighbourhood deformation** of `A ⊆ X`: a deformation `H : I × X → X` of the identity which
carries `A` into itself at every time and a neighbourhood of `A` into `A` at time `1`. -/
@[ext]
structure NeighborhoodDeformation (A : Set X) where
  /-- The deformation of `X`, starting at the identity. -/
  deformation : C(I × X, X)
  deformation_zero (x : X) : deformation (0, x) = x
  /-- The deformation carries `A` into itself at every time. -/
  mapsTo_deformation (t : I) : MapsTo (fun x ↦ deformation (t, x)) A A
  /-- At time `1` the deformation carries a neighbourhood of `A` into `A`. -/
  preimage_deformation_one_mem_nhdsSet : (fun x ↦ deformation (1, x)) ⁻¹' A ∈ 𝓝ˢ A

attribute [simp] NeighborhoodDeformation.deformation_zero

namespace NeighborhoodDeformation

variable (N : NeighborhoodDeformation A)

/-- The map `X → X` at the end of a neighbourhood deformation. It carries a neighbourhood of `A`
into `A`. -/
def endpoint : C(X, X) := N.deformation.curry 1

@[simp]
theorem endpoint_apply (x : X) : N.endpoint x = N.deformation (1, x) :=
  N.deformation.curry_apply 1 x

/-- A neighbourhood deformation, as a homotopy from the identity to its endpoint. -/
def homotopy : (ContinuousMap.id X).Homotopy N.endpoint :=
  .ofApplyZero (f := .id X) N.deformation N.deformation_zero

@[simp]
theorem homotopy_apply (p : I × X) : N.homotopy p = N.deformation p :=
  ContinuousMap.Homotopy.ofApplyZero_apply _ _ p

/-- The endpoint of a neighbourhood deformation carries a neighbourhood of `A` into `A`. -/
theorem preimage_endpoint_mem_nhdsSet : N.endpoint ⁻¹' A ∈ 𝓝ˢ A :=
  N.preimage_deformation_one_mem_nhdsSet

/-- A neighbourhood deformation of a point, as a homotopy relative to that point: it cannot move the
point inside `{x}`. -/
def homotopyRel {x : X} (N : NeighborhoodDeformation ({x} : Set X)) :
    (ContinuousMap.id X).HomotopyRel N.endpoint {x} where
  toHomotopy := N.homotopy
  prop' t y hy := by
    obtain rfl := mem_singleton_iff.1 hy
    exact (N.homotopy_apply (t, y)).trans (N.mapsTo_deformation t hy)

@[simp]
theorem homotopyRel_apply {x : X} (N : NeighborhoodDeformation ({x} : Set X)) (p : I × X) :
    N.homotopyRel p = N.deformation p :=
  N.homotopy_apply p

-- Not a simp lemma: `endpoint_apply` already rewrites the left-hand side.
/-- The endpoint of a neighbourhood deformation of a point fixes the point. -/
theorem endpoint_self {x : X} (N : NeighborhoodDeformation ({x} : Set X)) : N.endpoint x = x :=
  N.mapsTo_deformation 1 (mem_singleton x)

/-- A deformation of a neighbourhood of `A ⊆ X`, as one of a neighbourhood of `Z × A ⊆ Z × X`,
constant in `Z`. -/
def preimageSnd (Z : Type*) [TopologicalSpace Z] :
    NeighborhoodDeformation (Prod.snd ⁻¹' A : Set (Z × X)) where
  deformation := ⟨fun p ↦ (p.2.1, N.deformation (p.1, p.2.2)), by fun_prop⟩
  deformation_zero p := Prod.ext rfl (N.deformation_zero p.2)
  mapsTo_deformation t _ hp := N.mapsTo_deformation t hp
  preimage_deformation_one_mem_nhdsSet :=
    continuous_snd.tendsto_nhdsSet (mapsTo_preimage _ _) N.preimage_deformation_one_mem_nhdsSet

@[simp]
theorem preimageSnd_deformation_apply (Z : Type*) [TopologicalSpace Z] (p : I × (Z × X)) :
    (N.preimageSnd Z).deformation p = (p.2.1, N.deformation (p.1, p.2.2)) := (rfl)

end NeighborhoodDeformation

namespace NDRPair

variable (N : NDRPair A)

/-- The deformation of an NDR pair carries a neighbourhood of `A` into `A`. -/
def neighborhoodDeformation : NeighborhoodDeformation A where
  deformation := N.deformation
  deformation_zero := N.deformation_zero
  mapsTo_deformation t x hx := by simpa only [N.deformation_of_mem t hx] using hx
  preimage_deformation_one_mem_nhdsSet :=
    Filter.mem_of_superset
      ((isOpen_Iio.preimage N.control.continuous).mem_nhdsSet.2 fun x hx ↦
        ((N.control_eq_zero_iff x).2 hx).trans_lt one_pos)
      fun _ hx ↦ N.deformation_one_mem hx

@[simp]
theorem neighborhoodDeformation_deformation :
    N.neighborhoodDeformation.deformation = N.deformation := (rfl)

end NDRPair

/-- A subset with the homotopy extension property, closed or not, has a neighbourhood
deformation. -/
theorem HasHomotopyExtensionProperty.nonempty_neighborhoodDeformation
    (h : HasHomotopyExtensionProperty A) : Nonempty (NeighborhoodDeformation A) := by
  -- Retract the cylinder to `{0} × X ∪ I × A` and project to `X`. At time `1` the points that the
  -- retraction does not send to the bottom of the cylinder form a neighbourhood of `A`.
  obtain ⟨r, hr, hr'⟩ := h.exists_retraction
  have hrA (t : I) {x : X} (hx : x ∈ A) : r (t, x) = (t, x) :=
    hr' _ (mem_cylinderExtensionDomain_of_mem hx)
  refine ⟨⟨⟨fun p ↦ (r p).2, by fun_prop⟩,
    fun x ↦ congrArg Prod.snd (hr' _ (zero_mem_cylinderExtensionDomain x)),
    fun t x hx ↦ mem_of_eq_of_mem (congrArg Prod.snd (hrA t hx)) hx, ?_⟩⟩
  have hopen : IsOpen {x | (r (1, x)).1 ≠ 0} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  exact Filter.mem_of_superset
    (hopen.mem_nhdsSet.2 fun x hx ↦ (congrArg Prod.fst (hrA 1 hx)).trans_ne one_ne_zero)
    fun x hx ↦ (mem_cylinderExtensionDomain_iff.1 (hr (1, x))).resolve_left hx

end TauCeti
