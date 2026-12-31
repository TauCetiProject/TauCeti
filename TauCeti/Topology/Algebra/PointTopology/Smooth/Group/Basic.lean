/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.Smooth.Basic

/-!
# Smooth homomorphisms are open on field-valued points

A smooth map of commutative bialgebras induces an open map on convolution points valued in a
complete nontrivially normed field algebra. In the Hopf-algebra case these are groups of points;
the range subgroup is open and compact open subgroups have compact open images. The corresponding
valuative-topology statements are in
`TauCeti.Topology.Algebra.PointTopology.Smooth.Group.LocalField`.
-/

public section

open WithConv TauCeti.PointTopology
open scoped TauCeti.PointTopology

namespace BialgHom

/-- The map induced on convolution points is open if and only if the map induced on the underlying
algebra-valued points is. -/
theorem isOpenMap_mapDomain_iff {k R A B : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]
    [TopologicalSpace R] [Semiring A] [Semiring B] [Bialgebra k A] [Bialgebra k B]
    (φ : A →ₐc[k] B) :
    IsOpenMap (mapDomain (A := R) φ) ↔ IsOpenMap fun x : B →ₐ[k] R ↦ x.comp (φ : A →ₐ[k] B) := by
  let eA := (isHomeomorph_ofConv (k := k) (A := A) (R := R)).homeomorph _
  let eB := (isHomeomorph_ofConv (k := k) (A := B) (R := R)).homeomorph _
  have hcomm : eA ∘ mapDomain (A := R) φ = (fun x : B →ₐ[k] R ↦ x.comp (φ : A →ₐ[k] B)) ∘ eB := by
    funext x
    simp only [Function.comp_apply, eA, eB, IsHomeomorph.homeomorph_apply, mapDomain_apply]
  rw [← eA.comp_isOpenMap_iff, hcomm, eB.comp_isOpenMap_iff']

/-- A smooth map of commutative bialgebras induces an open map on convolution points valued
in a complete nontrivially normed field algebra over the base ring. -/
theorem isOpenMap_mapDomain_of_smooth {k K A B : Type*} [CommRing k]
    [NontriviallyNormedField K] [Algebra k K]
    [CompleteSpace K] [CommRing A] [CommRing B] [Bialgebra k A] [Bialgebra k B]
    (φ : A →ₐc[k] B) (hφ : φ.toAlgHom.toRingHom.Smooth) :
    IsOpenMap (mapDomain (A := K) φ) :=
  φ.isOpenMap_mapDomain_iff.2 (φ.toAlgHom.isOpenMap_comap_of_smooth hφ)

/-- A smooth map of commutative Hopf algebras carries compact open subgroups of points valued
in a complete nontrivially normed field to compact open subgroups. -/
theorem isCompact_and_isOpen_map_mapDomain_of_smooth {k K A B : Type*} [CommRing k]
    [NontriviallyNormedField K] [Algebra k K] [CompleteSpace K]
    [CommRing A] [CommRing B] [HopfAlgebra k A] [HopfAlgebra k B]
    (φ : A →ₐc[k] B) (hφ : φ.toAlgHom.toRingHom.Smooth)
    (U : Subgroup (WithConv (B →ₐ[k] K)))
    (hc : IsCompact (U : Set (WithConv (B →ₐ[k] K))))
    (ho : IsOpen (U : Set (WithConv (B →ₐ[k] K)))) :
    IsCompact (U.map (mapDomain (A := K) φ) : Set (WithConv (A →ₐ[k] K))) ∧
      IsOpen (U.map (mapDomain (A := K) φ) : Set (WithConv (A →ₐ[k] K))) := by
  rw [Subgroup.coe_map]
  exact ⟨hc.image (continuous_mapDomain φ), φ.isOpenMap_mapDomain_of_smooth hφ _ ho⟩

end BialgHom
