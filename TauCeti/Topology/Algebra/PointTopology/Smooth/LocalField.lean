/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.Topology.Algebra.PointTopology.Smooth.Basic

/-!
# Smooth maps on points over a local field

A smooth map of commutative algebras induces an open map on points valued in a nonarchimedean local
field, with its valuative topology. This is the local-field version of
`AlgHom.isOpenMap_comap_of_smooth`, which is stated for complete nontrivially normed fields. The
version for groups of points is in `TauCeti.Topology.Algebra.PointTopology.Smooth.Group.LocalField`.
-/

public section

open TauCeti.PointTopology

/-- A smooth map of commutative algebras is open on points valued in a nonarchimedean local field
algebra, with its valuative topology. -/
theorem AlgHom.isOpenMap_comap_of_smooth_of_isNonarchimedeanLocalField
    {k K A B : Type*} [CommRing k] [Field K] [Algebra k K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (hφ : φ.toRingHom.Smooth) : IsOpenMap fun x : B →ₐ[k] K ↦ x.comp φ := by
  have h : @IsOpenMap _ _
      (@topology k B K _ _ _ _ _ (TauCeti.normalizedNormedFieldTopology K))
      (@topology k A K _ _ _ _ _ (TauCeti.normalizedNormedFieldTopology K))
      fun x : B →ₐ[k] K ↦ x.comp φ := by
    let _ := TauCeti.normalizedNontriviallyNormedField K
    let _ := TauCeti.normalizedNormedField_completeSpace K
    exact φ.isOpenMap_comap_of_smooth hφ
  rwa [TauCeti.normalizedNormedField_topology_eq K] at h
