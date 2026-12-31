/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of the span of a separating monoid

The Stone–Weierstrass argument generalizes the character case in
`TauCeti.Analysis.Fourier.CompactAbelian`, adapted from `New.stone_weierstrass_span` in
`src/Lib/General/Analysis/FourierTransforms.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open ContinuousMap Set Submodule
open scoped Pointwise

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

/-- Stone–Weierstrass for the linear span of a conjugation-stable monoid of tests. -/
private theorem Submonoid.dense_span_of_separatesPoints_of_compactSpace [CompactSpace X]
    (S : Submonoid C(X, 𝕜))
    (hstar : ∀ φ ∈ S, star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y) :
    Dense (span 𝕜 (S : Set C(X, 𝕜)) : Set C(X, 𝕜)) := by
  have hs : star (S : Set C(X, 𝕜)) ⊆ S := fun φ hφ ↦ by
    simpa using hstar (star φ) hφ
  have ha : (StarAlgebra.adjoin 𝕜 (S : Set C(X, 𝕜))).SeparatesPoints := by
    intro x y hxy
    obtain ⟨φ, hφ, hne⟩ := hsep x y hxy
    exact ⟨φ, ⟨φ, StarAlgebra.subset_adjoin 𝕜 _ hφ, rfl⟩, hne⟩
  have hd := starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ha
  have he : (StarAlgebra.adjoin 𝕜 (S : Set C(X, 𝕜)) : Set C(X, 𝕜)) =
      (span 𝕜 (S : Set C(X, 𝕜)) : Set C(X, 𝕜)) := by
    rw [← StarSubalgebra.coe_toSubalgebra, ← Subalgebra.coe_toSubmodule,
      StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right hs, Submonoid.closure_eq]
  rw [dense_iff_closure_eq, ← he, ← StarSubalgebra.topologicalClosure_coe, hd,
    StarSubalgebra.coe_top]

/-- A conjugation-stable monoid separating points has dense linear span in the compact-open
topology. Restricting the monoid to each compact set gives approximants that lift to `X`. -/
theorem Submonoid.dense_span_of_separatesPoints (S : Submonoid C(X, 𝕜))
    (hstar : ∀ φ ∈ S, star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y) :
    Dense (span 𝕜 (S : Set C(X, 𝕜)) : Set C(X, 𝕜)) := by
  intro f
  refine (mem_closure_iff_nhds_basis
    (nhds_basis_uniformity' Metric.uniformity_basis_dist.compactConvergenceUniformity
      (x := f))).mpr fun ⟨K, ε⟩ ⟨hK, hε⟩ ↦ ?_
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let r := (⟨Subtype.val, continuous_subtypeVal⟩ : C(K, X)).compStarAlgHom' 𝕜 𝕜
  have hr (u : C(X, 𝕜)) (x : K) : r u x = u x := by simp [r]
  have hlin : ⇑r.toLinearMap = ⇑r := by
    rw [AlgHom.coe_toLinearMap, StarAlgHom.coe_toAlgHom]
  have hd := (S.map r).dense_span_of_separatesPoints_of_compactSpace (by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨star u, hstar u hu, map_star r u⟩) (by
    intro x y hne
    obtain ⟨u, hu, h⟩ := hsep x y (Subtype.coe_ne_coe.mpr hne)
    exact ⟨r u, ⟨u, hu, rfl⟩, by simpa only [hr] using h⟩)
  obtain ⟨v, hv, hvf⟩ := Metric.mem_closure_iff.mp (hd (r f)) ε hε
  have hm : v ∈ (span 𝕜 (S : Set C(X, 𝕜))).map r.toLinearMap := by
    rw [Submonoid.coe_map] at hv
    rw [Submodule.map_span, hlin]
    exact hv
  obtain ⟨u, hu, rfl⟩ := hm
  rw [hlin] at hvf
  refine ⟨u, hu, ?_⟩
  simp only [SetRel.mem_ball, SetRel.mem_inv, Set.mem_ofPred_eq]
  intro x hx
  simpa only [hr] using (dist_apply_le_dist (⟨x, hx⟩ : K)).trans_lt hvf
