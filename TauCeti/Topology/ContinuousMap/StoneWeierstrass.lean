/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of the span of a separating monoid

By the Stone–Weierstrass theorem, the linear span of a conjugation-stable multiplicative monoid of
continuous functions that separates the points of the space is dense for the topology of uniform
convergence on compact sets, which on a compact space is uniform convergence. For the powers of one
injective self-adjoint function this reduces the density of a span to the approximation of these
powers.

## Main results

* `Submonoid.dense_span_of_separatesPoints`: the span of a separating conjugation-stable monoid is
  dense.
* `ContinuousMap.dense_span_insert_one_of_forall_pow_mem_closure`: the span of `1` and `S` is dense
  if the closed span of `S` contains the positive powers of an injective self-adjoint function.

## References

The Stone–Weierstrass argument generalizes the character case in
`TauCeti.Analysis.Fourier.CompactAbelian`, adapted from `New.stone_weierstrass_span` in
`src/Lib/General/Analysis/FourierTransforms.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open ContinuousMap Set Submodule
open scoped Pointwise

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

/-- Stone–Weierstrass for the linear span of a conjugation-stable monoid of tests, for uniform
convergence on compact sets. -/
theorem Submonoid.dense_span_of_separatesPoints (S : Submonoid C(X, 𝕜))
    (hstar : ∀ φ ∈ S, star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y) :
    Dense (span 𝕜 (S : Set C(X, 𝕜)) : Set C(X, 𝕜)) := by
  refine fun f ↦ (mem_closure_iff_nhds_basis (nhds_basis_uniformity'
    Metric.uniformity_basis_dist.compactConvergenceUniformity)).2 ?_
  rintro ⟨K, ε⟩ ⟨hK, hε⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  -- The restrictions to `K` of the functions of `S` form a separating conjugation-stable monoid.
  let r : C(X, 𝕜) →ₐ[𝕜] C(K, 𝕜) := compRightAlgHom 𝕜 𝕜 ⟨((↑) : K → X), continuous_subtypeVal⟩
  have hs : star (S.map r : Set C(K, 𝕜)) ⊆ S.map r := by
    rintro ψ ⟨φ, hφ, hψ⟩
    exact ⟨star φ, hstar φ hφ, ContinuousMap.ext fun x ↦ by
      simpa [r] using congrArg star (ContinuousMap.congr_fun hψ x)⟩
  have ha : (StarAlgebra.adjoin 𝕜 (S.map r : Set C(K, 𝕜))).SeparatesPoints := by
    intro x y hxy
    obtain ⟨φ, hφ, hne⟩ := hsep x y (Subtype.coe_ne_coe.2 hxy)
    exact ⟨r φ, ⟨r φ, StarAlgebra.subset_adjoin 𝕜 _ ⟨φ, hφ, rfl⟩, rfl⟩, hne⟩
  have he : (StarAlgebra.adjoin 𝕜 (S.map r : Set C(K, 𝕜)) : Set C(K, 𝕜)) =
      span 𝕜 (S.map r : Set C(K, 𝕜)) := by
    rw [← StarSubalgebra.coe_toSubalgebra, ← Subalgebra.coe_toSubmodule,
      StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right hs, Submonoid.closure_eq]
  have hd : Dense (span 𝕜 (S.map r : Set C(K, 𝕜)) : Set C(K, 𝕜)) := by
    rw [dense_iff_closure_eq, ← he, ← StarSubalgebra.topologicalClosure_coe,
      starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ha, StarSubalgebra.coe_top]
  obtain ⟨_, hv, hfv⟩ := hd.exists_dist_lt (r f) hε
  rw [Submonoid.coe_map, ← AlgHom.coe_toLinearMap, ← map_span] at hv
  obtain ⟨v, hv, rfl⟩ := hv
  exact ⟨v, hv, fun x hx ↦ (dist_apply_le_dist (⟨x, hx⟩ : K)).trans_lt hfv⟩

/-- Let `φ` be an injective self-adjoint continuous function. For uniform convergence on compact
sets, if all powers `φ ^ n` with `n ≠ 0` lie in the closed linear span of `S`, then the span of
`1` and `S` is dense. -/
theorem ContinuousMap.dense_span_insert_one_of_forall_pow_mem_closure {S : Set C(X, 𝕜)}
    (φ : C(X, 𝕜)) (hφ : IsSelfAdjoint φ) (hinj : Function.Injective φ)
    (h : ∀ n : ℕ, n ≠ 0 → φ ^ n ∈ closure (span 𝕜 S : Set C(X, 𝕜))) :
    Dense (span 𝕜 (insert 1 S) : Set C(X, 𝕜)) := by
  have hd := (Submonoid.powers φ).dense_span_of_separatesPoints
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, (hφ.pow n).star_eq.symm⟩)
    fun x y hxy ↦ ⟨φ, Submonoid.mem_powers φ, hinj.ne hxy⟩
  refine (hd.mono (span_le (p := (span 𝕜 (insert 1 S)).topologicalClosure).2 ?_)).of_closure
  rintro _ ⟨n, rfl⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero]
    exact (span 𝕜 (insert 1 S)).le_topologicalClosure (subset_span (mem_insert _ _))
  · exact closure_mono (span_mono (subset_insert _ _)) (h n hn)
