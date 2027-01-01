/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.Restriction
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.LinearAlgebra.End.OrbitSpan
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Coinvariants of representations that are compact modulo the centre

Let `ρ` be a smooth representation of a Hausdorff topological group `G` on a vector space `V`, whose
matrix coefficients are compactly supported modulo the centre of `G`. Suppose that the compact open
subgroups of `G` whose pro-order is invertible in the coefficients form a neighbourhood basis of
`1`. Let `N` be a subgroup of `G` and `a`
an element that normalizes `N` and contracts it, in the following sense: conjugation by the powers
of `a` contracts some `u ≠ 1`, and every element of `G` close to `1` is a product `n * y` with `n`
in `N` such that all the conjugates of `y` by the powers of `a⁻¹` are close to `1`. The example is
the unipotent radical `N` of a parabolic subgroup `P` of a reductive `p`-adic group, with `a` a
strictly contracting element of the centre of a Levi subgroup and `y` in the opposite parabolic
subgroup. This file proves that `V` then has no nonzero `N`-coinvariants. This is the argument by
which compactness modulo the centre implies cuspidality in a theorem of Harish-Chandra.

The proof looks at one vector `v`. Let `l` be a linear form on the coinvariants `V_N`. If `K` is a
small compact open subgroup, then `K ⊆ N * Stab (aⁿ v)` for all `n ≥ 0`, so that averaging `aⁿ v`
over `K` does not change its class in `V_N`. Hence `l` of the class of `aⁿ v` is a matrix
coefficient of `v` at `aⁿ`, for the smooth linear form `l ∘ e_K`. Because `a` contracts some
`u ≠ 1`, its powers leave every compact set modulo the centre, so this value is zero for large `n`.
As `a` acts injectively on `V_N`, the class of `v` is zero by
`Module.End.eq_zero_of_forall_dual_eventually_pow_apply_eq_zero`. The argument does not use that `V`
is admissible or finitely generated.

## Main results

* `Representation.HasCompactMatrixCoefficientsModCenter.coinvariantsKer_comp_subtype_eq_top`: the
  vectors `n v - v` with `n` in `N` span `V`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 5.3.1.
-/

public section

open Filter Module TauCeti Topology

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module k V] {ρ : Representation k G V} {N : Subgroup G}

/-- **A representation that is compact modulo the centre has no coinvariants for a contracted
subgroup.** Let `a` normalize the subgroup `N`, let conjugation by the powers of `a` contract some
`u ≠ 1` to `1`, and suppose that every element of `G` close to `1` is a product `n * y` with `n` in
`N` and all the conjugates `a⁻ʲ y aʲ` close to `1`. If the matrix coefficients of `ρ` are compactly
supported modulo the centre of `G`, then the vectors `n v - v` with `n` in `N` span `V`. The compact
open subgroups of `G` of pro-order invertible in the coefficients are assumed to form a
neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficientsModCenter.coinvariantsKer_comp_subtype_eq_top
    [HasCompactMatrixCoefficientsModCenter ρ] (hG : HasCofinalUnitProOrder k G) {a u : G}
    (ha : a ∈ Subgroup.normalizer (N : Set G)) (hu : u ≠ 1)
    (hau : Tendsto (fun n : ℕ ↦ a ^ n * u * (a ^ n)⁻¹) atTop (𝓝 1))
    (hN : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ g in 𝓝 (1 : G), ∃ n ∈ N, ∃ y, g = n * y ∧
      ∀ j : ℕ, (a ^ j)⁻¹ * y * a ^ j ∈ W) :
    Coinvariants.ker (ρ.comp N.subtype) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v ↦ ?_
  set S := Coinvariants.ker (ρ.comp N.subtype)
  -- `ρ a` induces an injective endomorphism of the coinvariants of `N`.
  have hS : S.map (ρ a) = S := by
    rw [map_coinvariantsKer_comp_subtype]
    exact congrArg (fun N' : Subgroup G ↦ Coinvariants.ker (ρ.comp N'.subtype))
      (Subgroup.mem_normalizer_iff_map_conj_eq.1 ha)
  have hS' : S.comap (ρ a) = S := by
    conv_lhs => rw [← hS]
    exact Submodule.comap_map_eq_of_injective (ρ.apply_bijective a).1 S
  have hT : Function.Injective (S.mapQ S (ρ a) hS'.ge) :=
    (Submodule.mapQ_injective_iff _ _ _ _).2 hS'.le
  rw [← Submodule.Quotient.mk_eq_zero]
  refine Module.End.eq_zero_of_forall_dual_eventually_pow_apply_eq_zero hT fun l ↦ ?_
  -- Average over a compact open subgroup `K` contained in `N * Stab (a ^ n v)` for all `n`.
  obtain ⟨K, hKc, hK, hKN⟩ := hG.exists_openSubgroup_subset
    (hN _ ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _)))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hc := HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_matrixCoefficient
    (ρ.comp_smoothAverage_mem_smoothVectors_dual K hK (l ∘ₗ S.mkQ)) v
  have hesc := QuotientGroup.tendsto_mk_cocompact_of_tendsto_conj
    (Subgroup.center_le_centralizer {u}) hu hau
  filter_upwards [hesc.eventually hc.compl_mem_cocompact] with n hn
  have h0 := Function.notMem_support.1 fun h ↦ hn (subset_closure ⟨_, h, rfl⟩)
  rw [matrixCoefficient_apply, LinearMap.comp_apply,
    map_smoothAverage_of_forall_apply_eq (ρ.comp (K : Subgroup G).subtype) hK (l ∘ₗ S.mkQ)] at h0
  · rw [← Submodule.mapQ_pow, Submodule.mapQ_apply, ← map_pow]
    exact h0
  · rintro ⟨g, hg⟩
    obtain ⟨m, hm, y, rfl, hy⟩ := hKN hg
    have hy' : ρ y (ρ (a ^ n) v) = ρ (a ^ n) v := by
      have h := congrArg (ρ (a ^ n)) (mem_stabilizer.1 (hy n))
      rwa [← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul,
        mul_apply_eq_comp] at h
    have h : ρ (m * y) (ρ (a ^ n) v) = ρ m (ρ (a ^ n) v) := by
      rw [map_mul, mul_apply_eq_comp, hy']
    exact congrArg l ((congrArg S.mkQ h).trans ((Submodule.Quotient.eq S).2
      (Coinvariants.sub_mem_ker (ρ := ρ.comp N.subtype) ⟨m, hm⟩ (ρ (a ^ n) v))))

end Representation
