/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.LinearAlgebra.Pi
import TauCeti.Topology.Compactness.RangeLimit

/-!
# The image of a limit of linear maps over a compact ring

Let `R` be a compact semiring, `M` a finitely generated `R`-module and `N` a Hausdorff topological
`R`-module. If linear maps `u j : M →ₗ[R] N` with decreasing images converge pointwise to `v`, then
the image of `v` is the intersection of the images of the `u j`. No topology on `M` is needed. In
particular this applies to endomorphisms of a finite free `ℤ_p`-lattice `L`. For the maps `pⁿ · id`,
which tend to zero, it gives `⋂ n, pⁿ L = 0`.

## Main results

* `TauCeti.range_eq_iInf_range_of_tendsto`: the image of a pointwise limit is the intersection
  of the decreasing images.
* `TauCeti.iInf_range_pow_smul_id_eq_bot`: the submodules `aⁿ M` intersect in zero if `a` is
  topologically nilpotent and `M` is a finitely generated Hausdorff topological module.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ι R M N : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  [Semiring R] [TopologicalSpace R] [CompactSpace R]
  [AddCommMonoid M] [Module R M] [Module.Finite R M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [T2Space N] [ContinuousAdd N]
  [ContinuousSMul R N]

/-- Let `M` be a finitely generated module over a compact semiring and `u j` linear maps from `M`
to a Hausdorff topological module, indexed by a nonempty directed preorder, with decreasing images.
If `u j` tends to the linear map `v` pointwise, then the image of `v` is the intersection of the
images of the `u j`. -/
theorem range_eq_iInf_range_of_tendsto (u : ι → M →ₗ[R] N) (v : M →ₗ[R] N)
    (hanti : Antitone fun j ↦ LinearMap.range (u j))
    (huv : ∀ x, Tendsto (fun j ↦ u j x) atTop (𝓝 (v x))) :
    LinearMap.range v = ⨅ j, LinearMap.range (u j) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  have hrange (w : M →ₗ[R] N) : LinearMap.range w = LinearMap.range (w ∘ₗ π) :=
    (LinearMap.range_comp_of_range_eq_top w (LinearMap.range_eq_top.2 hπ)).symm
  have hsum (w : M →ₗ[R] N) (r : Fin n → R) :
      w (π r) = ∑ i, r i • w (π fun k ↦ if i = k then 1 else 0) :=
    LinearMap.pi_apply_eq_sum_univ (w ∘ₗ π) r
  apply SetLike.coe_injective
  rw [Submodule.coe_iInf, hrange v, iInter_congr fun j ↦ congrArg SetLike.coe (hrange (u j)),
    LinearMap.coe_range]
  simp only [LinearMap.coe_range]
  refine TauCeti.range_eq_iInter_range_of_tendsto_prod_nhds
    (fun j ↦ (u j ∘ₗ π).continuous_on_pi) (fun i j hij ↦ ?_) fun x ↦ ?_
  · dsimp only
    rw [← LinearMap.coe_range, ← LinearMap.coe_range, ← hrange, ← hrange]
    exact hanti hij
  · rw [LinearMap.comp_apply, hsum v]
    exact (tendsto_finsetSum _ fun i _ ↦
      (((continuous_apply i).tendsto x).comp tendsto_snd).smul
        ((huv _).comp tendsto_fst)).congr fun p ↦ (hsum (u p.1) p.2).symm

/-- If `a` is a topologically nilpotent element of a compact commutative semiring and `M` is a
finitely generated Hausdorff topological module, then the images `aⁿ M` intersect in zero. An
example is `a = p` for a finite free `ℤ_p`-lattice `M`. -/
theorem iInf_range_pow_smul_id_eq_bot {R M : Type*} [CommSemiring R] [TopologicalSpace R]
    [CompactSpace R] [AddCommMonoid M] [Module R M] [Module.Finite R M] [TopologicalSpace M]
    [T2Space M] [ContinuousAdd M] [ContinuousSMul R M] {a : R} (ha : IsTopologicallyNilpotent a) :
    ⨅ n : ℕ, LinearMap.range (a ^ n • (LinearMap.id : M →ₗ[R] M)) = ⊥ := by
  rw [← range_eq_iInf_range_of_tendsto _ 0 (antitone_nat_of_succ_le fun n ↦ ?_) fun x ↦ ?_,
    LinearMap.range_zero]
  · rintro _ ⟨x, rfl⟩
    exact ⟨a • x, by simp [pow_succ, smul_smul, mul_comm]⟩
  · simpa using ha.smul_const x

end TauCeti
