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
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.TopologicallyNilpotent.CompactModule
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
  have hr (w : M →ₗ[R] N) : range ⇑(w ∘ₗ π) = range ⇑w := by
    rw [LinearMap.coe_comp, hπ.range_comp]
  have hsum (w : M →ₗ[R] N) (r : Fin n → R) :
      w (π r) = ∑ i, r i • w (π fun k ↦ if i = k then 1 else 0) :=
    LinearMap.pi_apply_eq_sum_univ (w ∘ₗ π) r
  apply SetLike.coe_injective
  simp only [Submodule.coe_iInf, LinearMap.coe_range]
  have h := TauCeti.range_eq_iInter_range_of_tendsto_prod_nhds
    (f := fun j ↦ u j ∘ₗ π) (g := v ∘ₗ π) (fun j ↦ (u j ∘ₗ π).continuous_on_pi)
    (fun i j hij ↦ by
      simpa only [hr, LinearMap.coe_range] using SetLike.coe_subset_coe.2 (hanti hij))
    fun x ↦ by
      rw [LinearMap.comp_apply, hsum v]
      exact (tendsto_finsetSum _ fun i _ ↦
        (tendsto_snd.apply_nhds i).smul ((huv _).comp tendsto_fst)).congr
          fun p ↦ (hsum (u p.1) p.2).symm
  simpa only [hr] using h

/-- If `a` is a topologically nilpotent element of a compact commutative semiring and `M` is a
finitely generated Hausdorff topological module, then the images `aⁿ M` intersect in zero. An
example is `a = p` for a finite free `ℤ_p`-lattice `M`. -/
theorem iInf_range_pow_smul_id_eq_bot {R M : Type*} [CommSemiring R] [TopologicalSpace R]
    [CompactSpace R] [AddCommMonoid M] [Module R M] [Module.Finite R M] [TopologicalSpace M]
    [T2Space M] [ContinuousAdd M] [ContinuousSMul R M] {a : R} (ha : IsTopologicallyNilpotent a) :
    ⨅ n : ℕ, LinearMap.range (a ^ n • (LinearMap.id : M →ₗ[R] M)) = ⊥ := by
  have := Module.Finite.compactSpace R M
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ha.eq_zero_of_forall_exists_eq_pow_smul fun n ↦ ?_
  obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).1 hx n
  exact ⟨y, by simpa using hy.symm⟩

end TauCeti
