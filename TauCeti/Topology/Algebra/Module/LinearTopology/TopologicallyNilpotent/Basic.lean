/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Algebra.LinearTopology
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.TopologicallyNilpotent
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Topologically nilpotent endomorphisms of linearly topologized modules

Let `T` be a topologically nilpotent endomorphism of a linearly topologized module `M`, and let `K`
be a submodule of `M` which is finitely generated modulo every open submodule. We show that the
submodules `Tⁿ K` tend to zero, and deduce a form of Nakayama's lemma. The lattices in a Tate module
and their images under continuous linear maps are examples of such submodules `K`.

## Main results

* `ContinuousLinearMap.IsTopologicallyNilpotent.eventually_map_pow_le`: the powers of a
  topologically nilpotent endomorphism contract submodules which are finitely generated modulo every
  open submodule.
* `ContinuousLinearMap.IsTopologicallyNilpotent.subset_closure_of_le_sup_map`: a topological form of
  Nakayama's lemma for such submodules.
-/

public section

open ContinuousLinearMap Filter Topology

/-- Let `T` be a topologically nilpotent endomorphism of a linearly topologized module and let `K`
be a submodule which is finitely generated modulo every open submodule, for example the image of a
lattice under a continuous linear map. Then the submodules `Tⁿ K` tend to zero: every open submodule
`U` contains `Tⁿ K` for all sufficiently large `n`. -/
theorem ContinuousLinearMap.IsTopologicallyNilpotent.eventually_map_pow_le {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [SeparatelyContinuousAdd M]
    [IsLinearTopology R M] {T : M →L[R] M} (hT : T.IsTopologicallyNilpotent) {K : Submodule R M}
    (hK : ∀ V : Submodule R M, IsOpen (V : Set M) → (K.map V.mkQ).FG) {U : Submodule R M}
    (hU : IsOpen (U : Set M)) :
    ∀ᶠ n : ℕ in atTop, K.map ((T ^ n : M →L[R] M) : M →ₗ[R] M) ≤ U := by
  have := IsLinearTopology.isTopologicalAddGroup R (M := M)
  -- `Tⁿ` maps some open `V` into `U`, and `K` is finitely generated modulo `V`.
  obtain ⟨V, hV, hVU⟩ := (IsLinearTopology.hasBasis_open_submodule R).mem_iff.mp
    (hT.eventually_forall_pow_apply_mem (hU.mem_nhds U.zero_mem))
  obtain ⟨s, hs⟩ := hK V hV
  have hsU : ∀ᶠ n : ℕ in atTop,
      ∀ q ∈ s, q ∈ (U.comap (T ^ n : M →L[R] M).toLinearMap).map V.mkQ := by
    refine (Finset.eventually_all s).mpr fun q _ ↦ ?_
    obtain ⟨m, rfl⟩ := V.mkQ_surjective q
    filter_upwards [(hT.tendsto_pow_apply m).eventually (hU.mem_nhds U.zero_mem)] with n hn
    exact Submodule.mem_map_of_mem (Submodule.mem_comap.mpr hn)
  filter_upwards [hsU] with n hn
  have hle := hs ▸ Submodule.span_le.mpr hn
  rw [LinearMap.map_le_map_iff, Submodule.ker_mkQ, sup_eq_left.mpr fun m hm ↦ hVU hm n] at hle
  exact Submodule.map_le_iff_le_comap.mpr hle

/-- **A topological form of Nakayama's lemma.** Let `T` be a topologically nilpotent endomorphism of
a linearly topologized module, and let `K` be a submodule which is finitely generated modulo every
open submodule. If `P` is a `T`-stable submodule with `K ⊆ P + T K`, then `K` is contained in the
closure of `P`. -/
theorem ContinuousLinearMap.IsTopologicallyNilpotent.subset_closure_of_le_sup_map {R M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M] [SeparatelyContinuousAdd M]
    [IsLinearTopology R M] {T : M →L[R] M} (hT : T.IsTopologicallyNilpotent) {K P : Submodule R M}
    (hK : ∀ V : Submodule R M, IsOpen (V : Set M) → (K.map V.mkQ).FG)
    (hP : ∀ x ∈ P, T x ∈ P) (hKP : K ≤ P ⊔ K.map (T : M →ₗ[R] M)) :
    (K : Set M) ⊆ closure P := by
  have := IsLinearTopology.isTopologicalAddGroup R (M := M)
  -- By induction, `K ⊆ P + Tⁿ K` for all `n`.
  have hKn (n : ℕ) : K ≤ P ⊔ K.map ((T ^ n : M →L[R] M) : M →ₗ[R] M) := by
    induction n with
    | zero => exact le_sup_of_le_right fun x hx ↦ ⟨x, hx, by simp⟩
    | succ n ih =>
      refine hKP.trans (sup_le le_sup_left ?_)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (ih hx)
      exact Submodule.mem_sup.mpr ⟨T y, hP y hy, (T ^ (n + 1)) z, ⟨z, hz, rfl⟩, by
        simp only [pow_succ', mul_def, comp_apply, map_add, coe_coe]⟩
  refine fun x hx ↦ mem_closure_iff_nhds_zero.mpr fun t ht ↦ ?_
  obtain ⟨U, hU, hUt⟩ := (IsLinearTopology.hasBasis_open_submodule R).mem_iff.mp ht
  obtain ⟨n, hn⟩ := (hT.eventually_map_pow_le hK hU).exists
  obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp (hKn n hx)
  exact ⟨y, hy, hUt (by simpa using hn hu)⟩
