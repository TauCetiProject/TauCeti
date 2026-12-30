/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Basic
public import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.LaurentSeries
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Topologically nilpotent endomorphisms of Tate modules

For a Tate module `M` over a commutative ring `R`, a continuous endomorphism `T` is topologically
nilpotent exactly when for all lattices `L` and `L'` one has `Tⁿ L' ⊆ L` for all sufficiently large
`n` (`TauCeti.IsTate.isTopologicallyNilpotent_iff_isTateLattice`). Topological nilpotence is usually
defined in this way for Tate modules. The criterion holds for all topological modules in which the
lattices form a basis of neighbourhoods of zero.

Tate modules are complete, Hausdorff and linearly topologized, so the general results on power
series and Laurent series actions apply to them. We state the two characterizations without
reference to a uniform structure on `M`. If `R` acts continuously on `M`, for example if `R` is
discrete, then `T` is topologically nilpotent exactly when there is a unique continuous
`R⟦X⟧`-module structure on `M` which extends the `R`-module structure and for which `X` acts by `T`.
Without a condition on the topology of `R`, `T` is a topologically nilpotent topological
automorphism exactly when there is a unique continuous `R⸨X⸩`-module structure on `M` which extends
the `R`-module structure and for which `X` acts by `T`.

## Main results

* `ContinuousLinearMap.IsTopologicallyNilpotent.eventually_map_pow_le`: the powers of a
  topologically nilpotent endomorphism contract submodules which are finitely generated modulo every
  open submodule.
* `ContinuousLinearMap.IsTopologicallyNilpotent.subset_closure_of_le_sup_map`: a topological form of
  Nakayama's lemma for such submodules.
* `Filter.HasBasis.isTopologicallyNilpotent_iff_isTateLattice`,
  `TauCeti.IsTate.isTopologicallyNilpotent_iff_isTateLattice`: the criterion in terms of lattices.
* `TauCeti.IsTate.isTopologicallyNilpotent_iff_existsUnique_module`: topologically nilpotent
  endomorphisms of Tate modules and `R⟦X⟧`-module structures, if `R` acts continuously.
* `TauCeti.IsTate.isTopologicallyNilpotent_and_isUnit_iff_existsUnique_module`: topologically
  nilpotent automorphisms of Tate modules and `R⸨X⸩`-module structures.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  Lemma 3.9.
-/

public section

open ContinuousLinearMap Filter Topology PowerSeries
open scoped PowerSeries.WithPiTopology LaurentSeries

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
    exact Submodule.mem_map_of_mem hn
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
  refine fun x hx ↦ mem_closure_iff_nhds.mpr fun t ht ↦ ?_
  have ht' : (fun u ↦ x - u) ⁻¹' t ∈ 𝓝 (0 : M) :=
    (continuous_const.sub continuous_id).continuousAt (by simpa using ht)
  obtain ⟨U, hU, hUt⟩ := (IsLinearTopology.hasBasis_open_submodule R).mem_iff.mp ht'
  obtain ⟨n, hn⟩ := (hT.eventually_map_pow_le hK hU).exists
  obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp (hKn n hx)
  exact ⟨y, by simpa using hUt (hn hu), hy⟩

/-- **Topological nilpotence in terms of lattices.** Let `M` be a topological module in which the
lattices form a basis of neighbourhoods of zero. An endomorphism `T` of `M` is topologically
nilpotent exactly when for all lattices `L` and `L'` one has `Tⁿ L' ⊆ L` for all sufficiently large
`n`. -/
theorem Filter.HasBasis.isTopologicallyNilpotent_iff_isTateLattice {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [SeparatelyContinuousAdd M] {T : M →L[R] M}
    (hb : (𝓝 (0 : M)).HasBasis (fun L : Submodule R M ↦ L.IsTateLattice)
      fun L ↦ (L : Set M)) :
    T.IsTopologicallyNilpotent ↔ ∀ L L' : Submodule R M, L.IsTateLattice → L'.IsTateLattice →
      ∀ᶠ n : ℕ in atTop, L'.map ((T ^ n : M →L[R] M) : M →ₗ[R] M) ≤ L := by
  refine ⟨fun hT L L' hL hL' ↦ ?_, fun h ↦ isTopologicallyNilpotent_iff.mpr fun m ↦ ?_⟩
  · have := IsLinearTopology.mk_of_hasBasis R hb
    exact hT.eventually_map_pow_le (fun V hV ↦ hL'.fg_map_mkQ hV) hL.isOpen
  · -- Some lattice `L'` contains `m`, and it is a neighbourhood of `m`.
    obtain ⟨L₀, hL₀, -⟩ := hb.mem_iff.mp univ_mem
    have hL' := hL₀.sup_of_fg (Submodule.fg_span_singleton m)
    refine hb.tendsto_right_iff.mpr fun L hL ↦ ?_
    filter_upwards [(h L _ hL hL').prod_mk (hL'.isOpen.mem_nhds
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m)))] with p hp
    exact hp.1 (Submodule.mem_map_of_mem hp.2)

namespace TauCeti.IsTate

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTate R M]
  {T : M →L[R] M}

/-- An endomorphism `T` of a Tate module is topologically nilpotent exactly when for all lattices
`L` and `L'` one has `Tⁿ L' ⊆ L` for all sufficiently large `n`. -/
theorem isTopologicallyNilpotent_iff_isTateLattice :
    T.IsTopologicallyNilpotent ↔ ∀ L L' : Submodule R M, L.IsTateLattice → L'.IsTateLattice →
      ∀ᶠ n : ℕ in atTop, L'.map ((T ^ n : M →L[R] M) : M →ₗ[R] M) ≤ L :=
  have := IsTate.isTopologicalAddGroup R M
  (IsTate.hasBasis_isTateLattice R M).isTopologicallyNilpotent_iff_isTateLattice

/-- **Drinfeld's lemma.** Let `M` be a Tate module on which `R` acts continuously. A continuous
endomorphism `T` of `M` is topologically nilpotent exactly when there is a unique continuous
`R⟦X⟧`-module structure on `M`, extending the `R`-module structure, for which `X` acts by `T`. If
`R` is discrete, then it acts continuously on every Tate module, by
`IsLinearTopology.continuousSMul_of_discreteTopology`. -/
theorem isTopologicallyNilpotent_iff_existsUnique_module [TopologicalSpace R]
    [ContinuousSMul R M] :
    T.IsTopologicallyNilpotent ↔ ∃! _ : Module R⟦X⟧ M,
      IsScalarTower R R⟦X⟧ M ∧ ContinuousSMul R⟦X⟧ M ∧ ∀ m : M, (X : R⟦X⟧) • m = T m := by
  have := IsTate.isTopologicalAddGroup R M
  let _ : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  have : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  have := IsTate.t2Space R M
  have := IsTate.completeSpace R M
  exact ContinuousLinearMap.isTopologicallyNilpotent_iff_existsUnique_module

/-- A continuous endomorphism `T` of a Tate module `M` is a topologically nilpotent topological
automorphism exactly when there is a unique continuous `R⸨X⸩`-module structure on `M`, extending the
`R`-module structure, for which `X` acts by `T`. Here the submodules `Xᵃ R⟦X⟧` form a basis of
neighbourhoods of zero in `R⸨X⸩`. -/
theorem isTopologicallyNilpotent_and_isUnit_iff_existsUnique_module :
    T.IsTopologicallyNilpotent ∧ IsUnit T ↔ ∃! _ : Module R⸨X⸩ M,
      IsScalarTower R R⸨X⸩ M ∧
      (Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) ∧
      ∀ m : M, (HahnSeries.single 1 1 : R⸨X⸩) • m = T m := by
  have := IsTate.isTopologicalAddGroup R M
  let _ : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  have : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  have := IsTate.t2Space R M
  have := IsTate.completeSpace R M
  exact ContinuousLinearMap.isTopologicallyNilpotent_and_isUnit_iff_existsUnique_module

end TauCeti.IsTate
