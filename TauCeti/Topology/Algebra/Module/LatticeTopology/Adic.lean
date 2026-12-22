/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.LatticeTopology.Basic

/-!
# The lattice topology of an adic module

Let `f : M → V` be a localization of an `R`-module `M` at a submonoid `S` of `R`, and give `V` the
lattice topology `TauCeti.latticeTopology S f`. In general the image of `M` need not be open in
`V`, and `V` need not be Hausdorff. This file shows that both defects disappear when `M` carries
its `S`-adic topology, `R` is noetherian, the image of `M` is finitely generated and some element
of `S` lies in the Jacobson radical of `R`, as for a finitely generated `ℤ_ℓ`-module with its
`ℓ`-adic topology and its rationalization `V = M[1/ℓ]`:

* if every `s • M` with `s ∈ S` is a neighbourhood of zero in `M`, then the image of `M` is an
  open lattice (`TauCeti.isOpenLattice_range`), so it is open in `V`
  (`TauCeti.isOpen_range_latticeTopology`);
* if the `s • M` form a basis of neighbourhoods of zero in `M`, then the `s • f(M)` form a basis of
  neighbourhoods of zero in `V` (`Filter.HasBasis.nhds_zero_latticeTopology_smul_range`);
* if moreover `R` is noetherian, `f(M)` is finitely generated (for instance if `M` is) and some
  element of `S` lies in the Jacobson radical of `R` (for instance `ℓ ∈ ℤ_ℓ`), then `V` is
  Hausdorff (`TauCeti.t2Space_latticeTopology`), by Krull's intersection theorem for the finitely
  generated module `f(M)`;
* if finally `V` is a vector space over a complete nontrivially normed field `K`, a localization
  of `R` at `S` in which `R` is a neighbourhood of zero (for instance `ℚ_ℓ`), then `V` is
  finite-dimensional and the lattice topology is its module topology
  (`TauCeti.isModuleTopology_latticeTopology`), the unique Hausdorff topology making it a
  topological `K`-vector space.

## Main results

* `TauCeti.isOpenLattice_range`: the image of an adic module is an open lattice.
* `Filter.HasBasis.nhds_zero_latticeTopology_smul_range`: the lattice topology is the topology
  with the `s • f(M)` as basic neighbourhoods of zero.
* `TauCeti.t2Space_latticeTopology`: the lattice topology of a finitely generated adic module over
  a noetherian ring is Hausdorff, if some element of `S` lies in the Jacobson radical.
* `TauCeti.isModuleTopology_latticeTopology`: it is the module topology of the finite-dimensional
  vector space `V`.
-/

public section

open Filter Topology Pointwise

namespace TauCeti

variable {R M V : Type*} [CommRing R] {S : Submonoid R}
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [SeparatelyContinuousAdd M]
  [AddCommGroup V] [Module R V] {f : M →ₗ[R] V} [IsLocalizedModule S f]

/-- **The image of an adic module is an open lattice.** If every `s • M` with `s ∈ S` is a
neighbourhood of zero in `M`, then the image of `M` in its localization `V` is an open lattice. -/
theorem isOpenLattice_range
    (hM : ∀ s : S, (((s : R) • ⊤ : Submodule R M) : Set M) ∈ 𝓝 (0 : M)) :
    IsOpenLattice S f (LinearMap.range f) where
  exists_smul_mem v := IsLocalizedModule.exists_integer_multiple S f v
  isOpen_setOf_mk'_mem s := by
    -- the submodule `{m | f m / s ∈ f(M)}` contains the neighbourhood `s • M` of zero
    rw [← IsLocalizedModule.coe_comap_mk'LinearMap]
    refine AddSubgroup.isOpen_of_mem_nhds
      ((LinearMap.range f).comap (IsLocalizedModule.mk'LinearMap f s)).toAddSubgroup
      (mem_of_superset (hM s) fun m hm ↦ ?_)
    obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hm
    simp only [Submodule.coe_toAddSubgroup, SetLike.mem_coe, Submodule.mem_comap,
      IsLocalizedModule.mk'LinearMap_apply]
    rw [← Submonoid.smul_def, IsLocalizedModule.mk'_cancel]
    exact LinearMap.mem_range_self f m

/-- **The image of an adic module is open** in its localization with the lattice topology, if
every `s • M` with `s ∈ S` is a neighbourhood of zero in `M`. -/
theorem isOpen_range_latticeTopology
    (hM : ∀ s : S, (((s : R) • ⊤ : Submodule R M) : Set M) ∈ 𝓝 (0 : M)) :
    IsOpen[latticeTopology S f] (Set.range f) := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  rw [← LinearMap.coe_range, ← Submodule.coe_toAddSubgroup]
  exact AddSubgroup.isOpen_of_mem_nhds _
    ((hasBasis_nhds_zero_latticeTopology S f).mem_of_mem (isOpenLattice_range hM))

/-- **The lattice topology of an adic module.** If the submodules `s • M` with `s ∈ S` form a
basis of neighbourhoods of zero in `M`, then the submodules `s • f(M)` form a basis of
neighbourhoods of zero in the localization `V` with the lattice topology. -/
theorem _root_.Filter.HasBasis.nhds_zero_latticeTopology_smul_range
    (hM : (𝓝 (0 : M)).HasBasis (fun _ : S ↦ True) fun s ↦ ((s : R) • ⊤ : Submodule R M)) :
    (@nhds V (latticeTopology S f) 0).HasBasis (fun _ : S ↦ True)
      fun s ↦ ((s : R) • LinearMap.range f : Submodule R V) := by
  refine (hasBasis_nhds_zero_latticeTopology S f).to_hasBasis (fun Ω hΩ ↦ ?_)
    fun s _ ↦ ⟨_, (isOpenLattice_range fun t ↦ hM.mem_of_mem trivial).smul s, subset_rfl⟩
  -- the open preimage `f⁻¹(Ω)` contains some `s • M`, so `Ω` contains `s • f(M)`
  obtain ⟨s, -, hs⟩ := hM.mem_iff.1 (hΩ.isOpen_preimage.mem_nhds (by simp))
  refine ⟨s, trivial, ?_⟩
  rw [LinearMap.range_eq_map, ← Submodule.map_pointwise_smul]
  exact Submodule.map_le_iff_le_comap.2 hs

/-- **The lattice topology of a finitely generated adic module is Hausdorff.** Let `R` be
noetherian, the image `f(M)` finitely generated (for instance `M` finitely generated), and suppose
every `s • M` with `s ∈ S` is a neighbourhood of zero in `M` and some `s₀ ∈ S` lies in the Jacobson
radical of `R`. Then the localization `V` of `M` at `S` is Hausdorff for the lattice topology. -/
theorem t2Space_latticeTopology [IsNoetherianRing R] [Module.Finite R (LinearMap.range f)]
    (hM : ∀ s : S, (((s : R) • ⊤ : Submodule R M) : Set M) ∈ 𝓝 (0 : M)) {s₀ : R} (hs₀ : s₀ ∈ S)
    (hj : s₀ ∈ Ring.jacobson R) : @T2Space V (latticeTopology S f) := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun v hv ↦ ?_
  -- by Krull's intersection theorem for `f(M)`, some `s₀ ^ n • f(M)` does not contain `v`
  suffices h : ∃ n, v ∉ (s₀ ^ n • LinearMap.range f : Submodule R V) by
    obtain ⟨n, hn⟩ := h
    exact ⟨_, (hasBasis_nhds_zero_latticeTopology S f).mem_of_mem
      ((isOpenLattice_range hM).smul ⟨s₀ ^ n, pow_mem hs₀ n⟩), hn⟩
  by_contra! h
  have hvM : v ∈ LinearMap.range f := by simpa using h 0
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (Ideal.span {s₀})
    (M := LinearMap.range f) ((Ideal.span_singleton_le_iff_mem _).2 hj)
  have hmem : (⟨v, hvM⟩ : LinearMap.range f) ∈ (⨅ i : ℕ, Ideal.span {s₀} ^ i • ⊤ :
      Submodule R (LinearMap.range f)) := by
    refine Submodule.mem_iInf _ |>.2 fun n ↦ ?_
    rw [Submodule.mem_smul_top_iff, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact h n
  rw [hK, Submodule.mem_bot] at hmem
  exact hv (congrArg Subtype.val hmem)

/-- **The rationalization of a finitely generated adic module.** Let `R` be noetherian, the image
`f(M)` finitely generated (for instance `M` finitely generated), every `s • M` with `s ∈ S` a
neighbourhood of zero in `M`, and some element of `S` in the Jacobson radical of `R`. Let `K` be a
complete nontrivially normed field which is a localization of `R` at `S` in which the image of `R`
is a neighbourhood of zero, such as `ℤ_ℓ ⊆ ℚ_ℓ`. Then the localization `V` of `M`, a
finite-dimensional `K`-vector space spanned by generators of `f(M)`, carries its module topology as
lattice topology: this is its unique Hausdorff topology making it a topological `K`-vector space. -/
theorem isModuleTopology_latticeTopology (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [Algebra R K] [IsLocalization S K] [Module K V] [IsScalarTower R K V]
    (hK : Set.range (algebraMap R K) ∈ 𝓝 (0 : K)) [IsNoetherianRing R]
    [Module.Finite R (LinearMap.range f)]
    (hM : ∀ s : S, (((s : R) • ⊤ : Submodule R M) : Set M) ∈ 𝓝 (0 : M)) {s₀ : R} (hs₀ : s₀ ∈ S)
    (hj : s₀ ∈ Ring.jacobson R) : @IsModuleTopology K _ V _ _ (latticeTopology S f) := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  have := continuousSMul_latticeTopology S f K hK
  have := t2Space_latticeTopology (f := f) hM hs₀ hj
  -- generators of `f(M)` over `R` span `V` over `K`
  have : FiniteDimensional K V := by
    have hspan : Submodule.span K (LinearMap.range f : Set V) = ⊤ := by
      rw [LinearMap.coe_range, ← Set.image_univ]
      exact span_eq_top_of_isLocalizedModule (Rₛ := K) S f Submodule.span_univ
    exact Module.finite_def.2 (hspan ▸ (Module.Finite.iff_fg.1 ‹_›).span (A := K))
  exact isModuleTopologyOfFiniteDimensional

end TauCeti
