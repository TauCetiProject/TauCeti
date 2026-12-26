/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.LatticeTopology

/-!
# The lattice topology on the localization of a finite module

Let `f : M → V` be a localization of an `R`-module `M` at a submonoid `S` of `R`, and give `V`
the lattice topology `TauCeti.latticeTopology S f`. In general `V` need not be Hausdorff. This
file shows that it is when the topology of `M` is at least as fine as the `S`-adic one, `M` is
finite over a noetherian ring `R`, and some element of `S` lies in the Jacobson radical of `R`.
If moreover `K` is a complete nontrivially normed field as below, then the lattice topology is the
unique Hausdorff vector-space topology on `V` over `K`. The motivating case is `R = ℤ_ℓ`, `S`
the powers of `ℓ` and `K = ℚ_ℓ`, for a finitely generated `ℓ`-adic cohomology group `M` with its
`ℓ`-adic topology.

The hypothesis on the topology of `M` is that the multiples `s • M` for `s ∈ S` are open, that is,
the topology of `M` is at least as fine as the `S`-adic one. For a finite module over a
topological ring in which the ideals `s • R` are open, such as `ℤ_ℓ`, this holds for the module
topology (`IsModuleTopology.isOpen_smul_top`).

* Under this hypothesis alone, the image `f M` is an open lattice
  (`TauCeti.isOpenLattice_range`, in `TauCeti.Topology.Algebra.Module.LatticeTopology`).
* If moreover `R` is noetherian, `M` is finite, and some `s ∈ S` lies in the Jacobson radical of
  `R` (for instance `ℓ` in `ℤ_ℓ`), then the lattice topology is Hausdorff
  (`TauCeti.t2Space_latticeTopology`): the open lattices `sⁿ • f M` meet in zero by Krull's
  intersection theorem `Ideal.iInf_pow_smul_eq_bot_of_le_jacobson`, applied to the finite
  `R`-module `f M`.
* If finally `K` is a complete nontrivially normed field which is a localization of `R` at `S`
  and in which `R` is a neighbourhood of zero (as for `ℤ_ℓ ⊆ ℚ_ℓ`), then `V` is a
  finite-dimensional Hausdorff topological `K`-vector space, so the lattice topology is the module
  topology of `V` over `K` (`TauCeti.isModuleTopology_latticeTopology`), the unique Hausdorff
  vector-space topology on `V`.

The Jacobson radical hypothesis cannot be dropped. For `R = K = ℚ_ℓ`, `S = {1}` and `M = V = ℚ_ℓ`
with the indiscrete topology, `s • M = M` is open for every `s ∈ S`, but the only open lattice is
`V` itself, so the lattice topology is indiscrete.

## Main results

* `TauCeti.t2Space_latticeTopology`: the lattice topology on the localization of a finite module
  is Hausdorff.
* `TauCeti.isModuleTopology_latticeTopology`: it is the module topology over `K`.

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, Springer (2002), §4 (lattices).
* M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley (1969),
  Corollary 10.19 (Krull's intersection theorem).
-/

public section

open Filter Topology Pointwise

namespace TauCeti

variable {R M V : Type*} [CommRing R] {S : Submonoid R}
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [SeparatelyContinuousAdd M]
  [AddCommGroup V] [Module R V] {f : M →ₗ[R] V} [IsLocalizedModule S f]

/-- **The lattice topology on the localization of a finite module is Hausdorff.** Let `f : M → V`
be a localization at `S` of a finite module `M` over a noetherian ring `R`, such that the
multiples `s • M` for `s ∈ S` are open in `M`. If some element of `S` lies in the Jacobson radical
of `R`, then `V` is Hausdorff for the lattice topology. -/
theorem t2Space_latticeTopology [IsNoetherianRing R] [Module.Finite R M]
    (hM : ∀ s : S, IsOpen ((Ideal.span {(s : R)} • ⊤ : Submodule R M) : Set M))
    (hS : ∃ s ∈ S, s ∈ Ring.jacobson R) :
    @T2Space V (latticeTopology S f) := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  obtain ⟨s, hsS, hsJ⟩ := hS
  set I := Ideal.span {s}
  set N := LinearMap.range f
  -- Krull's intersection theorem for the finite `R`-module `N = f M`
  have hKrull : (⨅ n : ℕ, I ^ n • ⊤ : Submodule R N) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_le_jacobson I
      ((Ideal.span_singleton_le_iff_mem _).2 hsJ)
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun v hv ↦ ?_
  -- some `sⁿ • N`, an open lattice, does not contain `v`
  by_contra! h
  have hmem (n : ℕ) : v ∈ (s ^ n) • N := by
    have hΩ := (isOpenLattice_range (f := f) hM).smul (⟨s, hsS⟩ ^ n)
    have := h _ ((hasBasis_nhds_zero_latticeTopology S f).mem_of_mem hΩ)
    rwa [SetLike.mem_coe, SubmonoidClass.coe_pow] at this
  obtain ⟨w, hwN, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (hmem 0)
  rw [pow_zero, one_smul] at hv hmem
  have hw : (⟨w, hwN⟩ : N) ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule R N) := by
    refine Submodule.mem_iInf _ |>.2 fun n ↦ ?_
    obtain ⟨u, huN, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (hmem n)
    have : (⟨w, hwN⟩ : N) = s ^ n • ⟨u, huN⟩ := Subtype.ext hu.symm
    rw [this, Ideal.span_singleton_pow]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  rw [hKrull, Submodule.mem_bot, Subtype.ext_iff] at hw
  exact hv hw

/-- **The lattice topology on the localization of a finite module is its unique Hausdorff
vector-space topology.** Let `f : M → V` be a localization at `S` of a finite module `M` over a
noetherian ring `R`, such that the multiples `s • M` for `s ∈ S` are open in `M` and some
element of `S` lies in the Jacobson radical of `R`. Let `K` be a complete nontrivially normed field
which is a localization of `R` at `S` and in which `R` is a neighbourhood of zero, such as
`ℤ_ℓ ⊆ ℚ_ℓ`. Then the lattice topology on `V` is the module topology over `K`. In particular, as
`V` is finite-dimensional over `K` (`Module.Finite.of_isLocalizedModule`), this is the unique
Hausdorff vector-space topology on `V` (`isModuleTopologyOfFiniteDimensional`). -/
theorem isModuleTopology_latticeTopology [IsNoetherianRing R] [Module.Finite R M]
    (hM : ∀ s : S, IsOpen ((Ideal.span {(s : R)} • ⊤ : Submodule R M) : Set M))
    (hS : ∃ s ∈ S, s ∈ Ring.jacobson R)
    (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [Algebra R K] [IsLocalization S K]
    [Module K V] [IsScalarTower R K V] (hK : Set.range (algebraMap R K) ∈ 𝓝 (0 : K)) :
    @IsModuleTopology K _ V _ _ (latticeTopology S f) := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  have := continuousSMul_latticeTopology S f K hK
  have := t2Space_latticeTopology (f := f) hM hS
  -- `V` is finite-dimensional, and a Hausdorff vector-space topology on it is the module topology.
  have : Module.Finite K V := Module.Finite.of_isLocalizedModule S f
  exact isModuleTopologyOfFiniteDimensional

end TauCeti
