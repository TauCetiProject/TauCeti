/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Bases

/-!
# The neighbourhood basis of a submodules basis, and when two of them agree

Mathlib's `SubmodulesBasis B` turns a family `B : ι → Submodule R M` into a topology on `M`,
`SubmodulesBasis.topology`, by routing the family through
`SubmodulesBasis.toModuleFilterBasis`. That route leaves the neighbourhoods of `0` indexed by
*sets* `U` carrying a proof `∃ i, U = B i` rather than by `ι`. This file adds the `ι`-indexed
form, which Mathlib already has one level down for subgroups as
`RingSubgroupsBasis.hasBasis_nhds_zero`, and the comparison it makes routine: two submodule
bases on the same module induce the same topology exactly when they are mutually cofinal.

## Main results

* `Directed.submodulesBasis` constructs a submodules basis from a downward directed family
  over a discrete commutative ring.
* `SubmodulesBasis.hasBasis_nhds_zero`: the family is itself a neighbourhood basis at `0` for
  the topology it induces — a set is a neighbourhood of `0` exactly when it contains some
  `B i`.
* `SubmodulesBasis.topology_eq_iff`: two submodule bases, possibly over different scalar rings,
  induce the same topology if and only if they are mutually cofinal.

## References

* Mathlib's `Mathlib/Topology/Algebra/Nonarchimedean/Bases.lean`, whose
  `RingSubgroupsBasis.hasBasis_nhds_zero` is the model for `SubmodulesBasis.hasBasis_nhds_zero`.
-/

public section

/-- Over a discrete commutative ring, a downward directed family of submodules forms a basis
in the sense of `SubmodulesBasis`.
In particular, this applies to a decreasing filtration via `Antitone.directed_ge`. -/
theorem Directed.submodulesBasis {ι R M : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] [AddCommGroup M] [Module R M] {B : ι → Submodule R M}
    (hB : Directed (· ≥ ·) B) : SubmodulesBasis B where
  inter i j := by simpa only [le_inf_iff] using hB i j
  smul m i := by simp [nhds_discrete]

namespace SubmodulesBasis

variable {ι ι' R R' M : Type*} [CommRing R] [TopologicalSpace R] [CommRing R']
  [TopologicalSpace R'] [AddCommGroup M] [Module R M] [Module R' M]
  {B : ι → Submodule R M} {B' : ι' → Submodule R' M}

/-- **The family is a neighbourhood basis at `0`**, indexed by `ι`: a set is a neighbourhood of
`0` for the induced topology exactly when it contains some `B i`.

Mathlib reaches the same filter only through `SubmodulesBasis.toModuleFilterBasis`, whose basis
is indexed by the sets `U` with `∃ i, U = B i`; this is the `ι`-indexed form, mirroring
`RingSubgroupsBasis.hasBasis_nhds_zero`. -/
theorem hasBasis_nhds_zero [Nonempty ι] (hB : SubmodulesBasis B) :
    (@nhds M hB.topology 0).HasBasis (fun _ : ι ↦ True) fun i ↦ (B i : Set M) :=
  hB.toModuleFilterBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.to_hasBasis
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, trivial, subset_rfl⟩)
    (fun i _ ↦ ⟨B i, ⟨i, rfl⟩, subset_rfl⟩)

/-- **Submodule bases induce the same topology exactly when they are mutually cofinal**: every
`B i` contains some `B' j` and every `B' j` contains some `B i`. Both families are neighbourhood
bases at `0` of additive group topologies, so equal topologies amount to equal neighbourhood
filters at `0`, which is mutual cofinality.

The two families may be submodules over different scalar rings `R` and `R'`: only their
underlying sets in `M` are compared. No relation between the index types is needed, and neither
family need be antitone. -/
theorem topology_eq_iff [Nonempty ι] [Nonempty ι'] (hB : SubmodulesBasis B)
    (hB' : SubmodulesBasis B') : hB.topology = hB'.topology ↔
      (∀ j, ∃ i, (B i : Set M) ⊆ B' j) ∧ ∀ i, ∃ j, (B' j : Set M) ⊆ B i := by
  rw [IsTopologicalAddGroup.ext_iff inferInstance inferInstance, le_antisymm_iff,
    hB.hasBasis_nhds_zero.le_basis_iff hB'.hasBasis_nhds_zero,
    hB'.hasBasis_nhds_zero.le_basis_iff hB.hasBasis_nhds_zero]
  simp only [forall_const, true_and]

end SubmodulesBasis
