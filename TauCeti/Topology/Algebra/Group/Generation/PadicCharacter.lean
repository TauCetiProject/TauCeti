/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.Topology.Algebra.Group.Generation.ModKer

import TauCeti.NumberTheory.Padics.ProcyclicSubgroups

/-!
# Generators modulo the kernel of `ℓ`-adic characters of compact groups

For a continuous `ℓ`-adic character `κ : Γ →* ℤ_[ℓ]ˣ` of a compact group `Γ`, an element `γ : Γ`
generating `Γ` modulo `κ.ker` (`MonoidHom.IsGeneratorModKer κ γ`, defined in
`TauCeti/Topology/Algebra/Group/Generation/ModKer.lean`) always exists when `ℓ` is odd, and for
`ℓ = 2` whenever `(-1 : ℤ_[2]ˣ) ∉ κ.range` or `κ.range ⊓ U^(2) = ⊥`
(`MonoidHom.exists_isGeneratorModKer`).

This is used in Selmer-module and Galois-representation arguments to control the image of an
`ℓ`-adic character by a single topological generator modulo its kernel.

## Main results

* `MonoidHom.exists_isGeneratorModKer`: existence of a generator modulo `κ.ker` for a continuous
  character `κ : Γ →* ℤ_[ℓ]ˣ` of a compact group `Γ` (under the sharp procyclicity condition when
  `ℓ = 2`).

## Provenance

Adapted from `New.Selmer.exists_isGeneratorModKer` in `src/Lib/General/Topology.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
the sharp 2-adic condition via TauCeti's
`TauCeti.exists_topologicalClosure_zpowers_eq_iff_of_isClosed`, `PadicInt.unitsToZModPow`, and
Mathlib's `ZMod.isCyclic_units_of_prime_pow`.
-/

public section

namespace MonoidHom

/-- **Existence of a generator modulo the kernel of an `ℓ`-adic character of a compact group.**
A continuous character `κ : Γ →* ℤ_[ℓ]ˣ` from a compact group `Γ` admits `γ : Γ` such that every
closed subgroup containing `γ` and `κ.ker` is `⊤`, unconditionally for odd `ℓ` and whenever
`-1 ∉ κ.range` or `κ.range ⊓ U^(2) = ⊥` for `ℓ = 2`. -/
theorem exists_isGeneratorModKer {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_two : ℓ = 2 → (-1 : ℤ_[ℓ]ˣ) ∉ κ.range ∨ κ.range ⊓ TauCeti.unitsPrincipal ℓ 2 = ⊥) :
    ∃ γ : Γ, κ.IsGeneratorModKer γ := by
  have hrange_compact : IsCompact (κ.range : Set ℤ_[ℓ]ˣ) := by
    simpa [MonoidHom.coe_range] using isCompact_univ.image hκ
  have hex : ∃ u : ℤ_[ℓ]ˣ, (Subgroup.zpowers u).topologicalClosure = κ.range := by
    obtain hℓ | rfl := ne_or_eq ℓ 2
    · exact TauCeti.exists_topologicalClosure_zpowers_eq_of_isClosed_of_ne_two hℓ
        hrange_compact.isClosed
    · exact (TauCeti.exists_topologicalClosure_zpowers_eq_iff_of_isClosed
        hrange_compact.isClosed).mpr (hκ_two rfl)
  obtain ⟨u, hu⟩ := hex
  obtain ⟨γ, hγ⟩ : u ∈ κ.range := hu ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers u)
  exact ⟨γ, κ.isGeneratorModKer_of_topologicalClosure_zpowers_eq_range hκ (hγ.symm ▸ hu)⟩

end MonoidHom
