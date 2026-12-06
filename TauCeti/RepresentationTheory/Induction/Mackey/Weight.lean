/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.StabilizerWeight

/-!
# Equivariant coset weights from Mackey stabilizers

This file specializes the general orbit-weight theorem
`MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` (for an arbitrary `K`-action on `X`
under the pointwise divisibility condition `Nat.card (((stabilizer K q).map π).comap ψ) ∣ c`) to
coset spaces `G ⧸ Γ` when `ψ : Δ →* Q` is injective and `c` is divisible by the order of every
Mackey stabilizer `Γ ∩ g K g⁻¹` (`MonoidHom.exists_sum_eq_of_natCard_mackeySubgroup_dvd`).

## Main results

* `MonoidHom.exists_sum_eq_of_natCard_mackeySubgroup_dvd`: specialization of
  `MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` to `X = G ⧸ Γ` when `ψ` is
  injective and `c` is divisible by the order of every Mackey stabilizer `Γ ∩ g K g⁻¹`.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181, §3.

## Provenance

Specializes `MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` (from
`TauCeti.GroupTheory.GroupAction.Orbit.StabilizerWeight`, adapted from
`New.Patching.BaseLevel.exists_orbit_weight` in `grh/src/Lib/GaloisRep/TaylorWiles.lean` of
`grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC) to coset spaces `G ⧸ Γ` via Mackey stabilizers.
-/

public section

open TauCeti

namespace MonoidHom

/-- Specialization of `exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` when `ψ` is injective and
`c` is a common multiple of the orders of all Mackey stabilizers `Γ ∩ g K g⁻¹`. -/
theorem exists_sum_eq_of_natCard_mackeySubgroup_dvd {G Q Δ : Type*} [Group G] [Group Q] [Group Δ]
    [Fintype Δ] {Γ K : Subgroup G} (π : K →* Q) {ψ : Δ →* Q} (hψ : Function.Injective ψ)
    {c : ℕ} (h_aut : ∀ g : G, Nat.card (mackeySubgroup g K Γ) ∣ c) :
    ∃ u : G ⧸ Γ → Δ → ℕ,
      (∀ (q : G ⧸ Γ) (y : K) (d : Δ), π y = ψ d⁻¹ → u (y⁻¹ • q) 1 = u q d) ∧
      ∀ q : G ⧸ Γ, ∑ d : Δ, u q d = c :=
  exists_sum_eq_of_natCard_comap_map_stabilizer_dvd π fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (natCard_comap_map_stabilizer_dvd π hψ g).trans (h_aut g⁻¹)

end MonoidHom
