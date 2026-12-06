/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Equivariant coset weights from Mackey stabilizers

Given subgroups `Γ, K ≤ G`, a homomorphism `π : K →* Q`, an injective homomorphism `ψ : Δ →* Q`
from a finite group `Δ`, and a natural number `c` divisible by the order of every Mackey
stabilizer `Γ ∩ g K g⁻¹`, we construct an equivariant `ℕ`-valued weight on `G ⧸ Γ` summing to `c`
over `Δ` (`MonoidHom.exists_sum_eq_of_natCard_mackeySubgroup_dvd`).

This construction is purely group-theoretic and independent of representations; it is consumed by
`TauCeti.RepresentationTheory.Coinduced.Higman` to build Higman operators on coinduced
representations.

## Main results

* `MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd`: existence of an equivariant
  `ℕ`-valued weight `u : X → Δ → ℕ` for any `K`-action on `X`, summing to `c` over `Δ` under
  the sharp divisibility hypothesis `Nat.card (((stabilizer K q).map π).comap ψ) ∣ c`.
* `MonoidHom.exists_sum_eq_of_natCard_mackeySubgroup_dvd`: specialization to `X = G ⧸ Γ` when
  `ψ` is injective and `c` is divisible by the order of every Mackey stabilizer `Γ ∩ g K g⁻¹`.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181, §3.

## Provenance

Adapted and generalized from `New.Patching.BaseLevel.exists_orbit_weight` in
`grh/src/Lib/GaloisRep/TaylorWiles.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), there stated for complex algebraic modular forms on
definite unitary groups.
-/

public section

open MulAction Subgroup TauCeti

namespace MonoidHom

/-- If `K` acts on `X`, `π : K →* Q` and `ψ : Δ →* Q` are homomorphisms with `Δ` finite, and `c`
is divisible by `Nat.card (((stabilizer K q).map π).comap ψ)` for every `q : X`, then there is an
`ℕ`-valued weight `u : X → Δ → ℕ` satisfying `u (y⁻¹ • q) 1 = u q d` whenever `π y = ψ d⁻¹` and
`∑ d : Δ, u q d = c` for every `q : X`. -/
theorem exists_sum_eq_of_natCard_comap_map_stabilizer_dvd {K Q Δ X : Type*} [Group K] [Group Q]
    [Group Δ] [Fintype Δ] [MulAction K X] (π : K →* Q) {ψ : Δ →* Q} {c : ℕ}
    (h_dvd : ∀ q : X, Nat.card (((stabilizer K q).map π).comap ψ) ∣ c) :
    ∃ u : X → Δ → ℕ,
      (∀ (q : X) (y : K) (d : Δ), π y = ψ d⁻¹ → u (y⁻¹ • q) 1 = u q d) ∧
      ∀ q : X, ∑ d : Δ, u q d = c := by
  classical
  have h_out : ∀ a : X, ∃ x : ψ.range.comap π,
      x • a = Quotient.out (Quotient.mk (orbitRel (ψ.range.comap π) X) a) := fun a ↦
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.mk_out (s := orbitRel (ψ.range.comap π) X) a))
  choose x hx using h_out
  let A (q : X) : Subgroup Q := (stabilizer K ((x q).val • q)).map π
  refine ⟨fun q d ↦ if π (x q).val / ψ d ∈ A q then c / Nat.card ((A q).comap ψ) else 0,
    fun q y d hy ↦ ?_, fun q ↦ ?_⟩
  · have h_point : (x (y⁻¹ • q)).val • y⁻¹ • q = (x q).val • q := by
      simp only [← Subgroup.smul_def, hx]
      have hy_mem : y ∈ ψ.range.comap π := ⟨d⁻¹, hy.symm⟩
      refine congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.mpr ?_))
      exact MulAction.mem_orbit_iff.mpr
        ⟨(⟨y, hy_mem⟩ : ψ.range.comap π)⁻¹, by simp [Subgroup.smul_def]⟩
    have hA : A (y⁻¹ • q) = A q := by
      simp only [A, h_point]
    have h_stab : (x (y⁻¹ • q)).val * y⁻¹ / (x q).val ∈ stabilizer K ((x q).val • q) := by
      simp [mul_smul, h_point, division_def]
    have h_mem : π ((x (y⁻¹ • q)).val * y⁻¹ / (x q).val) ∈ A q := mem_map_of_mem π h_stab
    have h_eq : π ((x (y⁻¹ • q)).val * y⁻¹ / (x q).val) * (π (x q).val / ψ d) =
        π (x (y⁻¹ • q)).val / ψ 1 := by
      simp [hy, div_eq_mul_inv, mul_assoc]
    have h_iff : π (x (y⁻¹ • q)).val / ψ 1 ∈ A (y⁻¹ • q) ↔ π (x q).val / ψ d ∈ A q := by
      rw [hA, ← h_eq, mul_mem_cancel_left h_mem]
    simp_rw [h_iff, hA]
  · have h_dvd' : Nat.card ((A q).comap ψ) ∣ c := h_dvd ((x q).val • q)
    obtain ⟨k, hk⟩ : ∃ k : Δ, ψ k = π (x q).val := (x q).property
    have h_cond (d : Δ) :
        π (x q).val / ψ ((Equiv.divLeft k).symm d) ∈ A q ↔ d ∈ (A q).comap ψ := by
      simp [← hk]
    rw [← (Equiv.divLeft k).symm.sum_comp]
    simp_rw [h_cond]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have h_card : (Finset.univ.filter fun d : Δ ↦ d ∈ (A q).comap ψ).card =
        Nat.card ((A q).comap ψ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h_card]
    exact Nat.mul_div_cancel' h_dvd'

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
