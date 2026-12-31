/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.Group.Semiconj

/-!
# Contracting levels for a pair of subgroups

Let `N` and `N'` be subgroups of a topological group `G`, let `φ : M → G` be a homomorphism and `a`
an element of `M`. In the motivating example `G` is a reductive group over a nonarchimedean local
field, `N` and `N'` are the unipotent radicals of two opposite parabolic subgroups, `M` is their
common Levi factor, and `a` is a central element of `M` that contracts `N`.

A subgroup `K` is a **contracting level** if it has an Iwahori factorization
`K = (K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, conjugation by `φ(a)` maps `K ∩ N` into itself and its powers move
every element of `N` into `K`, and the same holds for `φ(a)⁻¹` and `N'`, uniformly on `K ∩ N'`.
These are the properties of `K` used in Casselman's study of the operator `e_K ∘ ρ(φ a)` on the
vectors of a representation fixed by `K`. The group has cofinally many of them
(`TauCeti.HasContractingLevels`) if every neighbourhood of the identity contains a compact open
contracting level whose pro-order is invertible in the ring of coefficients.

## Main definitions

* `Subgroup.IsContractingLevel`: contracting levels.
* `TauCeti.HasContractingLevels`: there are arbitrarily small compact open contracting levels of
  invertible pro-order.

## Main results

* `TauCeti.HasContractingLevels.tendsto_pow_conj`,
  `TauCeti.HasContractingLevels.tendsto_inv_pow_conj`: the powers of `φ(a)` contract `N` to the
  identity, and those of `φ(a)⁻¹` contract `N'`.
-/

public section

open Filter Topology

namespace TauCeti

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G]

/-- A subgroup `K` is a contracting level for the subgroups `N` and `N'` and the element `a` of `M`
if it factors as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, conjugation by `φ(a)` maps `K ∩ N` into itself and
its powers move every element of `N` into `K`, and conjugation by `φ(a)⁻¹` does the same for `N'`
and contracts `K ∩ N'` uniformly to the identity. -/
structure _root_.Subgroup.IsContractingLevel (K N N' : Subgroup G) (φ : M →* G) (a : M) :
    Prop where
  /-- The Iwahori factorization of `K`. -/
  exists_eq_mul : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n'
  /-- Conjugation by `φ(a)` maps `K ∩ N` into itself. -/
  conj_mem : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N
  /-- Conjugation by `φ(a)⁻¹` maps `K ∩ N'` into itself. -/
  inv_conj_mem : ∀ n' ∈ K ⊓ N', (φ a)⁻¹ * n' * φ a ∈ K ⊓ N'
  /-- Conjugation by some power of `φ(a)` moves a given element of `N` into `K`. -/
  exists_pow_conj_mem : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N
  /-- Conjugation by some power of `φ(a)⁻¹` moves a given element of `N'` into `K`. -/
  exists_inv_pow_conj_mem : ∀ n' ∈ N', ∃ k : ℕ, (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ K ⊓ N'
  /-- Conjugation by the powers of `φ(a)⁻¹` contracts `K ∩ N'` uniformly to the identity. -/
  exists_forall_inv_pow_conj_mem :
    ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n' ∈ K ⊓ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U

/-- The subgroups `N` and `N'` of `G` have cofinally many contracting levels for `a` if every
neighbourhood of the identity contains a compact open contracting level whose pro-order is
invertible in `A`. -/
def HasContractingLevels (A : Type*) [Semiring A] (N N' : Subgroup G) (φ : M →* G) (a : M) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧
    (K : Set G) ⊆ U ∧ K.toSubgroup.IsContractingLevel N N' φ a

variable {A : Type*} [Semiring A] {N N' : Subgroup G} {φ : M →* G} {a : M}

/-- The definition of `TauCeti.HasContractingLevels`. -/
theorem hasContractingLevels_iff : HasContractingLevels A N N' φ a ↔
    ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧
      (K : Set G) ⊆ U ∧ K.toSubgroup.IsContractingLevel N N' φ a :=
  Iff.rfl

/-- If there are cofinally many contracting levels, the compact open subgroups of invertible
pro-order are cofinal. -/
theorem HasContractingLevels.hasCofinalUnitProOrder (h : HasContractingLevels A N N' φ a) :
    HasCofinalUnitProOrder A G :=
  hasCofinalUnitProOrder_iff.2 fun U hU ↦
    let ⟨K, hKc, hK, hKU, _⟩ := h U hU
    ⟨K, hKc, hK, hKU⟩

/-- Conjugation by the powers of `φ a` contracts every element of `N` to `1`. -/
theorem HasContractingLevels.tendsto_pow_conj (h : HasContractingLevels A N N' φ a) {n : G}
    (hn : n ∈ N) : Tendsto (fun k : ℕ ↦ φ a ^ k * n * (φ a ^ k)⁻¹) atTop (𝓝 1) := fun U hU ↦ by
  obtain ⟨K, -, -, hKU, hK⟩ := h U hU
  obtain ⟨j, hj⟩ := hK.exists_pow_conj_mem n hn
  refine mem_map.2 (mem_of_superset (Ici_mem_atTop j) fun k hk ↦
    hKU (OpenSubgroup.mem_toSubgroup.1 ?_))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Set.mem_Ici.1 hk)
  have := (Subgroup.mem_inf.1 (Set.pow_mul_mul_inv_mem_of_forall
    (s := ((K.toSubgroup ⊓ N : Subgroup G) : Set G)) hK.conj_mem i _ hj)).1
  simpa only [pow_add, mul_inv_rev, mul_assoc] using this

/-- Conjugation by the powers of `(φ a)⁻¹` contracts every element of `N'` to `1`. -/
theorem HasContractingLevels.tendsto_inv_pow_conj (h : HasContractingLevels A N N' φ a) {n' : G}
    (hn' : n' ∈ N') : Tendsto (fun k : ℕ ↦ (φ a ^ k)⁻¹ * n' * φ a ^ k) atTop (𝓝 1) := fun U hU ↦ by
  obtain ⟨K, -, -, hKU, hK⟩ := h U hU
  obtain ⟨j, hj⟩ := hK.exists_inv_pow_conj_mem n' hn'
  refine mem_map.2 (mem_of_superset (Ici_mem_atTop j) fun k hk ↦
    hKU (OpenSubgroup.mem_toSubgroup.1 ?_))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Set.mem_Ici.1 hk)
  have := (Subgroup.mem_inf.1 (Set.inv_pow_mul_mul_mem_of_forall
    (s := ((K.toSubgroup ⊓ N' : Subgroup G) : Set G)) hK.inv_conj_mem i _ hj)).1
  simpa only [pow_add, mul_inv_rev, mul_assoc] using this

end TauCeti
