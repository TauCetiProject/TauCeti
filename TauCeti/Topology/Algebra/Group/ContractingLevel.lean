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
`K = (K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, conjugation by `φ(a)` maps `K ∩ N` into itself and carries every
element of `N` into `K ∩ N` after some power, conjugation by `φ(a)⁻¹` maps `K ∩ N'` into itself and
carries every element of `N'` into `K ∩ N'` after some power, and the powers of `φ(a)⁻¹` contract
`K ∩ N'` uniformly to the identity.
These are the properties of `K` used in Casselman's study of the operator `e_K ∘ ρ(φ a)` on the
vectors of a representation fixed by `K`. The group has cofinally many of them
(`TauCeti.HasCofinalContractingLevels`) if every neighbourhood of the identity contains a compact
open contracting level whose pro-order is invertible in the ring of coefficients.

## Main definitions

* `Subgroup.IsContractingLevel`: contracting levels.
* `TauCeti.HasCofinalContractingLevels`: there are arbitrarily small compact open contracting
  levels of invertible pro-order.

## Main results

* `TauCeti.HasCofinalContractingLevels.tendsto_pow_conj`,
  `TauCeti.HasCofinalContractingLevels.tendsto_inv_pow_conj`: the powers of `φ(a)` contract `N`
  to the identity, and those of `φ(a)⁻¹` contract `N'`.
* `TauCeti.HasCofinalContractingLevels.eventually_forall_pow_conj_mem`,
  `TauCeti.HasCofinalContractingLevels.eventually_forall_inv_pow_conj_mem`: for every compact set
  `K`, the powers of `φ(a)` contract `K ∩ N` uniformly to the identity, and those of `φ(a)⁻¹`
  contract `K ∩ N'`.
* `TauCeti.HasCofinalContractingLevels.symm`: the opposite pair `N'`, `N` has cofinally many
  contracting levels for `a⁻¹`.
-/

public section

open Filter Topology

namespace TauCeti

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G]

/-- A subgroup `K` is a contracting level for the subgroups `N` and `N'` and the element `a` of `M`
if it factors as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, conjugation by `φ(a)` maps `K ∩ N` into itself and
some power of it carries any given element of `N` into `K ∩ N`, conjugation by `φ(a)⁻¹` maps
`K ∩ N'` into itself and some power of it carries any given element of `N'` into `K ∩ N'`, and the
powers of `φ(a)⁻¹` contract `K ∩ N'` uniformly to the identity. -/
structure _root_.Subgroup.IsContractingLevel (K N N' : Subgroup G) (φ : M →* G) (a : M) :
    Prop where
  /-- The Iwahori factorization of `K`. -/
  exists_eq_mul : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n'
  /-- Conjugation by `φ(a)` maps `K ∩ N` into itself. -/
  conj_mem : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N
  /-- Conjugation by `φ(a)⁻¹` maps `K ∩ N'` into itself. -/
  inv_conj_mem : ∀ n' ∈ K ⊓ N', (φ a)⁻¹ * n' * φ a ∈ K ⊓ N'
  /-- Conjugation by some power of `φ(a)` carries a given element of `N` into `K ∩ N`. -/
  exists_pow_conj_mem : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N
  /-- Conjugation by some power of `φ(a)⁻¹` carries a given element of `N'` into
  `K ∩ N'`. -/
  exists_inv_pow_conj_mem : ∀ n' ∈ N', ∃ k : ℕ, (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ K ⊓ N'
  /-- Conjugation by the powers of `φ(a)⁻¹` contracts `K ∩ N'` uniformly to the identity. -/
  exists_forall_inv_pow_conj_mem :
    ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n' ∈ K ⊓ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U

section

variable {K N N' : Subgroup G} {φ : M →* G} {a : M}

/-- A contracting level also factors in the opposite order, as `(K ∩ N') φ(φ⁻¹(K)) (K ∩ N)`. -/
theorem _root_.Subgroup.IsContractingLevel.exists_eq_mul_symm
    (hK : K.IsContractingLevel N N' φ a) {c : G} (hc : c ∈ K) :
    ∃ n' ∈ K ⊓ N', ∃ m ∈ K.comap φ, ∃ n ∈ K ⊓ N, c = n' * φ m * n := by
  obtain ⟨n, hn, m, hm, n', hn', h⟩ := hK.exists_eq_mul _ (inv_mem hc)
  exact ⟨_, inv_mem hn', _, inv_mem hm, _, inv_mem hn, by rw [← inv_inv c, h]; simp [mul_assoc]⟩

/-- The Iwahori factorization of a contracting level, forgetting that the factor in `N` belongs to
`K`. -/
theorem _root_.Subgroup.IsContractingLevel.exists_mem_eq_mul (hK : K.IsContractingLevel N N' φ a) :
    ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n' := fun c hc ↦
  (hK.exists_eq_mul c hc).imp fun _ ↦ And.imp_left fun hn ↦ (Subgroup.mem_inf.1 hn).2

/-- Conjugation by the powers of `φ(a)` maps `K ∩ N` into itself. -/
theorem _root_.Subgroup.IsContractingLevel.pow_conj_mem
    (hK : K.IsContractingLevel N N' φ a) (k : ℕ) {n : G} (hn : n ∈ K ⊓ N) :
    φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N :=
  Set.pow_mul_mul_inv_mem_of_forall (s := ((K ⊓ N : Subgroup G) : Set G)) hK.conj_mem k n hn

/-- Conjugation by the powers of `φ(a)⁻¹` maps `K ∩ N'` into itself. -/
theorem _root_.Subgroup.IsContractingLevel.inv_pow_conj_mem
    (hK : K.IsContractingLevel N N' φ a) (k : ℕ) {n' : G} (hn' : n' ∈ K ⊓ N') :
    (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ K ⊓ N' :=
  Set.inv_pow_mul_mul_mem_of_forall (s := ((K ⊓ N' : Subgroup G) : Set G)) hK.inv_conj_mem k n' hn'

/-- If conjugation by `a` maps `φ⁻¹(K)` into itself, conjugation by the powers of `φ(a)` maps
`(K ∩ N) φ(φ⁻¹(K))` into `K`. -/
theorem _root_.Subgroup.IsContractingLevel.pow_conj_mul_mem (hK : K.IsContractingLevel N N' φ a)
    (ha : ∀ m ∈ K.comap φ, a * m * a⁻¹ ∈ K.comap φ) (k : ℕ) {n : G} (hn : n ∈ K ⊓ N) {m : M}
    (hm : m ∈ K.comap φ) : φ a ^ k * (n * φ m) * (φ a ^ k)⁻¹ ∈ K := by
  have h : φ (a ^ k * m * (a ^ k)⁻¹) ∈ K :=
    Set.pow_mul_mul_inv_mem_of_forall (s := (K.comap φ : Set M)) ha k m hm
  simpa [mul_assoc] using K.mul_mem (Subgroup.mem_inf.1 (hK.pow_conj_mem k hn)).1 h

/-- Every neighbourhood of the identity contains the conjugates by `φ(a)⁻ᵏ` of all elements of
`K ∩ N'`, for all large `k`. -/
theorem _root_.Subgroup.IsContractingLevel.eventually_forall_inv_pow_conj_mem
    (hK : K.IsContractingLevel N N' φ a) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ⊓ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U := by
  obtain ⟨j, hj⟩ := hK.exists_forall_inv_pow_conj_mem U hU
  filter_upwards [eventually_ge_atTop j] with k hk n' hn'
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [pow_add, mul_inv_rev, mul_assoc] using hj _ (hK.inv_pow_conj_mem i hn')

end

/-- The subgroups `N` and `N'` of `G` have cofinally many contracting levels for `a` if every
neighbourhood of the identity contains a compact open contracting level whose pro-order is
invertible in `A`. -/
def HasCofinalContractingLevels (A : Type*) [Semiring A] (N N' : Subgroup G) (φ : M →* G) (a : M) :
    Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧
    (K : Set G) ⊆ U ∧ K.toSubgroup.IsContractingLevel N N' φ a

variable {A : Type*} [Semiring A] {N N' : Subgroup G} {φ : M →* G} {a : M}

/-- The definition of `TauCeti.HasCofinalContractingLevels`. -/
theorem hasCofinalContractingLevels_iff : HasCofinalContractingLevels A N N' φ a ↔
    ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧
      (K : Set G) ⊆ U ∧ K.toSubgroup.IsContractingLevel N N' φ a :=
  Iff.rfl

/-- If there are cofinally many contracting levels, the compact open subgroups of invertible
pro-order are cofinal. -/
theorem HasCofinalContractingLevels.hasCofinalUnitProOrder
    (h : HasCofinalContractingLevels A N N' φ a) :
    HasCofinalUnitProOrder A G :=
  hasCofinalUnitProOrder_iff.2 fun U hU ↦
    let ⟨K, hKc, hK, hKU, _⟩ := h U hU
    ⟨K, hKc, hK, hKU⟩

/-- Conjugation by the powers of `φ a` contracts every element of `N` to `1`. -/
theorem HasCofinalContractingLevels.tendsto_pow_conj
    (h : HasCofinalContractingLevels A N N' φ a) {n : G} (hn : n ∈ N) :
    Tendsto (fun k : ℕ ↦ φ a ^ k * n * (φ a ^ k)⁻¹) atTop (𝓝 1) := fun U hU ↦ by
  obtain ⟨K, -, -, hKU, hK⟩ := h U hU
  obtain ⟨j, hj⟩ := hK.exists_pow_conj_mem n hn
  exact (eventually_ge_atTop j).mono fun k hk ↦
    hKU (Subgroup.mem_inf.1 (Set.pow_mul_mul_inv_mem_of_le hK.conj_mem hk hj)).1

/-- Conjugation by the powers of `(φ a)⁻¹` contracts every element of `N'` to `1`. -/
theorem HasCofinalContractingLevels.tendsto_inv_pow_conj
    (h : HasCofinalContractingLevels A N N' φ a) {n' : G} (hn' : n' ∈ N') :
    Tendsto (fun k : ℕ ↦ (φ a ^ k)⁻¹ * n' * φ a ^ k) atTop (𝓝 1) := fun U hU ↦ by
  obtain ⟨K, -, -, hKU, hK⟩ := h U hU
  obtain ⟨j, hj⟩ := hK.exists_inv_pow_conj_mem n' hn'
  exact (eventually_ge_atTop j).mono fun k hk ↦
    hKU (Subgroup.mem_inf.1 (Set.inv_pow_mul_mul_mem_of_le hK.inv_conj_mem hk hj)).1

/-- **Uniform contraction on compact sets.** If `N` and `N'` have cofinally many contracting levels
for `a`, then for every compact set `K` and every neighbourhood of the identity, the conjugates by
`φ(a)ᵏ` of all elements of `K ∩ N` lie in that neighbourhood for all large `k`. -/
theorem HasCofinalContractingLevels.eventually_forall_pow_conj_mem [SeparatelyContinuousMul G]
    (h : HasCofinalContractingLevels A N N' φ a) {K : Set G} (hK : IsCompact K)
    {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ K ∩ N, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ U := by
  obtain ⟨L, -, -, hLU, hL⟩ := h U hU
  have hc := hK.eventually_forall_apply_mem (H := N) (W := L) (L := L.toSubgroup.toSubmonoid)
    (f := fun k : ℕ ↦ (MulAut.conj (φ a ^ k)).toMonoidHom) (l := atTop)
    (.of_forall fun k n hn ↦ (Subgroup.mem_inf.1 (hL.pow_conj_mem k hn)).1)
    fun n hn ↦ (h.tendsto_pow_conj hn.2).eventually L.mem_nhds_one
  exact hc.mono fun k hk n hn ↦ hLU (hk n hn)

/-- **The opposite pair.** If `N` and `N'` have cofinally many contracting levels for `a`, then `N'`
and `N` have cofinally many contracting levels for `a⁻¹`. -/
theorem HasCofinalContractingLevels.symm [SeparatelyContinuousMul G]
    (h : HasCofinalContractingLevels A N N' φ a) : HasCofinalContractingLevels A N' N φ a⁻¹ :=
  fun U hU ↦
    let ⟨K, hKc, hK, hKU, hKl⟩ := h U hU
    ⟨K, hKc, hK, hKU,
      { exists_eq_mul _ := hKl.exists_eq_mul_symm
        conj_mem := by simpa using hKl.inv_conj_mem
        inv_conj_mem := by simpa using hKl.conj_mem
        exists_pow_conj_mem := by simpa using hKl.exists_inv_pow_conj_mem
        exists_inv_pow_conj_mem := by simpa using hKl.exists_pow_conj_mem
        exists_forall_inv_pow_conj_mem V hV := by
          simpa using (h.eventually_forall_pow_conj_mem hKc hV).exists }⟩

/-- **Uniform contraction on compact sets**, for the opposite subgroup `N'`: the conjugates by
`φ(a)⁻ᵏ` of all elements of `K ∩ N'` lie in a given neighbourhood of the identity for all large
`k`, if `K` is compact. -/
theorem HasCofinalContractingLevels.eventually_forall_inv_pow_conj_mem [SeparatelyContinuousMul G]
    (h : HasCofinalContractingLevels A N N' φ a) {K : Set G} (hK : IsCompact K)
    {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ∩ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U := by
  simpa using h.symm.eventually_forall_pow_conj_mem hK hU

end TauCeti
