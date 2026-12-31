/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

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
* `TauCeti.HasCofinalContractingLevels.eventually_forall_inv_pow_conj_mem`: the powers of `φ(a)⁻¹`
  contract `K ∩ N'` uniformly to the identity for every compact subgroup `K`.
* `Subgroup.exists_eq_mul_forall_inv_pow_conj_mem`: an Iwahori factorization that is stable under
  conjugation writes each element of `K` as a product `x * y` such that `φ(a)` conjugates `x` into
  `K` and every power of `φ(a)⁻¹` conjugates `y` into `K`.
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

omit [TopologicalSpace G] in
/-- If a set is stable under conjugation by `t` and contains the conjugate of `n` by some power
of `t`, it contains the conjugates of `n` by all large powers of `t`. -/
theorem _root_.Set.eventually_pow_mul_mul_inv_mem {s : Set G} {t n : G}
    (h : ∀ x ∈ s, t * x * t⁻¹ ∈ s) (hn : ∃ j : ℕ, t ^ j * n * (t ^ j)⁻¹ ∈ s) :
    ∀ᶠ k : ℕ in atTop, t ^ k * n * (t ^ k)⁻¹ ∈ s := by
  obtain ⟨j, hj⟩ := hn
  filter_upwards [eventually_ge_atTop j] with k hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [pow_add, mul_inv_rev, mul_assoc] using Set.pow_mul_mul_inv_mem_of_forall h i _ hj

omit [TopologicalSpace G] in
/-- Conjugation by a central element maps every subgroup into itself. -/
theorem _root_.Subgroup.mul_mul_inv_mem_of_mem_center {S : Subgroup G} {t : G}
    (ht : t ∈ Subgroup.center G) : ∀ x ∈ S, t * x * t⁻¹ ∈ S :=
  fun x ↦ (Subgroup.mem_normalizer_iff.1 (Subgroup.center_le_normalizer _ ht) x).1

omit [TopologicalSpace G] in
/-- Conjugation by the inverse of a central element maps every subgroup into itself. -/
theorem _root_.Subgroup.inv_mul_mul_mem_of_mem_center {S : Subgroup G} {t : G}
    (ht : t ∈ Subgroup.center G) : ∀ x ∈ S, t⁻¹ * x * t ∈ S :=
  fun x ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ ht) x).1

omit [TopologicalSpace G] in
/-- Let `K` factor as `(K ∩ N) φ(φ⁻¹(K)) L` with `L ⊆ K`, let conjugation by `a⁻¹` preserve `φ⁻¹(K)`
and conjugation by `φ(a)⁻¹` preserve `L`, and let conjugation by `φ(a)` preserve `K ∩ N`. Then every
element of `K` is a product `x * y` such that `φ(a)` conjugates `x` into `K` and all powers of
`φ(a)⁻¹` conjugate `y` into `K`. -/
theorem _root_.Subgroup.exists_eq_mul_forall_inv_pow_conj_mem {K N : Subgroup G} {φ : M →* G}
    {L : Set G} {a : M}
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L) :
    ∀ c ∈ K, ∃ x y : G, c = x * y ∧ φ a * x * (φ a)⁻¹ ∈ K ∧
      ∀ k : ℕ, (φ a ^ k)⁻¹ * y * φ a ^ k ∈ K := by
  intro c hc
  obtain ⟨n, hn, m, hm, l, hl, rfl⟩ := hdec c hc
  refine ⟨n, φ m * l, mul_assoc _ _ _, (Subgroup.mem_inf.1 (haN n hn)).left, fun k ↦ ?_⟩
  have h₁ : φ ((a ^ k)⁻¹ * m * a ^ k) ∈ K :=
    Set.inv_pow_mul_mul_mem_of_forall (s := (K.comap φ : Set M)) ha k m hm
  have h₂ := hLK (Set.inv_pow_mul_mul_mem_of_forall hL k l hl)
  simpa [mul_assoc] using K.mul_mem h₁ h₂

section

variable {K N N' : Subgroup G} {φ : M →* G} {a : M}

/-- A contracting level also factors in the opposite order, as `(K ∩ N') φ(φ⁻¹(K)) (K ∩ N)`. -/
theorem _root_.Subgroup.IsContractingLevel.exists_eq_mul_symm
    (hK : K.IsContractingLevel N N' φ a) {c : G} (hc : c ∈ K) :
    ∃ n' ∈ K ⊓ N', ∃ m ∈ K.comap φ, ∃ n ∈ K ⊓ N, c = n' * φ m * n := by
  obtain ⟨n, hn, m, hm, n', hn', h⟩ := hK.exists_eq_mul _ (inv_mem hc)
  exact ⟨_, inv_mem hn', _, inv_mem hm, _, inv_mem hn, by rw [← inv_inv c, h]; simp [mul_assoc]⟩

/-- Conjugation by `φ(a⁻¹)` maps `K ∩ N'` into itself. -/
theorem _root_.Subgroup.IsContractingLevel.map_inv_conj_mem
    (hK : K.IsContractingLevel N N' φ a) :
    ∀ n' ∈ K ⊓ N', φ a⁻¹ * n' * (φ a⁻¹)⁻¹ ∈ K ⊓ N' := by
  simpa using hK.inv_conj_mem

/-- Conjugation by the inverse of `φ(a⁻¹)` maps `K ∩ N` into itself. -/
theorem _root_.Subgroup.IsContractingLevel.inv_map_inv_conj_mem
    (hK : K.IsContractingLevel N N' φ a) :
    ∀ n ∈ K ⊓ N, (φ a⁻¹)⁻¹ * n * φ a⁻¹ ∈ K ⊓ N := by
  simpa using hK.conj_mem

/-- Conjugation by some power of `φ(a⁻¹)` carries a given element of `N'` into `K ∩ N'`. -/
theorem _root_.Subgroup.IsContractingLevel.exists_map_inv_pow_conj_mem
    (hK : K.IsContractingLevel N N' φ a) :
    ∀ n' ∈ N', ∃ k : ℕ, φ a⁻¹ ^ k * n' * (φ a⁻¹ ^ k)⁻¹ ∈ K ⊓ N' := by
  simpa using hK.exists_inv_pow_conj_mem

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
  have h' : ∀ᶠ k : ℕ in atTop, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K.toSubgroup ⊓ N :=
    Set.eventually_pow_mul_mul_inv_mem hK.conj_mem (hK.exists_pow_conj_mem n hn)
  exact h'.mono fun k hk ↦ hKU (Subgroup.mem_inf.1 hk).1

/-- Conjugation by the powers of `(φ a)⁻¹` contracts every element of `N'` to `1`. -/
theorem HasCofinalContractingLevels.tendsto_inv_pow_conj
    (h : HasCofinalContractingLevels A N N' φ a) {n' : G} (hn' : n' ∈ N') :
    Tendsto (fun k : ℕ ↦ (φ a ^ k)⁻¹ * n' * φ a ^ k) atTop (𝓝 1) := fun U hU ↦ by
  obtain ⟨K, -, -, hKU, hK⟩ := h U hU
  have h' : ∀ᶠ k : ℕ in atTop, (φ a)⁻¹ ^ k * n' * ((φ a)⁻¹ ^ k)⁻¹ ∈ K.toSubgroup ⊓ N' :=
    Set.eventually_pow_mul_mul_inv_mem (by simpa using hK.inv_conj_mem)
      (by simpa using hK.exists_inv_pow_conj_mem n' hn')
  simp only [inv_pow, inv_inv] at h'
  exact h'.mono fun k hk ↦ hKU (Subgroup.mem_inf.1 hk).1

/-- **Uniform contraction on compact subgroups.** If `N` and `N'` have cofinally many contracting
levels for `a`, then for every compact subgroup `K` and every neighbourhood of the identity, the
conjugates by `φ(a)⁻ᵏ` of all elements of `K ∩ N'` lie in that neighbourhood for all large `k`. The
subgroup `K` need not be a contracting level for `a`. -/
theorem HasCofinalContractingLevels.eventually_forall_inv_pow_conj_mem [SeparatelyContinuousMul G]
    (h : HasCofinalContractingLevels A N N' φ a) {K : Subgroup G} (hK : IsCompact (K : Set G))
    {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ⊓ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U := by
  obtain ⟨L, -, -, hLU, hL⟩ := h U hU
  -- `L ∩ K ∩ N'` has finite index in `K ∩ N'`. Powers of `φ(a)⁻¹` preserve `L ∩ N'` and carry the
  -- finitely many coset representatives into `L`.
  have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact L.isOpen hK
  have := Subgroup.isFiniteRelIndex_of_le_right L.toSubgroup (inf_le_left : K ⊓ N' ≤ K)
  have hrep (q : ↥(K ⊓ N') ⧸ L.toSubgroup.subgroupOf (K ⊓ N')) :=
    (h.tendsto_inv_pow_conj (Subgroup.mem_inf.1 q.out.property).2).eventually L.mem_nhds_one
  filter_upwards [eventually_all.2 hrep] with k hk n' hn'
  let q : ↥(K ⊓ N') ⧸ L.toSubgroup.subgroupOf (K ⊓ N') := QuotientGroup.mk ⟨n', hn'⟩
  have hq : q.out⁻¹ * ⟨n', hn'⟩ ∈ L.toSubgroup.subgroupOf (K ⊓ N') :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
  have hu : (q.out : G)⁻¹ * n' ∈ L.toSubgroup ⊓ N' :=
    ⟨Subgroup.mem_subgroupOf.1 hq,
      N'.mul_mem (N'.inv_mem (Subgroup.mem_inf.1 q.out.property).2) (Subgroup.mem_inf.1 hn').2⟩
  refine hLU ?_
  simpa [mul_assoc] using mul_mem (hk q) (Subgroup.mem_inf.1 (hL.inv_pow_conj_mem k hu)).1

end TauCeti
