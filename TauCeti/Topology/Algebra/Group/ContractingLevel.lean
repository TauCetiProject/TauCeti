/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.Group.Semiconj

/-!
# Contracting levels for a pair of subgroups

Let `N` and `N'` be subgroups of a topological group `G`, let `φ : M → G` be a homomorphism and `a`
an element of `M`. In the motivating example `G` is a reductive group over a nonarchimedean local
field, `N` and `N'` are the unipotent radicals of two opposite parabolic subgroups, `M` is their
common Levi factor, and `a` is a central element of `M` that contracts `N`.

A subgroup `K` is a **contracting level** if it factors as `K = (K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, for
instance because it has an Iwahori factorization (`Subgroup.HasIwahoriFactorization`), the element
`a` is strictly positive for `K` (`Subgroup.IsStrictlyPositive`), and conjugation by `φ(a)⁻¹`
carries every element of `N'` into `K ∩ N'` after some power. Strictly positive means that
conjugation by `φ(a)` maps `K ∩ N` into itself and carries every element of `N` into `K ∩ N` after
some power, conjugation by `φ(a)⁻¹` maps `K ∩ N'` into itself, and the powers of `φ(a)⁻¹` contract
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

* `TauCeti.HasCofinalContractingLevels.tendsto_pow_conj_nhds_one`,
  `TauCeti.HasCofinalContractingLevels.tendsto_inv_pow_conj_nhds_one`: the powers of `φ(a)`
  contract `N` to the identity, and those of `φ(a)⁻¹` contract `N'`.
* `TauCeti.HasCofinalContractingLevels.eventually_forall_pow_mul_mul_inv_mem`,
  `TauCeti.HasCofinalContractingLevels.eventually_forall_inv_pow_mul_mul_mem`: for every compact set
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
if it factors as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, the element `a` is strictly positive for `K`
(`Subgroup.IsStrictlyPositive`), and conjugation by some power of `φ(a)⁻¹` carries any given element
of `N'` into `K ∩ N'`. The factors need not be unique; for an Iwahori factorization in the sense of
`Subgroup.HasIwahoriFactorization` they are. -/
structure _root_.Subgroup.IsContractingLevel (K N N' : Subgroup G) (φ : M →* G) (a : M) : Prop
    extends K.IsStrictlyPositive N N' φ a where
  /-- The factorization of `K`. -/
  exists_eq_mul : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n'
  /-- Conjugation by some power of `φ(a)⁻¹` carries a given element of `N'` into
  `K ∩ N'`. -/
  exists_inv_pow_mul_mul_mem_inf : ∀ n' ∈ N', ∃ k : ℕ, (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ K ⊓ N'

/-- The factorization of a contracting level, forgetting that the factor in `N` belongs to `K`. -/
theorem _root_.Subgroup.IsContractingLevel.exists_mem_eq_mul {K N N' : Subgroup G} {φ : M →* G}
    {a : M} (hK : K.IsContractingLevel N N' φ a) :
    ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n' := fun c hc ↦
  (hK.exists_eq_mul c hc).imp fun _ ↦ And.imp_left fun hn ↦ (Subgroup.mem_inf.1 hn).2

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
theorem HasCofinalContractingLevels.tendsto_pow_conj_nhds_one
    (h : HasCofinalContractingLevels A N N' φ a) {n : G} (hn : n ∈ N) :
    Tendsto (fun k : ℕ ↦ φ a ^ k * n * (φ a ^ k)⁻¹) atTop (𝓝 1) := fun U hU ↦ by
  obtain ⟨K, -, -, hKU, hK⟩ := h U hU
  obtain ⟨j, hj⟩ := hK.exists_pow_mul_mul_inv_mem n hn
  exact (eventually_ge_atTop j).mono fun k hk ↦
    hKU (Subgroup.mem_inf.1 (Set.pow_mul_mul_inv_mem_of_le
      (Subgroup.mem_positiveSubmonoid_iff.1 hK.mem_positiveSubmonoid).1 hk hj)).1

/-- Conjugation by the powers of `(φ a)⁻¹` contracts every element of `N'` to `1`. -/
theorem HasCofinalContractingLevels.tendsto_inv_pow_conj_nhds_one
    (h : HasCofinalContractingLevels A N N' φ a) {n' : G} (hn' : n' ∈ N') :
    Tendsto (fun k : ℕ ↦ (φ a ^ k)⁻¹ * n' * φ a ^ k) atTop (𝓝 1) := fun U hU ↦ by
  obtain ⟨K, -, -, hKU, hK⟩ := h U hU
  obtain ⟨j, hj⟩ := hK.exists_inv_pow_mul_mul_mem_inf n' hn'
  exact (eventually_ge_atTop j).mono fun k hk ↦
    hKU (Subgroup.mem_inf.1 (Set.inv_pow_mul_mul_mem_of_le
      (Subgroup.mem_positiveSubmonoid_iff.1 hK.mem_positiveSubmonoid).2 hk hj)).1

/-- **Uniform contraction on compact sets.** If `N` and `N'` have cofinally many contracting levels
for `a`, then for every compact set `K` and every neighbourhood of the identity, the conjugates by
`φ(a)ᵏ` of all elements of `K ∩ N` lie in that neighbourhood for all large `k`. -/
theorem HasCofinalContractingLevels.eventually_forall_pow_mul_mul_inv_mem
    [SeparatelyContinuousMul G] (h : HasCofinalContractingLevels A N N' φ a) {K : Set G}
    (hK : IsCompact K) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ K ∩ N, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ U := by
  obtain ⟨L, -, -, hLU, hL⟩ := h U hU
  have hc := hK.eventually_forall_apply_mem (H := N) (W := L) (L := L.toSubgroup.toSubmonoid)
    (f := fun k : ℕ ↦ (MulAut.conj (φ a ^ k)).toMonoidHom) (l := atTop)
    (.of_forall fun k n hn ↦ (Subgroup.mem_inf.1
      (Subgroup.pow_mul_mul_inv_mem_of_mem_positiveSubmonoid hL.mem_positiveSubmonoid k hn)).1)
    fun n hn ↦ (h.tendsto_pow_conj_nhds_one hn.2).eventually L.mem_nhds_one
  exact hc.mono fun k hk n hn ↦ hLU (hk n hn)

/-- **The opposite pair.** If `N` and `N'` have cofinally many contracting levels for `a`, then `N'`
and `N` have cofinally many contracting levels for `a⁻¹`. -/
theorem HasCofinalContractingLevels.symm [SeparatelyContinuousMul G]
    (h : HasCofinalContractingLevels A N N' φ a) : HasCofinalContractingLevels A N' N φ a⁻¹ :=
  fun U hU ↦
    let ⟨K, hKc, hK, hKU, hKl⟩ := h U hU
    ⟨K, hKc, hK, hKU,
      { mem_positiveSubmonoid := Subgroup.inv_mem_positiveSubmonoid_iff.2 hKl.mem_positiveSubmonoid
        exists_pow_mul_mul_inv_mem := by simpa using hKl.exists_inv_pow_mul_mul_mem_inf
        exists_inv_pow_mul_mul_mem V hV := by
          simpa using (h.eventually_forall_pow_mul_mul_inv_mem hKc hV).exists
        exists_eq_mul := Subgroup.exists_eq_mul_symm hKl.exists_eq_mul
        exists_inv_pow_mul_mul_mem_inf := by simpa using hKl.exists_pow_mul_mul_inv_mem }⟩

/-- **Uniform contraction on compact sets**, for the opposite subgroup `N'`: the conjugates by
`φ(a)⁻ᵏ` of all elements of `K ∩ N'` lie in a given neighbourhood of the identity for all large
`k`, if `K` is compact. -/
theorem HasCofinalContractingLevels.eventually_forall_inv_pow_mul_mul_mem
    [SeparatelyContinuousMul G] (h : HasCofinalContractingLevels A N N' φ a) {K : Set G}
    (hK : IsCompact K) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ∩ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U := by
  simpa using h.symm.eventually_forall_pow_mul_mul_inv_mem hK hU

end TauCeti
