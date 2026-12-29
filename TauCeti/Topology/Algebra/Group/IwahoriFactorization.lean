/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.Coset.Card

/-!
# Iwahori factorizations and positive elements

Let `N` and `N'` be subgroups of a group `G` and `φ : M → G` a homomorphism. The motivating case is
that of the unipotent radicals `N` and `N'` of two opposite parabolic subgroups with common Levi
subgroup `M`. A subgroup `K` of `G` has an *Iwahori factorization* if
`K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`. The factors are unique if `N ∩ φ(M) N' = 1` and
`φ` is injective, as for opposite parabolic subgroups, but uniqueness is not part of the definition.

An element `a` of `M` is *positive* if conjugation by `a` maps `K ∩ N` into itself and conjugation
by `a⁻¹` maps `K ∩ N'` into itself. It is *strictly positive* if moreover the powers of `a` carry
every element of `N` into `K ∩ N`, and the powers of `a⁻¹` shrink `K ∩ N'` to `1`. For
`GL₂(ℚ_p)` with `N` upper and `N'` lower unitriangular and `K` the Iwahori subgroup, `diag(p, 1)`
is strictly positive.

For a positive `a` which normalizes `N` and `K_M`, the index `[K : K ∩ a K a⁻¹]`, which is the
number of left cosets of `K` in `K a K`, is `[K ∩ N : a (K ∩ N) a⁻¹]`, and this is the inverse of
the modulus of conjugation by `a` on `N`.

## Main definitions

* `Subgroup.HasIwahoriFactorization`: the factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`.
* `Subgroup.positiveSubmonoid`: the submonoid of positive elements of `M`.
* `Subgroup.IsStrictlyPositive`: strictly positive elements.

## Main results

* `Subgroup.HasIwahoriFactorization.relIndex_conjAct_smul`: the index of `K ∩ a K a⁻¹` in `K` can be
  computed in `N`.
* `Subgroup.HasIwahoriFactorization.relIndex_conjAct_mul_smul`: this index is multiplicative on
  positive elements.
* `Subgroup.HasIwahoriFactorization.conjModulus_mul_relIndex`,
  `Subgroup.HasIwahoriFactorization.modulusChar_mul_relIndex`: this index is the inverse of the
  modulus.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4 and Lemma 1.5.1.
* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze, R. Taylor
  and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023), §2.1.9.
-/

public section

open Topology
open scoped Pointwise

namespace Subgroup

variable {G M : Type*} [Group G] [Group M] {K N N' : Subgroup G} {φ : M →* G} {a b : M}

/-! ### Factorizations and positive elements -/

variable (K N N' φ) in
/-- `K` has an **Iwahori factorization** with respect to `N`, `φ : M → G` and `N'` if every element
of `K` is a product `n * φ m * n'` with `n ∈ K ∩ N`, `φ m ∈ K` and `n' ∈ K ∩ N'`. -/
def HasIwahoriFactorization : Prop :=
  ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n'

/-- Defining characterization of `Subgroup.HasIwahoriFactorization`. -/
theorem hasIwahoriFactorization_iff : K.HasIwahoriFactorization N N' φ ↔
    ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n' :=
  Iff.rfl

/-- The factors of an Iwahori factorization can be taken in the opposite order. -/
theorem HasIwahoriFactorization.symm (h : K.HasIwahoriFactorization N N' φ) :
    K.HasIwahoriFactorization N' N φ := fun c hc ↦ by
  obtain ⟨n, hn, m, hm, n', hn', h⟩ := h c⁻¹ (inv_mem hc)
  exact ⟨n'⁻¹, inv_mem hn', m⁻¹, inv_mem hm, n⁻¹, inv_mem hn, by
    rw [← inv_inv c, h, map_inv, mul_inv_rev, mul_inv_rev, mul_assoc]⟩

variable (K N N' φ) in
/-- The submonoid of **positive** elements of `M`: those `a` for which conjugation by `φ a` maps
`K ∩ N` into itself and conjugation by `(φ a)⁻¹` maps `K ∩ N'` into itself. -/
def positiveSubmonoid : Submonoid M where
  carrier := {a | (∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) ∧
    ∀ n ∈ K ⊓ N', (φ a)⁻¹ * n * φ a ∈ K ⊓ N'}
  one_mem' := ⟨fun n hn ↦ by simpa using hn, fun n hn ↦ by simpa using hn⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · simpa [mul_assoc] using ha.1 _ (hb.1 n hn)
    · simpa [mul_assoc] using hb.2 _ (ha.2 n hn)

theorem mem_positiveSubmonoid_iff : a ∈ K.positiveSubmonoid N N' φ ↔
    (∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) ∧ ∀ n ∈ K ⊓ N', (φ a)⁻¹ * n * φ a ∈ K ⊓ N' :=
  Iff.rfl

/-- An element of `K` that normalizes `N` and `N'` is positive. -/
theorem mem_positiveSubmonoid_of_mem_comap (ha : a ∈ K.comap φ)
    (hN : φ a ∈ normalizer (N : Set G)) (hN' : φ a ∈ normalizer (N' : Set G)) :
    a ∈ K.positiveSubmonoid N N' φ :=
  ⟨fun n hn ↦ ⟨K.mul_mem (K.mul_mem ha hn.1) (K.inv_mem ha), (mem_normalizer_iff.1 hN n).1 hn.2⟩,
    fun n hn ↦ ⟨K.mul_mem (K.mul_mem (K.inv_mem ha) hn.1) ha,
      (mem_normalizer_iff''.1 hN' n).1 hn.2⟩⟩

/-- For positive elements `a` and `b`, where `b` normalizes `φ⁻¹(K)`, every element of `K` is a
product `x * y` with `φ(a) x φ(a)⁻¹ ∈ K` and `φ(b)⁻¹ y φ(b) ∈ K`. -/
theorem HasIwahoriFactorization.exists_eq_mul_of_mem_positiveSubmonoid
    (h : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
    (hb : b ∈ K.positiveSubmonoid N N' φ) (hbK : b ∈ normalizer (K.comap φ : Set M)) {c : G}
    (hc : c ∈ K) : ∃ x y : G, c = x * y ∧ φ a * x * (φ a)⁻¹ ∈ K ∧ (φ b)⁻¹ * y * φ b ∈ K := by
  obtain ⟨n, hn, m, hm, n', hn', rfl⟩ := h c hc
  refine ⟨n, φ m * n', mul_assoc _ _ _, (ha.1 n hn).1, ?_⟩
  have hm' : φ (b⁻¹ * m * b) ∈ K := (mem_normalizer_iff''.1 hbK m).1 hm
  simpa [mul_assoc] using K.mul_mem hm' (hb.2 n' hn').1

section StrictlyPositive

variable [TopologicalSpace G]

variable (K N N' φ a) in
/-- An element `a` of `M` is **strictly positive** if it is positive, every element of `N` is
carried into `K ∩ N` by conjugation by some power of `φ a`, and conjugation by the powers of
`(φ a)⁻¹` carries `K ∩ N'` into every neighbourhood of `1`. -/
structure IsStrictlyPositive : Prop where
  mem_positiveSubmonoid : a ∈ K.positiveSubmonoid N N' φ
  exists_pow_mul_mul_inv_mem : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N
  exists_inv_pow_mul_mul_mem :
    ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n ∈ K ⊓ N', (φ a ^ k)⁻¹ * n * φ a ^ k ∈ U

end StrictlyPositive

/-! ### The index of `K ∩ a K a⁻¹` -/

/-- **The index of a positive element can be computed in `N`.** If `K` has an Iwahori factorization
and `a` is a positive element that normalizes `N` and `φ⁻¹(K)`, then
`[K : K ∩ a K a⁻¹] = [K ∩ N : a (K ∩ N) a⁻¹]`. -/
theorem HasIwahoriFactorization.relIndex_conjAct_smul (h : K.HasIwahoriFactorization N N' φ)
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : a ∈ normalizer (K.comap φ : Set M))
    (haN : φ a ∈ normalizer (N : Set G)) :
    (ConjAct.toConjAct (φ a) • K).relIndex K =
      (ConjAct.toConjAct (φ a) • (K ⊓ N)).relIndex (K ⊓ N) := by
  have hK : (K : Set G) ⊆ (K ⊓ N : Subgroup G) * (ConjAct.toConjAct (φ a) • K : Subgroup G) := by
    intro c hc
    obtain ⟨n, hn, m, hm, n', hn', rfl⟩ := h c hc
    refine ⟨n, hn, φ m * n', ?_, (mul_assoc _ _ _).symm⟩
    have hm' : φ (a⁻¹ * m * a) ∈ K := (mem_normalizer_iff''.1 haK m).1 hm
    rw [SetLike.mem_coe, mem_conjAct_smul_iff]
    simpa [mul_assoc] using K.mul_mem hm' (ha.2 n' hn').1
  rw [relIndex_eq_relIndex_of_subset_mul inf_le_left hK, ← inf_relIndex_right]
  congr 1
  ext x
  simp only [mem_inf, mem_conjAct_smul_iff]
  refine ⟨fun ⟨hx, _, hxN⟩ ↦ ⟨hx, (mem_normalizer_iff''.1 haN x).1 hxN⟩, fun ⟨hx, hxN⟩ ↦ ⟨hx, ?_⟩⟩
  simpa [mul_assoc] using ha.1 _ ⟨hx, hxN⟩

/-- **The index is multiplicative on positive elements.** If `K` has an Iwahori factorization, then
`[K : K ∩ ab K (ab)⁻¹] = [K : K ∩ a K a⁻¹] [K : K ∩ b K b⁻¹]` for positive elements `a` and `b` that
normalize `N` and `φ⁻¹(K)`. -/
theorem HasIwahoriFactorization.relIndex_conjAct_mul_smul (h : K.HasIwahoriFactorization N N' φ)
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : a ∈ normalizer (K.comap φ : Set M))
    (haN : φ a ∈ normalizer (N : Set G)) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : b ∈ normalizer (K.comap φ : Set M)) (hbN : φ b ∈ normalizer (N : Set G)) :
    (ConjAct.toConjAct (φ (a * b)) • K).relIndex K =
      (ConjAct.toConjAct (φ a) • K).relIndex K * (ConjAct.toConjAct (φ b) • K).relIndex K := by
  have hle {c : M} (hc : c ∈ K.positiveSubmonoid N N' φ) :
      ConjAct.toConjAct (φ c) • (K ⊓ N) ≤ K ⊓ N := fun x hx ↦ by
    simpa [mul_assoc] using hc.1 _ (mem_conjAct_smul_iff.1 hx)
  have habN : φ (a * b) ∈ normalizer (N : Set G) := by
    rw [map_mul]
    exact mul_mem haN hbN
  rw [h.relIndex_conjAct_smul (mul_mem ha hb) (mul_mem haK hbK) habN,
    h.relIndex_conjAct_smul ha haK haN, h.relIndex_conjAct_smul hb hbK hbN, mul_comm, map_mul,
    ConjAct.toConjAct_mul, mul_smul, ← relIndex_pointwise_smul (ConjAct.toConjAct (φ a))
      (ConjAct.toConjAct (φ b) • (K ⊓ N)),
    relIndex_mul_relIndex _ _ _ (pointwise_smul_le_pointwise_smul_iff.2 (hle hb)) (hle ha)]

section Modulus

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N]

/-- **The index of a positive element is the inverse of its modulus**: if the compact open subgroup
`K` has an Iwahori factorization, and `a` is a positive element that normalizes `N` and `φ⁻¹(K)`,
then `mod_N(a) [K : K ∩ a K a⁻¹] = 1`. -/
theorem HasIwahoriFactorization.conjModulus_mul_relIndex (h : K.HasIwahoriFactorization N N' φ)
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hN : IsClosed (N : Set G))
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : a ∈ normalizer (K.comap φ : Set M))
    (haN : φ a ∈ normalizer (N : Set G)) :
    N.conjModulus ⟨φ a, haN⟩ * (ConjAct.toConjAct (φ a) • K).relIndex K = 1 := by
  have hle : ConjAct.toConjAct (φ a) • (K ⊓ N) ≤ K ⊓ N := fun x hx ↦ by
    simpa [mul_assoc] using ha.1 _ (mem_conjAct_smul_iff.1 hx)
  have hKN : IsOpen ((K ⊓ N).subgroupOf N : Set N) := by
    rw [inf_subgroupOf_right]
    exact hKo.preimage continuous_subtypeVal
  have hKNc : IsCompact ((K ⊓ N : Subgroup G) : Set G) := hKc.inter_right hN
  have hpos := N.conjModulus_apply_pos ⟨φ a, haN⟩
  have hmod := conjModulus_apply_eq_indexRatio ⟨φ a, haN⟩ inf_le_right hKN hKNc
  rw [← conjAct_smul_eq_map, indexRatio_def, relIndex_eq_one.2 hle, Nat.cast_one] at hmod
  rw [h.relIndex_conjAct_smul ha haK haN, hmod, one_div]
  refine inv_mul_cancel₀ fun h₀ ↦ hpos.ne' ?_
  rw [hmod, h₀, div_zero]

/-- The coefficient form of `Subgroup.HasIwahoriFactorization.conjModulus_mul_relIndex`: if the
modulus of conjugation on `N` takes values in the powers of `q` on a subgroup `P`, and `u` is a unit
of `A` equal to `q`, then `δ(a) [K : K ∩ a K a⁻¹] = 1` in `A` for the modulus character `δ` of `P`
with coefficients in `A`. -/
theorem HasIwahoriFactorization.modulusChar_mul_relIndex (h : K.HasIwahoriFactorization N N' φ)
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hN : IsClosed (N : Set G))
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : a ∈ normalizer (K.comap φ : Set M))
    {P : Subgroup G} (hP : P ≤ normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hPq : ∀ p : P, ∃ k : ℤ, N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k)
    {A : Type*} [Semiring A] {u : Aˣ} (hu : (u : A) = q) (haP : φ a ∈ P) :
    (N.modulusChar hP hq hPq u ⟨φ a, haP⟩ : A) * (ConjAct.toConjAct (φ a) • K).relIndex K = 1 := by
  obtain ⟨k, hk⟩ := hPq ⟨φ a, haP⟩
  have hmul := h.conjModulus_mul_relIndex hKo hKc hN ha haK (hP haP)
  have hq₀ : (q : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hidx : (((ConjAct.toConjAct (φ a) • K).relIndex K : ℕ) : ℚ≥0) = (q : ℚ≥0) ^ (-k) := by
    rw [zpow_neg, ← hk]
    exact eq_inv_of_mul_eq_one_right hmul
  -- The index is a natural number, so the exponent `-k` is nonnegative.
  obtain ⟨j, hj⟩ : ∃ j : ℕ, -k = j := Int.eq_ofNat_of_zero_le <| by
    by_contra! hneg
    have h₁ : (q : ℚ≥0) ^ (-k) < 1 := zpow_lt_one_of_neg₀ (by exact_mod_cast hq) hneg
    rw [← hidx, Nat.cast_lt_one] at h₁
    rw [h₁, Nat.cast_zero, mul_zero] at hmul
    exact zero_ne_one hmul
  rw [hj, zpow_natCast, ← Nat.cast_pow, Nat.cast_inj] at hidx
  rw [modulusChar_apply_of_conjModulus_eq _ _ _ u hk, hidx, Nat.cast_pow, ← hu,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← hj, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one]

end Modulus

end Subgroup
