/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character

/-!
# Strictly positive elements and the modulus

Let `N` and `N'` be subgroups of a topological group `G` and `φ : M → G` a homomorphism, for
instance the unipotent radicals of two opposite parabolic subgroups with common Levi subgroup `M`.
Let `K` be a subgroup of `G` with an Iwahori factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where
`K_M = φ⁻¹(K)` (`Subgroup.HasIwahoriFactorization`).

An element `a` of `M` is *strictly positive* if it is positive (`Subgroup.positiveSubmonoid`), some
power of `a` carries any given element of `N` into `K ∩ N`, and the powers of `a⁻¹` shrink `K ∩ N'`
to `1`. For `GL₂(ℚ_p)` with `N` upper and `N'` lower unitriangular and `K` the Iwahori subgroup,
`diag(p, 1)` is strictly positive.

Let `N` be nonarchimedean and `K ∩ N` compact and open in `N`, for instance `K` compact and open and
`N` closed, and let `a` be a positive element such that `φ a` normalizes `N` and `a⁻¹ K_M a ⊆ K_M`.
Then the index `[K : K ∩ a K a⁻¹]` is the inverse of the modulus of conjugation by `φ a` on `N`.

## Main definitions

* `Subgroup.IsStrictlyPositive`: strictly positive elements.

## Main results

* `Subgroup.IsStrictlyPositive.mul_left`, `Subgroup.IsStrictlyPositive.pow`: products with commuting
  positive elements, and powers.
* `Subgroup.HasIwahoriFactorization.conjModulus_mul_relIndex`,
  `Subgroup.HasIwahoriFactorization.modulusChar_mul_relIndex`: for `K ∩ N` compact open in
  `N`, the index of a positive element that normalizes `N` is the inverse of its modulus.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4 and Lemma 1.5.1.
-/

public section

open Topology
open scoped Pointwise

namespace Subgroup

variable {G M : Type*} [Group G] [Group M] {K N N' : Subgroup G} {φ : M →* G} {a : M}
  [TopologicalSpace G]

variable (K N N' φ a) in
/-- An element `a` of `M` is **strictly positive** if it is positive, every element of `N` is
carried into `K ∩ N` by conjugation by some power of `φ a`, and conjugation by the powers of
`(φ a)⁻¹` carries `K ∩ N'` into every neighbourhood of `1`. -/
structure IsStrictlyPositive : Prop where
  mem_positiveSubmonoid : a ∈ K.positiveSubmonoid N N' φ
  exists_pow_mul_mul_inv_mem : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N
  exists_inv_pow_mul_mul_mem :
    ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n ∈ K ⊓ N', (φ a ^ k)⁻¹ * n * φ a ^ k ∈ U

/-- The product of a strictly positive element and a positive element commuting with it is strictly
positive. -/
theorem IsStrictlyPositive.mul_left {b : M} (ha : K.IsStrictlyPositive N N' φ a)
    (hb : b ∈ K.positiveSubmonoid N N' φ) (hab : Commute a b) :
    K.IsStrictlyPositive N N' φ (b * a) where
  mem_positiveSubmonoid := mul_mem hb ha.mem_positiveSubmonoid
  exists_pow_mul_mul_inv_mem n hn := by
    obtain ⟨k, hk⟩ := ha.exists_pow_mul_mul_inv_mem n hn
    refine ⟨k, ?_⟩
    have h := (mem_positiveSubmonoid_iff.1 (pow_mem hb k)).1 _ hk
    rw [← map_pow, hab.symm.mul_pow]
    simpa [mul_assoc] using h
  exists_inv_pow_mul_mul_mem U hU := by
    obtain ⟨k, hk⟩ := ha.exists_inv_pow_mul_mul_mem U hU
    refine ⟨k, fun n hn ↦ ?_⟩
    have h := hk _ ((mem_positiveSubmonoid_iff.1 (pow_mem hb k)).2 n hn)
    rw [← map_pow, hab.symm.mul_pow]
    simpa [mul_assoc] using h

/-- The positive powers of a strictly positive element are strictly positive. -/
theorem IsStrictlyPositive.pow (ha : K.IsStrictlyPositive N N' φ a) {n : ℕ} (hn : n ≠ 0) :
    K.IsStrictlyPositive N N' φ (a ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, pow_succ]
  exact ha.mul_left (pow_mem ha.mem_positiveSubmonoid n) (Commute.self_pow a n)

section Modulus

variable [SeparatelyContinuousMul G] [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]

/-- **The index of a positive element is the inverse of its modulus**: if `K` has an Iwahori
factorization, `N` is nonarchimedean, `K ∩ N` is compact and open in `N`, and `a` is a positive
element that normalizes `N` and satisfies `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)`, then
`mod_N(a) [K : K ∩ a K a⁻¹] = 1`. -/
theorem HasIwahoriFactorization.conjModulus_mul_relIndex (h : K.HasIwahoriFactorization N N' φ)
    (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N)) (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G))
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : φ a ∈ normalizer (N : Set G)) :
    N.conjModulus ⟨φ a, haN⟩ * (ConjAct.toConjAct (φ a) • K).relIndex K = 1 := by
  rw [mul_eq_one_iff_inv_eq₀ (N.conjModulus_apply_pos ⟨φ a, haN⟩).ne',
    conjModulus_apply_eq_indexRatio ⟨φ a, haN⟩ inf_le_right hKo hKc, ← conjAct_smul_eq_map,
    inv_indexRatio, indexRatio_eq_relIndex_of_le (conjAct_smul_inf_le_of_mem_positiveSubmonoid ha),
    h.relIndex_conjAct_smul ha haK fun n hn ↦ (mem_normalizer_iff''.1 haN n).1 hn]

/-- The coefficient form of `Subgroup.HasIwahoriFactorization.conjModulus_mul_relIndex`, under the
same hypotheses on `K`, `N` and `a`: if the modulus of conjugation on `N` takes values in the powers
of `q` on a subgroup `P`, and `u` is a unit of `A` equal to `q`, then `δ(a) [K : K ∩ a K a⁻¹] = 1`
in `A` for the modulus character `δ` of `P` with coefficients in `A`. -/
theorem HasIwahoriFactorization.modulusChar_mul_relIndex (h : K.HasIwahoriFactorization N N' φ)
    (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N)) (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G))
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    {P : Subgroup G} (hP : P ≤ normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hPq : ∀ p : P, ∃ k : ℤ, N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k)
    {A : Type*} [Semiring A] {u : Aˣ} (hu : (u : A) = q) (haP : φ a ∈ P) :
    (N.modulusChar hP hq hPq u ⟨φ a, haP⟩ : A) * (ConjAct.toConjAct (φ a) • K).relIndex K = 1 := by
  obtain ⟨k, hk⟩ := hPq ⟨φ a, haP⟩
  have hmul := h.conjModulus_mul_relIndex hKo hKc ha haK (hP haP)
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
  have hidxA : (((ConjAct.toConjAct (φ a) • K).relIndex K : ℕ) : A) = ((u ^ j : Aˣ) : A) := by
    rw [hj, zpow_natCast, ← Nat.cast_pow, Nat.cast_inj] at hidx
    rw [hidx, Nat.cast_pow, ← hu, Units.val_pow_eq_pow_val]
  have hu' : u ^ k * u ^ j = 1 := by
    rw [← zpow_natCast, ← hj, zpow_neg, mul_inv_cancel]
  calc (N.modulusChar hP hq hPq u ⟨φ a, haP⟩ : A) * (ConjAct.toConjAct (φ a) • K).relIndex K
      = ((u ^ k * u ^ j : Aˣ) : A) := by
        rw [modulusChar_apply_of_conjModulus_eq _ _ _ u hk, hidxA, Units.val_mul]
    _ = 1 := by rw [hu', Units.val_one]

end Modulus

end Subgroup
