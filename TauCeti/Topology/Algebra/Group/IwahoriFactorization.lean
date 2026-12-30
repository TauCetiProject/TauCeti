/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
import TauCeti.GroupTheory.GroupAction.ConjAct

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

Let `K` be compact and open and `N` closed and nonarchimedean, and let `a` be a positive element
such that `φ a` normalizes `N` and `a` normalizes `K_M`. Then the index `[K : K ∩ a K a⁻¹]` is the
inverse of the modulus of conjugation by `φ a` on `N`.

## Main definitions

* `Subgroup.IsStrictlyPositive`: strictly positive elements.

## Main results

* `Subgroup.HasIwahoriFactorization.conjModulus_mul_relIndex`,
  `Subgroup.HasIwahoriFactorization.modulusChar_mul_relIndex`: for `K` compact open, the index of a
  positive element that normalizes `N` and `K_M` is the inverse of its modulus.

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

section Modulus

variable [SeparatelyContinuousMul G] [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]

/-- **The index of a positive element is the inverse of its modulus**: if the compact open subgroup
`K` has an Iwahori factorization, and `a` is a positive element that normalizes `N` and `φ⁻¹(K)`,
then `mod_N(a) [K : K ∩ a K a⁻¹] = 1`. -/
theorem HasIwahoriFactorization.conjModulus_mul_relIndex (h : K.HasIwahoriFactorization N N' φ)
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hN : IsClosed (N : Set G))
    (ha : a ∈ K.positiveSubmonoid N N' φ) (haK : a ∈ normalizer (K.comap φ : Set M))
    (haN : φ a ∈ normalizer (N : Set G)) :
    N.conjModulus ⟨φ a, haN⟩ * (ConjAct.toConjAct (φ a) • K).relIndex K = 1 := by
  have hKN : IsOpen ((K ⊓ N).subgroupOf N : Set N) := by
    rw [inf_subgroupOf_right]
    exact hKo.preimage continuous_subtypeVal
  have hKNc : IsCompact ((K ⊓ N : Subgroup G) : Set G) := hKc.inter_right hN
  have hpos := N.conjModulus_apply_pos ⟨φ a, haN⟩
  have hmod := conjModulus_apply_eq_indexRatio ⟨φ a, haN⟩ inf_le_right hKN hKNc
  rw [← conjAct_smul_eq_map, indexRatio_def,
    relIndex_eq_one.2 (conjAct_smul_inf_le_of_mem_positiveSubmonoid ha), Nat.cast_one] at hmod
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
