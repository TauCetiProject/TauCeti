/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.GroupTheory.Torsion
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.GroupTheory.OrderOfElement.PPart
import TauCeti.RingTheory.RootsOfUnity.Coprime

/-!
# Roots of unity of `p`-power order

For a commutative monoid, the `p`-power roots of unity form the primary component of its unit
group. In a reduced ring of exponential characteristic `p` this subgroup is trivial. When finite
in a domain, it is cyclic by Mathlib's instance `isCyclic_subgroup_units`. For `m ≤ n`, the power
`ζ ^ p ^ (n - m)` of a primitive `p ^ n`-th root of unity `ζ` is a primitive `p ^ m`-th root of
unity. If a commutative monoid has no primitive `p ^ (k + 1)`-th root of unity, for a prime `p`,
then each of its roots of unity of `p`-power order is a `p ^ k`-th root of unity. So a domain has
finitely many roots of unity of `p`-power order exactly when it has no primitive `p ^ n`-th root of
unity for some `n`.

Two primitive roots of unity with a common `p ^ e`-th power, for a prime `p`, have orders with the
same prime-to-`p` part. Conversely, given primitive roots of two such orders, the second can be
chosen to share a `p ^ e`-th power with the first.
-/

public section

namespace TauCeti

variable (p : ℕ) (K : Type*) [CommMonoid K]

/-- The subgroup of `Kˣ` consisting of roots of unity of `p`-power order. -/
abbrev pPowerRootsOfUnity : Subgroup Kˣ := CommGroup.primaryComponent Kˣ p

/-- A unit is a `p`-power root of unity exactly when some power of `p` kills it. -/
theorem mem_pPowerRootsOfUnity_iff (x : Kˣ) :
    x ∈ pPowerRootsOfUnity p K ↔ ∃ n : ℕ, x ^ (p ^ n) = 1 :=
  CommGroup.mem_primaryComponent

/-- The `p`-power roots of unity are the union of the finite-level root groups. -/
theorem pPowerRootsOfUnity_eq_iSup_rootsOfUnity :
    pPowerRootsOfUnity p K = ⨆ n : ℕ, rootsOfUnity (p ^ n) K := by
  ext x
  simp only [mem_pPowerRootsOfUnity_iff, mem_rootsOfUnity, Subgroup.mem_iSup_of_directed
    (Monotone.directed_le fun _ _ h ↦ rootsOfUnity_le_of_dvd (pow_dvd_pow p h))]

/-- If a commutative monoid has finitely many roots of unity, it has finitely many of `p`-power
order, for every `p ≠ 0`. -/
instance finite_pPowerRootsOfUnity_of_finite_torsion [NeZero p] [Finite (CommGroup.torsion Kˣ)] :
    Finite (pPowerRootsOfUnity p K) := by
  refine .of_injective _ (Subgroup.inclusion_injective (K := CommGroup.torsion Kˣ) fun x hx ↦ ?_)
  obtain ⟨n, hn⟩ := (mem_pPowerRootsOfUnity_iff p K x).1 hx
  exact (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, NeZero.pos _, hn⟩)

/-- In a reduced ring of exponential characteristic `p`, the only root of unity of `p`-power
order is `1`, since the Frobenius is injective. -/
@[simp]
theorem pPowerRootsOfUnity_eq_bot (R : Type*) [CommRing R] [IsReduced R] [ExpChar R p] :
    pPowerRootsOfUnity p R = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := (mem_pPowerRootsOfUnity_iff p R x).1 hx
  simpa using (mem_rootsOfUnity_prime_pow_mul_iff' R p n 1).1 (by rwa [mul_one])

/-- In a reduced ring in which the prime `p` is zero, the only root of unity of `p`-power order is
`1`. -/
theorem pPowerRootsOfUnity_eq_bot_of_natCast_eq_zero {p : ℕ} (hp : p.Prime) {R : Type*}
    [CommRing R] [IsReduced R] (hpR : (p : R) = 0) : pPowerRootsOfUnity p R = ⊥ := by
  nontriviality R
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 hpR
  have : ExpChar R p := .prime hp
  exact pPowerRootsOfUnity_eq_bot p R

/-- If `ζ` is a primitive `p ^ n`-th root of unity and `m ≤ n`, then `ζ ^ p ^ (n - m)` is a
primitive `p ^ m`-th root of unity. -/
theorem _root_.IsPrimitiveRoot.pow_pow_sub {M : Type*} [CommMonoid M] {ζ : M} {p n : ℕ}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) (hp : p ≠ 0) {m : ℕ} (hm : m ≤ n) :
    IsPrimitiveRoot (ζ ^ p ^ (n - m)) (p ^ m) :=
  hζ.pow (pow_pos (Nat.pos_of_ne_zero hp) n) (by rw [← pow_add, Nat.sub_add_cancel hm])

/-- Primitive roots of unity with a common `p ^ e`-th power have orders with the same
prime-to-`p` part. -/
theorem _root_.IsPrimitiveRoot.ordCompl_eq_of_pow_prime_pow_eq {M : Type*} [CommMonoid M]
    {ζ ξ : M} {m n p e : ℕ} (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n) (hp : p.Prime)
    (h : ζ ^ p ^ e = ξ ^ p ^ e) : ordCompl[p] m = ordCompl[p] n := by
  have key {ζ ξ : M} {m n : ℕ} (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n)
      (h : ζ ^ p ^ e = ξ ^ p ^ e) : ordCompl[p] m ∣ ordCompl[p] n := by
    have hdvd : m ∣ p ^ e * n := hζ.dvd_of_pow_eq_one _ <| by
      rw [pow_mul, h, pow_right_comm, hξ.pow_eq_one, one_pow]
    simpa only [Nat.ordCompl_self_pow_mul _ _ hp] using Nat.ordCompl_dvd_ordCompl_of_dvd hdvd p
  exact Nat.dvd_antisymm (key hζ hξ h) (key hξ hζ h.symm)

/-- Let `ζ` be a primitive `m`-th and `ξ` a primitive `n`-th root of unity, where `m` and `n` have
the same prime-to-`p` part. Then some primitive `n`-th root of unity has the same `p ^ e`-th power
as `ζ`, for some `e`. -/
theorem _root_.IsPrimitiveRoot.exists_pow_prime_pow_eq_of_ordCompl_eq {M : Type*} [CommMonoid M]
    {ζ ξ : M} {m n p : ℕ} (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n)
    (h : ordCompl[p] m = ordCompl[p] n) :
    ∃ ζ' : M, IsPrimitiveRoot ζ' n ∧ ∃ e, ζ ^ p ^ e = ζ' ^ p ^ e := by
  -- Take the product of the `p`-free part of `ζ` and a power of `ξ` of order the `p`-part of `n`.
  have hs : IsPrimitiveRoot (pFreePart p ζ) (ordCompl[p] n) :=
    IsPrimitiveRoot.iff_orderOf.mpr (by rw [orderOf_pFreePart, ← hζ.eq_orderOf, h])
  have ht : IsPrimitiveRoot (ξ ^ ordCompl[p] n) (ordProj[p] n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact hξ.pow (Nat.pos_of_ne_zero hn) (by rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self])
  refine ⟨ξ ^ ordCompl[p] n * pFreePart p ζ, ?_, m.factorization p + n.factorization p, ?_⟩
  · simpa only [Nat.ordProj_mul_ordCompl_eq_self] using
      ht.mul_of_coprime hs (Nat.coprime_ordProj_ordCompl n p)
  · have hpow := pFreePart_pow_ordProj_orderOf p ζ
    rw [← hζ.eq_orderOf] at hpow
    rw [mul_pow, pow_add, pow_mul' (ξ ^ _), ht.pow_eq_one, one_pow, one_mul, pow_mul, pow_mul, hpow]

/-- If a commutative monoid has no primitive `p ^ (k + 1)`-th root of unity, for a prime `p`, then
every root of unity of `p`-power order in it is a `p ^ k`-th root of unity. -/
theorem pow_prime_pow_eq_one_of_forall_not_isPrimitiveRoot {M : Type*} [CommMonoid M]
    {p k n : ℕ} (hp : p.Prime) (h : ∀ ζ : M, ¬IsPrimitiveRoot ζ (p ^ (k + 1))) {ζ : M}
    (hζ : ζ ^ p ^ n = 1) : ζ ^ p ^ k = 1 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hζ)
  rcases le_or_gt j k with hjk | hkj
  · rw [← orderOf_dvd_iff_pow_eq_one, hj]
    exact pow_dvd_pow p hjk
  · -- otherwise `ζ ^ p ^ (j - (k + 1))` is a primitive `p ^ (k + 1)`-th root of unity
    exact (h _ ((hj ▸ IsPrimitiveRoot.orderOf ζ).pow_pow_sub hp.ne_zero hkj)).elim

/-- If a commutative monoid has no primitive `p ^ (k + 1)`-th root of unity, for a prime `p`, then
its roots of unity of `p`-power order are its `p ^ k`-th roots of unity. -/
theorem pPowerRootsOfUnity_eq_rootsOfUnity_of_forall_not_isPrimitiveRoot {M : Type*} [CommMonoid M]
    {p k : ℕ} (hp : p.Prime) (h : ∀ ζ : M, ¬IsPrimitiveRoot ζ (p ^ (k + 1))) :
    pPowerRootsOfUnity p M = rootsOfUnity (p ^ k) M := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦
    (mem_pPowerRootsOfUnity_iff p M x).2 ⟨k, (mem_rootsOfUnity _ _).1 hx⟩⟩
  obtain ⟨n, hn⟩ := (mem_pPowerRootsOfUnity_iff p M x).1 hx
  exact (mem_rootsOfUnity _ _).2 <| pow_prime_pow_eq_one_of_forall_not_isPrimitiveRoot hp
    (fun ζ hζ ↦ h _ (IsPrimitiveRoot.coe_units_iff.2 hζ)) hn

/-- If a commutative monoid contains a primitive `p ^ n`-th root of unity, where `p ≠ 0`, then
`p ^ n` divides the order of its group of roots of unity of `p`-power order. Here the order of an
infinite group is `0`. -/
theorem _root_.IsPrimitiveRoot.pow_dvd_natCard_pPowerRootsOfUnity {M : Type*} [CommMonoid M]
    {ζ : M} {p n : ℕ} [NeZero p] (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    p ^ n ∣ Nat.card (pPowerRootsOfUnity p M) := by
  have hu := hζ.isUnit_unit (NeZero.ne _)
  have hdvd := (pPowerRootsOfUnity p M).orderOf_dvd_natCard
    ((mem_pPowerRootsOfUnity_iff p M _).2 ⟨n, hu.pow_eq_one⟩)
  rwa [← hu.eq_orderOf] at hdvd

/-- A domain has finitely many roots of unity of `p`-power order, for a prime `p`, exactly when it
has no primitive `p ^ n`-th root of unity for some `n`. -/
theorem finite_pPowerRootsOfUnity_iff {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R]
    [IsDomain R] :
    Finite (pPowerRootsOfUnity p R) ↔ ∃ n, ∀ ζ : R, ¬IsPrimitiveRoot ζ (p ^ n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun hfin ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · -- The order of a primitive `p ^ c`-th root of unity cannot divide the order `c` of the group.
    refine ⟨Nat.card (pPowerRootsOfUnity p R), fun ζ hζ ↦ ?_⟩
    exact (Nat.le_of_dvd Nat.card_pos hζ.pow_dvd_natCard_pPowerRootsOfUnity).not_gt
      (Nat.lt_pow_self hp.one_lt)
  · have h (ζ : R) : ¬IsPrimitiveRoot ζ (p ^ (n + 1)) := fun hζ ↦
      hn _ (hζ.pow_pow_sub hp.ne_zero n.le_succ)
    rw [pPowerRootsOfUnity_eq_rootsOfUnity_of_forall_not_isPrimitiveRoot hp h]
    infer_instance

end TauCeti
