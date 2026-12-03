/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
import TauCeti.Algebra.Group.Hom.Instances
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.GroupTheory.OrderOfElement.Cauchy

/-!
# Basic results on roots of unity

This file records a criterion for a root of unity congruent to `1` modulo an ideal to equal `1`,
with its consequence that such a root of unity has `p`-power order when the ideal is proper and
contains a prime `p`, and counts the square roots of unity in a domain in which `2 ≠ 0`; in any
domain the number of
`n`-th roots of unity divides `n`, and a finite group of `N` units is the group of `N`-th roots
of unity. It transfers `HasEnoughRootsOfUnity` along an injective homomorphism into a domain,
and with it the nonemptiness of `primitiveRoots n R`. For a prime
`p` it relates the triviality of the `p`th roots of unity to the absence of a primitive one. It
identifies the `n`-torsion of a unit group, written additively, and the kernel of the `n`-th
power map of a commutative group with the `n`-th roots of unity, and shows that homomorphisms out
of an `n`-torsion monoid into `Mˣ` factor uniquely through `μₙ(M)`.
Finally, for `n ∣ m` it records the power map from the `m`-th to the `n`-th roots of unity.

## Main definitions

* `TauCeti.negOneRootsOfUnity`: the square root of unity `-1` in a commutative ring.

* `TauCeti.torsionByUnitsEquivRootsOfUnity`: the `n`-torsion of `Mˣ`, written additively, is
  `μₙ(M)`, written additively.
* `TauCeti.powMonoidHomKerEquivRootsOfUnity`: in a commutative group, the kernel of the `n`-th
  power map is `μₙ`.
* `TauCeti.rootsOfUnityPowOfDvd`: for `n ∣ m`, the power map `η ↦ η ^ (m / n)` from `μₘ(M)` to
  `μₙ(M)`.
  Its kernel consists of the `(m / n)`-th roots of unity
  (`TauCeti.mem_ker_rootsOfUnityPowOfDvd_iff`).

## Main results

* `rootsOfUnity.pow_eq_one`: an element of `rootsOfUnity k M` has `k`-th power `1` in that
  subgroup.
* `TauCeti.compHom_subtype_rootsOfUnity_bijective`: postcomposition with
  `(rootsOfUnity n M).subtype` is bijective on homomorphisms out of a monoid whose elements satisfy
  `g ^ n = 1`.

* `TauCeti.eq_one_of_pow_eq_one_of_sub_one_mem`: in a commutative ring without zero divisors, a
  root of unity that is congruent to `1` modulo an ideal not containing its order is `1`.
* `TauCeti.exists_pow_prime_pow_eq_one_of_sub_one_mem`: in a commutative ring without zero
  divisors, a root of unity congruent to `1` modulo a proper ideal containing a prime `p` has
  `p`-power order.
* `TauCeti.mul_sub_one_ne_zero_of_pow_eq_one`: if `ζ ^ n = 1` and `y ^ n ≠ 1`, then `ζ * y - 1 ≠ 0`,
  which supplies the nonzero denominators in root averaging.
* `TauCeti.subsingleton_rootsOfUnity_prime_pow`: in a reduced commutative ring of exponential
  characteristic `p`, the group of `pʲ`-th roots of unity is trivial.
* `TauCeti.card_rootsOfUnity_two`: in a domain in which `2 ≠ 0`, the group `μ₂ = {±1}` has two
  elements.
* `TauCeti.card_rootsOfUnity_dvd`: in a domain, the number of `n`-th roots of unity divides `n`.
* `Subgroup.eq_rootsOfUnity_natCard`: in a domain, a finite group of `N` units is the group of
  `N`-th roots of unity.
* `TauCeti.exponent_pi_rootsOfUnity_cast_ne_zero`: in a domain, the exponent of a finite product
  of groups `μ_{n i}` is nonzero as soon as each `n i` is.
* `IsPrimitiveRoot.neg_one_of_two_ne_zero`: when `2 ≠ 0`, `-1` is a primitive square root of
  unity.
* `TauCeti.ne_two_of_not_exists_isPrimitiveRoot`: when `2 ≠ 0`, a ring with no primitive `n`-th
  root of unity has `n ≠ 2`.
* `IsPrimitiveRoot.neg_of_odd`: when `2 ≠ 0`, the negative of a primitive root of unity of odd
  order `n` is a primitive `2n`-th root of unity.
* `IsPrimitiveRoot.sq_eq_neg_one`: a primitive fourth root of unity squares to `-1`.
* `IsPrimitiveRoot.one_add_add_sq`: a primitive cube root of unity is a root of `1 + X + X²`.
* `IsPrimitiveRoot.sum_pow_pow_eq` and `IsPrimitiveRoot.sum_prod_pow_pow_eq`: orthogonality of
  the characters `a ↦ (ζ ^ e) ^ a` of `ℤ ⧸ m`, in one and in several variables, together with
  `IsPrimitiveRoot.sum_zpow_pow_eq` and `IsPrimitiveRoot.sum_prod_pow_mul_inv_pow_eq` in a field.
* `HasEnoughRootsOfUnity.of_injective`: a domain receiving an injective homomorphism from a
  commutative monoid with enough `n`-th roots of unity has enough `n`-th roots of unity.
* `HasEnoughRootsOfUnity.primitiveRoots_nonempty` and
  `HasEnoughRootsOfUnity.primitiveRoots_nonempty_of_injective`: with enough `n`-th roots of unity,
  `primitiveRoots n R` is nonempty, also after an injective homomorphism into a domain.
* `TauCeti.natCast_card_ne_zero_of_hasEnoughRootsOfUnity`: a domain with enough roots of unity
  for the exponent of a finite group `G` has `#G ≠ 0`.
* `TauCeti.rootsOfUnity_eq_bot_iff`: for a prime `p`, the `p`th roots of unity are trivial
  exactly when there is no primitive `p`th root of unity.
* `TauCeti.finite_torsionBy_additive_units`: the `n`-torsion of `Mˣ`, written additively, is
  finite when the `n`-th roots of unity are, for instance in a domain for `n ≠ 0`.
* `TauCeti.exists_rootsOfUnity_isPrimitiveRoot_of_dvd`: for `k ∣ m`, if `M` has a primitive `k`-th
  root of unity, then some `m`-th root of unity is a primitive `k`-th root of unity.
* `TauCeti.natCard_powMonoidHom_ker`: with enough `n`-th roots of unity, the kernel of the `n`-th
  power map has `n` elements; in particular it is finite (`TauCeti.finite_powMonoidHom_ker`).
* `TauCeti.forall_powMonoidHom_ker_zpow_eq_one_iff`: with enough `n`-th roots of unity, every
  element of the kernel of the `n`-th power map has `k`-th power `1` exactly when `n ∣ k`.
-/

public section

noncomputable section

namespace TauCeti

/-- A `k`-th root of unity, as an element of the subgroup `rootsOfUnity k M`, has `k`-th power
`1`. -/
@[simp]
theorem _root_.rootsOfUnity.pow_eq_one {M : Type*} [CommMonoid M] {k : ℕ}
    (ζ : rootsOfUnity k M) : ζ ^ k = 1 :=
  Subtype.ext ζ.property

/-- An injective monoid homomorphism is injective on roots of unity. -/
theorem restrictRootsOfUnity_injective {R S F : Type*} [CommMonoid R] [CommMonoid S]
    [FunLike F R S] [MonoidHomClass F R S] (f : F) (n : ℕ) (hf : Function.Injective f) :
    Function.Injective (restrictRootsOfUnity f n) :=
  fun _ _ h ↦ Subtype.ext (Units.map_injective hf (congrArg Subtype.val h))

/-- Postcomposition with `(rootsOfUnity n M).subtype` is bijective on homomorphisms out of a
monoid `G` whose elements satisfy `g ^ n = 1`: every homomorphism `G →* Mˣ` lands in `μₙ(M)`. -/
theorem compHom_subtype_rootsOfUnity_bijective {G M : Type*} [Monoid G] [CommMonoid M] {n : ℕ}
    (hG : ∀ g : G, g ^ n = 1) :
    Function.Bijective
      (MonoidHom.compHom (rootsOfUnity n M).subtype :
        (G →* rootsOfUnity n M) →* (G →* Mˣ)) :=
  MonoidHom.compHom_bijective_of_forall_pow_eq_one Subtype.val_injective hG
    fun y hy ↦ ⟨⟨y, (mem_rootsOfUnity n y).2 hy⟩, rfl⟩

variable {R : Type*} [CommRing R]

/-- Multiplying by an `n`-th root of unity cannot turn an element whose `n`-th power
is not one into one. This supplies the nonzero denominators in root averaging. -/
theorem mul_sub_one_ne_zero_of_pow_eq_one {n : ℕ} {ζ y : R}
    (hζ : ζ ^ n = 1) (hy : y ^ n ≠ 1) :
    ζ * y - 1 ≠ 0 := by
  intro h
  apply hy
  have hpow := congrArg (fun z : R ↦ z ^ n) (sub_eq_zero.mp h)
  simpa [mul_pow, hζ] using hpow

/-- In a commutative ring without zero divisors, a root of unity that is congruent to `1` modulo an
ideal not containing its order is equal to `1`. -/
theorem eq_one_of_pow_eq_one_of_sub_one_mem [NoZeroDivisors R] {I : Ideal R} {n : ℕ}
    (hn : (n : R) ∉ I) {ζ : R} (hζ : ζ ^ n = 1) (hmem : ζ - 1 ∈ I) : ζ = 1 := by
  by_contra hne
  have : Nontrivial R := ⟨⟨ζ, 1, hne⟩⟩
  let : IsDomain R := NoZeroDivisors.to_isDomain R
  exact hn (I.mem_of_dvd (sub_one_dvd_natCast_of_pow_eq_one hζ hne) hmem)

/-- In a commutative ring without zero divisors, a root of unity that is congruent to `1` modulo a
proper ideal containing a prime `p` has `p`-power order. -/
theorem exists_pow_prime_pow_eq_one_of_sub_one_mem [NoZeroDivisors R] {I : Ideal R}
    (hI : I ≠ ⊤) {p : ℕ} (hp : p.Prime) (hpI : (p : R) ∈ I) {ζ : R} {m : ℕ} (hm : m ≠ 0)
    (hζ : ζ ^ m = 1) (hmem : ζ - 1 ∈ I) : ∃ k, ζ ^ p ^ k = 1 := by
  obtain ⟨k, r, hpr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  refine ⟨k, eq_one_of_pow_eq_one_of_sub_one_mem (I := I) (n := r) ?_ ?_ ?_⟩
  · -- `p` and `r` are coprime, so `1` is an integral combination of them and lies in `I`.
    refine fun hrI ↦ hI ?_
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpr)).map
        (Int.castRingHom R)
    rw [Ideal.eq_top_iff_one, ← hab]
    simpa using I.add_mem (I.mul_mem_left a hpI) (I.mul_mem_left b hrI)
  · rw [← pow_mul, hζ]
  · simpa using I.mem_of_dvd (sub_dvd_pow_sub_pow ζ 1 (p ^ k)) hmem

/-- In a commutative ring in which `2 ≠ 0`, `-1` is a primitive square root of unity. -/
theorem _root_.IsPrimitiveRoot.neg_one_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    IsPrimitiveRoot (-1 : R) 2 :=
  have : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  IsPrimitiveRoot.neg_one (ringChar R) fun h ↦
    h2 (by simpa [h] using ringChar.Nat.cast_ringChar (R := R))

/-- In a commutative ring in which `2 ≠ 0`, if there is no primitive `n`-th root of unity, then
`n ≠ 2`. -/
theorem ne_two_of_not_exists_isPrimitiveRoot (h2 : (2 : R) ≠ 0) {n : ℕ}
    (hno : ¬ ∃ ζ : R, IsPrimitiveRoot ζ n) : n ≠ 2 :=
  fun h ↦ hno ⟨-1, h ▸ IsPrimitiveRoot.neg_one_of_two_ne_zero h2⟩

/-- In a domain in which `2 ≠ 0`, the group `μ₂ = {±1}` of square roots of unity has two
elements. -/
theorem card_rootsOfUnity_two [IsDomain R] (h2 : (2 : R) ≠ 0) :
    Nat.card (rootsOfUnity 2 R) = 2 :=
  (IsPrimitiveRoot.neg_one_of_two_ne_zero h2).card_rootsOfUnity

/-- The square root of unity `-1` in a commutative ring. -/
def negOneRootsOfUnity : rootsOfUnity 2 R :=
  ⟨-1, (mem_rootsOfUnity 2 _).mpr (by simp)⟩

/-- The unit underlying the square root `-1` is the negative unit. -/
@[simp]
theorem coe_negOneRootsOfUnity :
    ((negOneRootsOfUnity : rootsOfUnity 2 R) : Rˣ) = -1 :=
  (rfl)

/-- In a ring without zero divisors, every square root of unity is `1` or `-1`. -/
theorem _root_.rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity [NoZeroDivisors R]
    (ζ : rootsOfUnity 2 R) :
    ζ = 1 ∨ ζ = negOneRootsOfUnity := by
  have h : ((ζ : Rˣ) : R) ∈ ({1, -1} : Set R) :=
    Units.val_set_image_rootsOfUnity_two (R := R) ▸ Set.mem_image_of_mem _ ζ.property
  rcases h with h | h
  · exact Or.inl (Subtype.ext (Units.ext h))
  · exact Or.inr (Subtype.ext (Units.ext h))

/-- The square roots `-1` and `1` coincide exactly when `2 = 0`. -/
@[simp]
theorem negOneRootsOfUnity_eq_one_iff :
    (negOneRootsOfUnity : rootsOfUnity 2 R) = 1 ↔ (2 : R) = 0 := by
  rw [← Subtype.coe_inj, ← Units.val_inj, coe_negOneRootsOfUnity, Units.val_neg,
    OneMemClass.coe_one, Units.val_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two]

/-- In a domain, the number of `n`-th roots of unity divides `n`: they form a cyclic group, and its
exponent divides `n`. -/
theorem card_rootsOfUnity_dvd [IsDomain R] (n : ℕ) : Nat.card (rootsOfUnity n R) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  have : NeZero n := ⟨hn⟩
  rw [← IsCyclic.exponent_eq_card]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one fun ζ ↦ OneMemClass.coe_eq_one.mp ζ.prop

/-- **A finite group of units of a domain consists of roots of unity.** A finite subgroup `H` of
`Rˣ` with `N` elements is the group of `N`-th roots of unity: it lies in it by Lagrange, and there
are at most `N` of those. -/
theorem _root_.Subgroup.eq_rootsOfUnity_natCard [IsDomain R] (H : Subgroup Rˣ) [Finite H] :
    H = rootsOfUnity (Nat.card H) R :=
  Subgroup.eq_of_le_of_card_ge (fun x hx ↦ (mem_rootsOfUnity _ _).2 <| by
    have h := congrArg ((↑) : H → Rˣ) (pow_card_eq_one' (G := H) (x := ⟨x, hx⟩))
    rwa [SubgroupClass.coe_pow, OneMemClass.coe_one] at h) (card_rootsOfUnity R _)

/-- The exponent of the product of the groups of `n i`-th roots of unity divides the least common
multiple of the `n i`. -/
theorem exponent_pi_rootsOfUnity_dvd_lcm {K ι : Type*} [CommMonoid K] [Fintype ι]
    (n : ι → ℕ) : Monoid.exponent (∀ i, rootsOfUnity (n i) K) ∣ Finset.univ.lcm n := by
  rw [Monoid.exponent_pi]
  refine Finset.lcm_dvd fun i hi ↦ dvd_trans ?_ (Finset.dvd_lcm hi)
  exact Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ OneMemClass.coe_eq_one.mp g.prop

/-- In a domain `K`, the exponent of the product of the groups of `n i`-th roots of unity is
nonzero in `K` when each `n i` is nonzero. -/
theorem exponent_pi_rootsOfUnity_cast_ne_zero {K ι : Type*} [CommRing K] [IsDomain K] [Finite ι]
    (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) :
    (Monoid.exponent (∀ i, rootsOfUnity (n i) K) : K) ≠ 0 := by
  have := Fintype.ofFinite ι
  -- An element of `μ_{n i}` whose order is the exponent of `μ_{n i}` is a primitive root of unity
  -- of that order in `K`, so that exponent is nonzero in `K`.
  have he (i : ι) : (Monoid.exponent (rootsOfUnity (n i) K) : K) ≠ 0 := by
    have : NeZero (n i) := ⟨hn i⟩
    obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := rootsOfUnity (n i) K)
      (Monoid.exponent_ne_zero.1 Monoid.exponent_ne_zero_of_finite)
    exact (IsPrimitiveRoot.coe_units_iff.2 <| IsPrimitiveRoot.coe_submonoidClass_iff.2 <|
      IsPrimitiveRoot.iff_orderOf.2 hg).neZero'.out
  -- The exponent of the product is the least common multiple of these exponents, which divides
  -- their product.
  rw [Monoid.exponent_pi]
  refine ne_zero_of_dvd_ne_zero ?_
    (Nat.cast_dvd_cast (Finset.lcm_dvd fun i hi ↦ Finset.dvd_prod_of_mem _ hi))
  rw [Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ he i

/-- In a commutative ring in which `2 ≠ 0`, the negative of a primitive `n`-th root of unity of
odd order `n` is a primitive `2n`-th root of unity. -/
theorem _root_.IsPrimitiveRoot.neg_of_odd {ζ : R} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : Odd n)
    (h2 : (2 : R) ≠ 0) : IsPrimitiveRoot (-ζ) (2 * n) := by
  have hneg := IsPrimitiveRoot.neg_one_of_two_ne_zero h2
  rw [IsPrimitiveRoot.iff_orderOf, neg_eq_neg_one_mul,
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, ← hneg.eq_orderOf, ← hζ.eq_orderOf]
  rwa [← hneg.eq_orderOf, ← hζ.eq_orderOf, Nat.coprime_two_left]

/-- In a commutative ring without zero divisors, a primitive fourth root of unity is a square root
of `-1`: its square is a primitive square root of unity. -/
theorem _root_.IsPrimitiveRoot.sq_eq_neg_one [NoZeroDivisors R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 4) : ζ ^ 2 = -1 :=
  (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right

/-- In a commutative ring without zero divisors, a primitive cube root of unity is a root of
`1 + X + X²`. -/
theorem _root_.IsPrimitiveRoot.one_add_add_sq [NoZeroDivisors R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 3) : 1 + ζ + ζ ^ 2 = 0 := by
  have h : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by linear_combination hζ.pow_eq_one
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by norm_num)))

/-- **Orthogonality of characters.** In a domain, the sum of the powers `(ζ ^ e) ^ a` over `a < m`
of a primitive `m`-th root of unity `ζ` is `m` if `m` divides `e`, and zero otherwise. -/
theorem _root_.IsPrimitiveRoot.sum_pow_pow_eq [IsDomain R] {ζ : R} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if m ∣ e then (m : R) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ (ζ ^ e) ^ a)]
  split_ifs with h
  · simp [(hζ.pow_eq_one_iff_dvd e).mpr h]
  · have h1 : ζ ^ e - 1 ≠ 0 := sub_ne_zero.mpr fun h' ↦ h ((hζ.pow_eq_one_iff_dvd e).mp h')
    refine (mul_eq_zero.mp ?_).resolve_left h1
    rw [mul_geom_sum, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

/-- **Orthogonality of characters, for an integral exponent.** In a field, the sum of the powers
`(ζ ^ e) ^ a` over `a < m` of a primitive `m`-th root of unity `ζ` is `m` if `m` divides the integer
`e`, and zero otherwise. -/
theorem _root_.IsPrimitiveRoot.sum_zpow_pow_eq {K : Type*} [Field K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℤ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if (m : ℤ) ∣ e then (m : K) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hr : (e % m).toNat = e % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  -- Reduce the exponent modulo `m`, where `ζ ^ m = 1`.
  have he : ζ ^ e = ζ ^ (e % m).toNat := by
    conv_lhs => rw [← Int.mul_ediv_add_emod e m]
    rw [zpow_add₀ (hζ.ne_zero hm.ne'), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul]
    nth_rw 1 [← hr]
    rw [zpow_natCast]
  rw [he, hζ.sum_pow_pow_eq]
  simp only [← Int.natCast_dvd_natCast, hr, Int.dvd_iff_emod_eq_zero, Int.emod_emod]

/-- **Orthogonality of characters in several variables.** In a domain, the sum of
`∏ᵢ (ζ ^ eᵢ) ^ jᵢ` over `j ∈ {0, …, m - 1} ^ ι`, for a primitive `m`-th root of unity `ζ`, is the
product over `i` of `m` if `m` divides `eᵢ`, and zero otherwise. -/
theorem _root_.IsPrimitiveRoot.sum_prod_pow_pow_eq [IsDomain R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ζ : R} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (e : ι → ℕ) :
    ∑ j : ι → Fin m, ∏ i, (ζ ^ e i) ^ (j i : ℕ) = ∏ i, if m ∣ e i then (m : R) else 0 := by
  simp only [← hζ.sum_pow_pow_eq, Fintype.prod_sum]

/-- **Orthogonality of characters on `{0, …, m - 1} ^ ι`.** In a field, for a primitive `m`-th root
of unity `ζ` and multi-indices `α, β : ι → ℕ` with all entries strictly less than `m`, summing
`∏ i, (ζ ^ β i * (ζ⁻¹) ^ α i) ^ (j i : ℕ)` over `j : ι → Fin m` equals `m ^ card ι` when `β = α`
and `0` otherwise. -/
theorem _root_.IsPrimitiveRoot.sum_prod_pow_mul_inv_pow_eq {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) {α β : ι → ℕ}
    (hα : ∀ i, α i < m) (hβ : ∀ i, β i < m) :
    ∑ j : ι → Fin m, ∏ i, (ζ ^ β i * (ζ⁻¹) ^ α i) ^ (j i : ℕ) =
      if β = α then (m : K) ^ Fintype.card ι else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp [Subsingleton.elim β α]
    · exact absurd (hα i) (Nat.not_lt_zero _)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm0
  have hpow (i : ι) : ζ ^ β i * (ζ⁻¹) ^ α i = ζ ^ ((β i : ℤ) - α i) := by
    rw [zpow_sub₀ hζ0, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  simp_rw [hpow]
  rw [← Fintype.prod_sum (fun i (t : Fin m) ↦ (ζ ^ ((β i : ℤ) - α i)) ^ (t : ℕ))]
  simp_rw [hζ.sum_zpow_pow_eq]
  have hdvd (i : ι) : ((m : ℤ) ∣ (β i : ℤ) - α i) ↔ β i = α i :=
    ⟨fun h ↦ (Nat.modEq_iff_dvd.2 h).symm.eq_of_lt_of_lt (hβ i) (hα i), fun h ↦ by simp [h]⟩
  simp_rw [hdvd]
  split_ifs with hβα
  · simp [hβα]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβα
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- A domain receiving an injective monoid homomorphism from a commutative monoid with enough
`n`-th roots of unity has enough `n`-th roots of unity: the image of a primitive root is primitive,
and the `n`-th roots of unity of a domain form a cyclic group. For instance, every field extension
of a field containing the `n`-th roots of unity contains them. -/
theorem _root_.HasEnoughRootsOfUnity.of_injective {M F : Type*} [CommMonoid M] [IsDomain R]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n] [FunLike F M R] [MonoidHomClass F M R] {f : F}
    (hf : Function.Injective f) :
    HasEnoughRootsOfUnity R n where
  prim := have ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot M n
    ⟨f ζ, hζ.map_of_injective hf⟩
  cyc := rootsOfUnity.isCyclic R n

variable (R) in
/-- A domain with enough `n`-th roots of unity, for `n ≠ 0`, has a primitive `n`-th root of
unity in `primitiveRoots n R`. -/
theorem _root_.HasEnoughRootsOfUnity.primitiveRoots_nonempty [IsDomain R] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity R n] : (primitiveRoots n R).Nonempty :=
  have ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R n
  ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ⟩

/-- A domain receiving an injective monoid homomorphism from a commutative monoid with enough
`n`-th roots of unity, for `n ≠ 0`, has a primitive `n`-th root of unity in
`primitiveRoots n R`. -/
theorem _root_.HasEnoughRootsOfUnity.primitiveRoots_nonempty_of_injective {M F : Type*}
    [CommMonoid M] [IsDomain R] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] [FunLike F M R]
    [MonoidHomClass F M R] {f : F} (hf : Function.Injective f) : (primitiveRoots n R).Nonempty :=
  have := HasEnoughRootsOfUnity.of_injective (n := n) hf
  HasEnoughRootsOfUnity.primitiveRoots_nonempty R n

/-- A domain with enough roots of unity for the exponent of a finite group `G` has `#G ≠ 0`: in its
fraction field, a primitive root of unity of that order makes the exponent a unit, so `#G` is a unit
(`TauCeti.isUnit_natCard_of_isUnit_exponent`). -/
theorem natCast_card_ne_zero_of_hasEnoughRootsOfUnity (R : Type*) [CommRing R] [IsDomain R]
    {G : Type*} [Group G] [Finite G] [HasEnoughRootsOfUnity R (Monoid.exponent G)] :
    (Nat.card G : R) ≠ 0 := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let K := FractionRing R
  have : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_injective (IsFractionRing.injective R K)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Monoid.exponent G)
  have h := (isUnit_natCard_of_isUnit_exponent (G := G) hζ.neZero'.out.isUnit).ne_zero
  exact fun h0 ↦ h (by rw [← map_natCast (algebraMap R K), h0, map_zero])

/-- For a prime `p`, the `p`th roots of unity of a commutative monoid are trivial exactly when it
has no primitive `p`th root of unity: a `p`th root of unity other than `1` has order `p`. -/
theorem rootsOfUnity_eq_bot_iff {M : Type*} [CommMonoid M] {p : ℕ} [Fact p.Prime] :
    rootsOfUnity p M = ⊥ ↔ ¬ ∃ ζ : M, IsPrimitiveRoot ζ p := by
  refine ⟨fun h ⟨ζ, hζ⟩ ↦ ?_, fun h ↦ eq_bot_iff.2 fun u hu ↦ Subgroup.mem_bot.2 <|
    by_contra fun hu1 ↦ h ⟨u, IsPrimitiveRoot.coe_units_iff.2 <|
      IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime ((mem_rootsOfUnity p u).1 hu) hu1)⟩⟩
  have hp := (Fact.out : p.Prime).one_lt
  have hu : (hζ.isUnit (by omega)).unit ∈ rootsOfUnity p M :=
    (mem_rootsOfUnity p _).2 (Units.ext (by simp [hζ.pow_eq_one]))
  rw [h, Subgroup.mem_bot, Units.ext_iff, IsUnit.unit_spec, Units.val_one] at hu
  rw [hζ.eq_orderOf, hu, orderOf_one] at hp
  exact lt_irrefl 1 hp

/-- The `n`-torsion of the unit group of a commutative monoid, written additively, is the group of
`n`-th roots of unity, written additively. -/
def torsionByUnitsEquivRootsOfUnity {M : Type*} [CommMonoid M] (n : ℕ) :
    Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ) ≃+ Additive (rootsOfUnity n M) where
  toFun x := Additive.ofMul ⟨x.val.toMul, (mem_rootsOfUnity _ _).2 <| by
    have hx := congrArg Additive.toMul ((Submodule.mem_torsionBy_iff _ _).1 x.property)
    rwa [natCast_zsmul, toMul_nsmul, toMul_zero] at hx⟩
  invFun ζ := ⟨Additive.ofMul (ζ.toMul : Mˣ), (Submodule.mem_torsionBy_iff _ _).2 <|
    Additive.toMul.injective <| by
      rw [natCast_zsmul, toMul_nsmul, toMul_ofMul, toMul_zero]
      exact (mem_rootsOfUnity _ _).1 ζ.toMul.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_torsionByUnitsEquivRootsOfUnity_apply {M : Type*} [CommMonoid M] (n : ℕ)
    (x : Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ)) :
    ((torsionByUnitsEquivRootsOfUnity n x).toMul : Mˣ) = x.val.toMul :=
  (rfl)

@[simp]
theorem coe_torsionByUnitsEquivRootsOfUnity_symm_apply {M : Type*} [CommMonoid M] (n : ℕ)
    (ζ : Additive (rootsOfUnity n M)) :
    ((torsionByUnitsEquivRootsOfUnity n).symm ζ : Additive Mˣ) = Additive.ofMul (ζ.toMul : Mˣ) :=
  (rfl)

/-- The `n`-torsion of the unit group of a commutative monoid, written additively, consists of the
`n`-th roots of unity; so it is finite when they are, for instance in a domain for `n ≠ 0`. -/
instance finite_torsionBy_additive_units {M : Type*} [CommMonoid M] (n : ℕ)
    [Finite (rootsOfUnity n M)] : Finite (Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ)) :=
  .of_equiv _ ((torsionByUnitsEquivRootsOfUnity n).toEquiv.trans Additive.toMul).symm

/-- In a commutative group, the kernel of the `n`-th power map is the group of `n`-th roots of
unity, through `toUnits`. -/
def powMonoidHomKerEquivRootsOfUnity {G : Type*} [CommGroup G] (n : ℕ) :
    (powMonoidHom n : G →* G).ker ≃* rootsOfUnity n G :=
  { toUnits.toEquiv.subtypeEquiv fun u ↦ by simp [mem_rootsOfUnity, ← map_pow] with
    map_mul' _ _ := Subtype.ext (map_mul toUnits _ _) }

@[simp]
theorem coe_powMonoidHomKerEquivRootsOfUnity_apply {G : Type*} [CommGroup G] (n : ℕ)
    (u : (powMonoidHom n : G →* G).ker) :
    (powMonoidHomKerEquivRootsOfUnity n u : Gˣ) = toUnits (u : G) :=
  (rfl)

@[simp]
theorem coe_powMonoidHomKerEquivRootsOfUnity_symm_apply {G : Type*} [CommGroup G] (n : ℕ)
    (ζ : rootsOfUnity n G) : ((powMonoidHomKerEquivRootsOfUnity n).symm ζ : G) = (ζ : Gˣ) :=
  (rfl)

/-- In a commutative group with enough `n`-th roots of unity, the kernel of the `n`-th power map
has `n` elements. -/
theorem natCard_powMonoidHom_ker (G : Type*) [CommGroup G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity G n] : Nat.card (powMonoidHom n : G →* G).ker = n :=
  (Nat.card_congr (powMonoidHomKerEquivRootsOfUnity n).toEquiv).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity G n)

/-- In a commutative group with enough `n`-th roots of unity, the kernel of the `n`-th power map
is finite. -/
instance finite_powMonoidHom_ker (G : Type*) [CommGroup G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity G n] : Finite (powMonoidHom n : G →* G).ker :=
  Nat.finite_of_card_ne_zero ((natCard_powMonoidHom_ker G n).trans_ne (NeZero.ne n))

/-- In a commutative group with enough `n`-th roots of unity, every element of the kernel of the
`n`-th power map has `k`-th power `1` exactly when `n` divides `k`. -/
theorem forall_powMonoidHom_ker_zpow_eq_one_iff (G : Type*) [CommGroup G] (n : ℕ)
    [HasEnoughRootsOfUnity G n] (k : ℤ) :
    (∀ a : (powMonoidHom n : G →* G).ker, (a : G) ^ k = 1) ↔ (n : ℤ) ∣ k := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot G n
  refine ⟨fun h ↦ (hζ.zpow_eq_one_iff_dvd k).1 (h ⟨ζ, hζ.pow_eq_one⟩), fun ⟨j, hj⟩ a ↦ ?_⟩
  rw [hj, zpow_mul, zpow_natCast, ← powMonoidHom_apply, a.property, one_zpow]

/-- For `n ∣ m`, raising to the power `m / n` maps the `m`-th roots of unity to the `n`-th roots of
unity. -/
def rootsOfUnityPowOfDvd {M : Type*} [CommMonoid M] {n m : ℕ} (h : n ∣ m) :
    rootsOfUnity m M →* rootsOfUnity n M :=
  ((powMonoidHom (m / n)).comp (rootsOfUnity m M).subtype).codRestrict _ fun η ↦ by
    rw [mem_rootsOfUnity, MonoidHom.comp_apply, powMonoidHom_apply, ← pow_mul,
      Nat.div_mul_cancel h]
    exact (mem_rootsOfUnity _ _).mp η.prop

/-- The power map `rootsOfUnityPowOfDvd h` raises a root of unity to the power `m / n`. -/
@[simp]
theorem coe_rootsOfUnityPowOfDvd_apply {M : Type*} [CommMonoid M] {n m : ℕ} (h : n ∣ m)
    (η : rootsOfUnity m M) : (rootsOfUnityPowOfDvd h η : Mˣ) = (η : Mˣ) ^ (m / n) :=
  (rfl)

/-- The kernel of the power map `rootsOfUnityPowOfDvd h` consists of the `m`-th roots of unity
that are `(m / n)`-th roots of unity. -/
theorem mem_ker_rootsOfUnityPowOfDvd_iff {M : Type*} [CommMonoid M] {n m : ℕ} (h : n ∣ m)
    {η : rootsOfUnity m M} : η ∈ (rootsOfUnityPowOfDvd h).ker ↔ (η : Mˣ) ^ (m / n) = 1 := by
  rw [MonoidHom.mem_ker, ← Subtype.coe_inj, coe_rootsOfUnityPowOfDvd_apply, OneMemClass.coe_one]

/-- For `k ∣ m`, if `M` has a primitive `k`-th root of unity, then some `m`-th root of unity is a
primitive `k`-th root of unity. -/
theorem exists_rootsOfUnity_isPrimitiveRoot_of_dvd {M : Type*} [CommMonoid M] {k m : ℕ}
    [NeZero k] (h : k ∣ m) {ζ : M} (hζ : IsPrimitiveRoot ζ k) :
    ∃ η : rootsOfUnity m M, IsPrimitiveRoot (η : Mˣ) k :=
  ⟨⟨hζ.toRootsOfUnity, rootsOfUnity_le_of_dvd h hζ.toRootsOfUnity.property⟩,
    IsPrimitiveRoot.coe_units_iff.mp (by simpa using hζ)⟩

/-- The power transition at a nonzero order is the identity. -/
@[simp]
theorem rootsOfUnityPowOfDvd_refl {M : Type*} [CommMonoid M] {n : ℕ} [NeZero n] :
    rootsOfUnityPowOfDvd (M := M) (dvd_refl n) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro η
  apply Subtype.ext
  simp [Nat.div_self (NeZero.pos n)]

/-- Power transitions compose along divisibility of orders. -/
@[simp]
theorem rootsOfUnityPowOfDvd_comp {M : Type*} [CommMonoid M] {n m l : ℕ}
    (h₁ : n ∣ m) (h₂ : m ∣ l) :
    (rootsOfUnityPowOfDvd (M := M) h₁).comp (rootsOfUnityPowOfDvd h₂) =
      rootsOfUnityPowOfDvd (h₁.trans h₂) := by
  apply MonoidHom.ext
  intro η
  apply Subtype.ext
  simp only [MonoidHom.comp_apply, coe_rootsOfUnityPowOfDvd_apply]
  rw [← pow_mul, Nat.div_mul_div h₂ h₁]

/-- In a reduced commutative ring of exponential characteristic `p`, there is no nontrivial
`pʲ`-th root of unity: `(u - 1) ^ pʲ = u ^ pʲ - 1`, so `u ^ pʲ = 1` forces `u = 1`. -/
theorem subsingleton_rootsOfUnity_prime_pow [IsReduced R] (p j : ℕ) [ExpChar R p] :
    Subsingleton (rootsOfUnity (p ^ j) R) := by
  have key (x : rootsOfUnity (p ^ j) R) : x = 1 := by
    have h : (x : Rˣ) ∈ rootsOfUnity 1 R :=
      (mem_rootsOfUnity_prime_pow_mul_iff R p j 1).1 (by simp)
    exact Subtype.ext (by simpa [mem_rootsOfUnity] using h)
  exact ⟨fun x y ↦ (key x).trans (key y).symm⟩

end TauCeti
