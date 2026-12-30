/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Range

/-!
# Basic results on roots of unity

This file records a criterion for a root of unity congruent to `1` modulo an ideal to equal `1`,
with its consequence that such a root of unity has `p`-power order when the ideal is proper and
contains a prime `p`, and characterizes when `-1` is a primitive square root of unity and when
`μ₂` has two elements. In a domain with `2 ≠ 0` the cast `ℤˣ → Rˣ` identifies `ℤˣ` with `μ₂`, so
that a `μ₂`-valued symbol can be read as a sign, and such a domain has enough square roots of
unity; in any domain the number of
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
* `TauCeti.intUnitsMulEquivRootsOfUnityTwo R`: in a domain with `2 ≠ 0`, the isomorphism
  `ℤˣ ≃* rootsOfUnity 2 R` given by the cast `ℤ → R` on values
  (`TauCeti.coe_intUnitsMulEquivRootsOfUnityTwo_apply`).

* `TauCeti.torsionByUnitsEquivRootsOfUnity`: the `n`-torsion of `Mˣ`, written additively, is
  `μₙ(M)`, written additively.
* `TauCeti.powMonoidHomKerEquivRootsOfUnity`: in a commutative group, the kernel of the `n`-th
  power map is `μₙ`.
* `TauCeti.rootsOfUnityPowOfDvd`: for `n ∣ m`, the power map `η ↦ η ^ (m / n)` from `μₘ(M)` to
  `μₙ(M)`.
  Its kernel consists of the `(m / n)`-th roots of unity
  (`TauCeti.mem_ker_rootsOfUnityPowOfDvd_iff`), and two elements have the same image exactly when
  their `(m / n)`-th powers agree (`TauCeti.rootsOfUnityPowOfDvd_eq_iff`).

* `RingHom.rootsOfUnityEquiv`: for a commutative semiring with cancellation by nonzero elements
  and enough `n`-th roots of unity, a ring homomorphism into another such semiring where `n ≠ 0`
  induces an isomorphism on `n`-th roots of unity (characterized by
  `RingHom.coe_rootsOfUnityEquiv_apply` and `RingHom.map_coe_rootsOfUnityEquiv_symm_apply`).

## Main results

* `rootsOfUnity.pow_eq_one`: an element of `rootsOfUnity k M` has `k`-th power `1` in that
  subgroup.
* `rootsOfUnity.eq_of_mul_eq_mul_left`: in a monoid with zero and left cancellation, a nonzero
  multiple of a root of unity determines the root of unity.
* `TauCeti.sum_range_pow_eq_zero_of_pow_eq_one`: in a semiring with left cancellation by nonzero
  elements, the geometric sum of a nontrivial `n`-th root of unity is zero.
* `TauCeti.finite_rootsOfUnity`, `TauCeti.card_rootsOfUnity_le`: in a commutative semiring with
  cancellation by nonzero elements, the `n`-th roots of unity (`n ≠ 0`) are finite and number at
  most `n`.
* `RingHom.eq_of_pow_eq_one_of_map_eq`, `RingHom.restrictRootsOfUnity_injective_of_natCast_ne_zero`:
  in a commutative semiring with cancellation by nonzero elements, two `n`-th roots of unity with
  the same image under a ring homomorphism into a semiring where `n ≠ 0` are equal, so the induced
  map on `n`-th roots of unity is injective.
* `IsPrimitiveRoot.restrictRootsOfUnity`: a primitive root of unity stays primitive under an
  injective monoid homomorphism.
* `IsPrimitiveRoot.algebraMap_units`: a primitive root of unity among the units of `R` stays
  primitive in every algebra `A` with `R → A` injective.
* `TauCeti.compHom_subtype_rootsOfUnity_bijective`: postcomposition with
  `(rootsOfUnity n M).subtype` is bijective on homomorphisms out of a monoid whose elements satisfy
  `g ^ n = 1`.
* `AddMonoidHom.apply_surjective_iff_addOrderOf_eq`: if `n` is positive and `M` has enough
  `n`-th roots of unity, an injective additive map into `μₙ(M)`-valued characters of a group
  sends precisely the elements of order `n` to surjective characters.

* `TauCeti.eq_one_of_pow_eq_one_of_sub_one_mem`: in a commutative ring without zero divisors, a
  root of unity that is congruent to `1` modulo an ideal not containing its order is `1`.
* `TauCeti.exists_pow_prime_pow_eq_one_of_sub_one_mem`: in a commutative ring without zero
  divisors, a root of unity congruent to `1` modulo a proper ideal containing a prime `p` has
  `p`-power order.
* `TauCeti.mul_sub_one_ne_zero_of_pow_eq_one`: if `ζ ^ n = 1` and `y ^ n ≠ 1`, then `ζ * y - 1 ≠ 0`,
  which supplies the nonzero denominators in root averaging.
* `TauCeti.subsingleton_rootsOfUnity_prime_pow`: in a reduced commutative ring of exponential
  characteristic `p`, the group of `pʲ`-th roots of unity is trivial.
* `TauCeti.card_rootsOfUnity_two_eq_two_iff`: in a commutative ring without zero divisors, the
  group `μ₂ = {±1}` has two elements iff `2 ≠ 0`.
* `TauCeti.instHasEnoughRootsOfUnityTwo`: a domain with `2 ≠ 0` has enough square roots of
  unity.
* `TauCeti.card_rootsOfUnity_dvd`: in a domain, the number of `n`-th roots of unity divides `n`.
* `Subgroup.eq_rootsOfUnity_natCard`: in a domain, a finite group of `N` units is the group of
  `N`-th roots of unity.
* `TauCeti.exists_isPrimitiveRoot_of_forall_pow_eq_one_dvd`: in a domain, a family of `n`-th roots
  of unity whose common exponents are all multiples of `n` gives a primitive `n`-th root of unity.
* `TauCeti.exponent_pi_rootsOfUnity_cast_ne_zero`: in a domain, the exponent of a finite product
  of groups `μ_{n i}` is nonzero as soon as each `n i` is.
* `IsPrimitiveRoot.neg_one_iff`: `-1` is a primitive square root of unity iff `2 ≠ 0`.
* `TauCeti.ne_two_of_not_exists_isPrimitiveRoot`: when `2 ≠ 0`, a ring with no primitive `n`-th
  root of unity has `n ≠ 2`.
* `IsPrimitiveRoot.neg_of_odd`: when `2 ≠ 0`, the negative of a primitive root of unity of odd
  order `n` is a primitive `2n`-th root of unity.
* `IsPrimitiveRoot.toRootsOfUnity_zpow_surjective`: in a domain, every `n`-th root of unity is an
  integer power of a given primitive one.
* `IsPrimitiveRoot.sq_eq_neg_one`: a primitive fourth root of unity squares to `-1`.
* `IsPrimitiveRoot.one_add_add_sq`: a primitive cube root of unity is a root of `1 + X + X²`.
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

/-- In a monoid with zero and left cancellation, a nonzero multiple of a root of unity determines
the root of unity. For instance, the phase in the polar form of a nonzero complex number is
unique. -/
theorem _root_.rootsOfUnity.eq_of_mul_eq_mul_left {M : Type*} [CommMonoidWithZero M]
    [IsLeftCancelMulZero M] {k : ℕ} {c : M} (hc : c ≠ 0) {ζ ζ' : rootsOfUnity k M}
    (h : c * ((ζ : Mˣ) : M) = c * ((ζ' : Mˣ) : M)) : ζ = ζ' :=
  Subtype.ext (Units.ext (mul_left_cancel₀ hc h))

/-- An injective monoid homomorphism is injective on roots of unity. -/
theorem restrictRootsOfUnity_injective {R S F : Type*} [CommMonoid R] [CommMonoid S]
    [FunLike F R S] [MonoidHomClass F R S] (f : F) (n : ℕ) (hf : Function.Injective f) :
    Function.Injective (restrictRootsOfUnity f n) :=
  fun _ _ h ↦ Subtype.ext (Units.map_injective hf (congrArg Subtype.val h))

/-- A primitive `n`-th root of unity in `μₙ(R)` stays primitive under an injective monoid
homomorphism. -/
theorem _root_.IsPrimitiveRoot.restrictRootsOfUnity {R S F : Type*} [CommMonoid R] [CommMonoid S]
    [FunLike F R S] [MonoidHomClass F R S] {n : ℕ} {ζ : rootsOfUnity n R}
    (hζ : IsPrimitiveRoot ζ n) {f : F} (hf : Function.Injective f) :
    IsPrimitiveRoot (_root_.restrictRootsOfUnity f n ζ) n :=
  hζ.map_of_injective (restrictRootsOfUnity_injective f n hf)

/-- A primitive `n`-th root of unity among the units of `R` stays primitive in every `R`-algebra `A`
with `R → A` injective. -/
theorem _root_.IsPrimitiveRoot.algebraMap_units {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [FaithfulSMul R A] {n : ℕ} {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n) :
    IsPrimitiveRoot (algebraMap R A ζ) n :=
  (IsPrimitiveRoot.coe_units_iff.2 hζ).map_of_injective (FaithfulSMul.algebraMap_injective R A)

/-- Postcomposition with `(rootsOfUnity n M).subtype` is bijective on homomorphisms out of a
monoid `G` whose elements satisfy `g ^ n = 1`: every homomorphism `G →* Mˣ` lands in `μₙ(M)`. -/
theorem compHom_subtype_rootsOfUnity_bijective {G M : Type*} [Monoid G] [CommMonoid M] {n : ℕ}
    (hG : ∀ g : G, g ^ n = 1) :
    Function.Bijective
      (MonoidHom.compHom (rootsOfUnity n M).subtype :
        (G →* rootsOfUnity n M) →* (G →* Mˣ)) :=
  MonoidHom.compHom_bijective_of_forall_pow_eq_one Subtype.val_injective hG
    fun y hy ↦ ⟨⟨y, (mem_rootsOfUnity n y).2 hy⟩, rfl⟩

/-- Suppose `M` has enough `n`-th roots of unity, with `n` positive. If `f` embeds an additive
monoid into the `μ_n`-valued characters of an additive group `B`, then `f a` is onto `μ_n`
exactly when `a` has order `n`. -/
theorem _root_.AddMonoidHom.apply_surjective_iff_addOrderOf_eq {A B M : Type*}
    [AddMonoid A] [AddGroup B] [CommMonoid M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n]
    (f : A →+ B →+ Additive (rootsOfUnity n M)) (hf : Function.Injective f) (a : A) :
    Function.Surjective (f a) ↔ addOrderOf a = n := by
  rw [(f a).surjective_iff_addOrderOf_eq_natCard, addOrderOf_injective f hf,
    Nat.card_congr Additive.toMul, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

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

/-- In a semiring with left cancellation by nonzero elements, the geometric sum of a nontrivial
`n`-th root of unity is zero. -/
theorem sum_range_pow_eq_zero_of_pow_eq_one {R : Type*} [Semiring R] [IsLeftCancelMulZero R]
    {n : ℕ} {ζ : R} (hζ : ζ ^ n = 1) (hζ₁ : ζ ≠ 1) :
    ∑ i ∈ Finset.range n, ζ ^ i = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    have hmul : (∑ i ∈ Finset.range (k + 1), ζ ^ i) * ζ =
        (∑ i ∈ Finset.range (k + 1), ζ ^ i) * 1 := by
      rw [mul_one, Finset.sum_mul, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [← pow_succ, hζ, pow_zero, add_comm]
    by_contra hs
    exact hζ₁ (mul_left_cancel₀ hs hmul)

/-- Two `n`-th roots of unity of a commutative semiring with cancellation by nonzero elements that
have the same image under a ring homomorphism into a non-associative semiring where `n ≠ 0` are
equal. -/
theorem _root_.RingHom.eq_of_pow_eq_one_of_map_eq {R S : Type*} [CommSemiring R]
    [IsCancelMulZero R] [NonAssocSemiring S] (f : R →+* S) {n : ℕ} (hn : (n : S) ≠ 0)
    {μ ν : R} (hμ : μ ^ n = 1) (hν : ν ^ n = 1) (h : f μ = f ν) : μ = ν := by
  have hn₀ : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨u, rfl⟩ := IsUnit.of_pow_eq_one hν hn₀
  by_contra hne
  have hζne : μ * ↑u⁻¹ ≠ 1 := fun h1 ↦
    hne (by simpa [mul_assoc] using congrArg (· * (u : R)) h1)
  have hu : u ^ n = 1 := Units.ext (by simpa using hν)
  have hζpow : (μ * ↑u⁻¹) ^ n = 1 := by
    rw [mul_pow, hμ, one_mul, ← Units.val_pow_eq_pow_val, inv_pow, hu, inv_one, Units.val_one]
  have hsum := sum_range_pow_eq_zero_of_pow_eq_one hζpow hζne
  have hfζ : f (μ * ↑u⁻¹) = 1 := by rw [map_mul, h, ← map_mul, Units.mul_inv, map_one]
  have hfpow (i : ℕ) : f ((μ * ↑u⁻¹) ^ i) = 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, map_mul, ih, hfζ, one_mul]
  exact hn (by simpa [map_sum, hfpow] using congrArg f hsum)

/-- A ring homomorphism from a commutative semiring with cancellation by nonzero elements into a
commutative semiring where `n ≠ 0` is injective on `n`-th roots of unity. -/
theorem _root_.RingHom.restrictRootsOfUnity_injective_of_natCast_ne_zero {R S : Type*}
    [CommSemiring R] [IsCancelMulZero R] [CommSemiring S] (f : R →+* S) {n : ℕ} (hn : (n : S) ≠ 0) :
    Function.Injective (restrictRootsOfUnity f n) := fun x y hxy ↦
  Subtype.ext <| Units.ext <| f.eq_of_pow_eq_one_of_map_eq hn
    ((mem_rootsOfUnity' n _).mp x.property) ((mem_rootsOfUnity' n _).mp y.property) <| by
      simpa [restrictRootsOfUnity_coe_apply] using
        congrArg (fun z : rootsOfUnity n S ↦ ((z : Sˣ) : S)) hxy

/-- Promote a commutative semiring admitting an additive inverse of `1` to a commutative ring with
the same underlying commutative semiring structure. -/
@[instance_reducible]
private def commRingOfAddOneEqZero {S : Type*} [CommSemiring S] {a : S} (ha : a + 1 = 0) :
    CommRing S :=
  let : Neg S := ⟨(a * ·)⟩
  { ‹CommSemiring S›, ‹Neg S› with
    zsmul := zsmulRec
    neg_add_cancel x := by
      change a * x + x = 0
      calc a * x + x = (a + 1) * x := by rw [add_mul, one_mul]
        _ = 0 := by rw [ha, zero_mul] }

/-- In a commutative semiring with cancellation by nonzero elements, either `-1` exists or `1` is
the only `n`-th root of unity (`n ≠ 0`). -/
private theorem exists_add_one_eq_zero_or_subsingleton_rootsOfUnity {S : Type*} [CommSemiring S]
    [IsCancelMulZero S] (n : ℕ) [NeZero n] :
    (∃ a : S, a + 1 = 0) ∨ Subsingleton (rootsOfUnity n S) := by
  by_cases hneg : ∃ a : S, a + 1 = 0
  · exact Or.inl hneg
  · refine Or.inr (subsingleton_iff.mpr fun x y ↦ ?_)
    suffices ∀ z : rootsOfUnity n S, z = 1 by rw [this x, this y]
    intro z
    by_contra hz
    have hsum := sum_range_pow_eq_zero_of_pow_eq_one
      ((mem_rootsOfUnity' n _).mp z.property) (fun h ↦ hz (Subtype.ext (Units.ext h)))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [Finset.sum_range_succ', pow_zero] at hsum
    exact hneg ⟨_, hsum⟩

/-- In a commutative semiring with cancellation by nonzero elements, the group of `n`-th roots of
unity (`n ≠ 0`) is finite. -/
theorem finite_rootsOfUnity (S : Type*) [CommSemiring S] [IsCancelMulZero S] (n : ℕ) [NeZero n] :
    Finite (rootsOfUnity n S) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Finite.of_subsingleton
  rcases exists_add_one_eq_zero_or_subsingleton_rootsOfUnity (S := S) n with ⟨a, ha⟩ | _
  · let : CommRing S := commRingOfAddOneEqZero ha
    let : IsDomain S := {}
    infer_instance
  · exact Finite.of_subsingleton

/-- In a commutative semiring with cancellation by nonzero elements, there are at most `n` `n`-th
roots of unity (`n ≠ 0`). -/
theorem card_rootsOfUnity_le (S : Type*) [CommSemiring S] [IsCancelMulZero S] (n : ℕ) [NeZero n] :
    Nat.card (rootsOfUnity n S) ≤ n := by
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Unique (rootsOfUnity n S) := uniqueOfSubsingleton 1
    rw [Nat.card_unique]
    exact NeZero.one_le
  rcases exists_add_one_eq_zero_or_subsingleton_rootsOfUnity (S := S) n with ⟨a, ha⟩ | _
  · let : CommRing S := commRingOfAddOneEqZero ha
    let : IsDomain S := {}
    exact card_rootsOfUnity S n
  · have : Unique (rootsOfUnity n S) := uniqueOfSubsingleton 1
    rw [Nat.card_unique]
    exact NeZero.one_le

/-- **Reduction of roots of unity along a ring homomorphism.** If `R` is a commutative semiring
with cancellation by nonzero elements and enough `n`-th roots of unity, and `f : R →+* S` is a
ring homomorphism into another such semiring where `n ≠ 0`, then `f` restricts to an isomorphism
between the `n`-th roots of unity of `R` and those of `S`. -/
noncomputable def _root_.RingHom.rootsOfUnityEquiv {R S : Type*} [CommSemiring R]
    [IsCancelMulZero R] [CommSemiring S] [IsCancelMulZero S] (f : R →+* S) (n : ℕ)
    [HasEnoughRootsOfUnity R n] (hn : (n : S) ≠ 0) : rootsOfUnity n R ≃* rootsOfUnity n S :=
  MulEquiv.ofBijective (restrictRootsOfUnity f n) <| by
    have : NeZero n := ⟨fun h ↦ hn (by simp [h])⟩
    have : Finite (rootsOfUnity n S) := finite_rootsOfUnity S n
    refine (f.restrictRootsOfUnity_injective_of_natCast_ne_zero hn).bijective_of_nat_card_le ?_
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity R n]
    exact card_rootsOfUnity_le S n

/-- The isomorphism `RingHom.rootsOfUnityEquiv` acts by applying `f`. -/
@[simp]
theorem _root_.RingHom.coe_rootsOfUnityEquiv_apply {R S : Type*} [CommSemiring R]
    [IsCancelMulZero R] [CommSemiring S] [IsCancelMulZero S] (f : R →+* S) (n : ℕ)
    [HasEnoughRootsOfUnity R n] (hn : (n : S) ≠ 0) (ζ : rootsOfUnity n R) :
    ((f.rootsOfUnityEquiv n hn ζ : Sˣ) : S) = f ((ζ : Rˣ) : R) :=
  restrictRootsOfUnity_coe_apply f ζ

/-- The inverse of `RingHom.rootsOfUnityEquiv` lifts an `n`-th root of unity of `S` to the unique
`n`-th root of unity of `R` mapping to it under `f`. -/
@[simp]
theorem _root_.RingHom.map_coe_rootsOfUnityEquiv_symm_apply {R S : Type*} [CommSemiring R]
    [IsCancelMulZero R] [CommSemiring S] [IsCancelMulZero S] (f : R →+* S) (n : ℕ)
    [HasEnoughRootsOfUnity R n] (hn : (n : S) ≠ 0) (ζ : rootsOfUnity n S) :
    f (((f.rootsOfUnityEquiv n hn).symm ζ : Rˣ) : R) = ((ζ : Sˣ) : S) := by
  rw [← f.coe_rootsOfUnityEquiv_apply n hn, MulEquiv.apply_symm_apply]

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

/-- In a commutative ring, `-1` is a primitive square root of unity if and only if `2 ≠ 0`. -/
@[simp]
theorem _root_.IsPrimitiveRoot.neg_one_iff :
    IsPrimitiveRoot (-1 : R) 2 ↔ (2 : R) ≠ 0 := by
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_eq_prime_iff]
  simp [neg_eq_iff_add_eq_zero, one_add_one_eq_two]

/-- In a commutative ring in which `2 ≠ 0`, if there is no primitive `n`-th root of unity, then
`n ≠ 2`. -/
theorem ne_two_of_not_exists_isPrimitiveRoot (h2 : (2 : R) ≠ 0) {n : ℕ}
    (hno : ¬ ∃ ζ : R, IsPrimitiveRoot ζ n) : n ≠ 2 :=
  fun h ↦ hno ⟨-1, h ▸ IsPrimitiveRoot.neg_one_iff.2 h2⟩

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

/-- In a commutative ring without zero divisors, the group `μ₂ = {±1}` of square roots of unity
has two elements if and only if `2 ≠ 0`. -/
theorem card_rootsOfUnity_two_eq_two_iff [NoZeroDivisors R] :
    Nat.card (rootsOfUnity 2 R) = 2 ↔ (2 : R) ≠ 0 := by
  by_cases h2 : (2 : R) = 0
  · have : Unique (rootsOfUnity 2 R) := ⟨⟨1⟩, fun x ↦ by
      rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity x with rfl | rfl <;> simp [h2]⟩
    rw [Nat.card_unique]
    simp [h2]
  · have : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
    let : IsDomain R := NoZeroDivisors.to_isDomain R
    rw [(IsPrimitiveRoot.neg_one_iff.2 h2).card_rootsOfUnity]
    simp [h2]

section IntUnits

variable (R) [IsDomain R] [NeZero (2 : R)]

/-- The cast `ℤˣ → Rˣ`, which takes values in the square roots of unity. -/
private def intUnitsToRootsOfUnityTwo : ℤˣ →* rootsOfUnity 2 R :=
  (Units.map (Int.castRingHom R).toMonoidHom).codRestrict _ fun s ↦ by
    rw [mem_rootsOfUnity, ← map_pow, Int.units_sq, map_one]

private theorem bijective_intUnitsToRootsOfUnityTwo :
    Function.Bijective (intUnitsToRootsOfUnityTwo R) := by
  have hneg : intUnitsToRootsOfUnityTwo R (-1) = negOneRootsOfUnity :=
    Subtype.ext (Units.ext (by simp [intUnitsToRootsOfUnityTwo]))
  have hne : (negOneRootsOfUnity : rootsOfUnity 2 R) ≠ 1 :=
    negOneRootsOfUnity_eq_one_iff.not.2 (NeZero.ne 2)
  refine ⟨(injective_iff_map_eq_one _).2 fun s hs ↦ ?_, fun η ↦ ?_⟩
  · rcases Int.units_eq_one_or s with rfl | rfl
    · rfl
    · exact absurd (hneg ▸ hs) hne
  · rcases rootsOfUnity.eq_one_or_eq_negOneRootsOfUnity η with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, hneg⟩

/-- In an integral domain with `2 ≠ 0`, the cast `ℤˣ → Rˣ` is an isomorphism onto the square roots
of unity `μ₂(R) = {1, -1}`. -/
def intUnitsMulEquivRootsOfUnityTwo : ℤˣ ≃* rootsOfUnity 2 R :=
  .ofBijective _ (bijective_intUnitsToRootsOfUnityTwo R)

/-- The isomorphism `ℤˣ ≃* μ₂(R)` is the cast `ℤ → R` on values. -/
@[simp]
theorem coe_intUnitsMulEquivRootsOfUnityTwo_apply (s : ℤˣ) :
    ((intUnitsMulEquivRootsOfUnityTwo R s : Rˣ) : R) = ((s : ℤ) : R) :=
  (rfl)

/-- An integral domain with `2 ≠ 0` has enough square roots of unity: `-1` is a primitive square
root of unity, and the square roots of unity form a cyclic group. -/
instance instHasEnoughRootsOfUnityTwo : HasEnoughRootsOfUnity R 2 where
  prim := ⟨-1, IsPrimitiveRoot.neg_one_iff.2 (NeZero.ne 2)⟩
  cyc := inferInstance

end IntUnits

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

/-- **A family of roots of unity with no smaller common exponent yields a primitive root.** In a
domain, if every `c i` is an `n`-th root of unity and every common exponent of the `c i` is a
multiple of `n`, then the cyclic group of `n`-th roots of unity has exponent `n`, so it contains a
primitive `n`-th root of unity. -/
theorem exists_isPrimitiveRoot_of_forall_pow_eq_one_dvd [IsDomain R] {ι : Type*} {n : ℕ}
    [NeZero n] (c : ι → R) (hc : ∀ i, c i ^ n = 1) (h : ∀ m, (∀ i, c i ^ m = 1) → n ∣ m) :
    ∃ ζ : R, IsPrimitiveRoot ζ n := by
  have hexp : Monoid.exponent (rootsOfUnity n R) = n := by
    refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one rootsOfUnity.pow_eq_one)
      (h _ fun i ↦ ?_)
    simpa using congrArg (fun w : rootsOfUnity n R ↦ ((w : Rˣ) : R))
      (Monoid.pow_exponent_eq_one (rootsOfUnity.mkOfPowEq (c i) (hc i)))
  exact card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
    (IsCyclic.exponent_eq_card.symm.trans hexp)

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
  have hneg := IsPrimitiveRoot.neg_one_iff.2 h2
  rw [IsPrimitiveRoot.iff_orderOf, neg_eq_neg_one_mul,
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, ← hneg.eq_orderOf, ← hζ.eq_orderOf]
  rwa [← hneg.eq_orderOf, ← hζ.eq_orderOf, Nat.coprime_two_left]

/-- In a domain, every `n`-th root of unity is an integer power of a given primitive `n`-th root of
unity. -/
theorem _root_.IsPrimitiveRoot.toRootsOfUnity_zpow_surjective [IsDomain R] {ζ : R} {n : ℕ}
    [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    Function.Surjective fun k : ℤ ↦ hζ.toRootsOfUnity ^ k := by
  intro ξ
  have h : IsPrimitiveRoot (hζ.toRootsOfUnity : Rˣ) n :=
    IsPrimitiveRoot.coe_units_iff.1 (by rwa [IsPrimitiveRoot.val_toRootsOfUnity_coe])
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h.zpowers_eq.ge ξ.property)
  exact ⟨k, Subtype.ext ((Subgroup.coe_zpow _ _ _).trans hk)⟩

/-- In a commutative ring without zero divisors, a primitive fourth root of unity is a square root
of `-1`: its square is a primitive square root of unity. -/
theorem _root_.IsPrimitiveRoot.sq_eq_neg_one [NoZeroDivisors R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 4) : ζ ^ 2 = -1 :=
  (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right

/-- In a commutative ring without zero divisors, a primitive cube root of unity is a root of
`1 + X + X²`. -/
theorem _root_.IsPrimitiveRoot.one_add_add_sq [NoZeroDivisors R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 3) : 1 + ζ + ζ ^ 2 = 0 := by
  have h : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by
    rw [← sub_eq_zero.mpr hζ.pow_eq_one]
    ring
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by norm_num)))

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

/-- If m divides n / m, the power map after inclusion of μ_m into μ_n is trivial.
This applies in particular to m = 2 and n = 4. -/
@[simp]
theorem rootsOfUnityPowOfDvd_inclusion {k : Type*} [CommMonoid k] {m n : ℕ}
    (h : m ∣ n) (hd : m ∣ n / m)
    (ζ : rootsOfUnity m k) :
    rootsOfUnityPowOfDvd h (Subgroup.inclusion (rootsOfUnity_le_of_dvd h) ζ) = 1 := by
  rw [← MonoidHom.mem_ker, mem_ker_rootsOfUnityPowOfDvd_iff]
  rw [Subgroup.coe_inclusion]
  exact (mem_rootsOfUnity _ _).mp (rootsOfUnity_le_of_dvd hd ζ.property)

/-- Two `m`-th roots of unity have the same image under the power map `rootsOfUnityPowOfDvd h`
exactly when their `(m / n)`-th powers agree. -/
theorem rootsOfUnityPowOfDvd_eq_iff {M : Type*} [CommMonoid M] {n m : ℕ} (h : n ∣ m)
    {η η' : rootsOfUnity m M} :
    rootsOfUnityPowOfDvd h η = rootsOfUnityPowOfDvd h η' ↔ η ^ (m / n) = η' ^ (m / n) := by
  simp only [Subtype.ext_iff, coe_rootsOfUnityPowOfDvd_apply, SubmonoidClass.coe_pow]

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
