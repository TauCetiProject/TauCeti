/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Roots of unity in separably closed fields

Mathlib's `IsSepClosed.hasEnoughRootsOfUnity` provides primitive `n`-th roots of unity in a
separably closed field `E` in which `n` is nonzero. If `n` is nonzero in some algebra over a
commutative semiring `K`, then it is nonzero in `K`, hence in every algebra over `K` in which `K`
embeds. Hence a separably closed field `E` into which `K` embeds contains a primitive `n`-th root of
unity as soon as some domain over `K` does. For instance, the separable closure of a field `K`
contains every primitive root of unity found in an algebraic closure of `K`, and a separably closed
field of characteristic zero (take `K = ℕ`) contains every primitive root of unity found in a domain
of characteristic zero.

A separably closed field contains every root of unity of a domain over it.

The power maps between the groups of roots of unity in a separably closed field are surjective, also
when the orders are divisible by the characteristic.

## Main results

* `IsPrimitiveRoot.neZero_natCast_of_algebra`: if a domain over `K` contains a primitive `n`-th
  root of unity with `n ≠ 0`, then `n` is nonzero in `K`; by
  `IsPrimitiveRoot.neZero_natCast_of_dvd`, so is every divisor of `n`.
* `IsPrimitiveRoot.exists_isPrimitiveRoot_of_isSepClosed`: a separably closed field into which `K`
  embeds contains a primitive `n`-th root of unity as soon as some domain over `K` does.
* `IsOfFinOrder.mem_range_algebraMap_of_isSepClosed`: an element of finite order of a domain over a
  separably closed field lies in that field.
* `TauCeti.rootsOfUnityPowOfDvd_surjective`: in a separably closed field, for `n ∣ m` and `m ≠ 0`,
  the power map from the `m`-th to the `n`-th roots of unity is surjective.
-/

public section

namespace IsPrimitiveRoot

/-- If a domain `M` over a commutative semiring `K` contains a primitive `n`-th root of unity with
`n ≠ 0`, then `n` is nonzero in `K`. -/
theorem neZero_natCast_of_algebra (K : Type*) {M : Type*} [CommSemiring K] [CommRing M] [IsDomain M]
    [Algebra K M] {n : ℕ} [NeZero n] {ζ : M} (hζ : IsPrimitiveRoot ζ n) : NeZero (n : K) :=
  have := hζ.neZero'
  .of_map (algebraMap K M) (neZero := by rwa [map_natCast])

/-- If a domain `M` over a commutative semiring `K` contains a primitive `n`-th root of unity with
`0 < n`, then every divisor of `n` is nonzero in `K`. -/
theorem neZero_natCast_of_dvd (K : Type*) {M : Type*} [CommSemiring K] [CommRing M] [IsDomain M]
    [Algebra K M] {m n : ℕ} {ζ : M} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hmn : m ∣ n) :
    NeZero (m : K) :=
  have : NeZero n := .of_pos hn
  ⟨ne_zero_of_dvd_ne_zero (hζ.neZero_natCast_of_algebra K).ne (Nat.cast_dvd_cast hmn)⟩

/-- A separably closed field `E` that is a faithful algebra over a commutative semiring `K` (for
instance any field extension of a field `K`) contains a primitive `n`-th root of unity as soon as
some domain `M` over `K` does. -/
theorem exists_isPrimitiveRoot_of_isSepClosed (K : Type*) {E M : Type*}
    [CommSemiring K] [Field E] [IsSepClosed E] [Algebra K E] [FaithfulSMul K E]
    [CommRing M] [IsDomain M] [Algebra K M]
    {n : ℕ} {ζ : M} (hζ : IsPrimitiveRoot ζ n) :
    ∃ ξ : E, IsPrimitiveRoot ξ n := by
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨0, .zero⟩
  -- For `n ≠ 0`, `n` is nonzero in `M`, hence in `K` and in `E`.
  have := NeZero.mk hn
  have := hζ.neZero_natCast_of_algebra K
  have : NeZero (n : E) := .nat_of_injective (FaithfulSMul.algebraMap_injective K E)
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot E n

end IsPrimitiveRoot

/-- **A separably closed field contains the roots of unity of every domain over it**: an element of
finite order of a domain over a separably closed field `k` lies in the image of `k`. -/
theorem IsOfFinOrder.mem_range_algebraMap_of_isSepClosed (k : Type*) {A : Type*} [Field k]
    [IsSepClosed k] [CommRing A] [IsDomain A] [Algebra k A] {x : A} (hx : IsOfFinOrder x) :
    x ∈ (algebraMap k A).range := by
  have : NeZero (orderOf x) := ⟨hx.orderOf_pos.ne'⟩
  obtain ⟨ξ, hξ⟩ := (IsPrimitiveRoot.orderOf x).exists_isPrimitiveRoot_of_isSepClosed k (E := k)
  obtain ⟨i, -, hi⟩ := (hξ.map_of_injective (algebraMap k A).injective).eq_pow_of_pow_eq_one
    (pow_orderOf_eq_one x)
  exact ⟨ξ ^ i, by rw [map_pow, hi]⟩

namespace TauCeti

/-- **The power map between roots of unity in a separably closed field is surjective**: for
`n ∣ m` and `m ≠ 0` every `n`-th root of unity is the `m / n`-th power of an `m`-th root of unity.
It is not necessary that `m` is invertible in the field. -/
theorem rootsOfUnityPowOfDvd_surjective (k : Type*) [Field k] [IsSepClosed k] {n m : ℕ} [NeZero m]
    (h : n ∣ m) : Function.Surjective (rootsOfUnityPowOfDvd (M := k) h) := fun x => by
  have hd : m / n ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) h)
    (Nat.pos_of_dvd_of_pos h (NeZero.pos m))).ne'
  have : NeZero n := ⟨fun hn => NeZero.ne m (Nat.eq_zero_of_zero_dvd (hn ▸ h))⟩
  -- It is enough to find an `m / n`-th root of `x` in the field.
  suffices ∃ y : k, y ^ (m / n) = (x : kˣ) by
    obtain ⟨y, hy⟩ := this
    have hy0 : y ≠ 0 := fun h0 => (x : kˣ).ne_zero (by rw [← hy, h0, zero_pow hd])
    have hyx : Units.mk0 y hy0 ^ (m / n) = (x : kˣ) := Units.ext (by simpa using hy)
    refine ⟨⟨Units.mk0 y hy0, ?_⟩, Subtype.ext ((coe_rootsOfUnityPowOfDvd_apply h _).trans hyx)⟩
    rw [mem_rootsOfUnity, ← Nat.div_mul_cancel h, pow_mul, hyx]
    exact (mem_rootsOfUnity _ _).1 x.property
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases hp.char_is_prime_or_zero k p with hp' | rfl
  -- In characteristic `p` split off the power of `p`, which acts bijectively on the finite `μₙ`.
  · obtain ⟨a, d, hd', had⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp'.ne_one
    have : Fact p.Prime := ⟨hp'⟩
    have : NeZero (d : k) := ⟨mt (CharP.cast_eq_zero_iff k p d).1 hd'⟩
    have hinj : Function.Injective fun z : rootsOfUnity n k => z ^ p ^ a :=
      fun z w hzw => Subtype.ext <| Units.ext <| iterateFrobenius_inj k p a <| by
        simpa [iterateFrobenius_def] using
          congrArg (fun u : rootsOfUnity n k => ((u : kˣ) : k)) hzw
    obtain ⟨w, rfl⟩ := Finite.surjective_of_injective hinj x
    obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq ((w : kˣ) : k) d
    exact ⟨y, by rw [had, mul_comm, pow_mul, hy]; simp⟩
  · have : CharZero k := CharP.charP_to_charZero k
    have : NeZero ((m / n : ℕ) : k) := ⟨Nat.cast_ne_zero.2 hd⟩
    exact IsSepClosed.exists_pow_nat_eq _ _

variable {k : Type*} [Field k] [IsSepClosed k] {m n : ℕ} [NeZero n]

/-- Over a separably closed field, for m dividing positive n, the kernel of the power
transition consists of the m-th powers of n-th roots of unity. -/
theorem ker_rootsOfUnityPowOfDvd (h : m ∣ n) :
    (rootsOfUnityPowOfDvd (M := k) h).ker =
      (powMonoidHom m : rootsOfUnity n k →* rootsOfUnity n k).range := by
  ext ζ
  rw [mem_ker_rootsOfUnityPowOfDvd_iff, MonoidHom.mem_range]
  constructor
  · intro hz
    have hd := Nat.div_dvd_of_dvd h
    obtain ⟨η, he⟩ := rootsOfUnityPowOfDvd_surjective k hd
      ⟨ζ, (mem_rootsOfUnity _ _).mpr hz⟩
    refine ⟨η, Subtype.ext ?_⟩
    have he' := congrArg Subtype.val he
    simpa only [coe_rootsOfUnityPowOfDvd_apply, Nat.div_div_self h (NeZero.ne n),
      powMonoidHom_apply, SubmonoidClass.coe_pow] using he'
  · rintro ⟨η, rfl⟩
    rw [powMonoidHom_apply, SubmonoidClass.coe_pow, ← pow_mul, Nat.mul_div_cancel' h]
    exact (mem_rootsOfUnity _ _).mp η.property

end TauCeti
