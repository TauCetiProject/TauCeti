/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.CharP.Invertible
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded supercommutativity

In a (possibly nonunital, nonassociative) ring `A` equipped with a family of homogeneous pieces
`ℬ : ι → σ` indexed by a Koszul-signed degree semiring `ι` (`[CommSemiring ι]
[Module ι (Additive ℤˣ)]`, in particular `ℤ`, `ℕ`, and `ZMod 2`), Koszul graded commutativity
`a * b = ((-1 : ℤˣ) ^ (p * q)) • (b * a)` for `a ∈ ℬ p` and `b ∈ ℬ q` has two direct consequences:

* When `ℬ` gives a `DirectSum.Decomposition` of `A`, every homogeneous element whose degree `p`
  has Koszul sign `(-1 : ℤˣ) ^ p = 1` (in particular, degree `0`) commutes with every element of
  `A`.
* Without requiring a decomposition, every homogeneous element whose degree `p` has Koszul sign
  `(-1 : ℤˣ) ^ p = -1` (in particular, degree `1`) satisfies `a * a = -(a * a)`. When `2` is
  invertible in the scalars, such an element squares to zero.

A graded ring without a specified unit may still have a left identity `e`. If the degrees form a
right-cancellative additive monoid and the elements of degree `0` commute with the homogeneous ones,
as they do under graded commutativity, then `e` has degree `0`.

## Main results

* `TauCeti.commute_of_mul_eq_uzpow_smul_mul`: a homogeneous element of degree `p` with
  `(-1 : ℤˣ) ^ p = 1` commutes with every element of `A`.
* `TauCeti.commute_of_mul_eq_uzpow_smul_mul_of_mem_zero`: every element of degree `0` commutes
  with every element of `A`.
* `TauCeti.mul_self_eq_neg_of_mul_eq_uzpow_smul_mul`: a homogeneous element of degree `p` with
  `(-1 : ℤˣ) ^ p = -1` satisfies `a * a = -(a * a)`.
* `TauCeti.mul_self_eq_neg_of_mul_eq_uzpow_smul_mul_of_mem_one`: every element of degree `1`
  satisfies `a * a = -(a * a)`.
* `TauCeti.mul_self_eq_zero_of_negOnePow_odd`: when `2` is invertible, an element whose square is
  fixed by the Koszul sign of an odd degree squares to zero.
* `TauCeti.isTwoSided_span_of_mul_eq_negOnePow_smul_mul`: in a `ℤ`-graded graded-commutative
  ring, the left ideal spanned by homogeneous elements is two-sided.
* `TauCeti.mem_zero_of_forall_mul_eq`: a left identity has degree `0` if the degrees form a
  right-cancellative additive monoid and the elements of degree `0` commute with the homogeneous
  elements.

For graded rings commutative up to an arbitrary sign function, see `TauCeti.IsEpsilonCommutative`
in `TauCeti.RingTheory.GradedAlgebra.Supercommutativity.Epsilon`.
-/

public section

open DirectSum

namespace TauCeti

universe uA uι

section SignedComm

variable {A : Type uA} {ι : Type uι} {σ : Type*}
  [NonUnitalNonAssocRing A] [CommSemiring ι] [Module ι (Additive ℤˣ)] [SetLike σ A]

/-- In an internally graded ring with Koszul signs, every homogeneous element whose degree `p`
satisfies `(-1 : ℤˣ) ^ p = 1` commutes with the entire ring. -/
theorem commute_of_mul_eq_uzpow_smul_mul [DecidableEq ι] [AddSubmonoidClass σ A] {ℬ : ι → σ}
    [Decomposition ℬ]
    (hcomm : ∀ {p q : ι} {a b : A},
      a ∈ ℬ p → b ∈ ℬ q → a * b = ((-1 : ℤˣ) ^ (p * q)) • (b * a))
    {p : ι} {a : A} (ha : a ∈ ℬ p) (hp : (-1 : ℤˣ) ^ p = 1) (b : A) : Commute a b := by
  induction b using Decomposition.inductionOn ℬ with
  | zero => simp [Commute, SemiconjBy]
  | @homogeneous q b => simpa [Commute, SemiconjBy, uzpow_mul, hp] using hcomm ha b.property
  | add x y hx hy => simp only [Commute, SemiconjBy, mul_add, add_mul, hx.eq, hy.eq]

/-- In an internally graded ring with Koszul signs, every element of degree `0` commutes with the
entire ring. -/
theorem commute_of_mul_eq_uzpow_smul_mul_of_mem_zero [DecidableEq ι] [AddSubmonoidClass σ A]
    {ℬ : ι → σ} [Decomposition ℬ]
    (hcomm : ∀ {p q : ι} {a b : A},
      a ∈ ℬ p → b ∈ ℬ q → a * b = ((-1 : ℤˣ) ^ (p * q)) • (b * a))
    {a : A} (ha : a ∈ ℬ 0) (b : A) : Commute a b :=
  commute_of_mul_eq_uzpow_smul_mul hcomm ha (uzpow_zero (-1)) b

/-- Under Koszul graded commutativity, every homogeneous element whose degree `p` satisfies
`(-1 : ℤˣ) ^ p = -1` squares to its own negative. -/
theorem mul_self_eq_neg_of_mul_eq_uzpow_smul_mul {ℬ : ι → σ}
    (hcomm : ∀ {p q : ι} {a b : A},
      a ∈ ℬ p → b ∈ ℬ q → a * b = ((-1 : ℤˣ) ^ (p * q)) • (b * a))
    {p : ι} {a : A} (ha : a ∈ ℬ p) (hp : (-1 : ℤˣ) ^ p = -1) : a * a = -(a * a) := by
  simpa [uzpow_mul, hp] using hcomm ha ha

/-- Under Koszul graded commutativity, every element of degree `1` squares to its own negative. -/
theorem mul_self_eq_neg_of_mul_eq_uzpow_smul_mul_of_mem_one {ℬ : ι → σ}
    (hcomm : ∀ {p q : ι} {a b : A},
      a ∈ ℬ p → b ∈ ℬ q → a * b = ((-1 : ℤˣ) ^ (p * q)) • (b * a))
    {a : A} (ha : a ∈ ℬ 1) : a * a = -(a * a) :=
  mul_self_eq_neg_of_mul_eq_uzpow_smul_mul hcomm ha (uzpow_one (-1))

end SignedComm

/-- If `2` is invertible in the scalars, an element `a` with `a * a = (-1) ^ (n * n) • (a * a)`
for an odd `n` squares to zero: in a graded-commutative algebra, every element of odd degree
squares to zero. -/
theorem mul_self_eq_zero_of_negOnePow_odd {K B : Type*} [Semiring K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing B] [Module K B] {a : B} {n : ℤ} (hn : Odd n)
    (ha : a * a = (n * n).negOnePow • (a * a)) : a * a = 0 :=
  eq_zero_of_eq_neg_of_invertible_two (R := K) <| by
    rwa [Int.negOnePow_mul_self, Int.negOnePow_odd _ hn, Units.neg_smul, one_smul] at ha

/-- In a `ℤ`-graded ring which is graded-commutative with the Koszul signs
`a * b = (-1) ^ (p * q) • (b * a)`, the left ideal spanned by homogeneous elements is two-sided:
a homogeneous generator times a homogeneous element is, up to sign, that element times the
generator. -/
theorem isTwoSided_span_of_mul_eq_negOnePow_smul_mul {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubmonoidClass σ A] {𝒜 : ℤ → σ} [Decomposition 𝒜]
    (hcomm : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a))
    {s : Set A} (hs : ∀ a ∈ s, SetLike.IsHomogeneousElem 𝒜 a) : (Ideal.span s).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    induction b using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous q b =>
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨p, hp⟩ := hs a ha
        rw [hcomm hp b.property, Units.smul_def]
        exact zsmul_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ha)) _
      | zero => simp
      | add a a' _ _ ha ha' => simpa only [add_mul] using add_mem ha ha'
      | smul r a _ ha => simpa only [smul_eq_mul, mul_assoc] using Ideal.mul_mem_left _ r ha
    | add b b' hb hb' => simpa only [mul_add] using add_mem hb hb'

/-- **A left identity has degree `0`.** Let `A` be a ring, not assumed unital or associative,
graded by a right-cancellative additive monoid, in which the elements of degree `0` commute with the
homogeneous elements. Then an element `e` with `e * a = a` for all `a` has degree `0`. -/
theorem mem_zero_of_forall_mul_eq {ι A σ : Type*} [AddMonoid ι] [IsRightCancelAdd ι]
    [DecidableEq ι] [NonUnitalNonAssocSemiring A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ)
    [Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    (hc : ∀ {i : ι} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 0 → a * b = b * a) {e : A}
    (he : ∀ a, e * a = a) : e ∈ 𝒜 0 := by
  classical
  -- Right multiplication by a homogeneous element commutes with the projections to the degrees.
  have key {j : ι} {a : A} (ha : a ∈ 𝒜 j) (i : ι) :
      (decompose 𝒜 a (i + j) : A) = decompose 𝒜 e i * a := by
    simpa [he] using (map_decompose_shift 𝒜 𝒜 (AddMonoidHom.mulRight a) (· + j)
      (add_left_injective j) (fun _ _ hx ↦ SetLike.mul_mem_graded hx ha) i e).symm
  -- So the component `e₀` of degree `0` is a left identity on homogeneous elements, and any other
  -- component is `eᵢ = e₀ eᵢ = eᵢ e₀`, a component of `e₀` of nonzero degree.
  rw [← sum_support_decompose 𝒜 e]
  refine sum_mem fun i _ ↦ ?_
  obtain rfl | hi := eq_or_ne i 0
  · exact SetLike.coe_mem _
  have h₀ : (decompose 𝒜 e 0 : A) * decompose 𝒜 e i = decompose 𝒜 e i := by
    rw [← key (SetLike.coe_mem _), zero_add, decompose_of_mem_same 𝒜 (SetLike.coe_mem _)]
  rw [← h₀, ← hc (SetLike.coe_mem _) (SetLike.coe_mem _), ← key (SetLike.coe_mem _), add_zero,
    decompose_of_mem_ne 𝒜 (SetLike.coe_mem _) hi.symm]
  exact zero_mem _

end TauCeti
