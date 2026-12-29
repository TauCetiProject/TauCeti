/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Lefschetz.Basic
import TauCeti.Algebra.DirectSum.Internal

/-!
# The Lefschetz decomposition in every degree

Let `ℓ` be a degree-one class with hard Lefschetz in top degree `r`, and assume that every
degree-zero vector is primitive, as holds when `ℓ ^ (r + 1) = 0`
(`TauCeti.Lefschetz.primitive_zero`). Every degree `n ≤ r` is the internal direct sum of the
images `ℓ ^ (n - i) * P i` of the primitive subspaces `P i` with `i ≤ min n (r - n)`. For
`2 * n ≤ r` this is `TauCeti.Lefschetz.isInternal_summand`. Above the middle degree the summands
are transported from degree `r - n` by the Lefschetz isomorphism.

The summands of a primitive subspace `P i` in the various degrees form a block, and the degree
pairing between complementary degrees respects the blocks. From the top degree on, a product of
elements from blocks of different primitive degrees vanishes. Within the block of `P i`, the
pairing is the Hodge–Riemann form of degree `i` up to the sign `(-1) ^ i`. A basis of each
primitive subspace therefore gives a basis of every piece, adapted to the blocks. If these bases are
orthogonal for the Hodge–Riemann forms, the degree pairing between complementary pieces is diagonal
in the resulting bases.

This is the decomposition used to reduce the Hodge–Riemann relations of a tensor product of two
algebras to truncated polynomial algebras in two variables, `TauCeti.TruncatedBivariate`.

## Main results

* `TauCeti.Lefschetz.isInternal_map_primitive_powMul`: the Lefschetz decomposition of every degree
  `n ≤ r`, when every degree-zero vector is primitive.
* `TauCeti.Lefschetz.powMul_mul_powMul_eq_zero`: blocks of different primitive degrees multiply to
  zero from the top degree on. `TauCeti.Lefschetz.powMul_mul_powMul_eq_zero_of_lt` needs
  primitivity only of the vector of the higher degree.
* `TauCeti.Lefschetz.deg_powMul_mul_powMul`: in complementary degrees, the pairing in one block is
  the Hodge–Riemann form up to sign.
* `TauCeti.Lefschetz.deg_powMul_mul_powMul_eq_zero`: for families of primitive vectors that are
  orthogonal for the Hodge–Riemann forms, the degree pairing of their images in complementary
  degrees is diagonal.
* `TauCeti.Lefschetz.lefschetzBasis`: the basis of a piece built from bases of the primitive
  subspaces.
* `TauCeti.Lefschetz.mem_span_pow_mul_basis`: when the pieces above the top degree vanish, every
  homogeneous element is a combination of the vectors `ℓ ^ (i - p) * b p j` built from bases `b p`
  of the primitive subspaces of degrees `p ≤ r / 2`.

## References

* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), 381–452, §7. The proof of Proposition 7.7 decomposes each factor using orthogonal
  bases of the primitive subspaces.
-/

public noncomputable section

open Module LinearMap Function

namespace TauCeti.Lefschetz

section Decomposition

variable {K R : Type*} [Ring K] [Semiring R] [Module K R] [SMulCommClass K R R]
  {A : ℕ → Submodule K R} [SetLike.GradedMul A] {ℓ : A 1} {r n : ℕ}

/-- Above the middle degree, the Lefschetz decomposition of degree `q` is carried to
degree `r - q` by the Lefschetz isomorphism. -/
private theorem isInternal_map_primitive_powMul_sub {q : ℕ} (ht : primitive ℓ r 0 = ⊤)
    (hq : 2 * q ≤ r) (hl : ∀ p (_hp : p ≤ q), Bijective (powMul ℓ p (r - p) (by omega))) :
    DirectSum.IsInternal fun i : Fin (q + 1) ↦
      (primitive ℓ r i).map (powMul ℓ i (r - q) (by have := i.isLt; omega)) := by
  have h := (isInternal_summand ht hq fun p hp ↦ hl p hp.le).map_linearEquiv
    (LinearEquiv.ofBijective _ (hl q le_rfl))
  convert h using 2 with i
  rw [summand_def, ← Submodule.map_comp]
  congr 1
  ext x
  simp

/-- **Lefschetz decomposition.** Suppose every degree-zero vector is primitive and hard Lefschetz
holds in every degree `p` with `p < n` and `p + n ≤ r`. Then for `n ≤ r`, the piece of degree `n`
is the internal direct sum of the images of the primitive subspaces of degrees
`i ≤ min n (r - n)` under multiplication by `ℓ ^ (n - i)`. -/
theorem isInternal_map_primitive_powMul (ht : primitive ℓ r 0 = ⊤) (hn : n ≤ r)
    (hl : ∀ p (_hp : p < n) (_hpn : p + n ≤ r), Bijective (powMul ℓ p (r - p) (by omega))) :
    DirectSum.IsInternal fun i : Fin (min n (r - n) + 1) ↦
      (primitive ℓ r i).map (powMul ℓ i n (by have := i.isLt; omega)) := by
  by_cases h2 : 2 * n ≤ r
  · convert (isInternal_summand ht h2 fun p hp ↦ hl p hp (by omega)).comp_equiv
      (finCongr (show min n (r - n) + 1 = n + 1 by omega)) using 2 with i
    simp [summand_def]
  · obtain ⟨q, rfl⟩ : ∃ q, n = r - q := ⟨r - n, by omega⟩
    convert (isInternal_map_primitive_powMul_sub ht (by omega)
      fun p hp ↦ hl p (by omega) (by omega)).comp_equiv
      (finCongr (show min (r - q) (r - (r - q)) + 1 = q + 1 by omega)) using 2 with i
    simp

variable {ι : ℕ → Type*}

/-- The basis of the piece of degree `n ≤ r` adapted to the Lefschetz decomposition: the
vectors `ℓ ^ (n - i) * b i j` for `i ≤ min n (r - n)`, where `b i` is a basis of the primitive
subspace of degree `i`. -/
def lefschetzBasis (ht : primitive ℓ r 0 = ⊤) (hn : n ≤ r)
    (hl : ∀ p (_hp : p < n) (_hpn : p + n ≤ r), Bijective (powMul ℓ p (r - p) (by omega)))
    (b : ∀ i : Fin (min n (r - n) + 1), Basis (ι i) K (primitive ℓ r i)) :
    Basis (Σ i : Fin (min n (r - n) + 1), ι i) K (A n) :=
  (isInternal_map_primitive_powMul ht hn hl).collectedBasis fun i ↦
    (b i).map ((primitive ℓ r i).equivMapOfInjective _
      (powMul_injective_of_le_min hn (Nat.le_of_lt_succ i.isLt)
        fun h ↦ (hl i h (by have := i.isLt; omega)).injective))

/-- The vectors of `lefschetzBasis` are the images `ℓ ^ (n - i) * b i j`. -/
@[simp] theorem lefschetzBasis_apply (ht : primitive ℓ r 0 = ⊤) (hn : n ≤ r)
    (hl : ∀ p (_hp : p < n) (_hpn : p + n ≤ r), Bijective (powMul ℓ p (r - p) (by omega)))
    (b : ∀ i : Fin (min n (r - n) + 1), Basis (ι i) K (primitive ℓ r i))
    (x : Σ i : Fin (min n (r - n) + 1), ι i) :
    lefschetzBasis ht hn hl b x =
      powMul ℓ x.1 n (by have := x.1.isLt; omega) (b x.1 x.2) := by
  simp [lefschetzBasis, Submodule.coe_equivMapOfInjective_apply]

/-- If hard Lefschetz holds up to the middle degree and the pieces above the top degree vanish,
every homogeneous element of degree `i` is a combination of the vectors `ℓ ^ (i - p) * b p j`, for
bases `b p` of the primitive subspaces of degrees `p ≤ r / 2`. -/
theorem mem_span_pow_mul_basis (hA : ∀ n, r < n → A n = ⊥)
    (hl : ∀ p (hp : 2 * p ≤ r), Bijective (powMul ℓ p (r - p) (by omega)))
    (b : ∀ i, Basis (ι i) K (primitive ℓ r i)) {i : ℕ} {u : R} (hu : u ∈ A i) :
    u ∈ Submodule.span K {z | ∃ x : Σ p, ι p, 2 * x.1 ≤ r ∧ x.1 ≤ i ∧
      z = (ℓ : R) ^ (i - x.1) * ((b x.1 x.2 : A x.1) : R)} := by
  rcases lt_or_ge r i with hi | hi
  · rw [hA i hi, Submodule.mem_bot] at hu
    rw [hu]
    exact zero_mem _
  set B := lefschetzBasis
    (primitive_zero ℓ (by rw [pow_succ]; exact pow_mul_eq_zero_of_eq_bot hA ℓ.property (by omega)))
    hi (fun p _ _ ↦ hl p (by omega)) fun p ↦ b p
  have h := Submodule.mem_map_of_mem (f := (A i).subtype) (B.mem_span ⟨u, hu⟩)
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  have := x.1.isLt
  exact ⟨⟨x.1, x.2⟩, by dsimp only; omega, by dsimp only; omega, by simp [B]⟩

end Decomposition

section Pairing

variable {K R : Type*} [Semiring K] [CommSemiring R] [Module K R] [SMulCommClass K R R]
  {A : ℕ → Submodule K R} [SetLike.GradedMul A] {ℓ : A 1} {r i j m n : ℕ}

/-- In degrees `m` and `n` with `r ≤ m + n`, the image `ℓ ^ (m - i) * x` of any vector of
degree `i` and the image `ℓ ^ (n - j) * y` of a primitive vector of a higher degree
`j ≤ r / 2` multiply to zero. -/
theorem powMul_mul_powMul_eq_zero_of_lt (hij : i < j) (hj : 2 * j ≤ r)
    (him : i ≤ m) (hjn : j ≤ n) (hmn : r ≤ m + n) (x : A i) {y : A j}
    (hy : y ∈ primitive ℓ r j) :
    (powMul ℓ i m him x : R) * powMul ℓ j n hjn y = 0 := by
  rw [coe_powMul, coe_powMul]
  have hz := pow_mul_eq_zero_of_le (show r - 2 * j + 1 ≤ m - i + (n - j) by omega)
    (mem_primitive_iff.mp hy)
  calc (ℓ : R) ^ (m - i) * x * (ℓ ^ (n - j) * y) = ℓ ^ (m - i + (n - j)) * y * x := by ring
    _ = 0 := by rw [hz, zero_mul]

/-- In degrees `m` and `n` with `r ≤ m + n`, the images `ℓ ^ (m - i) * x` and
`ℓ ^ (n - j) * y` of primitive vectors of different degrees `i ≠ j`, with `i ≤ r / 2` and
`j ≤ r / 2`, multiply to zero. -/
theorem powMul_mul_powMul_eq_zero (hij : i ≠ j) (hi : 2 * i ≤ r) (hj : 2 * j ≤ r)
    (him : i ≤ m) (hjn : j ≤ n) (hmn : r ≤ m + n) {x : A i} {y : A j}
    (hx : x ∈ primitive ℓ r i) (hy : y ∈ primitive ℓ r j) :
    (powMul ℓ i m him x : R) * powMul ℓ j n hjn y = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact powMul_mul_powMul_eq_zero_of_lt h hj him hjn hmn x hy
  · rw [mul_comm]
    exact powMul_mul_powMul_eq_zero_of_lt h hi hjn him (by omega) y hx

end Pairing

section Form

variable {K R : Type*} [CommRing K] [CommSemiring R] [Algebra K R]
  {A : ℕ → Submodule K R} [SetLike.GradedMul A] (ℓ : A 1) (deg : R →ₗ[K] K) {r i m n : ℕ}

/-- In complementary degrees `m + n = r`, the degree pairing of `ℓ ^ (m - i) * x` and
`ℓ ^ (n - i) * y` is the signed form of degree `i` evaluated at `x` and `y`, times `(-1) ^ i`. -/
theorem deg_powMul_mul_powMul (him : i ≤ m) (hin : i ≤ n) (hmn : m + n = r) (x y : A i) :
    deg ((powMul ℓ i m him x : R) * powMul ℓ i n hin y) = (-1) ^ i * form ℓ deg r i x y := by
  have hs : (-1 : K) ^ i * (-1) ^ i = 1 := by
    rw [← mul_pow]
    simp
  have he : r - 2 * i = m - i + (n - i) := by omega
  rw [form_apply, ← mul_assoc, hs, one_mul]
  congr 1
  simp only [coe_powMul, he, pow_add]
  ring

/-- Let `v i` be a family in the primitive subspace of degree `i`, orthogonal for the signed form
of degree `i` whenever `2 * i ≤ r`. For `2 * i ≤ r` and `2 * i' ≤ r`, in complementary degrees
`m + n = r`, the degree pairing of `ℓ ^ (m - i) * v i j` and `ℓ ^ (n - i') * v i' j'` vanishes
unless `⟨i, j⟩ = ⟨i', j'⟩`. -/
theorem deg_powMul_mul_powMul_eq_zero {ι : ℕ → Type*} {v : ∀ i, ι i → primitive ℓ r i}
    (hv : ∀ i, 2 * i ≤ r → Pairwise fun j j' ↦ form ℓ deg r i (v i j) (v i j') = 0)
    {x y : Σ i, ι i} (hxy : x ≠ y) (hx : 2 * x.1 ≤ r) (hy : 2 * y.1 ≤ r)
    (hxm : x.1 ≤ m) (hyn : y.1 ≤ n) (hmn : m + n = r) :
    deg ((powMul ℓ x.1 m hxm (v x.1 x.2) : R) * powMul ℓ y.1 n hyn (v y.1 y.2)) = 0 := by
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  by_cases h : i = i'
  · subst h
    have hj : j ≠ j' := fun hj ↦ hxy (hj ▸ rfl)
    rw [deg_powMul_mul_powMul ℓ deg hxm hyn hmn, hv i hx hj, mul_zero]
  · rw [powMul_mul_powMul_eq_zero h hx hy hxm hyn hmn.ge (v i j).property (v i' j').property,
      map_zero]

end Form

end TauCeti.Lefschetz
