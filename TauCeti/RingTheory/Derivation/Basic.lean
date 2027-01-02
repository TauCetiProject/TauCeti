/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.RingTheory.Derivation.Leibniz

/-!
# Basic properties of derivations

A derivation vanishes on the image `(n : A)` of a natural number (`Derivation.map_natCast`). A
numeric literal `(OfNat.ofNat n : A)` with `2 ≤ n` is not syntactically such a cast, so `simp`
does not apply that lemma to it. This file adds the literal form `Derivation.map_ofNat`, so that
`simp` differentiates polynomial expressions with numeric coefficients, for instance partial
derivatives `MvPolynomial.pderiv i (3 * X 0 ^ 2)`. A derivation also annihilates `n`-th powers
whenever `(n : A) = 0`, for instance `p`-th powers in characteristic `p`
(`Derivation.map_pow_eq_zero_of_natCast_eq_zero`).

A derivation differentiates a finite product termwise: `D (∏ i ∈ s, f i)` is the sum over
`j ∈ s` of `D (f j)` times the product of the other factors. In particular, a derivation `δ`
with `δ tⱼ = δᵢⱼ` sends a monomial `∏ⱼ tⱼ ^ βⱼ` to `βᵢ ∏ⱼ tⱼ ^ (β - eᵢ)ⱼ`, and its `n`-th
iterate sends it to `βᵢ (βᵢ - 1) ⋯ (βᵢ - n + 1) ∏ⱼ tⱼ ^ (β - n eᵢ)ⱼ`.

Iterates of a derivation remain linear over the scalars, so they commute with finite scalar
linear combinations. On products they satisfy the general Leibniz rule
`Dⁿ (a * b) = ∑ (n choose i) Dⁱ a Dⁿ⁻ⁱ b`, and they commute with multiplication by an element
whose derivative vanishes. If `D (D N) = 0`, then `Dⁱ (N ^ p)` is `p (p - 1) ⋯ (p - i + 1)` times
`D N ^ i * N ^ (p - i)`; so when also `D (D L) = 0`, `Dᵏ` kills `N ^ p * L ^ q` once `p + q < k`.
The iterates of a multiple `b • D` by `b : A` are combinations
`(b • D)^[n] = ∑ k ≤ n, c n k * D^[k]` of the iterates of `D`, with coefficients
`c n k = smulIterCoeff D b n k` given by an explicit recursion; the coefficient of `D` in
`(b • D)^[n + 1]` is `(b • D)^[n] b`. The same coefficients expand `(b • X) ^ n` for every
operator `X` on an `A`-module with the Leibniz rule `X (c • m) = c • X m + D c • m`, such as the
covariant derivative of a connection along `D`; the iterates of `b • D` are the case `X = D`.

Over a ring, the derivative of the total inverse `Ring.inverse a` is `-(Ring.inverse a) ^ 2 • D a`,
as for `⅟a`. If `D x = 1`, the divided power `x ^ (j + 1) / (j + 1)!` differentiates to
`x ^ j / j!` whenever `(j + 1)!` is a unit; this holds over any commutative semiring.

An element whose derivative is a unit is squarefree, since a square factor `x * x` of `a` makes
`x` divide `D a`. This detects squarefreeness of a polynomial from a partial derivative that is a
unit, without factoring it.

The elements killed by a derivation form a subalgebra (`Derivation.kerSubalgebra`), and a subfield
if the ring is a field (`Derivation.kerSubfield`).

A derivation over any scalars `S` which vanishes on the image of `R` is `R`-linear
(`Derivation.ofMapAlgebraMap`). In particular, the difference of two derivations which agree on the
image of `R` is `R`-linear (`Derivation.subRelative`). An `R`-algebra isomorphism
`e : A ≃ₐ[R] B` transports a derivation `D` of `A` to the derivation `e ∘ D ∘ e⁻¹` of `B`
(`Derivation.conjAlgEquiv`); this conjugation is semilinear over `e` (`Derivation.conjAlgEquivₛₗ`).

## Main results

* `Derivation.map_ofNat`: a derivation vanishes on numeric literals.
* `Derivation.map_invOf_ofNat`: a derivation vanishes on the inverse of a numeral.
* `Derivation.restrictScalars_self`: an `R`-derivation, regarded as an `R`-derivation by restriction
  of scalars, is itself.
* `Derivation.map_pow_eq_zero_of_natCast_eq_zero`: a derivation vanishes on `n`-th powers when
  `(n : A) = 0`, for instance on `p`-th powers in characteristic `p`.
* `Derivation.leibniz_prod`: the Leibniz rule for finite products.
* `Derivation.apply_prod_pow_of_apply_eq`: a derivation dual to the `i`-th coordinate
  differentiates a monomial in the coordinates by lowering its `i`-th exponent.
* `Derivation.iterate_apply_prod_pow_of_apply_eq`: the iterates of such a derivation on a
  monomial in the coordinates.
* `Derivation.iterate_sum_smul`: iterated differentiation commutes with scalar linear combinations.
* `Derivation.leibniz_toLinearMap`: the linear map underlying a derivation satisfies the Leibniz
  rule in the form used for linear endomorphisms.
* `Derivation.commute_mulLeft_toLinearMap`: multiplication by an element of the kernel of a
  derivation commutes with the derivation.
* `Derivation.iterate_apply_mul`: the general Leibniz rule for iterates of a derivation.
* `Derivation.iterate_apply_mul_of_apply_eq_zero`: iterates commute with multiplication by a
  constant.
* `Derivation.iterate_apply_pow_of_apply_apply_eq_zero`: the iterated derivatives of `N ^ p` when
  `D (D N) = 0`.
* `Derivation.iterate_apply_pow_mul_pow_eq_zero`: `Dᵏ (N ^ p * L ^ q) = 0` when `p + q < k` and
  `N`, `L` have vanishing second derivative.
* `Derivation.iterate_apply_pow_of_apply_eq_one`: if `D x = 1`, then `D^[j] (x ^ k)` is the
  descending factorial `k (k - 1) ⋯ (k - j + 1)` times `x ^ (k - j)`.
* `Derivation.iterate_smul_apply`: iterates of scalar multiples of a derivation.
* `Derivation.exists_iterate_smul_eq_zero`: scalar multiples preserve local nilpotence.
* `Derivation.smulIterCoeff`: the coefficients of the expansion of `(b • D)^[n]`, `b : A`.
* `Derivation.smul_pow_eq_sum_of_leibniz`: `(b • X) ^ n` as a combination of the `X ^ k`, for an
  operator `X` with the Leibniz rule along `D`.
* `Derivation.iterate_smul_apply_eq_sum`: `(b • D)^[n]` as a combination of the `D^[k]`.
* `TauCeti.eq_zero_of_sum_pow_smul_eq_zero`, `TauCeti.sum_pow_smul_eq_of_apply_eq_zero`:
  determining the coefficients of an expansion in powers of a single coordinate `x` with
  `D x = 1` under an additive operator satisfying the Leibniz rule for `D`.
* `Derivation.iterate_smul_apply_eq_add_sum`: the split expansion of `(b • D)^[n]` for `2 ≤ n`.
* `Derivation.smulIterCoeff_succ_one`: the coefficient of `D` in `(b • D)^[n + 1]`.
* `Derivation.map_smulIterCoeff`: the coefficients are natural in the ring.
* `Derivation.smulIterSumCoeff`, `Derivation.sum_smulIterSumCoeff_mul`: an operator
  `∑ i ≤ m, aᵢ (b • D)ⁱ` as a combination of the `Dʲ`, `j ≤ m`.
* `Derivation.leibniz_ringInverse`: the derivative of `Ring.inverse a`.
* `Derivation.leibniz_ringInverse_factorial_mul_pow_succ`: the derivative of the divided power
  `x ^ (j + 1) / (j + 1)!` when `D x = 1`.
* `Derivation.squarefree_of_isUnit`: an element whose derivative is a unit is squarefree.
* `Derivation.kerSubalgebra`, `Derivation.kerSubfield`: the subalgebra, respectively subfield, of
  the elements killed by a derivation.
* `Derivation.ofMapAlgebraMap`: a derivation killing the image of `R` as an `R`-derivation.
* `Derivation.subRelative`: the difference of two `k`-derivations `S → M` agreeing on
  `algebraMap R S`, viewed as an `R`-derivation `S → M`.
* `Derivation.conjAlgEquiv`: a derivation transported along an algebra isomorphism.
* `Derivation.conjAlgEquivₛₗ`: this transport as a map semilinear over the isomorphism.
-/

public section

namespace Derivation

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
  [Module A M] [Module R M] (D : Derivation R A M)

/-- The subalgebra of the elements killed by a derivation. -/
def kerSubalgebra : Subalgebra R A where
  carrier := {a | D a = 0}
  mul_mem' ha hb := by simp_all
  add_mem' ha hb := by simp_all
  algebraMap_mem' := D.map_algebraMap

variable {D} in
/-- `D.kerSubalgebra` consists of the elements `a` with `D a = 0`. -/
@[simp]
theorem mem_kerSubalgebra {a : A} : a ∈ D.kerSubalgebra ↔ D a = 0 :=
  Iff.rfl

/-- A derivation vanishes on numeric literals. -/
@[simp]
theorem map_ofNat (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat, map_natCast]

/-- A derivation vanishes on the inverse of an invertible numeral, such as `⅟2`. -/
@[simp]
theorem map_invOf_ofNat (n : ℕ) [n.AtLeastTwo] [Invertible (ofNat(n) : A)] :
    D ⅟(ofNat(n) : A) = 0 := by
  have h : (ofNat(n) : A) • D ⅟(ofNat(n) : A) = 0 := by
    simpa using (D.leibniz (ofNat(n) : A) ⅟(ofNat(n) : A)).symm
  rw [← one_smul A (D _), ← invOf_mul_self (ofNat(n) : A), mul_smul, h, smul_zero]

/-- Restricting the scalars of an `R`-derivation along the identity of `R` leaves it unchanged. -/
@[simp]
theorem restrictScalars_self : D.restrictScalars R = D :=
  ext (restrictScalars_apply R D)

/-- A derivation annihilates `n`-th powers whenever `(n : A) = 0`; for instance, in
characteristic `p` it annihilates `p`-th powers. -/
theorem map_pow_eq_zero_of_natCast_eq_zero {n : ℕ} (hn : (n : A) = 0) (x : A) :
    D (x ^ n) = 0 := by
  rw [leibniz_pow, ← Nat.cast_smul_eq_nsmul A, hn, zero_smul]

/-- **Leibniz rule for finite products**: `D (∏ i ∈ s, f i)` is the sum over `j ∈ s` of
`D (f j)` times the product of the other factors. -/
theorem leibniz_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, (∏ i ∈ s.erase j, f i) • D (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,
      Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h), smul_smul]

/-- A derivation that vanishes on each `f j` for `j ∈ s` vanishes on any product of powers
of these elements. -/
theorem apply_prod_pow_eq_zero {ι : Type*} {s : Finset ι} {f : ι → A} {e : ι → ℕ}
    (h : ∀ j ∈ s, D (f j) = 0) : D (∏ j ∈ s, f j ^ e j) = 0 := by
  classical
  rw [leibniz_prod]
  exact Finset.sum_eq_zero fun j hj ↦ by simp [leibniz_pow, h j hj]

/-- The correction from differentiating the coefficient is divisible by the omitted
coordinate in the multiplier of the complementary product. -/
theorem apply_mul_prod_of_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R A A) {x : ι → A} (i : ι)
    (h : ∀ j, D (x j) = if j = i then 1 else 0) (u : A) :
    D (u * ∏ j, x j) = (u + x i * D u) * ∏ j ∈ Finset.univ.erase i, x j := by
  rw [leibniz, leibniz_prod]
  simp only [h, smul_eq_mul, mul_ite_zero, Fintype.sum_ite_eq', mul_one]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), add_mul]
  ac_rfl

/-- A derivation dual to the `i`-th coordinate differentiates a monomial `∏ⱼ tⱼ ^ βⱼ` in the
coordinates to `βᵢ ∏ⱼ tⱼ ^ (β - eᵢ)ⱼ`. -/
theorem apply_prod_pow_of_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : Derivation R A A) {t : ι → A} {i : ι} (ht : ∀ j, δ (t j) = if j = i then 1 else 0)
    (β : ι → ℕ) :
    δ (∏ j, t j ^ β j) = β i • ∏ j, t j ^ (β - Pi.single i 1 : ι → ℕ) j := by
  have hrest : δ (∏ j ∈ Finset.univ.erase i, t j ^ β j) = 0 :=
    δ.apply_prod_pow_eq_zero fun j hj ↦ by simp [ht, Finset.ne_of_mem_erase hj]
  have hcongr : ∏ j ∈ Finset.univ.erase i, t j ^ (β - Pi.single i 1 : ι → ℕ) j =
      ∏ j ∈ Finset.univ.erase i, t j ^ β j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hcongr, leibniz, hrest,
    leibniz_pow, ht]
  simp only [ite_true, smul_eq_mul, mul_one, nsmul_eq_mul, Pi.sub_apply,
    Pi.single_eq_same]
  ring

/-- The `n`-th iterate of a derivation dual to the `i`-th coordinate sends a monomial
`∏ⱼ tⱼ ^ βⱼ` in the coordinates to `βᵢ (βᵢ - 1) ⋯ (βᵢ - n + 1) ∏ⱼ tⱼ ^ (β - n eᵢ)ⱼ`. In particular
it kills the monomial once `n > βᵢ`. -/
theorem iterate_apply_prod_pow_of_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : Derivation R A A) {t : ι → A} {i : ι} (ht : ∀ j, δ (t j) = if j = i then 1 else 0)
    (β : ι → ℕ) (n : ℕ) :
    (⇑δ)^[n] (∏ j, t j ^ β j) =
      (β i).descFactorial n • ∏ j, t j ^ (β - Pi.single i n : ι → ℕ) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : (β - Pi.single i n : ι → ℕ) - Pi.single i 1 = β - Pi.single i (n + 1) := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*, Nat.sub_sub]
    rw [Function.iterate_succ_apply', ih, map_nsmul, apply_prod_pow_of_apply_eq δ ht, hexp,
      smul_smul, Nat.descFactorial_succ]
    simp [mul_comm]

/-- Iterated differentiation commutes with finite scalar linear combinations. -/
theorem iterate_sum_smul {ι : Type*} (D : Derivation R A A) (m : ℕ) (s : Finset ι)
    (c : ι → R) (f : ι → A) :
    (D : A → A)^[m] (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • (D : A → A)^[m] (f i) := by
  have h := map_sum (D.toLinearMap ^ m) (fun i ↦ c i • f i) s
  simp only [LinearMap.map_smul] at h
  simpa only [pow_apply_eq_iterate, coeFn_coe] using h

/-- The linear map underlying a derivation satisfies the Leibniz rule
`D (x * y) = D x * y + x * D y`, in the form taken by the Leibniz lemmas for linear endomorphisms
such as `Module.End.pow_apply_mul_of_leibniz`. -/
theorem leibniz_toLinearMap (D : Derivation R A A) (x y : A) :
    (D : Module.End R A) (x * y) = (D : Module.End R A) x * y + x * (D : Module.End R A) y := by
  simp [D.leibniz, add_comm, mul_comm]

/-- Multiplication by an element of the kernel of a derivation commutes with the derivation. -/
theorem commute_mulLeft_toLinearMap (D : Derivation R A A) {x : A} (hx : D x = 0) :
    Commute (LinearMap.mulLeft R x) D.toLinearMap := by
  ext a
  simp [Derivation.leibniz, hx, smul_eq_mul]

/-- **General Leibniz rule** for iterates of a derivation of a commutative algebra. This is
`Module.End.pow_apply_mul_of_leibniz` for the linear map underlying `D`. -/
theorem iterate_apply_mul (D : Derivation R A A) (n : ℕ) (a b : A) :
    D^[n] (a * b) =
      ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 • (D^[ij.1] a * D^[ij.2] b) := by
  simpa [_root_.pow_apply_eq_iterate] using Module.End.pow_apply_mul_of_leibniz
    D.leibniz_toLinearMap n a b

/-- Iterates of a derivation commute with multiplication by an element whose derivative
vanishes. -/
theorem iterate_apply_mul_of_apply_eq_zero (D : Derivation R A A) {c : A} (hc : D c = 0) (n : ℕ)
    (x : A) : D^[n] (c * x) = c * D^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [ih, leibniz, hc]

/-- The iterated derivatives of a power of an element `N` with `D (D N) = 0`:
`D^i (N ^ p) = p (p - 1) ⋯ (p - i + 1) • D N ^ i * N ^ (p - i)`. In particular they vanish for
`i > p`. -/
theorem iterate_apply_pow_of_apply_apply_eq_zero (D : Derivation R A A) {N : A} (hN : D (D N) = 0)
    (i p : ℕ) :
    D^[i] (N ^ p) = p.descFactorial i • (D N ^ i * N ^ (p - i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, leibniz, leibniz_pow, leibniz_pow, hN,
      Nat.descFactorial_succ, Nat.sub_sub]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
    ring

/-- A product `N ^ p * L ^ q` of powers of two elements with vanishing second derivative is
killed by `D^k` once `p + q < k`. -/
theorem iterate_apply_pow_mul_pow_eq_zero (D : Derivation R A A) {N L : A} (hN : D (D N) = 0)
    (hL : D (D L) = 0) {p q k : ℕ} (h : p + q < k) : D^[k] (N ^ p * L ^ q) = 0 := by
  rw [iterate_apply_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [iterate_apply_pow_of_apply_apply_eq_zero D hN,
    iterate_apply_pow_of_apply_apply_eq_zero D hL]
  rcases lt_or_ge p ij.1 with hp | hp
  · simp [Nat.descFactorial_eq_zero_iff_lt.2 hp]
  · simp [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : q < ij.2)]

/-- **Iterated derivatives of powers of a coordinate.** If `D x = 1`, then
`D^[j] (x ^ k)` is the descending factorial `k (k - 1) ⋯ (k - j + 1)` times `x ^ (k - j)`. In
particular `D^[k] (x ^ k) = k !`, and `D^[j] (x ^ k) = 0` for `j > k`. -/
theorem iterate_apply_pow_of_apply_eq_one (D : Derivation R A A) {x : A} (hx : D x = 1)
    (k j : ℕ) : D^[j] (x ^ k) = k.descFactorial j * x ^ (k - j) := by
  rw [iterate_apply_pow_of_apply_apply_eq_zero D (by simp [hx]), hx, one_pow, one_mul,
    nsmul_eq_mul]

/-- Iterating a scalar multiple of a derivation scales its iterates by the corresponding power. -/
theorem iterate_smul_apply (D : Derivation R A A) (r : R) (n : ℕ) (a : A) :
    (r • D)^[n] a = r ^ n • D^[n] a := by
  simpa [_root_.pow_apply_eq_iterate, coeFn_coe] using
    LinearMap.congr_fun (smul_pow r D.toLinearMap n) a

/-- Scalar multiples of a locally nilpotent derivation are locally nilpotent. -/
theorem exists_iterate_smul_eq_zero (D : Derivation R A A)
    (hD : ∀ a, ∃ n, D^[n] a = 0) (r : R) (a : A) : ∃ n, (r • D)^[n] a = 0 := by
  obtain ⟨n, hn⟩ := hD a
  exact ⟨n, by rw [iterate_smul_apply, hn, smul_zero]⟩

/-- The coefficients `c n k` of the expansion `(b • D)^[n] = ∑ k ≤ n, c n k * D^[k]` for `b : A`
(`iterate_smul_apply_eq_sum`): `c 0 k` is `1` for `k = 0` and `0` otherwise, and
`c (n + 1) k = b * D (c n k) + b * c n (k - 1)`, the second term absent for `k = 0`. -/
def smulIterCoeff (D : Derivation R A A) (b : A) : ℕ → ℕ → A
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => b * D (smulIterCoeff D b n 0)
  | n + 1, k + 1 => b * D (smulIterCoeff D b n (k + 1)) + b * smulIterCoeff D b n k

/-- The coefficients of `(b • D)^[0]`: `1` for `k = 0` and `0` otherwise. -/
theorem smulIterCoeff_zero_left (D : Derivation R A A) (b : A) (k : ℕ) :
    smulIterCoeff D b 0 k = if k = 0 then 1 else 0 := by
  rw [smulIterCoeff]

/-- The recursion for the coefficients of `(b • D)^[n + 1]` beyond the constant term. -/
theorem smulIterCoeff_succ_succ (D : Derivation R A A) (b : A) (n k : ℕ) :
    smulIterCoeff D b (n + 1) (k + 1) =
      b * D (smulIterCoeff D b n (k + 1)) + b * smulIterCoeff D b n k := by
  rw [smulIterCoeff]

/-- For `n ≥ 1`, the expansion of `(b • D)^[n]` has no constant term. -/
@[simp]
theorem smulIterCoeff_succ_zero (D : Derivation R A A) (b : A) (n : ℕ) :
    smulIterCoeff D b (n + 1) 0 = 0 := by
  induction n with
  | zero => simp [smulIterCoeff]
  | succ n ih => rw [smulIterCoeff, ih, map_zero, mul_zero]

/-- The expansion of `(b • D)^[n]` involves only the iterates `D^[k]` with `k ≤ n`. -/
theorem smulIterCoeff_eq_zero_of_lt (D : Derivation R A A) (b : A) {n k : ℕ} (h : n < k) :
    smulIterCoeff D b n k = 0 := by
  induction n generalizing k with
  | zero => simp [smulIterCoeff_zero_left, h.ne']
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    simp [smulIterCoeff_succ_succ, ih (by omega : n < k + 1), ih (by omega : n < k)]

/-- The leading coefficient of the expansion of `(b • D)^[n]` is `b ^ n`. -/
@[simp]
theorem smulIterCoeff_self (D : Derivation R A A) (b : A) (n : ℕ) :
    smulIterCoeff D b n n = b ^ n := by
  induction n with
  | zero => simp [smulIterCoeff_zero_left]
  | succ n ih =>
    simp [smulIterCoeff_succ_succ, ih, smulIterCoeff_eq_zero_of_lt D b n.lt_succ_self, pow_succ']

/-- The coefficient of `D` in the expansion of `(b • D)^[n + 1]` is `(b • D)^[n] b`. -/
theorem smulIterCoeff_succ_one (D : Derivation R A A) (b : A) (n : ℕ) :
    smulIterCoeff D b (n + 1) 1 = (b • D)^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [smulIterCoeff_succ_succ, ih, smulIterCoeff_succ_zero, mul_zero, add_zero,
      Function.iterate_succ_apply', smul_apply, smul_eq_mul]

/-- The coefficients `smulIterCoeff` are natural: a ring homomorphism `f` intertwining `D` with
`E` carries the coefficients of `D` and `b` to those of `E` and `f b`. -/
theorem map_smulIterCoeff {S B : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B]
    (f : A →+* B) (D : Derivation R A A) (E : Derivation S B B) (hf : ∀ y, f (D y) = E (f y))
    (b : A) (n k : ℕ) : f (smulIterCoeff D b n k) = smulIterCoeff E (f b) n k := by
  induction n generalizing k with
  | zero => simp only [smulIterCoeff_zero_left]; split_ifs <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [smulIterCoeff_succ_succ, hf, ih]

/-- **Powers of `b • X`** for an operator `X` on an `A`-module with the Leibniz rule along `D`:
if `X (c • m) = c • X m + D c • m`, then `(b • X) ^ n` is the combination of the powers `X ^ k`,
`k ≤ n`, with the coefficients `smulIterCoeff D b n k` of the expansion of `(b • D)^[n]`. For a
connection, `X` is the covariant derivative along `D`. -/
theorem smul_pow_eq_sum_of_leibniz [SMulCommClass R A M] (D : Derivation R A A)
    {X : Module.End R M} (hX : ∀ (c : A) (m : M), X (c • m) = c • X m + D c • m) (b : A)
    (n : ℕ) : (b • X) ^ n = ∑ k ∈ Finset.range (n + 1), smulIterCoeff D b n k • X ^ k := by
  -- Commuting `X` past a scalar `c` produces the correction term `D c`.
  have hXc (c : A) (Y : Module.End R M) :
      b • X * (c • Y) = (b * c) • (X * Y) + (b * D c) • Y := by
    ext m
    simp [hX, mul_smul, smul_add]
  induction n with
  | zero => simp [smulIterCoeff_zero_left]
  | succ n ih =>
    -- Differentiating the coefficients shifts the index by one; the top term vanishes.
    have hshift : ∑ k ∈ Finset.range (n + 1), (b * D (smulIterCoeff D b n k)) • X ^ k =
        ∑ k ∈ Finset.range (n + 1), (b * D (smulIterCoeff D b n (k + 1))) • X ^ (k + 1) +
          (b * D (smulIterCoeff D b n 0)) • X ^ 0 := by
      rw [← Finset.sum_range_succ' (fun k ↦ (b * D (smulIterCoeff D b n k)) • X ^ k),
        Finset.sum_range_succ _ (n + 1), smulIterCoeff_eq_zero_of_lt D b n.lt_succ_self]
      simp
    rw [pow_succ', ih, Finset.mul_sum, Finset.sum_range_succ' _ (n + 1)]
    simp only [hXc, smulIterCoeff, add_smul, Finset.sum_add_distrib, hshift, ← pow_succ']
    abel

/-- **Iterates of `b • D`** for `b : A`: the `n`-th iterate is a combination of the iterates
`D^[k]`, `k ≤ n`, with coefficients `smulIterCoeff D b n k`. -/
theorem iterate_smul_apply_eq_sum (D : Derivation R A A) (b y : A) (n : ℕ) :
    (b • D)^[n] y = ∑ k ∈ Finset.range (n + 1), smulIterCoeff D b n k * D^[k] y := by
  simpa only [← coe_smul_linearMap, _root_.pow_apply_eq_iterate, coeFn_coe, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun
      (D.smul_pow_eq_sum_of_leibniz (X := D.toLinearMap) (fun c m ↦ by simp [mul_comm]) b n) y

/-- The expansion `iterate_smul_apply_eq_sum` for `n ≥ 2`, with its extreme coefficients
`smulIterCoeff D b n 0 = 0` and `smulIterCoeff D b n n = b ^ n` made explicit. -/
theorem iterate_smul_apply_eq_add_sum (D : Derivation R A A) (b y : A) {n : ℕ}
    (hn : 2 ≤ n) : (b • D)^[n] y = b ^ n * D^[n] y + smulIterCoeff D b n 1 * D y +
      ∑ k ∈ Finset.Ico 2 n, smulIterCoeff D b n k * D^[k] y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  -- Split off the top term `k = n`, then the bottom terms `k = 0` and `k = 1`.
  rw [iterate_smul_apply_eq_sum, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [smulIterCoeff_self, smulIterCoeff_succ_zero, zero_mul, zero_add,
    Function.iterate_one]
  ring

/-- The coefficients of the operator `∑ i ≤ m, aᵢ (b • D)ⁱ` as a combination of the iterates `Dʲ`,
`j ≤ m` (`sum_smulIterSumCoeff_mul`). -/
def smulIterSumCoeff (D : Derivation R A A) (b : A) {m : ℕ} (a : Fin (m + 1) → A)
    (j : Fin (m + 1)) : A :=
  ∑ i, a i * smulIterCoeff D b i j

/-- The coefficients of `∑ i ≤ m, aᵢ (b • D)ⁱ` in terms of those of the powers `(b • D)ⁱ`. -/
theorem smulIterSumCoeff_apply (D : Derivation R A A) (b : A) {m : ℕ} (a : Fin (m + 1) → A)
    (j : Fin (m + 1)) : smulIterSumCoeff D b a j = ∑ i, a i * smulIterCoeff D b i j :=
  (rfl)

/-- The leading coefficient of `∑ i ≤ m, aᵢ (b • D)ⁱ` is `aₘ b ^ m`. -/
@[simp]
theorem smulIterSumCoeff_last (D : Derivation R A A) (b : A) {m : ℕ} (a : Fin (m + 1) → A) :
    smulIterSumCoeff D b a (Fin.last m) = a (Fin.last m) * b ^ m := by
  rw [smulIterSumCoeff_apply, Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro i _ hi
    rw [smulIterCoeff_eq_zero_of_lt D b (by simpa using Fin.val_lt_last hi), mul_zero]
  · simp

/-- The coefficients `smulIterSumCoeff` are natural: a ring homomorphism `f` intertwining `D` with
`E` carries the coefficients of `D`, `b` and `a` to those of `E`, `f b` and `f ∘ a`. -/
theorem map_smulIterSumCoeff {S B : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B]
    (f : A →+* B) (D : Derivation R A A) (E : Derivation S B B) (hf : ∀ y, f (D y) = E (f y))
    (b : A) {m : ℕ} (a : Fin (m + 1) → A) (j : Fin (m + 1)) :
    f (smulIterSumCoeff D b a j) = smulIterSumCoeff E (f b) (f ∘ a) j := by
  simp [smulIterSumCoeff_apply, map_smulIterCoeff f D E hf]

/-- The operator `∑ i ≤ m, aᵢ (b • D)ⁱ` is the combination of the iterates `Dʲ`, `j ≤ m`, with
coefficients `smulIterSumCoeff D b a j`. -/
theorem sum_smulIterSumCoeff_mul (D : Derivation R A A) (b : A) {m : ℕ} (a : Fin (m + 1) → A)
    (x : A) : ∑ j, smulIterSumCoeff D b a j * D^[j] x = ∑ i, a i * (b • D)^[i] x := by
  have hexp (i : Fin (m + 1)) :
      (b • D)^[i] x = ∑ j : Fin (m + 1), smulIterCoeff D b i j * D^[j] x := by
    rw [iterate_smul_apply_eq_sum,
      Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ i.is_le))
        fun j _ hj ↦ by
          rw [smulIterCoeff_eq_zero_of_lt _ _ (by simpa using hj), zero_mul],
      Finset.sum_range]
  simp only [smulIterSumCoeff_apply, hexp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- An element whose derivative is a unit is squarefree: if `a = x * x * y`, then `x` divides
`D a = x * D (x * y) + x * y * D x`. -/
theorem squarefree_of_isUnit (D : Derivation R A A) {a : A} (ha : IsUnit (D a)) :
    Squarefree a := by
  rintro x ⟨y, rfl⟩
  refine isUnit_of_dvd_unit ?_ ha
  rw [mul_assoc, leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_right x _) (dvd_mul_of_dvd_left (dvd_mul_right x y) _)

open scoped Nat in
/-- If `D x = 1` and `(j + 1)!` is a unit, the derivative of the divided power
`x ^ (j + 1) / (j + 1)!` is `x ^ j / j!`. -/
theorem leibniz_ringInverse_factorial_mul_pow_succ (D : Derivation R A A) {x : A} (hx : D x = 1)
    {j : ℕ} (hj : IsUnit ((j + 1)! : A)) :
    D (Ring.inverse ((j + 1)! : A) * x ^ (j + 1)) = Ring.inverse (j ! : A) * x ^ j := by
  have hfac : ((j + 1)! : A) = (j + 1 : A) * j ! := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hj₁ : IsUnit (j + 1 : A) := isUnit_of_mul_isUnit_left (hfac ▸ hj)
  -- The constant `(j + 1)!⁻¹` has derivative zero: differentiate `(j + 1)! * (j + 1)!⁻¹ = 1`.
  have hinv : D (Ring.inverse ((j + 1)! : A)) = 0 := by
    have h := congrArg D (Ring.mul_inverse_cancel _ hj)
    rw [leibniz, map_natCast, smul_zero, add_zero, map_one_eq_zero, smul_eq_mul] at h
    exact hj.mul_right_eq_zero.1 h
  -- `D (x ^ (j + 1)) = (j + 1) x ^ j`.
  calc D (Ring.inverse ((j + 1)! : A) * x ^ (j + 1))
      = Ring.inverse ((j + 1)! : A) * ((j + 1 : A) * x ^ j) := by
        simp [leibniz, hinv, leibniz_pow, hx, mul_comm]
    _ = Ring.inverse (j ! : A) * x ^ j := by
        rw [hfac, Ring.inverse_mul (.inl hj₁), mul_assoc, Ring.inverse_mul_cancel_left _ _ hj₁]

section Ring

variable {R A M : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [AddCommGroup M]
  [Module A M] [Module R M]

/-- The derivative of the ring inverse: `D (Ring.inverse a) = -(Ring.inverse a) ^ 2 • D a`, the
form of `Derivation.leibniz_invOf` for the total inverse. When `a` is not a unit, both sides
vanish. -/
theorem leibniz_ringInverse (D : Derivation R A M) (a : A) :
    D (Ring.inverse a) = -Ring.inverse a ^ 2 • D a := by
  by_cases ha : IsUnit a
  · -- Mathlib's `leibniz_of_mul_eq_one` asks for a ring of scalars, so view `D` over `ℤ`.
    simpa only [restrictScalars_apply] using
      (D.restrictScalars ℤ).leibniz_of_mul_eq_one (Ring.inverse_mul_cancel a ha)
  · simp [Ring.inverse_non_unit a ha]

end Ring

section Field

variable {R K M : Type*} [CommSemiring R] [Field K] [Algebra R K] [AddCommGroup M]
  [Module K M] [Module R M]

/-- The subfield of the elements of a field killed by a derivation. -/
def kerSubfield (D : Derivation R K M) : Subfield K where
  __ := D.kerSubalgebra.toSubsemiring
  neg_mem' ha := by simp_all
  inv_mem' a ha := by
    have h := D.leibniz_ringInverse a
    simp_all

/-- `D.kerSubfield` consists of the elements `a` with `D a = 0`. -/
@[simp]
theorem mem_kerSubfield {D : Derivation R K M} {a : K} : a ∈ D.kerSubfield ↔ D a = 0 :=
  Iff.rfl

end Field

end Derivation

namespace Derivation

section OfMapAlgebraMap

variable {S R A M : Type*} [CommSemiring S] [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
  [Algebra S A] [Algebra R A] [Module A M] [Module S M] [Module R M] [IsScalarTower R A M]

/-- A derivation over `S` that vanishes on the image of `R` is `R`-linear. -/
def ofMapAlgebraMap (D : Derivation S A M) (hD : ∀ r : R, D (algebraMap R A r) = 0) :
    Derivation R A M where
  toFun := D
  map_add' := D.map_add
  map_smul' r a := by
    rw [RingHom.id_apply, Algebra.smul_def, D.leibniz, hD, smul_zero, add_zero, algebraMap_smul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

@[simp]
theorem coe_ofMapAlgebraMap (D : Derivation S A M) (hD : ∀ r : R, D (algebraMap R A r) = 0) :
    ⇑(D.ofMapAlgebraMap hD) = D :=
  (rfl)

end OfMapAlgebraMap

section SubRelative

variable {k R S M : Type*} [CommRing k] [CommSemiring R] [CommRing S] [Algebra k S] [Algebra R S]
  [AddCommGroup M] [Module S M] [Module k M] [Module R M] [IsScalarTower R S M]

/-- The difference of two `k`-derivations `S → M` that agree on `algebraMap R S`, viewed as a
relative `R`-derivation `S → M`. -/
def subRelative (δ₁ δ₂ : Derivation k S M)
    (h : ∀ r : R, δ₁ (algebraMap R S r) = δ₂ (algebraMap R S r)) :
    Derivation R S M :=
  (δ₁ - δ₂).ofMapAlgebraMap (R := R) fun r ↦ by simp [h r]

/-- Evaluation of `subRelative` on `s : S` is `δ₁ s - δ₂ s`. -/
@[simp]
theorem subRelative_apply (δ₁ δ₂ : Derivation k S M)
    (h : ∀ r : R, δ₁ (algebraMap R S r) = δ₂ (algebraMap R S r)) (s : S) :
    subRelative δ₁ δ₂ h s = δ₁ s - δ₂ s := by
  simp [subRelative]

end SubRelative

section ConjAlgEquiv

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B]

/-- A derivation of `A` transported along an `R`-algebra isomorphism `e : A ≃ₐ[R] B`: the
derivation `e ∘ D ∘ e⁻¹` of `B`. -/
def conjAlgEquiv (D : Derivation R A A) (e : A ≃ₐ[R] B) : Derivation R B B where
  toLinearMap := (e.toLinearMap : A →ₗ[R] B) ∘ₗ D.toLinearMap ∘ₗ (e.symm.toLinearMap : B →ₗ[R] A)
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [D.leibniz, smul_eq_mul]

@[simp]
theorem conjAlgEquiv_apply (D : Derivation R A A) (e : A ≃ₐ[R] B) (x : B) :
    D.conjAlgEquiv e x = e (D (e.symm x)) :=
  (rfl)

/-- Conjugation of derivations by an isomorphism is bijective. -/
theorem conjAlgEquiv_bijective (e : A ≃ₐ[R] B) :
    Function.Bijective fun D : Derivation R A A ↦ D.conjAlgEquiv e :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun D ↦ D.conjAlgEquiv e.symm, fun D ↦ by ext; simp, fun D ↦ by ext; simp⟩

/-- Conjugation `D ↦ e ∘ D ∘ e⁻¹` of derivations by an isomorphism `e : A ≃ₐ[R] B`, as a map
semilinear over `e`. -/
def conjAlgEquivₛₗ (e : A ≃ₐ[R] B) : Derivation R A A →ₛₗ[(e : A →+* B)] Derivation R B B where
  toFun D := D.conjAlgEquiv e
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem conjAlgEquivₛₗ_apply (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    conjAlgEquivₛₗ e D = D.conjAlgEquiv e :=
  (rfl)

end ConjAlgEquiv

section CompDer

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
  [AddCommMonoid N] [Algebra R A] [Module A M] [Module R M] [IsScalarTower R A M]
  [Module A N] [Module R N] [IsScalarTower R A N]

/-- Pushing a derivation forward along an `A`-linear map evaluates pointwise as composition. -/
theorem _root_.LinearMap.compDer_apply (f : M →ₗ[A] N) (D : Derivation R A M) (a : A) :
    (f.compDer D) a = f (D a) :=
  (rfl)

end CompDer

end Derivation

namespace TauCeti

section OneCoordinate

open Finset

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module A M]
  {D : Derivation R A A} {N : M →+ M} {x : A} {w : ℕ → M}

private theorem apply_sum_pow_smul (hN : ∀ (a : A) m, N (a • m) = a • N m + D a • m) (hx : D x = 1)
    (n : ℕ) (hw : ∀ k < n + 1, N (w k) = 0) :
    N (∑ k ∈ range (n + 1), x ^ k • w k) =
      ∑ k ∈ range n, x ^ k • (((k + 1 : ℕ) : A) • w (k + 1)) := by
  rw [map_sum, sum_range_succ']
  simp only [hN, pow_zero, add_zero, hw 0 (Nat.zero_lt_succ n), one_smul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hw (k + 1) (Nat.succ_lt_succ (mem_range.mp hk)), smul_zero, zero_add,
    D.leibniz_pow, hx, smul_smul]
  simp [mul_comm]

private theorem eq_zero_succ_and_sum_eq_zero_term {n : ℕ}
    (hn : ∀ k, 0 < k → k < n + 1 → IsSMulRegular M (k : A))
    (hs : ∀ k < n, ((k + 1 : ℕ) : A) • w (k + 1) = 0) :
    (∀ k < n, w (k + 1) = 0) ∧ ∑ k ∈ range (n + 1), x ^ k • w k = w 0 := by
  have hs' (k : ℕ) (hk : k < n) : w (k + 1) = 0 :=
    IsSMulRegular.right_eq_zero_of_smul (hn (k + 1) k.succ_pos (Nat.succ_lt_succ hk)) (hs k hk)
  refine ⟨hs', ?_⟩
  rw [sum_range_succ', sum_eq_zero fun k hk ↦ by rw [hs' k (mem_range.1 hk), smul_zero]]
  simp

/-- Let `N` be an additive operator on `M` satisfying the Leibniz rule for `D`, with `D x = 1`, and
suppose the integers `0 < k < n` act injectively on `M`. If `∑ k < n, x ^ k • w k = 0` and
`N (w k) = 0` for every `k < n`, then `w k = 0` for all `k < n`. -/
theorem eq_zero_of_sum_pow_smul_eq_zero
    (hN : ∀ (a : A) m, N (a • m) = a • N m + D a • m) (hx : D x = 1) {n : ℕ}
    (hn : ∀ k, 0 < k → k < n → IsSMulRegular M (k : A)) (hw : ∀ k < n, N (w k) = 0)
    (h : ∑ k ∈ range n, x ^ k • w k = 0) : ∀ k < n, w k = 0 := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have h' := apply_sum_pow_smul hN hx n hw
    rw [h, map_zero] at h'
    have hs := ih (fun k h₀ h₁ ↦ hn k h₀ (h₁.trans n.lt_succ_self))
      (fun k hk ↦ by simp [hN, hw (k + 1) (Nat.succ_lt_succ hk)]) h'.symm
    obtain ⟨hs', hsum⟩ := eq_zero_succ_and_sum_eq_zero_term (x := x) hn hs
    rintro (_ | k) hk
    · exact hsum.symm.trans h
    · exact hs' k (Nat.lt_of_succ_lt_succ hk)

/-- Let `N` be an additive operator on `M` satisfying the Leibniz rule for `D`, with `D x = 1`, and
suppose the integers `0 < k < n + 1` act injectively on `M`. If `N (∑ k < n + 1, x ^ k • w k) = 0`
with `N (w k) = 0` for every `k < n + 1`, then `∑ k < n + 1, x ^ k • w k = w 0`. -/
theorem sum_pow_smul_eq_of_apply_eq_zero
    (hN : ∀ (a : A) m, N (a • m) = a • N m + D a • m) (hx : D x = 1) {n : ℕ}
    (hn : ∀ k, 0 < k → k < n + 1 → IsSMulRegular M (k : A)) (hw : ∀ k < n + 1, N (w k) = 0)
    (h : N (∑ k ∈ range (n + 1), x ^ k • w k) = 0) :
    ∑ k ∈ range (n + 1), x ^ k • w k = w 0 := by
  rw [apply_sum_pow_smul hN hx _ hw] at h
  have hs := eq_zero_of_sum_pow_smul_eq_zero hN hx (fun k h₀ h₁ ↦ hn k h₀ (h₁.trans n.lt_succ_self))
    (fun k hk ↦ by simp [hN, hw (k + 1) (Nat.succ_lt_succ hk)]) h
  exact (eq_zero_succ_and_sum_eq_zero_term (x := x) hn hs).2

end OneCoordinate

end TauCeti
