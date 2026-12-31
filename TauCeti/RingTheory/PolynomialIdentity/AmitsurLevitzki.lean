/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialIdentity.GenericMatrices
public import TauCeti.RingTheory.PolynomialIdentity.GrassmannMatrix
public import TauCeti.RingTheory.PolynomialIdentity.StandardPolynomial
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Regular.NatCast
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# The Amitsur–Levitzki theorem

The Amitsur–Levitzki theorem says that the standard polynomial `S_{2n}` is a polynomial identity
of the `n × n` matrices over every commutative ring
(`TauCeti.isPolynomialIdentity_standardPolynomial_two_mul`), and hence so is `S_m` for every
`m ≥ 2n` (`TauCeti.isPolynomialIdentity_standardPolynomial_of_two_mul_le`). Equivalently,
`S_{2n}` vanishes on the `2n` generic `n × n` matrices over the integers
(`TauCeti.genericMatrices_standardPolynomial`).

The theorem is first proved over every commutative ring `C` in which `n!` is a non-zero-divisor,
for instance a unit (`TauCeti.isPolynomialIdentity_standardPolynomial_of_isRegular_factorial` and
`TauCeti.isPolynomialIdentity_standardPolynomial_of_isUnit_factorial`). This covers every
`ℚ`-algebra and every ring without additive torsion, such as `ℤ` and the polynomial rings over
`ℤ`. Applied to the generic matrices, whose entries lie in the integer polynomial ring
`ℤ[x_{a,i,j}]`, it gives the generic statement, which specializes to matrices over every
commutative ring (`TauCeti.isPolynomialIdentity_of_genericMatrices_eq_zero`).

The proof of the first step is Rosset's. Given `2n` matrices `x`, let `G = ∑ᵢ xᵢ εᵢ` be their
Grassmann matrix over the exterior algebra `E` of `C^{2n}` (`TauCeti.grassmannMatrix`). The
entries of `G²` are central in `E`, so `G²` is a matrix over the commutative ring
`Z = Subalgebra.center C E`. Its powers `G^{2j}` are traceless, and `n!` stays a
non-zero-divisor in `Z` because `E` is a free `C`-module, so the trace criterion
(`Matrix.pow_card_eq_zero_of_trace_pow_eq_zero_of_isRegular`) gives `G^{2n} = 0`. Since
`G^{2n} = S_{2n}(x) ε₀ ⋯ ε_{2n-1}` and `ε₀ ⋯ ε_{2n-1}` is a basis vector of `E`, `S_{2n}(x) = 0`.

Conversely, the theorem gives `Gᵏ = 0` for every `k ≥ 2n` and the Grassmann matrix `G` of any number
of `n × n` matrices (`TauCeti.grassmannMatrix_pow_eq_zero_of_two_mul_le`).

## References

* A. S. Amitsur and J. Levitzki, *Minimal identities for algebras*, Proc. Amer. Math. Soc. 1
  (1950), 449–463.
* S. Rosset, *A new proof of the Amitsur–Levitski identity*, Israel J. Math. 23 (1976), 187–188.
* R. Bezrukavnikov, *Noncommutative algebra*, lecture notes, MIT 18.706, Spring 2023,
  Lecture 23, §23.1, p. 66.
* C. Procesi, *On the theorem of Amitsur–Levitzki*, arXiv:1308.2421, pp. 2–3.
-/

public section

open FreeAlgebra

namespace TauCeti

variable {C : Type*} [CommRing C] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Rosset's theorem.** If `n!` is a non-zero-divisor of the commutative ring `C`, then the
standard polynomial `S_{2n}` is a polynomial identity of the `n × n` matrices over `C`. -/
theorem isPolynomialIdentity_standardPolynomial_of_isRegular_factorial
    (hn : IsRegular ((Fintype.card n).factorial : C)) :
    (standardPolynomial C (2 * Fintype.card n)).IsPolynomialIdentity (Matrix n n C) := by
  refine isPolynomialIdentity_iff.2 fun x => ?_
  let Z := Subalgebra.center C (ExteriorAlgebra C (Fin (2 * Fintype.card n) → C))
  -- The square of the Grassmann matrix, as a matrix over the commutative ring `Z`.
  let B : Matrix n n Z := Matrix.of fun a b =>
    ⟨(grassmannMatrix x ^ 2) a b, grassmannMatrix_pow_apply_mem_center x even_two a b⟩
  have hB2 : B.map Z.val = grassmannMatrix x ^ 2 := by
    ext a b
    simp [B]
  have hB (j : ℕ) : (B ^ j).map Z.val = grassmannMatrix x ^ (2 * j) := by
    rw [← AlgHom.mapMatrix_apply, map_pow, AlgHom.mapMatrix_apply, hB2, pow_mul]
  -- `n!` stays a non-zero-divisor in `Z`, since the exterior algebra is a free `C`-module.
  have hZ : IsRegular ((Fintype.card n).factorial : Z) := by
    have hE : IsSMulRegular (ExteriorAlgebra C (Fin (2 * Fintype.card n) → C))
        (Fintype.card n).factorial :=
      isSMulRegular_natCast_iff.1 (Module.Flat.isSMulRegular_of_isRegular hn)
    exact isRegular_natCast.2 fun a b h => Subtype.ext (hE (by simpa using congrArg Subtype.val h))
  -- The powers of `B` are traceless, so `B ^ n = 0` by the trace criterion.
  have hBn : B ^ Fintype.card n = 0 := by
    refine Matrix.pow_card_eq_zero_of_trace_pow_eq_zero_of_isRegular hZ fun j hj _ => ?_
    apply Subtype.val_injective
    rw [ZeroMemClass.coe_zero, ← Subalgebra.coe_val, AddMonoidHom.map_trace, hB,
      trace_grassmannMatrix_pow_two_mul_eq_zero x hj]
  rw [← grassmannMatrix_pow_self_eq_zero_iff, ← hB, hBn, Matrix.map_zero _ (map_zero _)]

/-- **Rosset's theorem** for a unit: if `n!` is a unit in the commutative ring `C`, for instance
when `C` is a `ℚ`-algebra, then `S_{2n}` is a polynomial identity of the `n × n` matrices over
`C`. -/
theorem isPolynomialIdentity_standardPolynomial_of_isUnit_factorial
    (hn : IsUnit ((Fintype.card n).factorial : C)) :
    (standardPolynomial C (2 * Fintype.card n)).IsPolynomialIdentity (Matrix n n C) :=
  isPolynomialIdentity_standardPolynomial_of_isRegular_factorial hn.isRegular

variable (n) in
/-- **The generic Amitsur–Levitzki theorem.** The standard polynomial `S_{2n}` vanishes on the
`2n` generic `n × n` matrices over the integers. -/
theorem genericMatrices_standardPolynomial :
    genericMatrices (Fin (2 * Fintype.card n)) n (standardPolynomial ℤ (2 * Fintype.card n)) =
      0 := by
  -- Rosset's theorem applies over `ℤ[x_{a,i,j}]`, where `n!` is a non-zero-divisor.
  have h := (isPolynomialIdentity_standardPolynomial_of_isRegular_factorial (n := n)
    (C := MvPolynomial (Fin (2 * Fintype.card n) × n × n) ℤ)
    (.of_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))).lift_eq_zero
    fun a => Matrix.of fun i j => MvPolynomial.X (a, i, j)
  rw [genericMatrices_def]
  exact (lift_standardPolynomial_int _).trans h

/-- **The Amitsur–Levitzki theorem.** For every commutative ring `R` and every commutative
`R`-algebra `C`, the standard polynomial `S_{2n}` with coefficients in `R` is a polynomial
identity of the `n × n` matrices over `C`. For `C = R`, this says that `S_{2n}` is an identity of
the `n × n` matrices over every commutative ring. -/
theorem isPolynomialIdentity_standardPolynomial_two_mul {R : Type*} [CommRing R] [Algebra R C] :
    (standardPolynomial R (2 * Fintype.card n)).IsPolynomialIdentity (Matrix n n C) :=
  isPolynomialIdentity_iff.2 fun x => (lift_standardPolynomial_int x).symm.trans
    ((isPolynomialIdentity_of_genericMatrices_eq_zero (R := C)
      (genericMatrices_standardPolynomial n)).lift_eq_zero x)

/-- The `n × n` matrices over a commutative `R`-algebra satisfy the standard polynomial `S_m` with
coefficients in `R` for every `m ≥ 2n`. -/
theorem isPolynomialIdentity_standardPolynomial_of_two_mul_le {R : Type*} [CommRing R]
    [Algebra R C] {m : ℕ} (hm : 2 * Fintype.card n ≤ m) :
    (standardPolynomial R m).IsPolynomialIdentity (Matrix n n C) :=
  isPolynomialIdentity_standardPolynomial_two_mul.standardPolynomial_of_le hm

/-- **The Amitsur–Levitzki theorem for the Grassmann matrix.** Over every commutative ring, the
Grassmann matrix `G` of any number of `n × n` matrices satisfies `Gᵏ = 0` for every `k ≥ 2n`. -/
theorem grassmannMatrix_pow_eq_zero_of_two_mul_le {m k : ℕ} (x : Fin m → Matrix n n C)
    (hk : 2 * Fintype.card n ≤ k) : grassmannMatrix x ^ k = 0 :=
  (grassmannMatrix_pow_eq_zero_iff x k).2 fun f =>
    (isPolynomialIdentity_standardPolynomial_of_two_mul_le hk).lift_eq_zero (x ∘ f)

end TauCeti
