/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.LinearAlgebra.Eigenspace.CyclicRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# A complex structure from an element of odd order in a real algebra

Let `A` be an `ℝ`-algebra and `σ ∈ A` with `σ ^ n = 1` for an odd `n`, for instance a deck
transformation of odd order acting on the sections over a cyclic cover. This file writes down two
real polynomials, evaluated at `σ`:

* the **average** `e = (1 / n) (1 + X + ⋯ + X ^ (n - 1))` (`TauCeti.cyclicAveragePoly`), whose
  value `e(σ)` is an idempotent (`TauCeti.isIdempotentElem_aeval_cyclicAveragePoly`) absorbing `σ`
  (`TauCeti.mul_aeval_cyclicAveragePoly`); on a module it projects onto the vectors fixed by `σ`
  (`TauCeti.aeval_cyclicAveragePoly_apply_eq_self_iff`);
* the polynomial `f = ∑_{k < n} c_k X ^ k` with
  `c_k = (2 / n) ∑_{j = 1}^{(n - 1) / 2} sin (2π j k / n)` (`TauCeti.cyclicComplexStructurePoly`),
  whose value `K = f(σ)` satisfies

  `K ^ 2 = e(σ) - 1`  and  `e(σ) K = 0`

  (`TauCeti.aeval_cyclicComplexStructurePoly_sq`,
  `TauCeti.aeval_cyclicAveragePoly_mul_aeval_cyclicComplexStructurePoly`).

So `K` vanishes on the image of `e(σ)` and squares to `-1` on the image of `1 - e(σ)`: it is a
complex structure on the complement of the fixed vectors of `σ`. Being a polynomial in `σ`, it
commutes with everything that commutes with `σ`. For a deck transformation of odd order, this is a
complex structure on the sections that are not pulled back from the base, commuting with every
deck-invariant operator, which replaces the decomposition into the two eigenspaces of an involution
used for double covers. The hypothesis that `n` is odd is needed: for even `n` the element
`σ = -1` of `ℝ` satisfies `σ ^ n = 1` and `e(σ) = 0`, and no real number squares to `-1`.

**The proof.** Both identities are identities of real polynomials modulo `X ^ n - 1`. A real
polynomial vanishing at every complex `n`-th root of unity is divisible by `X ^ n - 1`
(`IsPrimitiveRoot.X_pow_sub_one_dvd_of_forall_aeval_pow_eq_zero`), so it suffices to evaluate at
the roots `ζ ^ r`, `r < n`, of `ζ = exp (2π i / n)`. By the orthogonality of the characters of
`ℤ ⧸ n` (`IsPrimitiveRoot.sum_pow_pow_eq`), `e(ζ ^ r)` is `1` for `r = 0` and `0` otherwise
(`TauCeti.aeval_pow_cyclicAveragePoly`). Writing `2 sin θ = i (e^{-iθ} - e^{iθ})`, `f` is the
discrete Fourier transform of the function equal to `i` at the roots `ζ ^ r` with
`1 ≤ r ≤ (n - 1) / 2`, to `-i` at their conjugates and to `0` at `1`, and orthogonality gives
exactly these values (`TauCeti.aeval_pow_cyclicComplexStructurePoly`). As `n` is odd, every root
other than `1` is in one of the two halves, so `f(ζ ^ r) ^ 2 = e(ζ ^ r) - 1` at every root.

The properties of `e(σ)` alone need no roots of unity: `e(σ) = (1 / n) ∑_{k < n} σ ^ k`
(`TauCeti.aeval_cyclicAveragePoly`) is the averaging idempotent
`TauCeti.isIdempotentElem_invOf_smul_geom_sum`, and on a module it is the averaging projection
`Module.End.cyclicEigenProj` onto the `1`-eigenspace
(`TauCeti.aeval_cyclicAveragePoly_eq_cyclicEigenProj`).

## Main definitions

* `TauCeti.cyclicAveragePoly`: the averaging polynomial `(1 / n) ∑_{k < n} X ^ k`.
* `TauCeti.cyclicReflectionPoly`: the polynomial `2 e - 1`, an involution at `σ` splitting off the
  fixed vectors.
* `TauCeti.cyclicComplexStructurePoly`: the polynomial `f` above.

## Main results

* `TauCeti.aeval_cyclicComplexStructurePoly_sq`: `f(σ) ^ 2 = e(σ) - 1` when `σ ^ n = 1`, `n` odd.
* `TauCeti.aeval_cyclicAveragePoly_mul_aeval_cyclicComplexStructurePoly`: `e(σ) f(σ) = 0`.
* `TauCeti.isIdempotentElem_aeval_cyclicAveragePoly`, `TauCeti.mul_aeval_cyclicAveragePoly`,
  `TauCeti.aeval_cyclicAveragePoly_apply_eq_self_iff`: `e(σ)` is an idempotent onto the fixed
  vectors.
* `TauCeti.aeval_cyclicReflectionPoly_mul_self`: `τ(σ) = 2 e(σ) - 1` is an involution.
* `TauCeti.aeval_cyclicReflectionPoly_apply_eq_self_iff`,
  `TauCeti.eigenspace_aeval_cyclicReflectionPoly_one`,
  `TauCeti.aeval_cyclicReflectionPoly_apply_eq_neg_iff`,
  `TauCeti.eigenspace_aeval_cyclicReflectionPoly_neg_one`: its `1`-eigenvectors are the vectors
  fixed by `σ`, and its `-1`-eigenvectors are those killed by `e(σ)`.
* `TauCeti.involutive_aeval_cyclicReflectionPoly`,
  `TauCeti.eigenspace_aeval_cyclicReflectionPoly_one_eq_eigenspace`,
  `TauCeti.aeval_cyclicComplexStructurePoly_apply_apply`: for a continuous linear endomorphism
  `σ`, the cyclic reflection is an involution whose `1`-eigenspace is that of `σ`, and `f(σ)`
  squares to `-1` on its `-1`-eigenspace.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer, 1977, Chapter 1 (averaging over a finite group).
-/

public section

noncomputable section

open Polynomial Complex Module.End
open scoped Real

namespace TauCeti

/-- The **cyclic average** `(1 / n) (1 + X + ⋯ + X ^ (n - 1))`. At an element `σ` with
`σ ^ n = 1` it is an idempotent (`TauCeti.isIdempotentElem_aeval_cyclicAveragePoly`), projecting a
module onto the vectors fixed by `σ` (`TauCeti.aeval_cyclicAveragePoly_apply_eq_self_iff`). -/
def cyclicAveragePoly (n : ℕ) : ℝ[X] :=
  C (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X ^ k

/-- Unfolding formula for `TauCeti.cyclicAveragePoly`. -/
theorem cyclicAveragePoly_def (n : ℕ) :
    cyclicAveragePoly n = C (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X ^ k :=
  (rfl)

/-- The **cyclic reflection** `2 e - 1`, for the cyclic average `e`
(`TauCeti.cyclicAveragePoly`). At an element `σ` with `σ ^ n = 1` it is an involution
(`TauCeti.aeval_cyclicReflectionPoly_mul_self`) whose `1`-eigenvectors are the vectors fixed by
`σ` (`TauCeti.aeval_cyclicReflectionPoly_apply_eq_self_iff`) and whose `-1`-eigenvectors are those
killed by `e(σ)` (`TauCeti.aeval_cyclicReflectionPoly_apply_eq_neg_iff`). -/
def cyclicReflectionPoly (n : ℕ) : ℝ[X] :=
  C 2 * cyclicAveragePoly n - 1

/-- Unfolding formula for `TauCeti.cyclicReflectionPoly`. -/
theorem cyclicReflectionPoly_def (n : ℕ) :
    cyclicReflectionPoly n = C 2 * cyclicAveragePoly n - 1 :=
  (rfl)

/-- The **complex structure polynomial** of order `n`,
`∑_{k < n} c_k X ^ k` with `c_k = (2 / n) ∑_{j = 1}^{(n - 1) / 2} sin (2π j k / n)`. For odd `n`
and `σ ^ n = 1` its value `K` at `σ` satisfies `K ^ 2 = e(σ) - 1` and `e(σ) K = 0` for the cyclic
average `e` (`TauCeti.aeval_cyclicComplexStructurePoly_sq`,
`TauCeti.aeval_cyclicAveragePoly_mul_aeval_cyclicComplexStructurePoly`): it is a complex structure
on the complement of the fixed vectors of `σ`. -/
def cyclicComplexStructurePoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range n,
    C (2 / n * ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), Real.sin (2 * π * j * k / n)) * X ^ k

/-- Unfolding formula for `TauCeti.cyclicComplexStructurePoly`. -/
theorem cyclicComplexStructurePoly_def (n : ℕ) :
    cyclicComplexStructurePoly n = ∑ k ∈ Finset.range n,
      C (2 / n * ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), Real.sin (2 * π * j * k / n)) * X ^ k :=
  (rfl)

/-! ### Values at the complex roots of unity -/

section RootsOfUnity

variable {n r : ℕ}

/-- The value of the cyclic average at the root of unity `ζ ^ r`, `r < n`, of
`ζ = exp (2π i / n)`: `1` at `r = 0` and `0` otherwise. -/
theorem aeval_pow_cyclicAveragePoly (hr : r < n) :
    aeval (cexp (2 * π * I / n) ^ r) (cyclicAveragePoly n) = if r = 0 then 1 else 0 := by
  have hn : n ≠ 0 := by omega
  have hζ := isPrimitiveRoot_exp n hn
  rw [cyclicAveragePoly, map_mul, aeval_C, map_sum]
  simp only [aeval_X_pow]
  rw [hζ.sum_range_pow_pow_eq r, Complex.coe_algebraMap, ofReal_inv, ofReal_natCast]
  by_cases h₀ : r = 0
  · subst h₀
    simp [hn]
  · have h₁ : ¬ n ∣ r := fun h ↦ h₀ (Nat.eq_zero_of_dvd_of_lt h hr)
    simp [h₀, h₁]

/-- The coefficients of `TauCeti.cyclicComplexStructurePoly` through the roots of unity: with
`ζ = exp (2π i / n)`, `2 sin (2π j k / n) = i (ζ ^ ((n - j) k) - ζ ^ (j k))` for `j ≤ n`. -/
private theorem ofReal_two_mul_sin_eq {j k : ℕ} (hn : n ≠ 0) (hj : j ≤ n) :
    ((2 * Real.sin (2 * π * j * k / n) : ℝ) : ℂ) =
      I * (cexp (2 * π * I / n) ^ ((n - j) * k) - cexp (2 * π * I / n) ^ (j * k)) := by
  have hζ := isPrimitiveRoot_exp n hn
  set θ : ℝ := 2 * π * j * k / n
  have hθ : cexp (2 * π * I / n) ^ (j * k) = cexp (θ * I) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    simp only [θ]
    push_cast
    ring
  -- `ζ ^ ((n - j) k)` is the inverse of `ζ ^ (j k)`, because `ζ ^ (n k) = 1`.
  have hinv : cexp (2 * π * I / n) ^ ((n - j) * k) = cexp (-(θ * I)) := by
    rw [Complex.exp_neg, ← hθ]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, ← add_mul, Nat.sub_add_cancel hj, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hinv, hθ, ofReal_mul, ofReal_sin, Complex.sin, ofReal_ofNat, neg_mul]
  ring

/-- **The complex structure polynomial as a Fourier sum.** For `n = 2 m + 1` and
`ζ = exp (2π i / n)`, the value of `f` at `ζ ^ r` is `(1 / n) ∑_{j = 1}^{m} i (n [n ∣ n - j + r] -
n [n ∣ j + r])`, by orthogonality of the characters of `ℤ ⧸ n`. -/
private theorem aeval_pow_cyclicComplexStructurePoly_eq_sum (m r : ℕ) :
    aeval (cexp (2 * π * I / (2 * m + 1 : ℕ)) ^ r) (cyclicComplexStructurePoly (2 * m + 1)) =
      ((2 * m + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 ((2 * m + 1 - 1) / 2),
        I * ((if 2 * m + 1 ∣ 2 * m + 1 - j + r then ((2 * m + 1 : ℕ) : ℂ) else 0) -
          if 2 * m + 1 ∣ j + r then ((2 * m + 1 : ℕ) : ℂ) else 0) := by
  have hn0 : 2 * m + 1 ≠ 0 := by omega
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hζ := isPrimitiveRoot_exp (2 * m + 1) hn0
  set ζ := cexp (2 * π * I / (2 * m + 1 : ℕ))
  -- Expand the coefficients through the roots of unity and exchange the two sums.
  have hcoeff (k : ℕ) : algebraMap ℝ ℂ
      (2 / (2 * m + 1 : ℕ) * ∑ j ∈ Finset.Icc 1 m, Real.sin (2 * π * j * k / (2 * m + 1 : ℕ))) =
      ((2 * m + 1 : ℕ) : ℂ)⁻¹ *
        ∑ j ∈ Finset.Icc 1 m, I * (ζ ^ ((2 * m + 1 - j) * k) - ζ ^ (j * k)) := by
    rw [Complex.coe_algebraMap, ofReal_mul, ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← ofReal_two_mul_sin_eq hn0 (by simp at hj; omega)]
    push_cast
    ring
  rw [cyclicComplexStructurePoly, hm, map_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, aeval_C, aeval_X_pow, hcoeff]).trans ?_
  simp_rw [← hζ.sum_range_pow_pow_eq, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **The values of the complex structure polynomial** at the roots of unity `ζ ^ r`, `r < n`, of
`ζ = exp (2π i / n)`, for odd `n`: `0` at `r = 0`, `i` for `1 ≤ r ≤ (n - 1) / 2` and `-i` for
`(n - 1) / 2 < r < n`. -/
theorem aeval_pow_cyclicComplexStructurePoly (hn : Odd n) (hr : r < n) :
    aeval (cexp (2 * π * I / n) ^ r) (cyclicComplexStructurePoly n) =
      if r = 0 then 0 else if r ≤ (n - 1) / 2 then I else -I := by
  obtain ⟨m, rfl⟩ := hn
  have hn0 : 2 * m + 1 ≠ 0 := by omega
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [aeval_pow_cyclicComplexStructurePoly_eq_sum, hm]
  have hN : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  split_ifs with h₀ h₁
  · -- At `r = 0` no term survives.
    subst h₀
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj ↦ ?_)
    simp only [Finset.mem_Icc] at hj
    have h₁ : ¬ 2 * m + 1 ∣ 2 * m + 1 - j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h₂ : ¬ 2 * m + 1 ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simp only [add_zero, h₁, h₂, ↓reduceIte, sub_self, mul_zero]
  · -- For `1 ≤ r ≤ m` only the term `j = r` of the first sum survives.
    rw [Finset.sum_eq_single r]
    · have h₂ : 2 * m + 1 ∣ 2 * m + 1 - r + r := ⟨1, by omega⟩
      have h₃ : ¬ 2 * m + 1 ∣ r + r := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simp only [h₂, h₃, ↓reduceIte, sub_zero]
      rw [mul_left_comm, inv_mul_cancel₀ hN, mul_one]
    · intro j hj hjr
      simp only [Finset.mem_Icc] at hj
      have h₂ : ¬ 2 * m + 1 ∣ 2 * m + 1 - j + r := fun h ↦
        absurd (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)) (by omega)
      have h₃ : ¬ 2 * m + 1 ∣ j + r := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simp [h₂, h₃]
    · exact fun h ↦ absurd (Finset.mem_Icc.2 ⟨by omega, h₁⟩) h
  · -- For `m < r < 2 m + 1` only the term `j = 2 m + 1 - r` of the second sum survives.
    rw [Finset.sum_eq_single (2 * m + 1 - r)]
    · have h₂ : ¬ 2 * m + 1 ∣ 2 * m + 1 - (2 * m + 1 - r) + r := fun h ↦
        absurd (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)) (by omega)
      have h₃ : 2 * m + 1 ∣ 2 * m + 1 - r + r := ⟨1, by omega⟩
      simp only [h₂, h₃, ↓reduceIte, zero_sub, mul_neg]
      rw [mul_left_comm, inv_mul_cancel₀ hN, mul_one]
    · intro j hj hjr
      simp only [Finset.mem_Icc] at hj
      have h₂ : ¬ 2 * m + 1 ∣ 2 * m + 1 - j + r := fun h ↦
        absurd (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)) (by omega)
      have h₃ : ¬ 2 * m + 1 ∣ j + r := fun h ↦
        absurd (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)) (by omega)
      simp [h₂, h₃]
    · exact fun h ↦ absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h

end RootsOfUnity

/-! ### Identities at an element of finite order -/

section Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A] {σ : A} {n : ℕ}

/-- The value of the cyclic average at `σ` is `(1 / n) ∑_{k < n} σ ^ k`. -/
theorem aeval_cyclicAveragePoly :
    aeval σ (cyclicAveragePoly n) = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, σ ^ k := by
  rw [cyclicAveragePoly, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, map_sum]
  simp only [aeval_X_pow]

/-- **The cyclic average absorbs `σ`.** If `σ ^ n = 1`, then `σ e(σ) = e(σ)`. -/
theorem mul_aeval_cyclicAveragePoly (hσ : σ ^ n = 1) :
    σ * aeval σ (cyclicAveragePoly n) = aeval σ (cyclicAveragePoly n) := by
  rw [aeval_cyclicAveragePoly, mul_smul_comm]
  congr 1
  -- `(σ - 1) ∑_{k < n} σ ^ k = σ ^ n - 1 = 0`
  rw [← sub_eq_zero, ← sub_one_mul, mul_geom_sum, hσ, sub_self]

/-- **The cyclic average is an idempotent.** If `σ ^ n = 1`, then `e(σ) ^ 2 = e(σ)`. -/
theorem isIdempotentElem_aeval_cyclicAveragePoly (hσ : σ ^ n = 1) :
    IsIdempotentElem (aeval σ (cyclicAveragePoly n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [aeval_cyclicAveragePoly] using IsIdempotentElem.zero
  · let := invertibleOfNonzero (Nat.cast_ne_zero.2 hn : (n : ℝ) ≠ 0)
    rw [aeval_cyclicAveragePoly, ← invOf_eq_inv]
    exact isIdempotentElem_invOf_smul_geom_sum ℝ hσ

/-- The value of the cyclic reflection is `2 e(σ) - 1`. -/
theorem aeval_cyclicReflectionPoly :
    aeval σ (cyclicReflectionPoly n) = 2 * aeval σ (cyclicAveragePoly n) - 1 := by
  rw [cyclicReflectionPoly, map_sub, map_mul, aeval_C, map_one, map_ofNat]

/-- **The cyclic reflection is an involution.** If `σ ^ n = 1`, then `τ(σ) ^ 2 = 1` for
`τ = 2 e - 1`, as `e(σ)` is an idempotent (`IsIdempotentElem.two_mul_sub_one_mul_self`). -/
theorem aeval_cyclicReflectionPoly_mul_self (hσ : σ ^ n = 1) :
    aeval σ (cyclicReflectionPoly n) * aeval σ (cyclicReflectionPoly n) = 1 := by
  rw [aeval_cyclicReflectionPoly]
  exact (isIdempotentElem_aeval_cyclicAveragePoly hσ).two_mul_sub_one_mul_self

/-- **A complex structure from an element of odd order.** If `σ ^ n = 1` for an odd `n`, the value
`K = f(σ)` of `TauCeti.cyclicComplexStructurePoly` satisfies `K ^ 2 = e(σ) - 1`, with `e` the cyclic
average: on the complement of the fixed vectors of `σ`, where `e(σ)` vanishes, `K ^ 2 = -1`. -/
theorem aeval_cyclicComplexStructurePoly_sq (hn : Odd n) (hσ : σ ^ n = 1) :
    aeval σ (cyclicComplexStructurePoly n) ^ 2 = aeval σ (cyclicAveragePoly n) - 1 := by
  have h := (isPrimitiveRoot_exp n hn.pos.ne').aeval_eq_zero_of_forall_aeval_pow_eq_zero hn.pos hσ
    (p := cyclicComplexStructurePoly n ^ 2 - (cyclicAveragePoly n - 1)) fun r hr ↦ by
      rw [map_sub, map_sub, map_pow, map_one, aeval_pow_cyclicComplexStructurePoly hn hr,
        aeval_pow_cyclicAveragePoly hr]
      split_ifs <;> simp
  rwa [map_sub, map_sub, map_pow, map_one, sub_eq_zero] at h

/-- **The complex structure vanishes on fixed vectors.** If `σ ^ n = 1` for an odd `n`, then
`e(σ) f(σ) = 0`, for the cyclic average `e` and the complex structure polynomial `f`. -/
theorem aeval_cyclicAveragePoly_mul_aeval_cyclicComplexStructurePoly (hn : Odd n) (hσ : σ ^ n = 1) :
    aeval σ (cyclicAveragePoly n) * aeval σ (cyclicComplexStructurePoly n) = 0 := by
  have h := (isPrimitiveRoot_exp n hn.pos.ne').aeval_eq_zero_of_forall_aeval_pow_eq_zero hn.pos hσ
    (p := cyclicAveragePoly n * cyclicComplexStructurePoly n) fun r hr ↦ by
      rw [map_mul, aeval_pow_cyclicComplexStructurePoly hn hr, aeval_pow_cyclicAveragePoly hr]
      split_ifs <;> simp
  rwa [map_mul] at h

end Algebra

/-! ### The fixed vectors of an endomorphism of finite order -/

section Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {σ : Module.End ℝ V} {n : ℕ} {v : V}

/-- The cyclic average of an endomorphism `σ` is the averaging operator
`Module.End.cyclicEigenProj` of `σ` for the eigenvalue `1`. -/
theorem aeval_cyclicAveragePoly_eq_cyclicEigenProj [Invertible (n : ℝ)] :
    aeval σ (cyclicAveragePoly n) = cyclicEigenProj σ n 1 := by
  rw [aeval_cyclicAveragePoly, cyclicEigenProj_def, inv_one, Units.val_one, one_smul,
    invOf_eq_inv]

/-- **The cyclic average projects onto the fixed vectors.** For an endomorphism `σ` of a real
vector space with `σ ^ n = 1`, `n ≠ 0`, a vector `v` satisfies `e(σ) v = v` exactly when
`σ v = v`. -/
theorem aeval_cyclicAveragePoly_apply_eq_self_iff (hn : n ≠ 0) (hσ : σ ^ n = 1) :
    aeval σ (cyclicAveragePoly n) v = v ↔ σ v = v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.2 hn : (n : ℝ) ≠ 0)
  rw [aeval_cyclicAveragePoly_eq_cyclicEigenProj,
    cyclicEigenProj_apply_eq_self_iff hσ (one_pow (M := ℝˣ) n), mem_eigenspace_iff, Units.val_one,
    one_smul]

/-- The value of the cyclic reflection of `σ` at a vector `v` is `2 e(σ) v - v`. -/
theorem aeval_cyclicReflectionPoly_apply :
    aeval σ (cyclicReflectionPoly n) v = (2 : ℝ) • aeval σ (cyclicAveragePoly n) v - v := by
  simp [aeval_cyclicReflectionPoly, two_mul, two_smul]

/-- **The `-1`-eigenvectors of the cyclic reflection** of `σ` are the vectors killed by the cyclic
average `e(σ)`. -/
theorem aeval_cyclicReflectionPoly_apply_eq_neg_iff :
    aeval σ (cyclicReflectionPoly n) v = -v ↔ aeval σ (cyclicAveragePoly n) v = 0 := by
  rw [aeval_cyclicReflectionPoly_apply, sub_eq_neg_self, smul_eq_zero, or_iff_right two_ne_zero]

/-- The `-1`-eigenspace of the cyclic reflection of `σ` is the kernel of the cyclic average
`e(σ)`. -/
theorem eigenspace_aeval_cyclicReflectionPoly_neg_one :
    eigenspace (aeval σ (cyclicReflectionPoly n)) (-1) =
      LinearMap.ker (aeval σ (cyclicAveragePoly n)) := by
  ext v
  rw [mem_eigenspace_iff, neg_one_smul, aeval_cyclicReflectionPoly_apply_eq_neg_iff,
    LinearMap.mem_ker]

/-- The `1`-eigenvectors of the cyclic reflection of `σ` are the vectors fixed by the cyclic average
`e(σ)`, for every endomorphism `σ` and every `n`. -/
theorem aeval_cyclicReflectionPoly_apply_eq_self_iff_aeval_cyclicAveragePoly :
    aeval σ (cyclicReflectionPoly n) v = v ↔ aeval σ (cyclicAveragePoly n) v = v := by
  rw [aeval_cyclicReflectionPoly_apply, sub_eq_iff_eq_add, ← two_smul ℝ v,
    smul_right_inj two_ne_zero]

/-- **The `1`-eigenvectors of the cyclic reflection** of `σ` with `σ ^ n = 1`, `n ≠ 0`, are the
vectors fixed by `σ`. -/
theorem aeval_cyclicReflectionPoly_apply_eq_self_iff (hn : n ≠ 0) (hσ : σ ^ n = 1) :
    aeval σ (cyclicReflectionPoly n) v = v ↔ σ v = v := by
  rw [aeval_cyclicReflectionPoly_apply_eq_self_iff_aeval_cyclicAveragePoly,
    aeval_cyclicAveragePoly_apply_eq_self_iff hn hσ]

/-- The `1`-eigenspace of the cyclic reflection of `σ` with `σ ^ n = 1`, `n ≠ 0`, is the kernel
of `σ - 1`, the subspace of vectors fixed by `σ`. -/
theorem eigenspace_aeval_cyclicReflectionPoly_one (hn : n ≠ 0) (hσ : σ ^ n = 1) :
    eigenspace (aeval σ (cyclicReflectionPoly n)) 1 = LinearMap.ker (σ - 1) := by
  ext v
  rw [mem_eigenspace_iff, one_smul, aeval_cyclicReflectionPoly_apply_eq_self_iff hn hσ,
    LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]

end Module

/-! ### Continuous endomorphisms of finite order -/

section ContinuousLinearMap

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℝ V] {σ : V →L[ℝ] V} {n : ℕ}

/-- The cyclic reflection `τ = 2 e - 1` (`TauCeti.cyclicReflectionPoly`) of a continuous linear
endomorphism `σ` with `σ ^ n = 1` is an involution. -/
theorem involutive_aeval_cyclicReflectionPoly (hσ : σ ^ n = 1) :
    Function.Involutive (aeval σ (cyclicReflectionPoly n)) := fun x ↦ by
  rw [← mul_apply_eq_comp, aeval_cyclicReflectionPoly_mul_self hσ,
    one_apply_eq_self]

/-- The `1`-eigenspace of the cyclic reflection of a continuous linear endomorphism `σ` with
`σ ^ n = 1`, `n ≠ 0`, is the `1`-eigenspace of `σ`: the vectors fixed by the cyclic reflection are
those fixed by `σ`. -/
theorem eigenspace_aeval_cyclicReflectionPoly_one_eq_eigenspace (hn : n ≠ 0) (hσ : σ ^ n = 1) :
    eigenspace ((aeval σ (cyclicReflectionPoly n) : V →L[ℝ] V) : Module.End ℝ V) 1 =
      eigenspace (σ : Module.End ℝ V) 1 := by
  have hσ' : (σ : Module.End ℝ V) ^ n = 1 := by
    rw [← ContinuousLinearMap.toLinearMap_pow, hσ, ContinuousLinearMap.toLinearMap_one]
  ext v
  rw [mem_eigenspace_iff, mem_eigenspace_iff, one_smul, ContinuousLinearMap.toLinearMap_aeval,
    aeval_cyclicReflectionPoly_apply_eq_self_iff hn hσ']

/-- On the vectors negated by the cyclic reflection of a continuous linear endomorphism `σ`, with
`σ ^ n = 1` for an odd `n`, the complex structure polynomial `K = f(σ)`
(`TauCeti.cyclicComplexStructurePoly`) squares to `-1`. -/
theorem aeval_cyclicComplexStructurePoly_apply_apply (hn : Odd n) (hσ : σ ^ n = 1) {x : V}
    (hx : aeval σ (cyclicReflectionPoly n) x = -x) :
    aeval σ (cyclicComplexStructurePoly n) (aeval σ (cyclicComplexStructurePoly n) x) = -x := by
  -- `τ x = -x` says `e(σ) x = 0`.
  have he : aeval σ (cyclicAveragePoly n) x = 0 := by
    rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_aeval] at hx ⊢
    exact aeval_cyclicReflectionPoly_apply_eq_neg_iff.1 hx
  rw [← mul_apply_eq_comp, ← sq, aeval_cyclicComplexStructurePoly_sq hn hσ,
    sub_apply, he, one_apply_eq_self, zero_sub]

/-- Let `C` intertwine the continuous linear endomorphisms `σ` and `σ'`. If `x` is fixed by the
cyclic reflection of `σ`, then `C x` is fixed by the cyclic average `e(σ')`. -/
theorem aeval_cyclicAveragePoly_apply_apply_of_comp_eq_of_mem_eigenspace {W : Type*}
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W] [IsTopologicalAddGroup W]
    [ContinuousConstSMul ℝ W] {σ' : W →L[ℝ] W} {C : V →L[ℝ] W} (hC : C.comp σ = σ'.comp C) {x : V}
    (hx : x ∈ eigenspace ((aeval σ (cyclicReflectionPoly n) : V →L[ℝ] V) : Module.End ℝ V) 1) :
    aeval σ' (cyclicAveragePoly n) (C x) = C x := by
  have he : aeval σ (cyclicAveragePoly n) x = x := by
    rw [mem_eigenspace_iff, one_smul, ContinuousLinearMap.toLinearMap_aeval] at hx
    rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_aeval]
    exact aeval_cyclicReflectionPoly_apply_eq_self_iff_aeval_cyclicAveragePoly.1 hx
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_aeval_eq_aeval_comp hC,
    ContinuousLinearMap.comp_apply, he]

end ContinuousLinearMap

end TauCeti
