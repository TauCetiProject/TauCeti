/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Euler.Basic
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic

/-!
# Wigner's small `d`-functions

Edmonds's reduced matrix element `d^j_{m'm}(β)` of spin `j = d / 2` is the finite sum
(Edmonds (4.1.15))

`√(i!(d-i)!/(k!(d-k)!)) Σ_s C(k, d-i-s) C(d-k, s) (-1)^{d-i-s} cos(β/2)^{2s+i+k-d}
sin(β/2)^{2d-i-k-2s}`

in the indices `i = j + m'`, `k = j + m` (`TauCeti.SU2.wignerSmallD`). It is defined for every
real `β`, and is `0` when an index exceeds `d`. It is the matrix element of the middle Euler factor
`eulerMiddle β`, so that the matrix elements of the Euler element are
`D^j_{m'm}(euler α β γ) = e^{im'α} d^j_{m'm}(β) e^{imγ}` (Edmonds (4.1.12)). From the group law
and unitarity follow the symmetries of Edmonds (4.2.2)–(4.2.6) and the values at `0` and `π`.

## Main definitions

* `TauCeti.SU2.wignerSmallD d i k β`: Edmonds's `d^j_{m'm}(β)` with `d = 2j`, `i = j + m'`,
  `k = j + m`.

## Main results

* `TauCeti.SU2.wignerSmallD_add_add_eq_sum`: Edmonds's sum in ascending powers of `sin (β / 2)`.

* `TauCeti.SU2.matrixElement_eulerMiddle`: `D^j_{m'm}(eulerMiddle β) = d^j_{m'm}(β)`.
* `TauCeti.SU2.matrixElement_euler`: `D^j_{m'm}(euler α β γ) = e^{im'α} d^j_{m'm}(β) e^{imγ}`.
* `TauCeti.SU2.wignerSmallD_add`: the group law `d(β + β') = d(β) d(β')` of the middle factors.
* `TauCeti.SU2.sum_wignerSmallD_mul_wignerSmallD`: the columns of `d^j(β)` are orthonormal.
* `TauCeti.SU2.wignerSmallD_neg`, `TauCeti.SU2.wignerSmallD_swap`,
  `TauCeti.SU2.wignerSmallD_reflect`, `TauCeti.SU2.wignerSmallD_pi_add`: the symmetries
  `d_{m'm}(-β) = d_{mm'}(β)`, `d_{m'm} = (-1)^{m'-m} d_{mm'} = (-1)^{m'-m} d_{-m',-m}` and
  `d_{m'm}(π + β) = (-1)^{j-m'} d_{-m',m}(β)`.
* `TauCeti.SU2.wignerSmallD_zero`, `TauCeti.SU2.wignerSmallD_pi`: `d_{m'm}(0) = δ_{m'm}` and
  `d_{m'm}(π) = (-1)^{j+m} δ_{m',-m}`.
* `TauCeti.SU2.conj_matrixElement`: `conj D^j_{m'm}(g) = (-1)^{m'-m} D^j_{-m',-m}(g)`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.12), p. 55, (4.1.15), p. 57, and (4.2.1)–(4.2.6), pp. 59–60.

The definition, the values at `0` and `π` and the proofs of `matrixElement_eulerMiddle` and
`matrixElement_euler` are adapted from lean-SFVK (https://github.com/bjbraams/lean-SFVK),
`SFVK/SU2/Basic/WignerSmallD.lean` and `SFVK/SU2/SpecialFunctions.lean`.
-/

public section

open Complex Finset
open scoped Nat Real ComplexConjugate

namespace TauCeti.SU2

/-- **Edmonds's `d^j_{m'm}(β)`** by his finite sum (4.1.15), in the indices `i = j + m'`,
`k = j + m`:
`√(i!(d-i)!/(k!(d-k)!)) Σ_s C(k, d-i-s) C(d-k, s) (-1)^{d-i-s} cos(β/2)^{2s+i+k-d}
sin(β/2)^{2d-i-k-2s}`. It is `0` when an index exceeds `d`, and is defined for every real `β`. -/
noncomputable def wignerSmallD (d i k : ℕ) (β : ℝ) : ℝ :=
  if i ≤ d ∧ k ≤ d then
    Real.sqrt ((i.factorial * (d - i).factorial : ℕ) / (k.factorial * (d - k).factorial : ℕ)) *
      ∑ s ∈ Finset.range (d - i + 1),
        ((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) * (-1) ^ (d - i - s) *
          Real.cos (β / 2) ^ (2 * s + i + k - d) * Real.sin (β / 2) ^ (2 * d - i - k - 2 * s)
  else 0

/-- The defining finite sum of `wignerSmallD`. -/
theorem wignerSmallD_def (d i k : ℕ) (β : ℝ) :
    wignerSmallD d i k β =
      if i ≤ d ∧ k ≤ d then
        Real.sqrt ((i.factorial * (d - i).factorial : ℕ) /
            (k.factorial * (d - k).factorial : ℕ)) *
          ∑ s ∈ Finset.range (d - i + 1),
            ((k.choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) * (-1) ^ (d - i - s) *
              Real.cos (β / 2) ^ (2 * s + i + k - d) *
                Real.sin (β / 2) ^ (2 * d - i - k - 2 * s)
      else 0 :=
  (rfl)

/-- **Edmonds's sum in ascending powers of `sin (β / 2)`.** The matrix element with
row index `k + n` and column index `k` at `d = k + e` is
`√(C(k + n, n) / C(e, n)) ∑ₜ (-1)ᵗ C(k, t) C(e, t + n) cos(β / 2)^(k + e - n - 2 t)
sin(β / 2)^(n + 2 t)`, the sum over `0 ≤ t ≤ e - n`. The exponent of the cosine is a truncated
difference; where it is truncated, `C(k, t) = 0`. For `e < n` both sides vanish, the right one
through `C(e, n) = 0`. -/
theorem wignerSmallD_add_add_eq_sum (k e n : ℕ) (β : ℝ) :
    wignerSmallD (k + e) (k + n) k β =
      √(((k + n).choose n : ℝ) / e.choose n) *
        ∑ t ∈ range (e - n + 1), (-1) ^ t * ((k.choose t * e.choose (t + n) : ℕ) : ℝ) *
          Real.cos (β / 2) ^ (k + e - n - 2 * t) * Real.sin (β / 2) ^ (n + 2 * t) := by
  rcases lt_or_ge e n with hn | hn
  · rw [wignerSmallD_def, ite_eq_right (by omega), Nat.choose_eq_zero_of_lt hn, Nat.cast_zero,
      div_zero, Real.sqrt_zero, zero_mul]
  have hd : k + e - (k + n) = e - n := by omega
  have hdk : k + e - k = e := by omega
  rw [wignerSmallD_def, ite_eq_left ⟨by omega, by omega⟩, hd, hdk, ← sum_range_reflect]
  congr 1
  · -- `(k + n)! (e - n)! / (k! e!) = C(k + n, n) / C(e, n)`.
    congr 1
    have he : (e.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hn).ne'
    have hke : ((k ! * e ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    rw [div_eq_div_iff hke he]
    norm_cast
    rw [← Nat.add_choose_mul_factorial_mul_factorial k n,
      ← Nat.choose_mul_factorial_mul_factorial hn]
    ring
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t ≤ e - n := Nat.lt_succ_iff.1 (mem_range.1 ht)
    -- Reflection introduces truncated natural differences, which ring normalization cannot cancel.
    have hreflect : e - n + 1 - 1 - t = e - (t + n) := by omega
    have hindex : e - n - (e - (t + n)) = t := by omega
    have hcos : 2 * (e - (t + n)) + (k + n) + k - (k + e) = k + e - n - 2 * t := by omega
    have hsin : 2 * (k + e) - (k + n) - k - 2 * (e - (t + n)) = n + 2 * t := by omega
    rw [hreflect, hindex, hcos, hsin, Nat.choose_symm (by omega : t + n ≤ e)]
    ring

/-- `d^j_{m'm}` vanishes when the row index exceeds `d`. -/
theorem wignerSmallD_eq_zero_of_lt_left {d i : ℕ} (h : d < i) (k : ℕ) (β : ℝ) :
    wignerSmallD d i k β = 0 := by
  simp [wignerSmallD_def, Nat.not_le.2 h]

/-- `d^j_{m'm}` vanishes when the column index exceeds `d`. -/
theorem wignerSmallD_eq_zero_of_lt_right {d k : ℕ} (h : d < k) (i : ℕ) (β : ℝ) :
    wignerSmallD d i k β = 0 := by
  simp [wignerSmallD_def, Nat.not_le.2 h]

/-- At spin zero, `d^0_{00} = 1`. -/
@[simp]
theorem wignerSmallD_zero_zero_zero (β : ℝ) : wignerSmallD 0 0 0 β = 1 := by
  simp [wignerSmallD_def]

/-- Outside the binomial support, the coefficient, and hence the whole summand, vanishes. -/
private theorem wignerSmallD_coeff_eq_zero {d i k s : ℕ}
    (h : ¬ (d - i - s ≤ k ∧ s ≤ d - k)) :
    k.choose (d - i - s) * (d - k).choose s = 0 := by
  rcases not_and_or.mp h with h | h <;>
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

/-- The coefficients of `entrySum` in the binomial form of `wignerSmallD`:
`√(i!(d-i)!k!(d-k)!)/(s!(s+i+k-d)!(d-k-s)!(d-i-s)!) = √(i!(d-i)!/(k!(d-k)!)) C(k, d-i-s) C(d-k, s)`
whenever every factorial argument is a genuine difference. -/
private theorem entrySum_coeff_eq {d i k s : ℕ}
    (h : d ≤ s + i + k ∧ s + i ≤ d ∧ s + k ≤ d) :
    (√(i ! * (d - i)! * k ! * (d - k)!) / (s ! * (s + i + k - d)! * (d - k - s)! * (d - i - s)!) :
        ℝ) =
      √((i ! * (d - i)! : ℕ) / (k ! * (d - k)! : ℕ) : ℝ) *
        (k.choose (d - i - s) * (d - k).choose s : ℕ) := by
  rw [entrySum_coeff_eq_choose d h, Real.sqrt_div (by positivity),
    ← Nat.choose_symm (by omega : s + i + k - d ≤ k),
    ← Nat.choose_symm (Nat.sub_le (d - k) s)]
  have hp : k - (s + i + k - d) = d - i - s := by omega
  have hr : d - k - (d - k - s) = s := by omega
  simp only [Nat.cast_mul, hp, hr]

/-- **The middle Euler factor**: `D^j_{m'm}(eulerMiddle β) = d^j_{m'm}(β)`. -/
@[simp]
theorem matrixElement_eulerMiddle (d : ℕ) (i k : Fin (d + 1)) (β : ℝ) :
    matrixElement d i k (eulerMiddle β) = wignerSmallD d i k β := by
  have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
  have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
  rw [matrixElement_eq_entrySum, entrySum_def, wignerSmallD_def, ite_eq_left ⟨hi, hk⟩,
    ofReal_mul, ofReal_sum, mul_sum]
  set c := Real.cos (β / 2)
  set t := Real.sin (β / 2)
  have h00 : (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = c := by simp [c]
  have h01 : (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = t := by simp [t]
  have h10 : (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -t := by simp [t]
  have h11 : (eulerMiddle β : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = c := by simp [c]
  rw [h00, h01, h10, h11]
  -- the terms of `entrySum` with `s > d - i` vanish
  rw [← sum_subset (range_mono (by omega : d - i + 1 ≤ d + 1)) (fun s _ hsmall ↦ by
    simp only [mem_range, not_lt] at hsmall
    rw [ite_eq_right (by omega)])]
  refine sum_congr rfl fun s hsd ↦ ?_
  have hsi : s ≤ d - i := Nat.le_of_lt_succ (mem_range.mp hsd)
  by_cases h : d ≤ s + i + k ∧ s + i ≤ d ∧ s + k ≤ d
  · rw [ite_eq_left h, entrySum_coeff_eq h]
    have hcos : s + i + k - d + s = 2 * s + i + k - d := by omega
    have hsin : d - k - s + (d - i - s) = 2 * d - i - k - 2 * s := by omega
    rw [← hcos, ← hsin]
    push_cast
    rw [pow_add, pow_add, neg_pow]
    ring
  · rw [ite_eq_right h]
    simp [wignerSmallD_coeff_eq_zero (by omega : ¬ (d - i - s ≤ k ∧ s ≤ d - k))]

/-- **Matrix elements in Euler angles** (Edmonds (4.1.12)):
`D^j_{m'm}(euler α β γ) = e^{im'α} d^j_{m'm}(β) e^{imγ}` for all real angles. -/
@[simp]
theorem matrixElement_euler (d : ℕ) (i k : Fin (d + 1)) (α β γ : ℝ) :
    matrixElement d i k (euler α β γ) =
      exp (I * (magneticWeight d i * α)) * wignerSmallD d i k β *
        exp (I * (magneticWeight d k * γ)) := by
  have he (j : Fin (d + 1)) (θ : ℝ) :
      exp (2 * magneticWeight d j * (θ / 2 : ℝ) * I) = exp (I * (magneticWeight d j * θ)) := by
    congr 1
    push_cast
    ring
  rw [euler_def, matrixElement_mul]
  simp only [matrixElement_mul, matrixElement_torusExp, matrixElement_eulerMiddle, he, ite_mul,
    mul_ite, zero_mul, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte]

/-! ### The group law of the middle factors -/

/-- **The group law of the middle factors**:
`d^j_{m'm}(β + β') = Σ_μ d^j_{m'μ}(β) d^j_{μm}(β')`. -/
theorem wignerSmallD_add (d i k : ℕ) (β β' : ℝ) :
    wignerSmallD d i k (β + β') =
      ∑ μ ∈ range (d + 1), wignerSmallD d i μ β * wignerSmallD d μ k β' := by
  rcases Nat.lt_or_ge d i with hi | hi
  · simp [wignerSmallD_eq_zero_of_lt_left hi]
  rcases Nat.lt_or_ge d k with hk | hk
  · simp [wignerSmallD_eq_zero_of_lt_right hk]
  apply ofReal_injective
  have h := matrixElement_eulerMiddle d ⟨i, Nat.lt_succ_of_le hi⟩ ⟨k, Nat.lt_succ_of_le hk⟩
    (β + β')
  rw [eulerMiddle_add, matrixElement_mul] at h
  simp only [matrixElement_eulerMiddle] at h
  rw [← h, ofReal_sum, ← Fin.sum_univ_eq_sum_range
    (fun μ ↦ ((wignerSmallD d i μ β * wignerSmallD d μ k β' : ℝ) : ℂ))]
  simp

/-! ### Symmetries -/

/-- **Parity**: `d^j_{m'm}(-β) = (-1)^{m'-m} d^j_{m'm}(β)`. -/
theorem wignerSmallD_neg_eq_neg_one_pow_mul (d i k : ℕ) (β : ℝ) :
    wignerSmallD d i k (-β) = (-1) ^ (i + k) * wignerSmallD d i k β := by
  rw [wignerSmallD_def, wignerSmallD_def]
  split_ifs with h
  · rw [mul_left_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    by_cases hsupport : d - i - s ≤ k ∧ s ≤ d - k
    swap
    · simp [wignerSmallD_coeff_eq_zero hsupport]
    -- On the binomial support the sine exponent is not truncated, so it has parity `i + k`.
    have hpar : (2 * d - i - k - 2 * s) % 2 = (i + k) % 2 := by
      rw [mem_range] at hs
      omega
    rw [neg_div, Real.cos_neg, Real.sin_neg, neg_pow (Real.sin _),
      neg_one_pow_eq_pow_mod_two (n := 2 * d - i - k - 2 * s), hpar,
      ← neg_one_pow_eq_pow_mod_two]
    ring
  · rw [mul_zero]

/-- `d_{m'm}(-β) = d_{mm'}(β)` (Edmonds (4.2.2)). -/
theorem wignerSmallD_neg (d i k : ℕ) (β : ℝ) :
    wignerSmallD d i k (-β) = wignerSmallD d k i β := by
  rcases Nat.lt_or_ge d i with hi | hi
  · simp [wignerSmallD_eq_zero_of_lt_left hi, wignerSmallD_eq_zero_of_lt_right hi]
  rcases Nat.lt_or_ge d k with hk | hk
  · simp [wignerSmallD_eq_zero_of_lt_left hk, wignerSmallD_eq_zero_of_lt_right hk]
  apply ofReal_injective
  rw [← matrixElement_eulerMiddle d ⟨i, Nat.lt_succ_of_le hi⟩ ⟨k, Nat.lt_succ_of_le hk⟩,
    ← matrixElement_eulerMiddle d ⟨k, Nat.lt_succ_of_le hk⟩ ⟨i, Nat.lt_succ_of_le hi⟩,
    eulerMiddle_neg, matrixElement_inv, matrixElement_eulerMiddle, conj_ofReal]

/-- `d_{m'm} = (-1)^{m'-m} d_{mm'}` (Edmonds (4.2.6)). -/
theorem wignerSmallD_swap (d i k : ℕ) (β : ℝ) :
    wignerSmallD d i k β = (-1) ^ (i + k) * wignerSmallD d k i β := by
  rw [← wignerSmallD_neg, wignerSmallD_neg_eq_neg_one_pow_mul, add_comm]

/-- **Orthogonality of the columns of `d^j(β)`.** For `s ≤ d`,
`Σ_x d_{xs}(β) d_{xq}(β) = δ_{sq}`. For `q > d` both sides are `0`. -/
theorem sum_wignerSmallD_mul_wignerSmallD (d s q : ℕ) (hs : s ≤ d) (β : ℝ) :
    ∑ x ∈ range (d + 1), wignerSmallD d x s β * wignerSmallD d x q β = if s = q then 1 else 0 := by
  rcases lt_or_ge d q with hq | hq
  · rw [ite_eq_right (by omega)]
    exact sum_eq_zero fun x _ ↦ by rw [wignerSmallD_eq_zero_of_lt_right hq, mul_zero]
  have h := sum_conj_matrixElement_mul_matrixElement (d := d) ⟨s, by omega⟩ ⟨q, by omega⟩
    (eulerMiddle β)
  simp only [matrixElement_eulerMiddle, Complex.conj_ofReal, Fin.mk.injEq] at h
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (wignerSmallD d x s β : ℂ) * wignerSmallD d x q β)]
    at h
  apply Complex.ofReal_injective
  push_cast
  rw [h]
  split_ifs <;> simp

/-- `d_{m'm}(0) = δ_{m'm}`. -/
theorem wignerSmallD_zero (d i k : ℕ) (hi : i ≤ d) :
    wignerSmallD d i k 0 = if i = k then 1 else 0 := by
  rcases Nat.lt_or_ge d k with hk | hk
  · rw [wignerSmallD_eq_zero_of_lt_right hk, ite_eq_right (by omega)]
  apply ofReal_injective
  rw [← matrixElement_eulerMiddle d ⟨i, Nat.lt_succ_of_le hi⟩ ⟨k, Nat.lt_succ_of_le hk⟩,
    eulerMiddle_zero, matrixElement_one]
  split_ifs <;> simp_all [Fin.ext_iff]

/-- `d_{m'm}(π) = (-1)^{j+m} δ_{m',-m}` (Edmonds (4.2.1)). -/
@[simp]
theorem wignerSmallD_pi (d i k : ℕ) :
    wignerSmallD d i k π = if i + k = d then (-1) ^ k else 0 := by
  by_cases hik : i ≤ d ∧ k ≤ d
  swap
  · rw [wignerSmallD_def, ite_eq_right hik, ite_eq_right (by omega)]
  rw [wignerSmallD_def, ite_eq_left hik]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, one_pow, mul_one]
  split_ifs with heq
  · rw [sum_eq_single 0]
    · have hi' : d - i = k := by omega
      have hk' : d - k = i := by omega
      simp [hi', hk', heq, mul_comm, div_self (by positivity : (i ! : ℝ) * k ! ≠ 0)]
    · intro s _ hne
      simp [zero_pow (by omega : 2 * s + i + k - d ≠ 0)]
    · simp
  · rw [sum_eq_zero, mul_zero]
    intro s hs
    by_cases hsupport : d - i - s ≤ k ∧ s ≤ d - k
    · simp [zero_pow (by have := mem_range.mp hs; omega : 2 * s + i + k - d ≠ 0)]
    · simp [wignerSmallD_coeff_eq_zero hsupport]

/-- `d_{m'm}(π + β) = (-1)^{j-m'} d_{-m',m}(β)` (Edmonds (4.2.3)). -/
theorem wignerSmallD_pi_add (d i k : ℕ) (hi : i ≤ d) (β : ℝ) :
    wignerSmallD d i k (π + β) = (-1) ^ (d - i) * wignerSmallD d (d - i) k β := by
  rw [wignerSmallD_add, sum_eq_single (d - i)]
  · rw [wignerSmallD_pi, ite_eq_left (by omega)]
  · intro μ _ hμ
    rw [wignerSmallD_pi, ite_eq_right (by omega), zero_mul]
  · exact fun h ↦ absurd (mem_range.2 (by omega)) h

/-- `d_{m'm}(β + π) = (-1)^{j+m} d_{m',-m}(β)`. -/
theorem wignerSmallD_add_pi (d i k : ℕ) (hk : k ≤ d) (β : ℝ) :
    wignerSmallD d i k (β + π) = (-1) ^ k * wignerSmallD d i (d - k) β := by
  rw [wignerSmallD_add, sum_eq_single (d - k)]
  · rw [wignerSmallD_pi, ite_eq_left (by omega), mul_comm]
  · intro μ _ hμ
    rw [wignerSmallD_pi, ite_eq_right (by omega), mul_zero]
  · exact fun h ↦ absurd (mem_range.2 (by omega)) h

/-- `d_{m'm} = (-1)^{m'-m} d_{-m',-m}` (Edmonds (4.2.5)). -/
theorem wignerSmallD_reflect (d i k : ℕ) (hi : i ≤ d) (hk : k ≤ d) (β : ℝ) :
    wignerSmallD d i k β = (-1) ^ (i + k) * wignerSmallD d (d - i) (d - k) β := by
  -- `π + β = β + π`, read through `wignerSmallD_pi_add` at the row `d - i`
  have h := wignerSmallD_pi_add d (d - i) k (Nat.sub_le d i) β
  rw [add_comm π β, wignerSmallD_add_pi d (d - i) k hk, Nat.sub_sub_self hi] at h
  rw [pow_add, mul_assoc, h, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Conjugate matrix elements**: `conj D^j_{m'm}(g) = (-1)^{m'-m} D^j_{-m',-m}(g)` for every
`g ∈ SU(2)`, with the sign written as `(-1)^{i+k}`, which has the parity of `m' - m`. The reversed
index `Fin.rev i = d - i` has the weight `-m'`. -/
theorem conj_matrixElement (d : ℕ) (i k : Fin (d + 1)) (g : SU2) :
    conj (matrixElement d i k g) = (-1) ^ (i + k : ℕ) * matrixElement d i.rev k.rev g := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  -- conjugation reverses the phase of an exponential factor
  have hc (x : ℝ) : conj (exp (I * x)) = exp (I * ((-x : ℝ) : ℂ)) := by
    rw [← exp_conj, map_mul, conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]
  -- the real middle factor reflects to the reversed indices
  have hd : wignerSmallD d i k β = (-1) ^ (i + k : ℕ) * wignerSmallD d i.rev k.rev β := by
    rw [wignerSmallD_reflect d i k i.is_le k.is_le, Fin.val_rev, Fin.val_rev, Nat.add_sub_add_right,
      Nat.add_sub_add_right]
  rw [matrixElement_euler, matrixElement_euler, magneticWeight_rev, magneticWeight_rev, hd]
  simp only [map_mul, ← ofReal_mul, hc, conj_ofReal]
  push_cast
  simp only [neg_mul]
  ring

end TauCeti.SU2
