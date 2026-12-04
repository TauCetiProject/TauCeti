/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Euler
public import TauCeti.RepresentationTheory.SU2.MatrixElement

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

* `TauCeti.SU2.matrixElement_eulerMiddle`: `D^j_{m'm}(eulerMiddle β) = d^j_{m'm}(β)`.
* `TauCeti.SU2.matrixElement_euler`: `D^j_{m'm}(euler α β γ) = e^{im'α} d^j_{m'm}(β) e^{imγ}`.
* `TauCeti.SU2.wignerSmallD_add`: the group law `d(β + β') = d(β) d(β')` of the middle factors.
* `TauCeti.SU2.wignerSmallD_neg`, `TauCeti.SU2.wignerSmallD_swap`,
  `TauCeti.SU2.wignerSmallD_reflect`, `TauCeti.SU2.wignerSmallD_pi_add`: the symmetries
  `d_{m'm}(-β) = d_{mm'}(β)`, `d_{m'm} = (-1)^{m'-m} d_{mm'} = (-1)^{m'-m} d_{-m',-m}` and
  `d_{m'm}(π + β) = (-1)^{j-m'} d_{-m',m}(β)`.
* `TauCeti.SU2.wignerSmallD_zero`, `TauCeti.SU2.wignerSmallD_pi`: `d_{m'm}(0) = δ_{m'm}` and
  `d_{m'm}(π) = (-1)^{j+m} δ_{m',-m}`.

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

/-- `d^j_{m'm}` vanishes when the row index exceeds `d`. -/
theorem wignerSmallD_of_lt_left {d i : ℕ} (h : d < i) (k : ℕ) (β : ℝ) :
    wignerSmallD d i k β = 0 := by
  simp [wignerSmallD_def, Nat.not_le.2 h]

/-- `d^j_{m'm}` vanishes when the column index exceeds `d`. -/
theorem wignerSmallD_of_lt_right {d k : ℕ} (h : d < k) (i : ℕ) (β : ℝ) :
    wignerSmallD d i k β = 0 := by
  simp [wignerSmallD_def, Nat.not_le.2 h]

/-- At spin zero, `d^0_{00} = 1`. -/
@[simp]
theorem wignerSmallD_zero_zero_zero (β : ℝ) : wignerSmallD 0 0 0 β = 1 := by
  simp [wignerSmallD_def]

/-- The coefficients of `entrySum` in the binomial form of `wignerSmallD`:
`√(i!(d-i)!k!(d-k)!)/(s!(s+i+k-d)!(d-k-s)!(d-i-s)!) = √(i!(d-i)!/(k!(d-k)!)) C(k, d-i-s) C(d-k, s)`
whenever every factorial argument is a genuine difference. -/
private theorem entrySum_coeff_eq {d i k s : ℕ}
    (h : d ≤ s + i + k ∧ s + i ≤ d ∧ s + k ≤ d) :
    (√(i ! * (d - i)! * k ! * (d - k)!) / (s ! * (s + i + k - d)! * (d - k - s)! * (d - i - s)!) :
        ℝ) =
      √((i ! * (d - i)! : ℕ) / (k ! * (d - k)! : ℕ) : ℝ) *
        (k.choose (d - i - s) * (d - k).choose s : ℕ) := by
  have hv : √(k ! * (d - k)! : ℝ) ^ 2 = k ! * (d - k)! := Real.sq_sqrt (by positivity)
  have hv0 : √(k ! * (d - k)! : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hsub : k - (d - i - s) = s + i + k - d := by omega
  simp only [Nat.cast_mul]
  rw [Nat.cast_choose ℝ (by omega : d - i - s ≤ k),
    Nat.cast_choose ℝ (by omega : s ≤ d - k), hsub,
    show (i ! * (d - i)! * k ! * (d - k)! : ℝ) = (i ! * (d - i)!) * (k ! * (d - k)!) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
  field_simp
  rw [hv]

/-- **The middle Euler factor**: `D^j_{m'm}(eulerMiddle β) = d^j_{m'm}(β)`. -/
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
    rcases Nat.lt_or_ge (d - k) s with hs' | hs'
    · simp [Nat.choose_eq_zero_of_lt hs']
    simp [Nat.choose_eq_zero_of_lt (by omega : (k : ℕ) < d - i - s)]

/-- **Matrix elements in Euler angles** (Edmonds (4.1.12)):
`D^j_{m'm}(euler α β γ) = e^{im'α} d^j_{m'm}(β) e^{imγ}` for all real angles. -/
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
  · simp [wignerSmallD_of_lt_left hi]
  rcases Nat.lt_or_ge d k with hk | hk
  · simp [wignerSmallD_of_lt_right hk]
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
    rcases Nat.lt_or_ge (d - k) s with hs' | hs'
    · simp [Nat.choose_eq_zero_of_lt hs']
    -- the exponent of the sine has the parity of `i + k`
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
  · simp [wignerSmallD_of_lt_left hi, wignerSmallD_of_lt_right hi]
  rcases Nat.lt_or_ge d k with hk | hk
  · simp [wignerSmallD_of_lt_left hk, wignerSmallD_of_lt_right hk]
  apply ofReal_injective
  rw [← matrixElement_eulerMiddle d ⟨i, Nat.lt_succ_of_le hi⟩ ⟨k, Nat.lt_succ_of_le hk⟩,
    ← matrixElement_eulerMiddle d ⟨k, Nat.lt_succ_of_le hk⟩ ⟨i, Nat.lt_succ_of_le hi⟩,
    eulerMiddle_neg, matrixElement_inv, matrixElement_eulerMiddle, conj_ofReal]

/-- `d_{m'm} = (-1)^{m'-m} d_{mm'}` (Edmonds (4.2.6)). -/
theorem wignerSmallD_swap (d i k : ℕ) (β : ℝ) :
    wignerSmallD d i k β = (-1) ^ (i + k) * wignerSmallD d k i β := by
  rw [← wignerSmallD_neg, wignerSmallD_neg_eq_neg_one_pow_mul, add_comm]

/-- `d_{m'm}(0) = δ_{m'm}`. -/
theorem wignerSmallD_zero (d i k : ℕ) (hi : i ≤ d) :
    wignerSmallD d i k 0 = if i = k then 1 else 0 := by
  rcases Nat.lt_or_ge d k with hk | hk
  · rw [wignerSmallD_of_lt_right hk, ite_eq_right (by omega)]
  rw [wignerSmallD_def, ite_eq_left ⟨hi, hk⟩]
  simp only [zero_div, Real.cos_zero, Real.sin_zero, one_pow, mul_one]
  split_ifs with heq
  · subst k
    rw [sum_eq_single (d - i)]
    · rw [Nat.sub_self, show 2 * d - i - i - 2 * (d - i) = 0 by omega]
      simp [div_self (by positivity : (i ! : ℝ) * (d - i)! ≠ 0)]
    · intro s hs hne
      simp [zero_pow (by have := mem_range.mp hs; omega : 2 * d - i - i - 2 * s ≠ 0)]
    · simp
  · rw [sum_eq_zero, mul_zero]
    intro s hs
    have hsd := mem_range.mp hs
    rcases Nat.lt_or_ge (d - k) s with hs' | hs'
    · simp [Nat.choose_eq_zero_of_lt hs']
    simp [zero_pow (by omega : 2 * d - i - k - 2 * s ≠ 0)]

/-- `d_{m'm}(π) = (-1)^{j+m} δ_{m',-m}` (Edmonds (4.2.1)). -/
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
    rcases Nat.lt_or_ge k (d - i - s) with ht | ht
    · simp [Nat.choose_eq_zero_of_lt ht]
    simp [zero_pow (by have := mem_range.mp hs; omega : 2 * s + i + k - d ≠ 0)]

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
  rw [add_comm, wignerSmallD_add_pi d (d - i) k hk, Nat.sub_sub_self hi] at h
  rw [pow_add, mul_assoc, h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end TauCeti.SU2
