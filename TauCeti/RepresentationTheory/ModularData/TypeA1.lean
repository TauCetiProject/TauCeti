/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Matrix.TridiagonalToeplitz

/-!
# The finite modular data of type `A₁` at level `k`

At level `k` put `ℓ = k + 2`. The `k + 1` labels `a = 0, ..., k` carry the normalized sine matrix
`S a b = √(2 / ℓ) sin ((a + 1) (b + 1) π / ℓ)` and the ribbon twist
`θ a = exp (π i a (a + 2) / (2 ℓ))`. The `T`-matrix of the inverse-twist convention has the
diagonal entries `θ a⁻¹`.

## Main definitions

* `TauCeti.QuantumGroupModularData.Labels k`: the labels `Fin (k + 1)`.
* `TauCeti.QuantumGroupModularData.angle k`: the angle `π / (k + 2)`.
* `TauCeti.QuantumGroupModularData.normalizedS k`: the normalized sine matrix.
* `TauCeti.QuantumGroupModularData.twist k`: the ribbon twist `θ`.
* `TauCeti.QuantumGroupModularData.inverseTwist k`: the inverse twist `θ⁻¹`.

## Main statements

* `TauCeti.QuantumGroupModularData.normalizedS_apply_eq_sineVector`: the entries of `normalizedS k`
  are the entries of the discrete sine vectors `TauCeti.sineVector (k + 1)`, times `√(2 / ℓ)`.
* `TauCeti.QuantumGroupModularData.isSymm_normalizedS`: `normalizedS k` is symmetric.
* `TauCeti.QuantumGroupModularData.normalizedS_square`: `S * S = 1`. All labels are self-dual,
  so the charge conjugation matrix is the identity. The proof reduces the statement to the
  orthogonality of the sine vectors, `TauCeti.sineVector_dotProduct`.
* `TauCeti.QuantumGroupModularData.normalizedS_im`: the entries of `normalizedS k` are real.
* `TauCeti.QuantumGroupModularData.normalizedS_zero_re_pos`,
  `TauCeti.QuantumGroupModularData.normalizedS_zero_ne_zero`: the entries of the unit row have
  positive real part, so in particular they are nonzero.
* `TauCeti.QuantumGroupModularData.twist_pow_eq_one`,
  `TauCeti.QuantumGroupModularData.inverseTwist_order`: `θ a ^ (4 ℓ) = 1` and
  `(θ a)⁻¹ ^ (4 ℓ) = 1` for every label `a`, also for `k = 0`.

## References

* Stephen F. Sawin, *Quantum groups at roots of unity and modularity*,
  J. Knot Theory Ramifications 15 (2006), 1245-1277; arXiv:math/0308281v2.
-/

public section

noncomputable section

open Real

namespace TauCeti.QuantumGroupModularData

/-- The k+1 alcove labels of the type-A1 specialization. -/
abbrev Labels (k : ℕ) := Fin (k + 1)

/-- The fundamental sine angle pi/(k+2). -/
def angle (k : ℕ) : ℝ := Real.pi / ((k : ℝ) + 2)

/-- The normalized finite type-A1 sine matrix. -/
def normalizedS (k : ℕ) : Matrix (Labels k) (Labels k) ℂ :=
  fun a b => ((Real.sqrt (2 / ((k : ℝ) + 2)) *
    Real.sin (((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) * angle k)) : ℂ)

/-- The quantum ribbon twist in the selected positive phase. -/
def twist (k : ℕ) (a : Labels k) : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) * (a.val : ℂ) *
    ((a.val : ℂ) + 2) / (2 * ((k : ℂ) + 2)))

/-- The inverse twist, the diagonal of the `T`-matrix in the inverse-twist convention. -/
def inverseTwist (k : ℕ) (a : Labels k) : ℂ := (twist k a)⁻¹

/-- The angle `π / (k + 2)`. -/
theorem angle_def (k : ℕ) : angle k = π / ((k : ℝ) + 2) :=
  (rfl)

/-- The entries of the normalized sine matrix. -/
@[simp]
theorem normalizedS_apply (k : ℕ) (a b : Labels k) :
    normalizedS k a b = ((√(2 / ((k : ℝ) + 2)) *
      sin (((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) * angle k) : ℝ) : ℂ) :=
  (Complex.ofReal_mul _ _).symm

/-- The ribbon twist `exp (π i a (a + 2) / (2 (k + 2)))`. -/
theorem twist_def (k : ℕ) (a : Labels k) :
    twist k a = Complex.exp (Complex.I * (π : ℂ) * (a.val : ℂ) *
      ((a.val : ℂ) + 2) / (2 * ((k : ℂ) + 2))) :=
  (rfl)

/-- The inverse twist is the inverse of the ribbon twist. -/
theorem inverseTwist_def (k : ℕ) (a : Labels k) : inverseTwist k a = (twist k a)⁻¹ :=
  (rfl)

/-- The entries of `normalizedS k` are `√(2 / (k + 2))` times the entries of the discrete sine
vectors on `k + 1` interior points. -/
theorem normalizedS_apply_eq_sineVector (k : ℕ) (a b : Labels k) :
    normalizedS k a b = ((√(2 / ((k : ℝ) + 2)) * sineVector (k + 1) a b : ℝ) : ℂ) := by
  rw [normalizedS_apply, sineVector_apply, angle_def]
  congr 3
  push_cast
  ring

/-- The normalized sine matrix is symmetric. -/
theorem isSymm_normalizedS (k : ℕ) : (normalizedS k).IsSymm :=
  Matrix.IsSymm.ext fun a b ↦ by
    rw [normalizedS_apply, normalizedS_apply, mul_comm ((b.val : ℝ) + 1)]

/-- The normalized sine matrix squares to the identity: every type-A1 label is self-dual. -/
theorem normalizedS_square (k : ℕ) :
    normalizedS k * normalizedS k = 1 := by
  ext a c
  have hx : √(2 / ((k : ℝ) + 2)) * √(2 / ((k : ℝ) + 2)) = 2 / ((k : ℝ) + 2) :=
    mul_self_sqrt (by positivity)
  have h : (normalizedS k * normalizedS k) a c =
      ((2 / ((k : ℝ) + 2) * (sineVector (k + 1) a ⬝ᵥ sineVector (k + 1) c) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, dotProduct, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← (isSymm_normalizedS k).apply b c, normalizedS_apply_eq_sineVector,
      normalizedS_apply_eq_sineVector, ← Complex.ofReal_mul]
    congr 1
    linear_combination sineVector (k + 1) a b * sineVector (k + 1) c b * hx
  have hk : (2 : ℝ) / ((k : ℝ) + 2) * ((((k + 1 : ℕ) : ℝ) + 1) / 2) = 1 := by
    push_cast
    field_simp
    ring
  rw [h, sineVector_dotProduct, Matrix.one_apply]
  split_ifs
  · rw [hk, Complex.ofReal_one]
  · rw [mul_zero, Complex.ofReal_zero]

/-- The entries of the normalized sine matrix are real. -/
theorem normalizedS_im (k : ℕ) (a b : Labels k) : (normalizedS k a b).im = 0 := by
  rw [normalizedS_apply, Complex.ofReal_im]

/-- The entries of the unit row of the normalized sine matrix have positive real part. -/
theorem normalizedS_zero_re_pos (k : ℕ) (b : Labels k) : 0 < (normalizedS k 0 b).re := by
  have hb := pi_mul_succ_div_succ_mem_Ioo b
  have he : ((b.val : ℝ) + 1) * angle k = π * ((b.val : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 1) := by
    rw [angle_def]
    push_cast
    ring
  rw [normalizedS_apply, Complex.ofReal_re, Fin.val_zero, Nat.cast_zero, zero_add, one_mul, he]
  exact mul_pos (sqrt_pos.2 (by positivity)) (sin_pos_of_pos_of_lt_pi hb.1 hb.2)

/-- The unit row of the normalized sine matrix has no zero entry. -/
theorem normalizedS_zero_ne_zero (k : ℕ) (b : Labels k) : normalizedS k 0 b ≠ 0 :=
  fun h ↦ (normalizedS_zero_re_pos k b).ne' (by rw [h, Complex.zero_re])

/-- The `4 (k + 2)`-th power of every ribbon twist of type A1 at level `k` is `1`. -/
theorem twist_pow_eq_one (k : ℕ) (a : Labels k) : twist k a ^ (4 * (k + 2)) = 1 := by
  have hk : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  have h : ((4 * (k + 2) : ℕ) : ℂ) * (Complex.I * (π : ℂ) * (a.val : ℂ) *
      ((a.val : ℂ) + 2) / (2 * ((k : ℂ) + 2))) = ((a.val * (a.val + 2) : ℕ) : ℂ) *
        (2 * π * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [twist_def, ← Complex.exp_natCast_mul, h, Complex.exp_nat_mul_two_pi_mul_I]

/-- A sufficient finite order for every inverse-twist entry, including k = 0. -/
theorem inverseTwist_order (k : ℕ) (a : Labels k) :
    inverseTwist k a ^ (4 * (k + 2)) = 1 := by
  rw [inverseTwist_def, inv_pow, twist_pow_eq_one, inv_one]

end TauCeti.QuantumGroupModularData
