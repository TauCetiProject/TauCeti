/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Matrix.TridiagonalToeplitz
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.SineProgressionSum
public import TauCeti.QuantumGroups.QuantumInteger.Complex
public import TauCeti.QuantumGroups.QuantumInteger.Real
public import TauCeti.RepresentationTheory.ModularData.Verlinde
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The finite modular data of type `A₁` at level `k`

At level `k` put `ℓ = k + 2`. The `k + 1` labels `a = 0, ..., k` carry the normalized sine matrix
`S a b = √(2 / ℓ) sin ((a + 1) (b + 1) π / ℓ)` and the ribbon twist
`θ a = exp (π i a (a + 2) / (2 ℓ))`. The `T`-matrix of the inverse-twist convention has the
diagonal entries `θ a⁻¹`.

The unnormalized data are the quantum dimensions `d a = sin ((a + 1) π / ℓ) / sin (π / ℓ)` and the
`S`-matrix `S a b = sin ((a + 1) (b + 1) π / ℓ) / sin (π / ℓ)` with `S 0 0 = 1`, whose unit row is
`d`. With the total dimension `Δ = √(ℓ / 2) / sin (π / ℓ)`, the positive square root of
`∑ a, d a ^ 2`, the normalized matrix is `S / Δ`. At `q = exp (π i / ℓ)` the entries are the quantum
integers `d a = [a + 1]_q` and `S a b = [(a + 1) (b + 1)]_q`, the ratios of the rank-one Weyl
alternating sums `q ^ n - q ^ (-n)`, and `θ a = s ^ (a (a + 2))` for `s = exp (π i / (2 ℓ))`, so
`q = s ^ 2`.

## Main definitions

* `TauCeti.QuantumGroupModularData.Labels k`: the labels `Fin (k + 1)`.
* `TauCeti.QuantumGroupModularData.angle k`: the angle `π / (k + 2)`.
* `TauCeti.QuantumGroupModularData.normalizedS k`: the normalized sine matrix.
* `TauCeti.QuantumGroupModularData.twist k`: the ribbon twist `θ`.
* `TauCeti.QuantumGroupModularData.inverseTwist k`: the inverse twist `θ⁻¹`.
* `TauCeti.QuantumGroupModularData.dimension k a`: the quantum dimension `d a`.
* `TauCeti.QuantumGroupModularData.unnormalizedS k`: the unnormalized `S`-matrix.
* `TauCeti.QuantumGroupModularData.totalDimension k`: the total dimension `Δ`.
* `TauCeti.QuantumGroupModularData.FusionAllowed k a b c`: the truncated Clebsch–Gordan condition
  `|a - b| ≤ c ≤ min (a + b) (2 k - a - b)` with `a + b + c` even.
* `TauCeti.QuantumGroupModularData.fusionCoefficient k a b c`: the fusion multiplicity `N a b c`,
  which is `1` under `FusionAllowed k a b c` and `0` otherwise.

## Main statements

* `TauCeti.QuantumGroupModularData.normalizedS_apply_eq_sineVector`: the entries of `normalizedS k`
  are the entries of the discrete sine vectors `TauCeti.sineVector (k + 1)`, times `√(2 / ℓ)`.
* `TauCeti.QuantumGroupModularData.isSymm_normalizedS`: `normalizedS k` is symmetric.
* `TauCeti.QuantumGroupModularData.normalizedS_square`: `S * S = 1`. Equivalently, the discrete
  sine vectors are orthogonal with squared norm `(k + 2) / 2`.
* `TauCeti.QuantumGroupModularData.normalizedS_im`: the entries of `normalizedS k` are real.
* `TauCeti.QuantumGroupModularData.conjTranspose_normalizedS`,
  `TauCeti.QuantumGroupModularData.normalizedS_mul_conjTranspose`: `Sᴴ = S` and `S * Sᴴ = 1 • 1`,
  the row-orthogonality hypothesis of the `Matrix.verlinde` API.
* `TauCeti.QuantumGroupModularData.normalizedS_dotProduct_self_star`: every row of
  `normalizedS k` has norm `1`.
* `TauCeti.QuantumGroupModularData.normalizedS_zero_re_pos`,
  `TauCeti.QuantumGroupModularData.normalizedS_zero_ne_zero`: the entries of the unit row have
  positive real part, so in particular they are nonzero.
* `TauCeti.QuantumGroupModularData.twist_pow_eq_one`,
  `TauCeti.QuantumGroupModularData.inverseTwist_order`: `θ a ^ (4 ℓ) = 1` and
  `(θ a)⁻¹ ^ (4 ℓ) = 1` for every label `a`, also for `k = 0`.
* `TauCeti.QuantumGroupModularData.sum_fusionCoefficient_smul`: the labels `c` with `N a b c = 1`
  are exactly `|a - b|, |a - b| + 2, ..., min (a + b) (2 k - a - b)`.
* `TauCeti.QuantumGroupModularData.sin_mul_sin_eq_sin_mul_sum_fusionCoefficient`: the truncated
  Clebsch–Gordan rule for the functions `sin ((a + 1) x) / sin x` at every `x` with
  `sin (ℓ x) = 0`.
* `TauCeti.QuantumGroupModularData.normalizedS_apply_mul_normalizedS_apply`: the columns of
  `normalizedS k` diagonalize the fusion rule, `S a z * S b z = S 0 z * ∑ c, N a b c * S c z`.
* `TauCeti.QuantumGroupModularData.sum_normalizedS_mul_div_eq_fusionCoefficient`: the Verlinde
  formula `∑ z, S a z * S b z * S c z / S 0 z = N a b c`.
* `TauCeti.QuantumGroupModularData.verlinde_normalizedS`: the same statement for the raw Verlinde
  coefficients `Matrix.verlinde` of `normalizedS k` with unit label `0`.
* `TauCeti.QuantumGroupModularData.dimension_pos`, `TauCeti.QuantumGroupModularData.dimension_rev`:
  the quantum dimensions are positive and invariant under `a ↦ k - a`.
* `TauCeti.QuantumGroupModularData.unnormalizedS_zero_apply`: the unit row of `unnormalizedS k` is
  the quantum dimensions.
* `TauCeti.QuantumGroupModularData.unnormalizedS_rev_apply`: `S (k - a) b = (-1) ^ b * S a b`.
* `TauCeti.QuantumGroupModularData.normalizedS_eq_inv_smul_unnormalizedS`:
  `normalizedS k = Δ⁻¹ • S`.
* `TauCeti.QuantumGroupModularData.unnormalizedS_mul_self`: `S * S = Δ² • 1`.
* `TauCeti.QuantumGroupModularData.conjTranspose_unnormalizedS`,
  `TauCeti.QuantumGroupModularData.unnormalizedS_mul_conjTranspose`,
  `TauCeti.QuantumGroupModularData.unnormalizedS_zero_ne_zero`: `Sᴴ = S`, `S * Sᴴ = Δ² • 1` and
  the entries of the unit row are nonzero, as the `Matrix.verlinde` API requires.
* `TauCeti.QuantumGroupModularData.totalDimension_sq`: `Δ² = ∑ a, d a ^ 2`.
* `TauCeti.QuantumGroupModularData.dimension_mul_dimension`: `d a * d b = ∑ c, N a b c * d c`.
* `sum_unnormalizedS_mul_div_eq_totalDimension_sq_mul_fusionCoefficient`, in the namespace
  `TauCeti.QuantumGroupModularData`: the Verlinde formula
  `∑ z, S a z * S b z * S c z / S 0 z = Δ² * N a b c`.
* `TauCeti.QuantumGroupModularData.verlinde_unnormalizedS`: the raw Verlinde coefficients of
  `unnormalizedS k` are the fusion multiplicities.
* `TauCeti.QuantumGroupModularData.dimension_eq_quantumInteger`,
  `TauCeti.QuantumGroupModularData.dimension_eq_qInt`,
  `TauCeti.QuantumGroupModularData.unnormalizedS_apply_eq_quantumInteger`,
  `TauCeti.QuantumGroupModularData.twist_eq_pow`: `d a = [a + 1]_q`, also at the loop parameter
  `q + q⁻¹ = 2 cos (π / ℓ)`, `S a b = [(a + 1) (b + 1)]_q` and `θ a = s ^ (a (a + 2))`.

## Implementation notes

The fusion rule rests on the identity
`sin x * ∑ j < n, sin ((d + 2 j + 1) x) = sin (n x) * sin ((n + d) x)`
(`Real.sin_mul_sum_sin_add_two_mul`):
for `a + b ≤ k` the progression is the untruncated Clebsch–Gordan range, and otherwise its end
points are the reflections `ℓ - (a + 1)` and `ℓ - (b + 1)`, at which `sin (ℓ x) = 0` changes the
sines only by the sign `-cos (ℓ x) = ±1`. Orthogonality of the sine vectors then gives the
Verlinde formula.

## References

* Stephen F. Sawin, *Quantum groups at roots of unity and modularity*,
  J. Knot Theory Ramifications 15 (2006), 1245-1277; arXiv:math/0308281v2.
* Erik Verlinde, *Fusion rules and modular transformations in 2D conformal field theory*,
  Nuclear Phys. B 300 (1988), 360-376.
-/

public section

noncomputable section

open Real

open scoped Matrix

namespace TauCeti.QuantumGroupModularData

/-- The k+1 alcove labels of the type-A1 specialization. -/
abbrev Labels (k : ℕ) := Fin (k + 1)

/-- The fundamental sine angle pi/(k+2). -/
def angle (k : ℕ) : ℝ := Real.pi / ((k : ℝ) + 2)

/-- The normalized finite type-A1 sine matrix. -/
def normalizedS (k : ℕ) : Matrix (Labels k) (Labels k) ℂ :=
  fun a b => ((Real.sqrt (2 / ((k : ℝ) + 2)) *
    Real.sin (((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) * angle k)) : ℂ)

/-- The ribbon twist `θ a = exp (π i a (a + 2) / (2 (k + 2)))` of the label `a`. -/
def twist (k : ℕ) (a : Labels k) : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) * (a.val : ℂ) *
    ((a.val : ℂ) + 2) / (2 * ((k : ℂ) + 2)))

/-- The inverse twist, the diagonal of the `T`-matrix in the inverse-twist convention. -/
def inverseTwist (k : ℕ) (a : Labels k) : ℂ := (twist k a)⁻¹

/-- The angle `π / (k + 2)`. -/
theorem angle_def (k : ℕ) : angle k = π / ((k : ℝ) + 2) :=
  (rfl)

/-- The angle `π / (k + 2)` is positive. -/
theorem angle_pos (k : ℕ) : 0 < angle k := by
  rw [angle_def]
  positivity

/-- `(k + 2) * (π / (k + 2)) = π`. -/
theorem add_two_mul_angle (k : ℕ) : ((k : ℝ) + 2) * angle k = π := by
  rw [angle_def]
  field_simp

/-- The sine of the angle `π / (k + 2)` is positive. -/
theorem sin_angle_pos (k : ℕ) : 0 < sin (angle k) := by
  rw [angle_def]
  exact sin_pi_div_pos (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])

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

/-- The normalized sine matrix is an involution, `S * S = 1`. -/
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

/-- The entries of the normalized sine matrix are self-conjugate. -/
theorem star_normalizedS_apply (k : ℕ) (a b : Labels k) :
    star (normalizedS k a b) = normalizedS k a b :=
  Complex.conj_eq_iff_im.2 (normalizedS_im k a b)

/-- The normalized sine matrix is self-adjoint, `(normalizedS k)ᴴ = normalizedS k`. -/
@[simp]
theorem conjTranspose_normalizedS (k : ℕ) : (normalizedS k)ᴴ = normalizedS k :=
  Matrix.ext fun a b ↦ by
    rw [Matrix.conjTranspose_apply, star_normalizedS_apply, (isSymm_normalizedS k).apply a b]

/-- The normalized sine matrix is unitary, `S * Sᴴ = 1`. The right-hand side is written `1 • 1`, the
form of the row-orthogonality hypothesis `S * Sᴴ = c • 1` of the `Matrix.verlinde` API. -/
theorem normalizedS_mul_conjTranspose (k : ℕ) :
    normalizedS k * (normalizedS k)ᴴ = (1 : ℂ) • 1 := by
  rw [conjTranspose_normalizedS, normalizedS_square, one_smul]

/-- Every row of the normalized sine matrix has norm `1`,
`normalizedS k a ⬝ᵥ star (normalizedS k a) = 1`. -/
theorem normalizedS_dotProduct_self_star (k : ℕ) (a : Labels k) :
    normalizedS k a ⬝ᵥ star (normalizedS k a) = 1 :=
  Matrix.dotProduct_self_star_eq_of_mul_conjTranspose_eq_smul_one
    (normalizedS_mul_conjTranspose k) a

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

/-! ### The truncated Clebsch–Gordan rule -/

/-- The truncated Clebsch–Gordan condition on the labels `a`, `b`, `c` at level `k`:
`|a - b| ≤ c ≤ min (a + b) (2 k - a - b)` and `a + b + c` is even. -/
def FusionAllowed (k : ℕ) (a b c : Labels k) : Prop :=
  Nat.dist a.val b.val ≤ c.val ∧ c.val ≤ min (a.val + b.val) (2 * k - a.val - b.val) ∧
    Even (a.val + b.val + c.val)

/-- Unfolding lemma for `FusionAllowed`. -/
theorem fusionAllowed_iff (k : ℕ) (a b c : Labels k) :
    FusionAllowed k a b c ↔ Nat.dist a.val b.val ≤ c.val ∧
      c.val ≤ min (a.val + b.val) (2 * k - a.val - b.val) ∧ Even (a.val + b.val + c.val) :=
  Iff.rfl

instance (k : ℕ) (a b c : Labels k) : Decidable (FusionAllowed k a b c) :=
  decidable_of_iff' _ (fusionAllowed_iff k a b c)

/-- The truncated Clebsch–Gordan condition is symmetric in its first two labels. -/
theorem fusionAllowed_comm (k : ℕ) (a b c : Labels k) :
    FusionAllowed k a b c ↔ FusionAllowed k b a c := by
  rw [fusionAllowed_iff, fusionAllowed_iff, Nat.dist_comm, add_comm b.val a.val,
    Nat.sub_right_comm]

/-- The fusion multiplicity `N a b c` of type A1 at level `k`: `1` if `a`, `b`, `c` satisfy the
truncated Clebsch–Gordan condition `FusionAllowed k a b c`, and `0` otherwise. -/
def fusionCoefficient (k : ℕ) (a b c : Labels k) : ℕ :=
  if FusionAllowed k a b c then 1 else 0

/-- Unfolding lemma for `fusionCoefficient`. -/
theorem fusionCoefficient_def (k : ℕ) (a b c : Labels k) :
    fusionCoefficient k a b c = if FusionAllowed k a b c then 1 else 0 :=
  (rfl)

/-- The fusion multiplicity `N a b c` is `1` exactly when `FusionAllowed k a b c` holds. -/
@[simp]
theorem fusionCoefficient_eq_one_iff {k : ℕ} {a b c : Labels k} :
    fusionCoefficient k a b c = 1 ↔ FusionAllowed k a b c := by
  rw [fusionCoefficient_def]
  split_ifs with h <;> simp [h]

/-- The fusion multiplicity `N a b c` is `0` exactly when `FusionAllowed k a b c` fails. -/
@[simp]
theorem fusionCoefficient_eq_zero_iff {k : ℕ} {a b c : Labels k} :
    fusionCoefficient k a b c = 0 ↔ ¬FusionAllowed k a b c := by
  rw [fusionCoefficient_def]
  split_ifs with h <;> simp [h]

/-- The type-A1 fusion rule is multiplicity free, `N a b c ≤ 1`. -/
theorem fusionCoefficient_le_one (k : ℕ) (a b c : Labels k) : fusionCoefficient k a b c ≤ 1 := by
  rw [fusionCoefficient_def]
  split_ifs <;> simp

/-- The fusion multiplicities are symmetric in the first two labels, `N a b c = N b a c`. -/
theorem fusionCoefficient_comm (k : ℕ) (a b c : Labels k) :
    fusionCoefficient k a b c = fusionCoefficient k b a c := by
  simp only [fusionCoefficient_def, fusionAllowed_comm k a b c]

/-- The labels `c` with `N a b c = 1` are `|a - b|, |a - b| + 2, ..., min (a + b) (2 k - a - b)`,
an arithmetic progression of `min (min a b) (k - max a b) + 1` terms: summing `N a b c • f c` over
all labels is summing `f` over this progression. -/
theorem sum_fusionCoefficient_smul {M : Type*} [AddCommMonoid M] (k : ℕ) (a b : Labels k)
    (f : ℕ → M) :
    ∑ c : Labels k, fusionCoefficient k a b c • f c.val =
      ∑ j ∈ Finset.range (min (min a.val b.val) (k - max a.val b.val) + 1),
        f (Nat.dist a.val b.val + 2 * j) := by
  classical
  let P : ℕ → Prop := fun c ↦ Nat.dist a.val b.val ≤ c ∧
    c ≤ min (a.val + b.val) (2 * k - a.val - b.val) ∧ Even (a.val + b.val + c)
  have h (c : Labels k) : fusionCoefficient k a b c • f c.val = if P c.val then f c.val else 0 := by
    -- `P c.val` is the right-hand side of `fusionAllowed_iff`.
    have hc : FusionAllowed k a b c ↔ P c.val := fusionAllowed_iff k a b c
    by_cases h' : P c.val
    · simp [fusionCoefficient_eq_one_iff.2 (hc.2 h'), h']
    · simp [fusionCoefficient_eq_zero_iff.2 (mt hc.1 h'), h']
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ if P c then f c else 0), ← Finset.sum_filter]
  have ha := a.isLt
  have hb := b.isLt
  symm
  refine Finset.sum_nbij' (fun j ↦ Nat.dist a.val b.val + 2 * j)
    (fun c ↦ (c - Nat.dist a.val b.val) / 2) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl <;>
    simp only [Finset.mem_range, Finset.mem_filter, P, Nat.even_iff, Nat.dist] <;> omega

/-- The truncated Clebsch–Gordan rule for `U a (x) = sin ((a + 1) x) / sin x`: at every `x` with
`sin ((k + 2) x) = 0`, `U a (x) * U b (x) = ∑ c, N a b c * U c (x)`, stated without division. -/
theorem sin_mul_sin_eq_sin_mul_sum_fusionCoefficient {k : ℕ} {x : ℝ}
    (hx : sin (((k : ℝ) + 2) * x) = 0) (a b : Labels k) :
    sin (((a.val : ℝ) + 1) * x) * sin (((b.val : ℝ) + 1) * x) =
      sin x * ∑ c : Labels k, (fusionCoefficient k a b c : ℝ) * sin (((c.val : ℝ) + 1) * x) := by
  have hsum := sum_fusionCoefficient_smul k a b fun c ↦ sin (((c : ℝ) + 1) * x)
  simp only [nsmul_eq_mul] at hsum
  rw [hsum, sin_mul_sum_sin_add_two_mul]
  -- Away from the untruncated range, the end points are reflected by `m ↦ k + 2 - m`.
  have hcos : cos (((k : ℝ) + 2) * x) ^ 2 = 1 := by
    nlinarith [sin_sq_add_cos_sq (((k : ℝ) + 2) * x)]
  have hrefl (m : ℕ) (hm : m ≤ k + 2) : sin (((k + 2 - m : ℕ) : ℝ) * x) =
      -cos (((k : ℝ) + 2) * x) * sin ((m : ℝ) * x) := by
    rw [Nat.cast_sub hm, sub_mul, sin_sub]
    push_cast
    rw [hx]
    ring
  have ha := a.isLt
  have hb := b.isLt
  set n := min (min a.val b.val) (k - max a.val b.val)
  have hcases : (n + 1 = a.val + 1 ∧ n + 1 + Nat.dist a.val b.val = b.val + 1) ∨
      (n + 1 = b.val + 1 ∧ n + 1 + Nat.dist a.val b.val = a.val + 1) ∨
      (n + 1 = k + 2 - (b.val + 1) ∧ n + 1 + Nat.dist a.val b.val = k + 2 - (a.val + 1)) ∨
      (n + 1 = k + 2 - (a.val + 1) ∧ n + 1 + Nat.dist a.val b.val = k + 2 - (b.val + 1)) := by
    simp only [n, Nat.dist]
    omega
  have hA : (((a.val + 1 : ℕ) : ℝ)) = (a.val : ℝ) + 1 := by push_cast; ring
  have hB : (((b.val + 1 : ℕ) : ℝ)) = (b.val : ℝ) + 1 := by push_cast; ring
  rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₂, h₁]
  · rw [hA, hB]
  · rw [hA, hB, mul_comm]
  -- In both truncated cases the end points are the reflections of `a + 1` and `b + 1`.
  all_goals
    rw [hrefl _ (by omega), hrefl _ (by omega), hA, hB]
    linear_combination (-sin (((a.val : ℝ) + 1) * x) * sin (((b.val : ℝ) + 1) * x)) * hcos

/-- The columns of the normalized sine matrix diagonalize the type-A1 fusion rule:
`S a z * S b z = S 0 z * ∑ c, N a b c * S c z`. -/
theorem normalizedS_apply_mul_normalizedS_apply (k : ℕ) (a b z : Labels k) :
    normalizedS k a z * normalizedS k b z =
      normalizedS k 0 z * ∑ c, (fusionCoefficient k a b c : ℂ) * normalizedS k c z := by
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, ((z.val : ℝ) + 1) * angle k = x := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, √(2 / ((k : ℝ) + 2)) = r := ⟨_, rfl⟩
  have hx : sin (((k : ℝ) + 2) * x) = 0 := by
    have hk : (k : ℝ) + 2 ≠ 0 := by positivity
    have hz : ((k : ℝ) + 2) * (((z.val : ℝ) + 1) * angle k) = ((z.val + 1 : ℕ) : ℝ) * π := by
      rw [angle_def]
      push_cast
      field_simp
    rw [← hxdef, hz]
    exact sin_nat_mul_pi _
  have e (c : Labels k) :
      ((c.val : ℝ) + 1) * ((z.val : ℝ) + 1) * angle k = ((c.val : ℝ) + 1) * x := by
    rw [mul_assoc, hxdef]
  have h := sin_mul_sin_eq_sin_mul_sum_fusionCoefficient hx a b
  have key : r * sin (((a.val : ℝ) + 1) * x) * (r * sin (((b.val : ℝ) + 1) * x)) =
      r * sin x * ∑ c : Labels k,
        (fusionCoefficient k a b c : ℝ) * (r * sin (((c.val : ℝ) + 1) * x)) := by
    simp_rw [mul_left_comm _ r, ← Finset.mul_sum]
    linear_combination r ^ 2 * h
  simp only [normalizedS_apply, e, hr, Fin.val_zero, Nat.cast_zero, zero_add, one_mul, hxdef]
  exact_mod_cast key

/-- The Verlinde formula for type A1 at level `k`: the normalized sine matrix recovers the truncated
Clebsch–Gordan multiplicities, `∑ z, S a z * S b z * S c z / S 0 z = N a b c`. -/
theorem sum_normalizedS_mul_div_eq_fusionCoefficient (k : ℕ) (a b c : Labels k) :
    ∑ z, normalizedS k a z * normalizedS k b z * normalizedS k c z / normalizedS k 0 z =
      fusionCoefficient k a b c := by
  have h (z : Labels k) : normalizedS k a z * normalizedS k b z * normalizedS k c z /
      normalizedS k 0 z =
        ∑ c', (fusionCoefficient k a b c' : ℂ) * (normalizedS k c' z * normalizedS k z c) := by
    rw [normalizedS_apply_mul_normalizedS_apply, (isSymm_normalizedS k).apply z c]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ (normalizedS_zero_ne_zero k z)
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, normalizedS_square, Matrix.one_apply]
  simp

/-- The raw Verlinde coefficients of the normalized sine matrix, with unit label `0`, are the
type-A1 fusion multiplicities. -/
theorem verlinde_normalizedS (k : ℕ) (a b c : Labels k) :
    (normalizedS k).verlinde 0 a b c = fusionCoefficient k a b c := by
  rw [Matrix.verlinde_def, normalizedS_dotProduct_self_star, inv_one, one_mul,
    ← sum_normalizedS_mul_div_eq_fusionCoefficient]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_normalizedS_apply, (isSymm_normalizedS k).apply a l, (isSymm_normalizedS k).apply b l,
    (isSymm_normalizedS k).apply c l]


/-! ### The unnormalized modular data -/

/-- The quantum dimension `d a = sin ((a + 1) π / (k + 2)) / sin (π / (k + 2))` of the label `a`. -/
def dimension (k : ℕ) (a : Labels k) : ℝ :=
  sin (((a.val : ℝ) + 1) * angle k) / sin (angle k)

/-- The unnormalized `S`-matrix `S a b = sin ((a + 1) (b + 1) π / (k + 2)) / sin (π / (k + 2))`,
normalized by `S 0 0 = 1`. Its unit row is the quantum dimensions. -/
def unnormalizedS (k : ℕ) : Matrix (Labels k) (Labels k) ℂ :=
  fun a b => ((sin (((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) * angle k) / sin (angle k) : ℝ) : ℂ)

/-- The total quantum dimension `Δ = √((k + 2) / 2) / sin (π / (k + 2))`, the positive square root
of `∑ a, d a ^ 2` (`TauCeti.QuantumGroupModularData.totalDimension_sq`). -/
def totalDimension (k : ℕ) : ℝ :=
  √(((k : ℝ) + 2) / 2) / sin (angle k)

/-- The quantum dimension `sin ((a + 1) π / (k + 2)) / sin (π / (k + 2))`. -/
theorem dimension_def (k : ℕ) (a : Labels k) :
    dimension k a = sin (((a.val : ℝ) + 1) * angle k) / sin (angle k) :=
  (rfl)

/-- The entries of the unnormalized `S`-matrix. -/
@[simp]
theorem unnormalizedS_apply (k : ℕ) (a b : Labels k) :
    unnormalizedS k a b =
      ((sin (((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) * angle k) / sin (angle k) : ℝ) : ℂ) :=
  (rfl)

/-- The total quantum dimension `√((k + 2) / 2) / sin (π / (k + 2))`. -/
theorem totalDimension_def (k : ℕ) :
    totalDimension k = √(((k : ℝ) + 2) / 2) / sin (angle k) :=
  (rfl)

/-- The unit has quantum dimension `1`. -/
@[simp]
theorem dimension_zero (k : ℕ) : dimension k 0 = 1 := by
  rw [dimension_def, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
    div_self (sin_angle_pos k).ne']

/-- The total quantum dimension is positive. -/
theorem totalDimension_pos (k : ℕ) : 0 < totalDimension k :=
  div_pos (sqrt_pos.2 (by positivity)) (sin_angle_pos k)

/-- The unit row of the unnormalized `S`-matrix is the quantum dimensions. -/
theorem unnormalizedS_zero_apply (k : ℕ) (b : Labels k) :
    unnormalizedS k 0 b = dimension k b := by
  rw [unnormalizedS_apply, dimension_def, Fin.val_zero, Nat.cast_zero, zero_add, one_mul]

/-- The unnormalized `S`-matrix is symmetric. -/
theorem isSymm_unnormalizedS (k : ℕ) : (unnormalizedS k).IsSymm :=
  Matrix.IsSymm.ext fun a b ↦ by
    rw [unnormalizedS_apply, unnormalizedS_apply, mul_comm ((b.val : ℝ) + 1)]

/-- The unit column of the unnormalized `S`-matrix is the quantum dimensions. -/
theorem unnormalizedS_apply_zero (k : ℕ) (a : Labels k) :
    unnormalizedS k a 0 = dimension k a := by
  rw [← (isSymm_unnormalizedS k).apply a 0, unnormalizedS_zero_apply]

/-- The row of the reflected label `k - a` is the row of `a` twisted by the sign `(-1) ^ b`:
`S (k - a) b = (-1) ^ b * S a b`. -/
theorem unnormalizedS_rev_apply (k : ℕ) (a b : Labels k) :
    unnormalizedS k a.rev b = (-1) ^ b.val * unnormalizedS k a b := by
  have h : (a.rev.val : ℝ) + a.val = k := by
    have : a.rev.val + a.val = k := by rw [Fin.val_rev]; omega
    exact_mod_cast this
  have he : ((a.rev.val : ℝ) + 1) * ((b.val : ℝ) + 1) * angle k =
      ((b.val + 1 : ℕ) : ℝ) * π - ((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) * angle k := by
    push_cast
    linear_combination ((b.val : ℝ) + 1) * angle k * h + ((b.val : ℝ) + 1) * add_two_mul_angle k
  rw [unnormalizedS_apply, unnormalizedS_apply, he, sin_nat_mul_pi_sub, pow_succ]
  push_cast
  ring

/-- The quantum dimensions are invariant under the reflection `a ↦ k - a` of the labels. -/
@[simp]
theorem dimension_rev (k : ℕ) (a : Labels k) : dimension k a.rev = dimension k a := by
  have h := unnormalizedS_rev_apply k a 0
  rw [unnormalizedS_apply_zero, unnormalizedS_apply_zero, Fin.val_zero, pow_zero, one_mul] at h
  exact_mod_cast h

/-- The label `k` has quantum dimension `1`. -/
@[simp]
theorem dimension_last (k : ℕ) : dimension k (Fin.last k) = 1 := by
  rw [← Fin.rev_zero, dimension_rev, dimension_zero]

/-- **The normalized sine matrix is the unnormalized one divided by the total dimension**,
`normalizedS k = Δ⁻¹ • unnormalizedS k`. -/
theorem normalizedS_eq_inv_smul_unnormalizedS (k : ℕ) :
    normalizedS k = ((totalDimension k : ℂ))⁻¹ • unnormalizedS k := by
  ext a b
  have hs := (sin_angle_pos k).ne'
  have hr : √(2 / ((k : ℝ) + 2)) = (√(((k : ℝ) + 2) / 2))⁻¹ := by rw [← sqrt_inv, inv_div]
  have hq : √(((k : ℝ) + 2) / 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [normalizedS_apply, Matrix.smul_apply, unnormalizedS_apply, smul_eq_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, totalDimension_def, hr]
  congr 1
  field_simp

/-- The unnormalized `S`-matrix is the total dimension times the normalized sine matrix,
`unnormalizedS k = Δ • normalizedS k`. -/
theorem unnormalizedS_eq_smul_normalizedS (k : ℕ) :
    unnormalizedS k = (totalDimension k : ℂ) • normalizedS k := by
  rw [normalizedS_eq_inv_smul_unnormalizedS, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (totalDimension_pos k).ne'), one_smul]

/-- The unit row of the unnormalized `S`-matrix has no zero entry. -/
theorem unnormalizedS_zero_ne_zero (k : ℕ) (b : Labels k) : unnormalizedS k 0 b ≠ 0 := by
  rw [unnormalizedS_eq_smul_normalizedS, Matrix.smul_apply, smul_eq_mul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (totalDimension_pos k).ne')
    (normalizedS_zero_ne_zero k b)

/-- The unnormalized `S`-matrix is self-adjoint, `(unnormalizedS k)ᴴ = unnormalizedS k`. -/
@[simp]
theorem conjTranspose_unnormalizedS (k : ℕ) : (unnormalizedS k)ᴴ = unnormalizedS k := by
  rw [unnormalizedS_eq_smul_normalizedS, Matrix.conjTranspose_smul, conjTranspose_normalizedS,
    Complex.star_def, Complex.conj_ofReal]

/-- `S * S = Δ² • 1` for the unnormalized `S`-matrix. -/
theorem unnormalizedS_mul_self (k : ℕ) :
    unnormalizedS k * unnormalizedS k = ((totalDimension k : ℂ) ^ 2) • 1 := by
  rw [unnormalizedS_eq_smul_normalizedS, Matrix.smul_mul, Matrix.mul_smul, normalizedS_square,
    smul_smul, sq]

/-- The rows of the unnormalized `S`-matrix are orthogonal of squared length `Δ²`,
`S * Sᴴ = Δ² • 1`: the row-orthogonality hypothesis `S * Sᴴ = c • 1` of the `Matrix.verlinde`
API. -/
theorem unnormalizedS_mul_conjTranspose (k : ℕ) :
    unnormalizedS k * (unnormalizedS k)ᴴ = ((totalDimension k : ℂ) ^ 2) • 1 := by
  rw [conjTranspose_unnormalizedS, unnormalizedS_mul_self]

/-- **The total dimension squares to the sum of the squared dimensions**, `Δ² = ∑ a, d a ^ 2`. -/
theorem totalDimension_sq (k : ℕ) : totalDimension k ^ 2 = ∑ a, dimension k a ^ 2 := by
  have h := congrFun (congrFun (unnormalizedS_mul_self k) 0) 0
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  simp_rw [unnormalizedS_zero_apply, unnormalizedS_apply_zero, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, ← Complex.ofReal_pow, Complex.ofReal_inj, ← sq] at h
  exact h.symm

/-- The columns of the unnormalized `S`-matrix diagonalize the type-A1 fusion rule:
`S a z * S b z = S 0 z * ∑ c, N a b c * S c z`. -/
theorem unnormalizedS_apply_mul_unnormalizedS_apply (k : ℕ) (a b z : Labels k) :
    unnormalizedS k a z * unnormalizedS k b z =
      unnormalizedS k 0 z * ∑ c, (fusionCoefficient k a b c : ℂ) * unnormalizedS k c z := by
  simp only [unnormalizedS_eq_smul_normalizedS, Matrix.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ (totalDimension k : ℂ), ← Finset.mul_sum]
  linear_combination (totalDimension k : ℂ) ^ 2 * normalizedS_apply_mul_normalizedS_apply k a b z

/-- **The quantum dimensions satisfy the fusion rule**, `d a * d b = ∑ c, N a b c * d c`. -/
theorem dimension_mul_dimension (k : ℕ) (a b : Labels k) :
    dimension k a * dimension k b = ∑ c, (fusionCoefficient k a b c : ℝ) * dimension k c := by
  have h := unnormalizedS_apply_mul_unnormalizedS_apply k a b 0
  simp only [unnormalizedS_apply_zero, dimension_zero, Complex.ofReal_one, one_mul] at h
  exact_mod_cast h

/-- The Verlinde formula for the unnormalized `S`-matrix:
`∑ z, S a z * S b z * S c z / S 0 z = Δ² * N a b c`. -/
theorem sum_unnormalizedS_mul_div_eq_totalDimension_sq_mul_fusionCoefficient (k : ℕ)
    (a b c : Labels k) :
    ∑ z, unnormalizedS k a z * unnormalizedS k b z * unnormalizedS k c z / unnormalizedS k 0 z =
      (totalDimension k : ℂ) ^ 2 * fusionCoefficient k a b c := by
  have hΔ : (totalDimension k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (totalDimension_pos k).ne'
  rw [← sum_normalizedS_mul_div_eq_fusionCoefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h0 := normalizedS_zero_ne_zero k z
  simp only [unnormalizedS_eq_smul_normalizedS, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- The raw Verlinde coefficients of the unnormalized `S`-matrix, with unit label `0`, are the
type-A1 fusion multiplicities. -/
theorem verlinde_unnormalizedS (k : ℕ) (a b c : Labels k) :
    (unnormalizedS k).verlinde 0 a b c = fusionCoefficient k a b c := by
  rw [unnormalizedS_eq_smul_normalizedS,
    Matrix.verlinde_smul (Complex.ofReal_ne_zero.2 (totalDimension_pos k).ne'),
    verlinde_normalizedS]

/-! ### Quantum integers and the phase `s` -/

/-- **The quantum dimensions are quantum integers**, `d a = [a + 1]_q` at
`q = exp (π i / (k + 2))`. -/
theorem dimension_eq_quantumInteger (k : ℕ) (a : Labels k) :
    (dimension k a : ℂ) = quantumInteger (Complex.exp (angle k * Complex.I)) (a.val + 1) := by
  rw [quantumInteger_exp_mul_I, dimension_def]
  norm_cast

/-- The quantum dimensions are the quantum integers `d a = [a + 1]` at the loop parameter
`δ = q + q⁻¹ = 2 cos (π / (k + 2))`. -/
theorem dimension_eq_qInt (k : ℕ) (a : Labels k) :
    dimension k a = qInt ℝ (2 * cos (angle k)) (a.val + 1) := by
  rw [qInt_two_mul_cos (sin_angle_pos k).ne', dimension_def, Nat.cast_add_one]

/-- Every quantum dimension of type A1 at level `k` is positive. -/
theorem dimension_pos (k : ℕ) (a : Labels k) : 0 < dimension k a := by
  have h := qInt_two_mul_cos_pi_div_pos (m := k + 2) (n := a.val + 1) a.val.succ_pos (by omega)
  rw [dimension_eq_qInt, angle_def]
  exact_mod_cast h

/-- **The unnormalized `S`-matrix entries are quantum integers**,
`S a b = [(a + 1) (b + 1)]_q = (q ^ n - q ^ (-n)) / (q - q⁻¹)` with `n = (a + 1) (b + 1)` and
`q = exp (π i / (k + 2))`. In rank one the Weyl alternating sum of the labels `a`, `b` is
`q ^ n - q ^ (-n)`, so this is the Weyl-sum ratio `B a b / B 0 0`. -/
theorem unnormalizedS_apply_eq_quantumInteger (k : ℕ) (a b : Labels k) :
    unnormalizedS k a b = quantumInteger (Complex.exp (angle k * Complex.I))
      ((a.val + 1) * (b.val + 1)) := by
  rw [quantumInteger_exp_mul_I, unnormalizedS_apply]
  norm_cast

/-- **The twist is a power of the phase `s = exp (π i / (2 (k + 2)))`**:
`θ a = s ^ (a (a + 2))`, where `q = s ^ 2`. -/
theorem twist_eq_pow (k : ℕ) (a : Labels k) :
    twist k a = Complex.exp (π * Complex.I / (2 * ((k : ℂ) + 2))) ^ (a.val * (a.val + 2)) := by
  rw [twist_def, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

end TauCeti.QuantumGroupModularData
