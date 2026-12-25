/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.RepresentationTheory.ModularData.Verlinde

/-!
# Raw numerical modular data

A *numerical input* of rank `r` is a raw `S`-matrix indexed by `Fin r`, a tuple of twists
`θ : Fin r → ℂ` and a duality permutation `i ↦ i*`, with the label `0` playing the role of the
unit. This is the unnormalized convention of Ng–Rowell–Wen: the dimensions are the unit row
`d i = S 0 i`, the squared global dimension is `D² = ∑ i, d i * conj (d i)`, the positive Gauss
sum is `p⁺ = ∑ i, d i ^ 2 * θ i`, and the charge conjugation matrix has entries
`C i j = 1` if `j* = i` and `0` otherwise. The Verlinde coefficients of an input are those of its
`S`-matrix with respect to the unit label, `a.S.verlinde 0`.

The predicate `CoreConditions N a` collects the matrix identities of Ng–Rowell–Wen,
Proposition II.1, that involve only these data: `S 0 0 = θ 0 = 1`, an involutive duality fixing
`0`, real nonzero dimensions, twists that are `N`-th roots of unity, a symmetric `S` with
`S * Sᴴ = D² • 1` and `S * S = D² • C`, and the projective modular relation
`(S T) ^ 3 = p⁺ • S ^ 2` for `T = diagonal θ`. The predicate `SourceBalancing a n` is the source's
balancing identity `S i j = ∑ k, n i j k * (θ i * θ j / θ k) * d k` for natural-number fusion
coefficients `n`, in which the twists enter inversely compared with the categorical convention.

## Main definitions

* `TauCeti.ModularData.NumericalInput`: a raw `S`-matrix, twists and duality of rank `r`.
* `TauCeti.ModularData.NumericalInput.dimensions`, `.dimensionSquared`, `.gaussPlus`,
  `.chargeMatrix`: the dimensions `d`, `D²`, `p⁺` and the charge conjugation matrix `C`.
* `TauCeti.ModularData.NumericalInput.CoreConditions`: the core numerical identities.
* `TauCeti.ModularData.NumericalInput.SourceBalancing`: the inverse-twist balancing identity.
* `TauCeti.ModularData.rankOneDatum`: the trivial rank-one input `S = T = (1)`, with projections
  `TauCeti.ModularData.rankOneDatum_S`, `_twists` and `_dual`.

## Main statements

* `TauCeti.ModularData.NumericalInput.CoreConditions.dimensionSquared_eq`: under the core
  conditions, `D² = ∑ i, d i ^ 2`, the square of the real dimensions.
* `TauCeti.ModularData.NumericalInput.CoreConditions.chargeMatrix_eq`: the identity
  `S * S = D² • C` determines the charge conjugation matrix.
* `TauCeti.ModularData.NumericalInput.CoreConditions.norm_twists`: for a positive exponent `N`,
  every twist has absolute value one.
* `TauCeti.ModularData.coreConditions_iff_eq_rankOneDatum`: in rank one the core conditions,
  for any exponent `N` (including `N = 0`), single out `rankOneDatum`.

## References

* S.-H. Ng, E. C. Rowell, X.-G. Wen, *Classification of modular data up to rank 12*,
  arXiv:2308.09670v2, Proposition II.1.
-/

public section

noncomputable section

open Matrix

open scoped ComplexOrder

namespace TauCeti.ModularData

/-- A raw numerical input of rank `r` in the Ng–Rowell–Wen convention: an `S`-matrix, twists
`θ i` and a duality permutation `i ↦ i*`, with the label `0` as the unit. -/
@[ext]
structure NumericalInput (r : ℕ) where
  /-- The raw (unnormalized) `S`-matrix. -/
  S : Matrix (Fin r) (Fin r) ℂ
  /-- The twists `θ i`, the diagonal entries of `T`. -/
  twists : Fin r → ℂ
  /-- The duality permutation `i ↦ i*`. -/
  dual : Equiv.Perm (Fin r)

namespace NumericalInput

variable {r : ℕ} (a : NumericalInput r)

/-- The charge conjugation matrix `C`, with `C i j = 1` if `j* = i` and `0` otherwise: the
transpose of the permutation matrix of the duality. -/
def chargeMatrix : Matrix (Fin r) (Fin r) ℂ := (a.dual.permMatrix ℂ)ᵀ

theorem chargeMatrix_apply (i j : Fin r) :
    a.chargeMatrix i j = if a.dual j = i then 1 else 0 := by
  simp [chargeMatrix, PEquiv.toMatrix_apply]

/-- The charge conjugation matrix is the identity matrix exactly when the duality is trivial. -/
@[simp]
theorem chargeMatrix_eq_one_iff : a.chargeMatrix = 1 ↔ a.dual = 1 := by
  refine ⟨fun h => Equiv.ext fun j => ?_, fun h => by simp [chargeMatrix, h]⟩
  have : a.chargeMatrix (a.dual j) j = (1 : Matrix (Fin r) (Fin r) ℂ) (a.dual j) j := by rw [h]
  rw [chargeMatrix_apply, Matrix.one_apply] at this
  simpa using this

/-- For an involutive duality the charge conjugation matrix squares to the identity. -/
theorem chargeMatrix_mul_self (h : Function.Involutive a.dual) :
    a.chargeMatrix * a.chargeMatrix = 1 := by
  have h1 : a.dual * a.dual = 1 := Equiv.ext h
  rw [chargeMatrix, transpose_permMatrix, inv_eq_of_mul_eq_one_right h1, ← permMatrix_mul, h1,
    permMatrix_one]

variable [NeZero r]

/-- The dimensions `d i = S 0 i`: the unit row of the raw `S`-matrix. -/
def dimensions : Fin r → ℂ := a.S 0

/-- Unfolding lemma for `TauCeti.ModularData.NumericalInput.dimensions`. -/
theorem dimensions_apply (i : Fin r) : a.dimensions i = a.S 0 i := (rfl)

/-- The squared global dimension `D² = ∑ i, d i * conj (d i)`. This is the normalizing constant
of the Verlinde coefficients `a.S.verlinde 0`. -/
def dimensionSquared : ℂ := a.dimensions ⬝ᵥ star a.dimensions

theorem dimensionSquared_eq_sum :
    a.dimensionSquared = ∑ i, a.dimensions i * star (a.dimensions i) :=
  (rfl)

/-- The positive Gauss sum `p⁺ = ∑ i, d i ^ 2 * θ i`. -/
def gaussPlus : ℂ := ∑ i, a.dimensions i ^ 2 * a.twists i

/-- The squared global dimension is a positive real number exactly when some dimension is
nonzero. -/
theorem dimensionSquared_pos_iff : 0 < a.dimensionSquared ↔ a.dimensions ≠ 0 :=
  dotProduct_self_star_pos_iff

theorem gaussPlus_eq_sum : a.gaussPlus = ∑ i, a.dimensions i ^ 2 * a.twists i := (rfl)

/-- The core numerical identities of Ng–Rowell–Wen, Proposition II.1, for an exponent `N`:
normalization of the unit, an involutive duality fixing the unit, real nonzero dimensions,
twists that are `N`-th roots of unity, a symmetric `S` with `S * Sᴴ = D² • 1` and
`S * S = D² • C`, and the projective relation `(S * T) ^ 3 = p⁺ • (S * S)` for `T = diagonal θ`.
These are necessary conditions on raw modular data; they do not include the arithmetic,
integrality or Galois conditions of the source. -/
structure CoreConditions (N : ℕ) (a : NumericalInput r) : Prop where
  /-- The unit entry of `S` is `1`. -/
  S_zero_zero : a.S 0 0 = 1
  /-- The twist of the unit is `1`. -/
  twists_zero : a.twists 0 = 1
  /-- The unit is self-dual. -/
  dual_zero : a.dual 0 = 0
  /-- Duality is an involution. -/
  involutive_dual : Function.Involutive a.dual
  /-- The dimensions are real. -/
  im_dimensions : ∀ i, (a.dimensions i).im = 0
  /-- The dimensions are nonzero. -/
  dimensions_ne_zero : ∀ i, a.dimensions i ≠ 0
  /-- The twists are `N`-th roots of unity. -/
  twists_pow : ∀ i, a.twists i ^ N = 1
  /-- `S` is symmetric. -/
  isSymm : a.S.IsSymm
  /-- The rows of `S` are orthogonal of squared length `D²`: `S * Sᴴ = D² • 1`. -/
  mul_conjTranspose : a.S * a.Sᴴ = a.dimensionSquared • 1
  /-- `S * S = D² • C`. -/
  mul_self : a.S * a.S = a.dimensionSquared • a.chargeMatrix
  /-- The projective modular relation `(S * T) ^ 3 = p⁺ • (S * S)` for `T = diagonal θ`. -/
  mul_diagonal_pow_three : (a.S * diagonal a.twists) ^ 3 = a.gaussPlus • (a.S * a.S)

/-- The balancing identity in the source's inverse-twist convention,
`S i j = ∑ k, n i j k * (θ i * θ j / θ k) * d k`, for natural-number fusion coefficients `n`. -/
def SourceBalancing (a : NumericalInput r) (n : Fin r → Fin r → Fin r → ℕ) : Prop :=
  ∀ i j, a.S i j = ∑ k, (n i j k : ℂ) * (a.twists i * a.twists j / a.twists k) * a.dimensions k

theorem sourceBalancing_iff (n : Fin r → Fin r → Fin r → ℕ) :
    a.SourceBalancing n ↔ ∀ i j,
      a.S i j = ∑ k, (n i j k : ℂ) * (a.twists i * a.twists j / a.twists k) * a.dimensions k :=
  .rfl

variable {a}

namespace CoreConditions

variable {N : ℕ} (ha : CoreConditions N a)
include ha

/-- Under the core conditions each dimension is the complex image of a real number. -/
theorem ofReal_re_dimensions (i : Fin r) : ((a.dimensions i).re : ℂ) = a.dimensions i :=
  Complex.ext rfl (ha.im_dimensions i).symm

/-- Under the core conditions the squared global dimension is the sum of the squares of the
(real) dimensions. -/
theorem dimensionSquared_eq : a.dimensionSquared = ∑ i, a.dimensions i ^ 2 := by
  rw [dimensionSquared_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ha.ofReal_re_dimensions i, Complex.star_def, Complex.conj_ofReal, sq]

/-- Under the core conditions the squared global dimension is a positive real number. -/
theorem dimensionSquared_pos : 0 < a.dimensionSquared :=
  (dimensionSquared_pos_iff a).2 fun h => one_ne_zero <| by
    rw [← ha.S_zero_zero, ← dimensions_apply, h, Pi.zero_apply]

/-- The identity `S * S = D² • C` determines the charge conjugation matrix: `C = D²⁻¹ • S * S`. -/
theorem chargeMatrix_eq : a.chargeMatrix = a.dimensionSquared⁻¹ • (a.S * a.S) := by
  rw [ha.mul_self, smul_smul, inv_mul_cancel₀ ha.dimensionSquared_pos.ne', one_smul]

/-- Under the core conditions with a positive exponent `N`, every twist has absolute value one. -/
theorem norm_twists (hN : N ≠ 0) (i : Fin r) : ‖a.twists i‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (ha.twists_pow i) hN

end CoreConditions

end NumericalInput

/-- The trivial rank-one numerical input, `S = T = C = (1)`. -/
def rankOneDatum : NumericalInput 1 where
  S := 1
  twists := 1
  dual := 1

@[simp]
theorem rankOneDatum_S : rankOneDatum.S = 1 := (rfl)

@[simp]
theorem rankOneDatum_twists : rankOneDatum.twists = 1 := (rfl)

@[simp]
theorem rankOneDatum_dual : rankOneDatum.dual = 1 := (rfl)

/-- **Rank one.** For every exponent `N`, including `N = 0`, the trivial input is the only rank-one
numerical input satisfying the core conditions for `N`. -/
theorem coreConditions_iff_eq_rankOneDatum (N : ℕ) (a : NumericalInput 1) :
    a.CoreConditions N ↔ a = rankOneDatum := by
  refine ⟨fun ha => ?_, ?_⟩
  · have hS : a.S = 1 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ha.S_zero_zero, one_apply_eq]
    have hθ : a.twists = 1 := funext fun i => by
      rw [Subsingleton.elim i 0, ha.twists_zero, Pi.one_apply]
    exact NumericalInput.ext hS hθ (Subsingleton.elim _ _)
  · rintro rfl
    have hD : rankOneDatum.dimensionSquared = 1 := by
      simp [NumericalInput.dimensionSquared_eq_sum, NumericalInput.dimensions_apply]
    have hp : rankOneDatum.gaussPlus = 1 := by
      simp [NumericalInput.gaussPlus_eq_sum, NumericalInput.dimensions_apply]
    have hC : rankOneDatum.chargeMatrix = 1 := by simp
    refine
      { S_zero_zero := by simp
        twists_zero := by simp
        dual_zero := by simp
        involutive_dual := fun _ => by simp
        im_dimensions := fun i => by simp [NumericalInput.dimensions_apply, Subsingleton.elim i 0]
        dimensions_ne_zero := fun i => by
          simp [NumericalInput.dimensions_apply, Subsingleton.elim i 0]
        twists_pow := fun _ => by simp
        isSymm := by simp [isSymm_one]
        mul_conjTranspose := by rw [hD]; simp
        mul_self := by rw [hD, hC]; simp
        mul_diagonal_pow_three := by rw [hp]; simp }

end TauCeti.ModularData
