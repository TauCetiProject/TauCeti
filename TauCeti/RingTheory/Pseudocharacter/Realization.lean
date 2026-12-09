/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RingTheory.Pseudocharacter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Matrix realizations of rank-two pseudocharacters

Let `τ : S → A` be a `2`-dimensional pseudocharacter on an algebra `S` over a commutative ring
`A`, and let `e ∈ S` be an idempotent with `τ e = 1`. For a pseudocharacter with an odd involution
`c` and `2` invertible, `e = (1 + c) / 2` is such an idempotent. Set

* `a(u) = τ(e u)` and `d(u) = τ((1 - e) u)`, the *trace coordinates*, and
* `x(y, z) = τ(e y (1 - e) z)`, the *off-diagonal pairing*.

The pairing has rank at most one: `x(y, z) x(y₀, z₀) = x(y, z₀) x(y₀, z)`. If some value
`x(y₀, z₀)` is a unit of `A`, then
`u ↦ !![a(u), x(u, z₀) / x(y₀, z₀); x(y₀, u), d(u)]` is an algebra map `S → M₂(A)` with trace `τ`
that sends `e` to `diag(1, 0)` (`TauCeti.IsPseudocharacter.matrixModel`). It is the only such
algebra map whose upper right entry at `y₀` is `1`. Every algebra map with trace `τ` that
sends `e` to `diag(1, 0)` is conjugate to it by a diagonal matrix `diag(1, t)` with `t` a unit
(`TauCeti.IsPseudocharacter.exists_eq_diagonal_mul_matrixModel_mul_diagonal`). In such an
algebra map `ρ`, the trace coordinates are the diagonal entries and `x(y, z)` is the product
`b(y) c(z)` of the upper right entry of `ρ(y)` and the lower left entry of `ρ(z)`.

So once a value of the off-diagonal pairing is inverted, the trace coordinates of `τ` recover
every entry of a matrix realization normalized by `ρ(e) = diag(1, 0)` and `b(y₀) = 1`. Over a
local ring `A` the pairing takes a unit value exactly when its values do not all lie in the
maximal ideal. For `e = (1 + c) / 2` these values generate the reducibility ideal of `τ`
(`TauCeti.IsPseudocharacter.reducibilityIdeal_oddGMAData`), so this happens exactly when that ideal
is the unit ideal. When the pairing vanishes identically, the diagonal matrices
`diag(a(u), d(u))` give an algebra map with trace `τ` instead.

## Main definitions

* `TauCeti.IsPseudocharacter.matrixModel`: the algebra map
  `u ↦ !![a(u), x(u, z₀) / x(y₀, z₀); x(y₀, u), d(u)]`, defined when `x(y₀, z₀)` is a unit or the
  pairing vanishes identically.

## Main results

* `TauCeti.IsPseudocharacter.map_mul_one_sub_mul_mul_map_mul_one_sub_mul`: the off-diagonal
  pairing has rank at most one.
* `TauCeti.IsPseudocharacter.trace_matrixModel`,
  `TauCeti.IsPseudocharacter.matrixModel_apply_idempotent`: the model has trace `τ` and sends `e`
  to `diag(1, 0)`.
* `AlgHom.trace_apply_mul_of_apply_eq`, `AlgHom.trace_apply_one_sub_mul_of_apply_eq`,
  `AlgHom.trace_apply_mul_mul_one_sub_mul_of_apply_eq`: in an algebra map `ρ : S → M₂(A)` with
  `ρ(e) = diag(1, 0)`, the trace coordinates of `tr ∘ ρ` are the diagonal entries and the
  off-diagonal pairing is `b(y) c(z)`.
* `TauCeti.IsPseudocharacter.eq_matrixModel`,
  `TauCeti.IsPseudocharacter.existsUnique_algHom_trace_eq`: if `x(y₀, z₀)` is a unit, the model
  is the unique algebra map with trace `τ`, sending `e` to `diag(1, 0)`, with upper right entry `1`
  at `y₀`.
* `TauCeti.IsPseudocharacter.exists_eq_diagonal_mul_matrixModel_mul_diagonal`: every algebra map
  with trace `τ` sending `e` to `diag(1, 0)` is the model conjugated by `diag(1, t)`.

## References

* L. Pan, *The Fontaine–Mazur conjecture in the residually reducible case*, J. Amer. Math. Soc. 35
  (2022), §§2.1.3–2.1.6.
* J. Bellaïche, G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), §1.3.
-/

public section

open Matrix

namespace TauCeti

namespace IsPseudocharacter

variable {A S : Type*} [CommRing A] [Ring S] [Algebra A S] {τ : S →ₗ[A] A}
  (hτ : IsPseudocharacter τ 2)
include hτ

/-- Cyclic invariance of `τ`, with both sides given up to reassociation. -/
private lemma cyc (p q : S) {s r : S} (hs : s = p * q) (hr : q * p = r) : τ s = τ r := by
  rw [hs, hτ.map_mul_comm, hr]

variable {e : S} (he : IsIdempotentElem e) (he1 : τ e = 1)
include he he1

/-- `map_mul_mul_mul_of_isIdempotentElem` for the complementary idempotent `1 - e`. -/
private lemma map_one_sub_mul_mul_one_sub_mul (y w : S) :
    τ ((1 - e) * y * (1 - e) * w) = τ ((1 - e) * y) * τ ((1 - e) * w) :=
  hτ.map_mul_mul_mul_of_isIdempotentElem he.one_sub (hτ.map_one_sub_eq_one he1) y w

/-- The trace coordinate `a(u) = τ(e u)` is multiplicative up to the off-diagonal pairing. -/
private lemma map_mul_mul (y z : S) :
    τ (e * (y * z)) = τ (e * y) * τ (e * z) + τ (e * y * (1 - e) * z) := by
  rw [show e * (y * z) = e * y * e * z + e * y * (1 - e) * z by noncomm_ring, map_add,
    hτ.map_mul_mul_mul_of_isIdempotentElem he he1]

/-- The trace coordinate `d(u) = τ((1 - e) u)` is multiplicative up to the off-diagonal pairing. -/
private lemma map_one_sub_mul_mul (y z : S) :
    τ ((1 - e) * (y * z)) = τ (e * z * (1 - e) * y) + τ ((1 - e) * y) * τ ((1 - e) * z) := by
  have h : τ ((1 - e) * y * e * z) = τ (e * z * (1 - e) * y) :=
    hτ.cyc ((1 - e) * y) (e * z) (by noncomm_ring) (by noncomm_ring)
  rw [show (1 - e) * (y * z) = (1 - e) * y * (1 - e) * z + (1 - e) * y * e * z by
      noncomm_ring, map_add, hτ.map_one_sub_mul_mul_one_sub_mul he he1, h]
  ring

private lemma map_offDiag_mul_left (y z z₀ : S) :
    τ (e * (y * z) * (1 - e) * z₀) =
      τ (e * y) * τ (e * z * (1 - e) * z₀) + τ (e * y * (1 - e) * z₀) * τ ((1 - e) * z) := by
  have h₁ :=
    hτ.map_mul_mul_mul_of_isIdempotentElem he he1 y (z * (1 - e) * z₀)
  have h₂ := hτ.map_one_sub_mul_mul_one_sub_mul he he1 z (z₀ * e * y)
  have h₃ : τ (e * y * (1 - e) * z * (1 - e) * z₀) =
      τ ((1 - e) * z * (1 - e) * (z₀ * e * y)) :=
    hτ.cyc (e * y) ((1 - e) * z * (1 - e) * z₀) (by noncomm_ring) (by noncomm_ring)
  have h₄ : τ ((1 - e) * (z₀ * e * y)) = τ (e * y * (1 - e) * z₀) :=
    hτ.cyc ((1 - e) * z₀) (e * y) (by noncomm_ring) (by noncomm_ring)
  have h₅ : e * (z * (1 - e) * z₀) = e * z * (1 - e) * z₀ := by noncomm_ring
  rw [show e * (y * z) * (1 - e) * z₀ = e * y * e * (z * (1 - e) * z₀) +
      e * y * (1 - e) * z * (1 - e) * z₀ by noncomm_ring, map_add, h₁, h₃, h₂, h₄, h₅]
  ring

private lemma map_offDiag_mul_right (y₀ y z : S) :
    τ (e * y₀ * (1 - e) * (y * z)) =
      τ (e * y₀ * (1 - e) * y) * τ (e * z) + τ ((1 - e) * y) * τ (e * y₀ * (1 - e) * z) := by
  have h₁ : τ (e * y₀ * (1 - e) * y * e * z) = τ (e * z * e * (y₀ * (1 - e) * y)) :=
    hτ.cyc (e * y₀ * (1 - e) * y) (e * z) (by noncomm_ring) (by noncomm_ring)
  have h₂ :=
    hτ.map_mul_mul_mul_of_isIdempotentElem he he1 z (y₀ * (1 - e) * y)
  have h₃ : τ (e * y₀ * (1 - e) * y * (1 - e) * z) =
      τ ((1 - e) * y * (1 - e) * (z * e * y₀)) :=
    hτ.cyc (e * y₀) ((1 - e) * y * (1 - e) * z) (by noncomm_ring) (by noncomm_ring)
  have h₄ := hτ.map_one_sub_mul_mul_one_sub_mul he he1 y (z * e * y₀)
  have h₅ : τ ((1 - e) * (z * e * y₀)) = τ (e * y₀ * (1 - e) * z) :=
    hτ.cyc ((1 - e) * z) (e * y₀) (by noncomm_ring) (by noncomm_ring)
  have h₆ : e * (y₀ * (1 - e) * y) = e * y₀ * (1 - e) * y := by noncomm_ring
  rw [show e * y₀ * (1 - e) * (y * z) = e * y₀ * (1 - e) * y * e * z +
      e * y₀ * (1 - e) * y * (1 - e) * z by noncomm_ring, map_add, h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- **The off-diagonal pairing has rank at most one**: for an idempotent `e` of trace one, the
pairing `x(y, z) = τ(e y (1 - e) z)` satisfies `x(y, z) x(y₀, z₀) = x(y, z₀) x(y₀, z)`. In a
matrix realization with `e ↦ diag(1, 0)`, `x(y, z)` is the product `b(y) c(z)` of an upper right
and a lower left entry. -/
theorem map_mul_one_sub_mul_mul_map_mul_one_sub_mul (y z y₀ z₀ : S) :
    τ (e * y * (1 - e) * z) * τ (e * y₀ * (1 - e) * z₀) =
      τ (e * y * (1 - e) * z₀) * τ (e * y₀ * (1 - e) * z) := by
  have h₁ := hτ.map_mul_mul_mul_of_isIdempotentElem he he1
    (y * (1 - e) * z₀) (y₀ * (1 - e) * z)
  have h₂ := hτ.map_one_sub_mul_mul_one_sub_mul he he1 (z₀ * e * y₀) (z * e * y)
  have h₃ : τ ((1 - e) * (z₀ * e * y₀) * (1 - e) * (z * e * y)) =
      τ (e * (y * (1 - e) * z₀) * e * (y₀ * (1 - e) * z)) :=
    hτ.cyc ((1 - e) * (z₀ * e * y₀) * (1 - e) * z) (e * y) (by noncomm_ring) (by noncomm_ring)
  have h₄ : τ ((1 - e) * (z₀ * e * y₀)) = τ (e * y₀ * (1 - e) * z₀) :=
    hτ.cyc ((1 - e) * z₀) (e * y₀) (by noncomm_ring) (by noncomm_ring)
  have h₅ : τ ((1 - e) * (z * e * y)) = τ (e * y * (1 - e) * z) :=
    hτ.cyc ((1 - e) * z) (e * y) (by noncomm_ring) (by noncomm_ring)
  have h₆ : e * (y * (1 - e) * z₀) = e * y * (1 - e) * z₀ := by noncomm_ring
  have h₇ : e * (y₀ * (1 - e) * z) = e * y₀ * (1 - e) * z := by noncomm_ring
  rw [h₃, h₁, h₄, h₅, h₆, h₇] at h₂
  linear_combination -h₂

omit hτ he1 in
private lemma map_mul_one_sub_mul_left (z : S) : τ (e * (1 - e) * z) = 0 := by
  rw [mul_sub, mul_one, he.eq, sub_self, zero_mul, map_zero]

omit he1 in
private lemma map_mul_mul_one_sub (y : S) : τ (e * y * (1 - e)) = 0 := by
  rw [hτ.cyc (e * y) (1 - e) (r := 0) (by noncomm_ring) (by
    rw [← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]), map_zero]

/-- The entries `x(y, z₀) / x(y₀, z₀)` and `x(y₀, z)` of the model multiply to `x(y, z)`, when
either `x(y₀, z₀)` is a unit or the pairing vanishes. -/
private lemma map_offDiag_mul_inverse_mul {y₀ z₀ : S}
    (hx : IsUnit (τ (e * y₀ * (1 - e) * z₀)) ∨ ∀ y z, τ (e * y * (1 - e) * z) = 0) (y z : S) :
    τ (e * y * (1 - e) * z₀) * Ring.inverse (τ (e * y₀ * (1 - e) * z₀)) *
        τ (e * y₀ * (1 - e) * z) =
      τ (e * y * (1 - e) * z) := by
  rcases hx with hx | hx
  · rw [mul_right_comm, ← hτ.map_mul_one_sub_mul_mul_map_mul_one_sub_mul he he1,
      Ring.mul_inverse_cancel_right _ _ hx]
  · simp [hx]

/-- **The matrix model of a rank-two pseudocharacter.** For an idempotent `e` with `τ e = 1`, and
`y₀ z₀` such that `x(y₀, z₀) = τ(e y₀ (1 - e) z₀)` is a unit or the pairing
`x(y, z) = τ(e y (1 - e) z)` vanishes identically, the algebra map
`u ↦ !![τ(e u), x(u, z₀) / x(y₀, z₀); x(y₀, u), τ((1 - e) u)]`. Here `/` is multiplication by
`Ring.inverse`, so the upper right entries vanish when the pairing does. -/
noncomputable def matrixModel {y₀ z₀ : S}
    (hx : IsUnit (τ (e * y₀ * (1 - e) * z₀)) ∨ ∀ y z, τ (e * y * (1 - e) * z) = 0) :
    S →ₐ[A] Matrix (Fin 2) (Fin 2) A :=
  AlgHom.ofLinearMap
    { toFun u := !![τ (e * u),
        τ (e * u * (1 - e) * z₀) * Ring.inverse (τ (e * y₀ * (1 - e) * z₀));
        τ (e * y₀ * (1 - e) * u), τ ((1 - e) * u)]
      map_add' u v := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add, add_mul]
      map_smul' r u := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_assoc] }
    (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hτ.map_one_sub_eq_one he1, he1, map_mul_one_sub_mul_left he,
          hτ.map_mul_mul_one_sub he])
    (fun y z => by
      have h := hτ.map_offDiag_mul_inverse_mul he he1 hx
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hτ.map_mul_mul he he1,
          hτ.map_offDiag_mul_left he he1, hτ.map_offDiag_mul_right he he1,
          hτ.map_one_sub_mul_mul he he1, ← h y z, ← h z y] <;>
        ring)

variable {y₀ z₀ : S}
  (hx : IsUnit (τ (e * y₀ * (1 - e) * z₀)) ∨ ∀ y z, τ (e * y * (1 - e) * z) = 0)

theorem matrixModel_apply (u : S) :
    hτ.matrixModel he he1 hx u =
      !![τ (e * u), τ (e * u * (1 - e) * z₀) * Ring.inverse (τ (e * y₀ * (1 - e) * z₀));
        τ (e * y₀ * (1 - e) * u), τ ((1 - e) * u)] :=
  (rfl)

/-- The matrix model has trace `τ`. -/
@[simp]
theorem trace_matrixModel (u : S) : (hτ.matrixModel he he1 hx u).trace = τ u := by
  rw [matrixModel_apply, Matrix.trace_fin_two_of, sub_mul, one_mul, map_sub]
  ring

/-- The matrix model sends the idempotent `e` to `diag(1, 0)`. -/
@[simp]
theorem matrixModel_apply_idempotent : hτ.matrixModel he he1 hx e = !![1, 0; 0, 0] := by
  have h₁ : e * y₀ * (1 - e) * e = 0 := by
    rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have h₂ : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  rw [matrixModel_apply, he.eq, he1, map_mul_one_sub_mul_left he, h₁, h₂]
  simp

/-- When `x(y₀, z₀)` is a unit, the upper right entry of the matrix model at `y₀` is `1`. -/
theorem matrixModel_apply_zero_one (hu : IsUnit (τ (e * y₀ * (1 - e) * z₀))) :
    hτ.matrixModel he he1 (.inl hu) y₀ 0 1 = 1 := by
  simp [matrixModel_apply, Ring.mul_inverse_cancel _ hu]

/-- The two off-diagonal entries of the matrix model vanish identically together. -/
theorem matrixModel_offDiag_iff :
    (∀ u, hτ.matrixModel he he1 hx u 0 1 = 0) ↔ ∀ u, hτ.matrixModel he he1 hx u 1 0 = 0 := by
  -- If `x(y₀, z₀)` is a unit and the entries vanish at `(y₀, z₀)`, then `A` is trivial.
  have hzero : τ (e * y₀ * (1 - e) * z₀) = 0 → ∀ y z, τ (e * y * (1 - e) * z) = 0 := by
    intro h y z
    rcases hx with hx | hx
    · have : Subsingleton A := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (h ▸ hx))
      exact Subsingleton.elim _ _
    · exact hx y z
  constructor
  · intro h u
    rcases hx with hu | hx'
    · have := h y₀
      rw [hτ.matrixModel_apply_zero_one he he1 hu] at this
      have : Subsingleton A := subsingleton_of_zero_eq_one this.symm
      exact Subsingleton.elim _ _
    · simp [matrixModel_apply, hx']
  · intro h u
    simp [matrixModel_apply, hzero (by simpa [matrixModel_apply] using h z₀)]

end IsPseudocharacter

end TauCeti

/-! ### Matrix realizations adapted to an idempotent -/

namespace AlgHom

variable {A S : Type*} [CommRing A] [Ring S] [Algebra A S] {e : S}
  (ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A) (hρe : ρ e = !![1, 0; 0, 0])
include hρe

/-- If `ρ(e) = diag(1, 0)`, the trace coordinate `tr ρ(e u)` is the upper left entry of `ρ(u)`. -/
theorem trace_apply_mul_of_apply_eq (u : S) : (ρ (e * u)).trace = ρ u 0 0 := by
  rw [map_mul, hρe, Matrix.eta_fin_two (ρ u)]
  simp [Matrix.trace_fin_two]

/-- If `ρ(e) = diag(1, 0)`, the trace coordinate `tr ρ((1 - e) u)` is the lower right entry of
`ρ(u)`. -/
theorem trace_apply_one_sub_mul_of_apply_eq (u : S) : (ρ ((1 - e) * u)).trace = ρ u 1 1 := by
  rw [map_mul, map_sub, map_one, hρe, Matrix.eta_fin_two (ρ u)]
  simp [Matrix.trace_fin_two, Matrix.one_fin_two]

/-- If `ρ(e) = diag(1, 0)`, the off-diagonal pairing `tr ρ(e y (1 - e) z)` is the product of the
upper right entry of `ρ(y)` and the lower left entry of `ρ(z)`. -/
theorem trace_apply_mul_mul_one_sub_mul_of_apply_eq (y z : S) :
    (ρ (e * y * (1 - e) * z)).trace = ρ y 0 1 * ρ z 1 0 := by
  rw [map_mul, map_mul, map_mul, map_sub, map_one, hρe, Matrix.eta_fin_two (ρ y),
    Matrix.eta_fin_two (ρ z)]
  simp [Matrix.trace_fin_two, Matrix.one_fin_two]

end AlgHom

namespace TauCeti.IsPseudocharacter

variable {A S : Type*} [CommRing A] [Ring S] [Algebra A S] {τ : S →ₗ[A] A}
  (hτ : IsPseudocharacter τ 2) {e : S} (he : IsIdempotentElem e) (he1 : τ e = 1) {y₀ z₀ : S}
  (hu : IsUnit (τ (e * y₀ * (1 - e) * z₀)))
include hτ he he1 hu

/-- **Uniqueness of the normalized realization.** If `x(y₀, z₀) = τ(e y₀ (1 - e) z₀)` is a unit,
then an algebra map `ρ : S → M₂(A)` with trace `τ`, with `ρ(e) = diag(1, 0)` and with upper right
entry `1` at `y₀` is the matrix model: its entries are the trace coordinates
`!![τ(e u), x(u, z₀) / x(y₀, z₀); x(y₀, u), τ((1 - e) u)]`. -/
theorem eq_matrixModel (ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A) (hρ : ∀ u, (ρ u).trace = τ u)
    (hρe : ρ e = !![1, 0; 0, 0]) (hρ₀ : ρ y₀ 0 1 = 1) : ρ = hτ.matrixModel he he1 (.inl hu) := by
  have h₀₀ (u : S) : τ (e * u) = ρ u 0 0 := by rw [← hρ, ρ.trace_apply_mul_of_apply_eq hρe]
  have h₁₁ (u : S) : τ ((1 - e) * u) = ρ u 1 1 := by
    rw [← hρ, ρ.trace_apply_one_sub_mul_of_apply_eq hρe]
  have hx (y z : S) : τ (e * y * (1 - e) * z) = ρ y 0 1 * ρ z 1 0 := by
    rw [← hρ, ρ.trace_apply_mul_mul_one_sub_mul_of_apply_eq hρe]
  have hc : ρ z₀ 1 0 = τ (e * y₀ * (1 - e) * z₀) := by rw [hx, hρ₀, one_mul]
  refine AlgHom.ext fun u => ?_
  have h₀₁ : ρ u 0 1 = τ (e * u * (1 - e) * z₀) * Ring.inverse (τ (e * y₀ * (1 - e) * z₀)) := by
    rw [hx u z₀, hc, Ring.mul_inverse_cancel_right _ _ hu]
  have h₁₀ : ρ u 1 0 = τ (e * y₀ * (1 - e) * u) := by rw [hx, hρ₀, one_mul]
  rw [matrixModel_apply, Matrix.eta_fin_two (ρ u), h₀₁, h₁₀, ← h₀₀, ← h₁₁]

/-- **Existence and uniqueness of the normalized realization.** If `x(y₀, z₀) = τ(e y₀ (1 - e) z₀)`
is a unit, there is exactly one algebra map `ρ : S → M₂(A)` with trace `τ`, with
`ρ(e) = diag(1, 0)` and with upper right entry `1` at `y₀`. -/
theorem existsUnique_algHom_trace_eq :
    ∃! ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A,
      (∀ u, (ρ u).trace = τ u) ∧ ρ e = !![1, 0; 0, 0] ∧ ρ y₀ 0 1 = 1 :=
  ⟨hτ.matrixModel he he1 (.inl hu),
    ⟨hτ.trace_matrixModel he he1 _, hτ.matrixModel_apply_idempotent he he1 _,
      hτ.matrixModel_apply_zero_one he he1 hu⟩,
    fun ρ ⟨hρ, hρe, hρ₀⟩ => hτ.eq_matrixModel he he1 hu ρ hρ hρe hρ₀⟩

/-- **Realizations are conjugate.** If `x(y₀, z₀) = τ(e y₀ (1 - e) z₀)` is a unit, then every
algebra map `ρ : S → M₂(A)` with trace `τ` and `ρ(e) = diag(1, 0)` is the matrix model conjugated
by `diag(1, t)` for a unit `t`, namely the inverse of the upper right entry of `ρ(y₀)`. -/
theorem exists_eq_diagonal_mul_matrixModel_mul_diagonal (ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A)
    (hρ : ∀ u, (ρ u).trace = τ u) (hρe : ρ e = !![1, 0; 0, 0]) :
    ∃ t : Aˣ, ∀ u, ρ u =
      !![1, 0; 0, (t : A)] * hτ.matrixModel he he1 (.inl hu) u * !![1, 0; 0, ((t⁻¹ : Aˣ) : A)] := by
  have hx (y z : S) : τ (e * y * (1 - e) * z) = ρ y 0 1 * ρ z 1 0 := by
    rw [← hρ, ρ.trace_apply_mul_mul_one_sub_mul_of_apply_eq hρe]
  -- `b(y₀)` is a unit, since `b(y₀) c(z₀) = x(y₀, z₀)` is.
  obtain ⟨s, hs⟩ : IsUnit (ρ y₀ 0 1) := isUnit_of_mul_isUnit_left (hx y₀ z₀ ▸ hu)
  -- Conjugating `ρ` by `diag(1, b(y₀))` normalizes its upper right entry at `y₀` to `1`.
  let D : Matrix (Fin 2) (Fin 2) A := !![1, 0; 0, (s : A)]
  let D' : Matrix (Fin 2) (Fin 2) A := !![1, 0; 0, ((s⁻¹ : Aˣ) : A)]
  have hDD' : D * D' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, D', Matrix.mul_apply, Fin.sum_univ_two]
  have hD'D : D' * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, D', Matrix.mul_apply, Fin.sum_univ_two]
  let σ := (Matrix.GeneralLinearGroup.innerAut (⟨D, D', hDD', hD'D⟩ : GL (Fin 2) A)).toAlgHom.comp ρ
  have hσ (u : S) : σ u = D * ρ u * D' := by simp [σ]
  have hσρ (u : S) : ρ u = D' * σ u * D := by
    rw [hσ, ← mul_assoc, ← mul_assoc, hD'D, one_mul, mul_assoc, hD'D, mul_one]
  have hσtr (u : S) : (σ u).trace = τ u := by
    rw [hσ, Matrix.trace_mul_cycle, hD'D, one_mul, hρ]
  have hσe : σ e = !![1, 0; 0, 0] := by
    rw [hσ, hρe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, D', Matrix.mul_apply, Fin.sum_univ_two]
  have hσ₀ : σ y₀ 0 1 = 1 := by
    rw [hσ, Matrix.eta_fin_two (ρ y₀), ← hs]
    simp [D, D', Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨s⁻¹, fun u => ?_⟩
  rw [hσρ, hτ.eq_matrixModel he he1 hu σ hσtr hσe hσ₀, inv_inv]

end TauCeti.IsPseudocharacter
