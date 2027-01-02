/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Triple transitivity of `PSL(2, ℂ)` on the Riemann sphere

The projective special linear group `PSL(2, ℂ)` acts on the Riemann sphere `OnePoint ℂ` by Möbius
transformations. This file proves that any ordered triple of pairwise distinct points is carried
to any other by an element of `PSL(2, ℂ)`, and records the resulting
`MulAction.IsMultiplyPretransitive (PSL(2, ℂ)) (OnePoint ℂ) 3` instance. This is the boundary
action behind Kleinian groups: the Möbius action on `ℍ³` is determined by its action on the
Riemann sphere, and `PSL(2, ℂ)` is the full group of orientation-preserving Möbius transformations
of the boundary.

## Main results

* `OnePoint.exists_psl_smul_eq_of_nodup`: given two ordered triples of pairwise distinct points of
  `OnePoint ℂ`, there is `g : PSL(2, ℂ)` carrying one triple to the other.
* `OnePoint.instIsMultiplyPretransitivePSLComplex`: `PSL(2, ℂ)` acts 3-transitively on
  `OnePoint ℂ`.

## Proof

Using `OnePoint.exists_psl_smul_zero_infty_eq`, move the first two points of the source triple to
`0` and `∞` and the first two points of the target triple to `0` and `∞`. The third points become
two nonzero finite points `z` and `z'`. A complex square root `s` of `z' / z` gives the diagonal
matrix `diag(s, s⁻¹) ∈ SL(2, ℂ)`, which fixes `0` and `∞` and multiplies finite points by
`s² = z' / z`, so it sends `z` to `z'`. Conjugating by the two pair-moving elements produces the
desired transformation of the triples.
-/

public section

noncomputable section

open scoped MatrixGroups OnePoint
open Matrix.SpecialLinearGroup

namespace OnePoint

variable {K : Type*} [Field K]

/-- The diagonal matrix `diag(s, s⁻¹)` in `SL(2, ℂ)`, for `s ≠ 0`. -/
private noncomputable def diagSL (s : ℂ) (hs : s ≠ 0) : SL(2, ℂ) :=
  ⟨!![s, 0; 0, s⁻¹], by
    rw [Matrix.det_fin_two]
    simp [hs]⟩

private lemma diagSL_coe_matrix (s : ℂ) (hs : s ≠ 0) :
    ((diagSL s hs : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![s, 0; 0, s⁻¹] := by
  simp [diagSL]

private lemma diagSL_GL_matrix (s : ℂ) (hs : s ≠ 0) :
    (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![s, 0; 0, s⁻¹] := by
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSL]

private lemma diagSL_smul_infty (s : ℂ) (hs : s ≠ 0) :
    (diagSL s hs : PSL(2, ℂ)) • (∞ : OnePoint ℂ) = ∞ := by
  rw [pslMk_smul]
  change ((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = ∞
  rw [OnePoint.smul_infty_eq_ite]
  have h10 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    rw [diagSL_GL_matrix]
    simp
  simp [h10]

private lemma diagSL_smul_zero (s : ℂ) (hs : s ≠ 0) :
    (diagSL s hs : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [pslMk_smul]
  change ((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
  rw [OnePoint.smul_some_eq_ite]
  have h10 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    rw [diagSL_GL_matrix]
    simp
  have h11 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 1 = s⁻¹ := by
    rw [diagSL_GL_matrix]
    simp
  have h00 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0 = s := by
    rw [diagSL_GL_matrix]
    simp
  have h01 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    rw [diagSL_GL_matrix]
    simp
  have hden : s⁻¹ ≠ 0 := inv_ne_zero hs
  simp [h10, h11, h00, h01, hden]

private lemma diagSL_smul_coe (s z : ℂ) (hs : s ≠ 0) :
    (diagSL s hs : PSL(2, ℂ)) • (z : OnePoint ℂ) = ((s ^ 2 * z : ℂ) : OnePoint ℂ) := by
  rw [pslMk_smul]
  change ((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) • (z : OnePoint ℂ) =
    ((s ^ 2 * z : ℂ) : OnePoint ℂ)
  rw [OnePoint.smul_some_eq_ite]
  have h10 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    rw [diagSL_GL_matrix]
    simp
  have h11 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 1 = s⁻¹ := by
    rw [diagSL_GL_matrix]
    simp
  have h00 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0 = s := by
    rw [diagSL_GL_matrix]
    simp
  have h01 : (((diagSL s hs : SL(2, ℂ)) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    rw [diagSL_GL_matrix]
    simp
  have hden : s⁻¹ ≠ 0 := inv_ne_zero hs
  simp only [h10, h11, h00, h01, zero_mul, zero_add, hden, ↓reduceIte, OnePoint.coe_eq_coe]
  field_simp [hs]
  ring

/-- An inverse translate of `x` is not `y` when `x` is not the translate of `y`. -/
private lemma inv_smul_ne_of_ne {g : PSL(2, ℂ)} {x y : OnePoint ℂ} (h : x ≠ g • y) :
    g⁻¹ • x ≠ y := by
  intro hxy
  apply h
  calc x = g • (g⁻¹ • x) := (smul_inv_smul g x).symm
    _ = g • y := by rw [hxy]

/-- A point of `OnePoint ℂ` other than `∞` is a finite point. -/
private lemma exists_coe_of_ne_infty {t : OnePoint ℂ} (hinf : t ≠ (∞ : OnePoint ℂ)) :
    ∃ z : ℂ, t = ((z : ℂ) : OnePoint ℂ) := by
  cases ht : t with
  | infty => exact (hinf ht).elim
  | coe z => exact ⟨z, rfl⟩

/-- A finite point different from `0` has nonzero coordinate. -/
private lemma coe_ne_zero {t : OnePoint ℂ} {z : ℂ} (ht : t = ((z : ℂ) : OnePoint ℂ))
    (h0 : t ≠ ((0 : ℂ) : OnePoint ℂ)) : z ≠ 0 := by
  intro hz
  apply h0
  rw [ht, hz]

/-- For nonzero complex numbers `z` and `z'`, a nonzero square root `s` of `z' / z` scales `z`
to `z'`. -/
private lemma exists_sq_mul_eq {z z' : ℂ} (hz0 : z ≠ 0) (hz'0 : z' ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ s ^ 2 * z = z' := by
  have hw0 : z' / z ≠ 0 := div_ne_zero hz'0 hz0
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq (z' / z) (by norm_num : 0 < 2)
  refine ⟨s, ?_, ?_⟩
  · intro hs
    exact hw0 (by rw [← hs2, hs]; norm_num)
  · rw [hs2, div_mul_cancel₀ z' hz0]

/-- **Triple transitivity of `PSL(2, ℂ)` on the Riemann sphere.** Any ordered triple of pairwise
distinct points is carried to any other such triple by an element of `PSL(2, ℂ)`. -/
theorem exists_psl_smul_eq_of_nodup {a b c a' b' c' : OnePoint ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ g : PSL(2, ℂ), g • a = a' ∧ g • b = b' ∧ g • c = c' := by
  obtain ⟨g, hg0, hginf⟩ := exists_psl_smul_zero_infty_eq (K := ℂ) hab
  obtain ⟨h, hh0, hhinf⟩ := exists_psl_smul_zero_infty_eq (K := ℂ) hab'
  let t : OnePoint ℂ := g⁻¹ • c
  let t' : OnePoint ℂ := h⁻¹ • c'
  have ht0 : t ≠ ((0 : ℂ) : OnePoint ℂ) := by
    have h := inv_smul_ne_of_ne (g := g) (x := c) (y := ((0 : ℂ) : OnePoint ℂ)) (by
      rw [hg0]
      exact hac.symm)
    simpa [t] using h
  have htinf : t ≠ (∞ : OnePoint ℂ) := by
    have h := inv_smul_ne_of_ne (g := g) (x := c) (y := (∞ : OnePoint ℂ)) (by
      rw [hginf]
      exact hbc.symm)
    simpa [t] using h
  have ht0' : t' ≠ ((0 : ℂ) : OnePoint ℂ) := by
    have h := inv_smul_ne_of_ne (g := h) (x := c') (y := ((0 : ℂ) : OnePoint ℂ)) (by
      rw [hh0]
      exact hac'.symm)
    simpa [t'] using h
  have htinf' : t' ≠ (∞ : OnePoint ℂ) := by
    have h := inv_smul_ne_of_ne (g := h) (x := c') (y := (∞ : OnePoint ℂ)) (by
      rw [hhinf]
      exact hbc'.symm)
    simpa [t'] using h
  obtain ⟨z, htz⟩ := exists_coe_of_ne_infty htinf
  obtain ⟨z', htz'⟩ := exists_coe_of_ne_infty htinf'
  have hz0 : z ≠ 0 := coe_ne_zero htz ht0
  have hz'0 : z' ≠ 0 := coe_ne_zero htz' ht0'
  obtain ⟨s, hs0, hsz⟩ := exists_sq_mul_eq hz0 hz'0
  refine ⟨h * (diagSL s hs0 : PSL(2, ℂ)) * g⁻¹, ?_, ?_, ?_⟩
  · simp only [mul_smul, ← hg0, inv_smul_smul, diagSL_smul_zero, hh0]
  · simp only [mul_smul, ← hginf, inv_smul_smul, diagSL_smul_infty, hhinf]
  · have hk : (diagSL s hs0 : PSL(2, ℂ)) • t = t' := by
      rw [htz, htz']
      rw [diagSL_smul_coe]
      rw [hsz]
    calc
      (h * (diagSL s hs0 : PSL(2, ℂ)) * g⁻¹) • c
          = h • ((diagSL s hs0 : PSL(2, ℂ)) • t) := by
              simp only [mul_smul, t]
      _ = h • t' := by rw [hk]
      _ = c' := by
          simp only [t', smul_inv_smul]

/-- `PSL(2, ℂ)` acts 3-transitively on the Riemann sphere `OnePoint ℂ`. -/
instance instIsMultiplyPretransitivePSLComplex :
    MulAction.IsMultiplyPretransitive (PSL(2, ℂ)) (OnePoint ℂ) 3 := by
  rw [MulAction.isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨g, h0, h1, h2⟩ := exists_psl_smul_eq_of_nodup
    (a := x 0) (b := x 1) (c := x 2) (a' := y 0) (b' := y 1) (c' := y 2)
    (x.injective.ne (by decide)) (x.injective.ne (by decide))
    (x.injective.ne (by decide))
    (y.injective.ne (by decide)) (y.injective.ne (by decide))
    (y.injective.ne (by decide))
  refine ⟨g, ?_⟩
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

end OnePoint

end

end
