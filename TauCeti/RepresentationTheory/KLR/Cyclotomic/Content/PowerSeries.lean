/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Presentation
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.PowerSeries
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Power series in fixed-content cyclotomic quiver Hecke dots

The cyclotomic dots in a content block admit power-series substitution for arbitrary colour
types, using homogeneity only on the support of the content. Truncation and transport along
crossings allow these series to be used in the formulas for Hecke generators.
-/

public section

noncomputable section

namespace TauCeti.KLR

namespace ContentCyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra CyclotomicQuiverHeckeAlgebra BraidGroup

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {ν : I →₀ ℕ}

/-- Evaluate a series in the dots of the fixed-content cyclotomic algebra. The parameters only
need to be homogeneous on the support of the content. -/
def dotPowerSeriesEval
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous) :
    MvPowerSeries (Fin ν.degree) k →ₐ[k] ContentCyclotomicQuiverHeckeAlgebra P Λ ν :=
  ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom k
    (isMulCentral_mkAlgHom_contentIdempotent _)).comp
      (CyclotomicQuiverHeckeAlgebra.dotPowerSeriesEval hP)

/-- Fixed-content evaluation compresses the value of the series in the support-restricted
cyclotomic quotient. -/
theorem dotPowerSeriesEval_apply
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (f : MvPowerSeries (Fin ν.degree) k) :
    dotPowerSeriesEval (Λ := Λ) hP f =
      (isIdempotentElem_mkAlgHom_contentIdempotent _).compress
        (CyclotomicQuiverHeckeAlgebra.dotPowerSeriesEval hP f) := by
  rw [dotPowerSeriesEval, AlgHom.comp_apply, IsIdempotentElem.compressAlgHom_apply]

/-- The variable for strand `r` evaluates to the dot compressed to the content block. -/
@[simp]
theorem dotPowerSeriesEval_X
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (r : Fin ν.degree) :
    dotPowerSeriesEval (Λ := Λ) hP (MvPowerSeries.X r) =
      strandProjection P Λ ν (y r) := by
  simp [dotPowerSeriesEval, IsIdempotentElem.compressAlgHom_apply]

/-- On polynomials, the fixed-content evaluation is the projection of ordinary dot evaluation. -/
@[simp]
theorem dotPowerSeriesEval_coe
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (p : MvPolynomial (Fin ν.degree) k) :
    dotPowerSeriesEval (Λ := Λ) hP (p : MvPowerSeries (Fin ν.degree) k) =
      strandProjection P Λ ν (orderedProdEval y p) := by
  simp [dotPowerSeriesEval, IsIdempotentElem.compressAlgHom_apply]

/-- Nilpotence bounds for the projected dots allow fixed-content evaluation by rectangular
truncation. -/
theorem dotPowerSeriesEval_eq_trunc'
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (b : Fin ν.degree →₀ ℕ)
    (hb : ∀ r, strandProjection P Λ ν (y r) ^ (b r + 1) = 0)
    (f : MvPowerSeries (Fin ν.degree) k) :
    dotPowerSeriesEval (Λ := Λ) hP f =
      strandProjection P Λ ν (orderedProdEval y (MvPowerSeries.trunc' k b f)) := by
  let x (r : Fin ν.degree) := strandProjection P Λ ν (y r)
  have hc (r s : Fin ν.degree) : Commute (x r) (x s) := (commute_y r s).map _
  have hn (r : Fin ν.degree) : IsNilpotent (x r) := ⟨b r + 1, hb r⟩
  -- Compare the two evaluations using a common bound from the support-restricted quotient.
  obtain ⟨N, hN, hzero⟩ := exists_pos_pow_mkAlgHom_y_eq_zero
    (n := ν.degree) (Λ := fun i : ν.support => Λ i) hP
  let c : Fin ν.degree →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N - 1
  have hbound (r : Fin ν.degree) : c r + 1 = N := by
    simpa only [c, Finsupp.equivFunOnFinite_symm_apply_apply] using Nat.sub_add_cancel hN
  have hprojected (r : Fin ν.degree) : x r ^ (c r + 1) = 0 := by
    rw [hbound r]
    simpa only [x, strandProjection_apply, map_pow, map_zero,
      IsIdempotentElem.compressAlgHom_apply] using
      congrArg ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent _)) (hzero r)
  have heval (g : MvPowerSeries (Fin ν.degree) k) :
      dotPowerSeriesEval (Λ := Λ) hP g = MvPowerSeries.aevalOfCommute x hc hn g := by
    rw [dotPowerSeriesEval_apply,
      CyclotomicQuiverHeckeAlgebra.dotPowerSeriesEval_eq_trunc' hP c
        (fun r => by rw [hbound r, hzero r]), ← strandProjection_apply]
    rw [MvPowerSeries.aevalOfCommute_eq_trunc' x hc c hprojected g,
      ← orderedProdEval_eq_aevalOfCommute]
    exact (strandProjection P Λ ν).map_orderedProdEval y _
  rw [← dotPowerSeriesEval_coe hP, heval f, heval,
    MvPowerSeries.aevalOfCommute_coe]
  exact MvPowerSeries.aevalOfCommute_eq_trunc' x hc b hb f

/-- Series in the fixed-content dots commute with projected sequence idempotents. -/
theorem commute_strandProjection_e_dotPowerSeriesEval
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (i : Fin ν.degree → ν.support) (f : MvPowerSeries (Fin ν.degree) k) :
    Commute (strandProjection P Λ ν (e i)) (dotPowerSeriesEval hP f) := by
  simpa only [strandProjection_apply, dotPowerSeriesEval_apply,
    IsIdempotentElem.compressAlgHom_apply] using
    (commute_mkAlgHom_e_dotPowerSeriesEval (Λ := fun j : ν.support => Λ j) hP i f).map
      ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent _))

/-- The projected resolution intertwiner swaps the adjacent variables of a series in the
fixed-content dots. -/
theorem strandProjection_resolutionIntertwiner_mul_dotPowerSeriesEval
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (r : Fin (ν.degree - 1)) (f : MvPowerSeries (Fin ν.degree) k) :
    strandProjection P Λ ν (resolutionIntertwiner _ r) * dotPowerSeriesEval hP f =
      dotPowerSeriesEval hP (MvPowerSeries.rename (Equiv.swap (strand r) (strandSucc r)) f) *
        strandProjection P Λ ν (resolutionIntertwiner _ r) := by
  simpa only [map_mul, strandProjection_apply, dotPowerSeriesEval_apply,
    IsIdempotentElem.compressAlgHom_apply] using
    congrArg ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent _))
      (mkAlgHom_resolutionIntertwiner_mul_dotPowerSeriesEval
        (Λ := fun j : ν.support => Λ j) hP r f)

/-- A projected unequal-colour crossing swaps the adjacent variables of a series in the
fixed-content dots on its source idempotent. -/
theorem strandProjection_psi_mul_dotPowerSeriesEval_mul_e_of_ne
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (r : Fin (ν.degree - 1)) (i : Fin ν.degree → ν.support)
    (hi : i (strand r) ≠ i (strandSucc r)) (f : MvPowerSeries (Fin ν.degree) k) :
    strandProjection P Λ ν (psi r) * dotPowerSeriesEval hP f * strandProjection P Λ ν (e i) =
      dotPowerSeriesEval hP (MvPowerSeries.rename (Equiv.swap (strand r) (strandSucc r)) f) *
        strandProjection P Λ ν (psi r) * strandProjection P Λ ν (e i) := by
  simpa only [map_mul, strandProjection_apply, dotPowerSeriesEval_apply,
    IsIdempotentElem.compressAlgHom_apply] using
    congrArg ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent _))
      (mkAlgHom_psi_mul_dotPowerSeriesEval_mul_e_of_ne
        (Λ := fun j : ν.support => Λ j) hP r i hi f)

/-- A series with unit constant coefficient evaluates to a unit in the fixed-content algebra. -/
theorem isUnit_dotPowerSeriesEval
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    {f : MvPowerSeries (Fin ν.degree) k} (hf : IsUnit (MvPowerSeries.constantCoeff f)) :
    IsUnit (dotPowerSeriesEval (Λ := Λ) hP f) :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr hf).map (dotPowerSeriesEval hP)

end ContentCyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
