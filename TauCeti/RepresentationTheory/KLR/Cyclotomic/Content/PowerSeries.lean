/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DotNilpotence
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
  MvPowerSeries.aevalOfCommute (fun r => strandProjection P Λ ν (y r))
    (fun r s => (commute_y r s).map _)
    (fun r => by simpa only [strandProjection_apply] using isNilpotent_compress_mkAlgHom_y hP r)

/-- Fixed-content dot evaluation is power-series evaluation at the commuting nilpotent projected
dots. -/
theorem dotPowerSeriesEval_eq_aevalOfCommute
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous) :
    dotPowerSeriesEval (Λ := Λ) hP =
      MvPowerSeries.aevalOfCommute (fun r => strandProjection P Λ ν (y r))
        (fun r s => (commute_y r s).map _)
        (fun r => by
          simpa only [strandProjection_apply] using isNilpotent_compress_mkAlgHom_y hP r) := by
  rw [dotPowerSeriesEval]

/-- Fixed-content evaluation compresses the value of the series in the support-restricted
cyclotomic quotient. -/
theorem dotPowerSeriesEval_apply
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (f : MvPowerSeries (Fin ν.degree) k) :
    dotPowerSeriesEval (Λ := Λ) hP f =
      (isIdempotentElem_mkAlgHom_contentIdempotent _).compress
        (CyclotomicQuiverHeckeAlgebra.dotPowerSeriesEval hP f) := by
  rw [← IsIdempotentElem.compressAlgHom_apply (R := k) _
      (isMulCentral_mkAlgHom_contentIdempotent _),
    CyclotomicQuiverHeckeAlgebra.dotPowerSeriesEval_eq_aevalOfCommute, AlgHom.map_aevalOfCommute]
  simp only [dotPowerSeriesEval_eq_aevalOfCommute, strandProjection_apply,
    IsIdempotentElem.compressAlgHom_apply]

/-- A constant series evaluates to the corresponding scalar in the content block. -/
@[simp]
theorem dotPowerSeriesEval_C
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous) (a : k) :
    dotPowerSeriesEval (Λ := Λ) hP (MvPowerSeries.C a) =
      algebraMap k (ContentCyclotomicQuiverHeckeAlgebra P Λ ν) a :=
  MvPowerSeries.aevalOfCommute_C _ _ _ a

/-- The variable for strand `r` evaluates to the dot compressed to the content block. -/
@[simp]
theorem dotPowerSeriesEval_X
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (r : Fin ν.degree) :
    dotPowerSeriesEval (Λ := Λ) hP (MvPowerSeries.X r) =
      strandProjection P Λ ν (y r) :=
  MvPowerSeries.aevalOfCommute_X _ _ _ r

/-- On polynomials, the fixed-content evaluation is the projection of ordinary dot evaluation. -/
@[simp]
theorem dotPowerSeriesEval_coe
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (p : MvPolynomial (Fin ν.degree) k) :
    dotPowerSeriesEval (Λ := Λ) hP (p : MvPowerSeries (Fin ν.degree) k) =
      strandProjection P Λ ν (orderedProdEval y p) :=
  (MvPowerSeries.aevalOfCommute_coe _ _ _ p).trans
    ((orderedProdEval_eq_aevalOfCommute _ _ p).symm.trans
      ((strandProjection P Λ ν).map_orderedProdEval y p).symm)

/-- Nilpotence bounds for the projected dots allow fixed-content evaluation by rectangular
truncation. -/
theorem dotPowerSeriesEval_eq_trunc'
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    (b : Fin ν.degree →₀ ℕ)
    (hb : ∀ r, strandProjection P Λ ν (y r) ^ (b r + 1) = 0)
    (f : MvPowerSeries (Fin ν.degree) k) :
    dotPowerSeriesEval (Λ := Λ) hP f =
      strandProjection P Λ ν (orderedProdEval y (MvPowerSeries.trunc' k b f)) := by
  rw [← dotPowerSeriesEval_coe hP]
  exact (MvPowerSeries.aevalOfCommute_eq_trunc' _ _ b hb f).trans
    (MvPowerSeries.aevalOfCommute_coe _ _ _ _).symm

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
