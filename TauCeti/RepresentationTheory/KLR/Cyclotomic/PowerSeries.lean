/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DotNilpotence
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Presentation
public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Basic
public import TauCeti.RingTheory.MvPowerSeries.Evaluation.Commute
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Power series in cyclotomic quiver Hecke dots

For homogeneous parameters, the commuting nilpotent dots of the cyclotomic quiver Hecke algebra
can be substituted in a formal power series. The evaluation restricts to ordinary polynomial
evaluation and commutes with sequence idempotents. A resolution intertwiner exchanges the
corresponding two variables in any power series. The fixed-content evaluation is defined over
arbitrary colour types, using homogeneity only on the support of the content.

## References

* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda algebras*,
  Invent. Math. **178** (2009), §2.1, for formal power series in the cyclotomic dots.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. **190** (2012), Lemma 4.12, for dot transport by
  the resolution intertwiner.
-/

public section

noncomputable section

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

/-- Substitute the cyclotomic dots for the variables of a formal power series. -/
def dotPowerSeriesEval (hP : P.IsHomogeneous) : MvPowerSeries (Fin n) k →ₐ[k]
    CyclotomicQuiverHeckeAlgebra P n Λ :=
  MvPowerSeries.aevalOfCommute (fun r => mkAlgHom (y r))
    (fun r s => (commute_y r s).map mkAlgHom) (isNilpotent_mkAlgHom_y_of_isHomogeneous hP)

/-- The variable for strand `r` evaluates to its cyclotomic dot. -/
@[simp]
theorem dotPowerSeriesEval_X (hP : P.IsHomogeneous) (r : Fin n) :
    dotPowerSeriesEval (n := n) (Λ := Λ) hP (MvPowerSeries.X r) = mkAlgHom (y r) :=
  MvPowerSeries.aevalOfCommute_X _ _ _ r

/-- On a polynomial, evaluate the dots before taking the cyclotomic quotient. -/
@[simp]
theorem dotPowerSeriesEval_coe (hP : P.IsHomogeneous) (p : MvPolynomial (Fin n) k) :
    dotPowerSeriesEval (Λ := Λ) hP (p : MvPowerSeries (Fin n) k) =
      mkAlgHom (orderedProdEval y p) := by
  have h : (dotPowerSeriesEval (n := n) (Λ := Λ) hP).comp
      (MvPolynomial.coeToMvPowerSeries.algHom k) =
        mkAlgHom.comp (MvPolynomial.aevalOfCommute y commute_y) :=
    MvPolynomial.algHom_ext fun r => by
      simp only [AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
        MvPolynomial.coe_X, MvPowerSeries.map_X, dotPowerSeriesEval_X,
        MvPolynomial.aevalOfCommute_X]
  rw [← aevalOfCommute_y]
  exact DFunLike.congr_fun h p

/-- A bound on the nilpotence of each dot allows evaluation by rectangular truncation. -/
theorem dotPowerSeriesEval_eq_trunc' (hP : P.IsHomogeneous) (b : Fin n →₀ ℕ)
    (hb : ∀ r, mkAlgHom (Λ := Λ) (y (P := P) r) ^ (b r + 1) = 0)
    (f : MvPowerSeries (Fin n) k) :
    dotPowerSeriesEval (Λ := Λ) hP f =
      mkAlgHom (orderedProdEval y (MvPowerSeries.trunc' k b f)) := by
  rw [← dotPowerSeriesEval_coe hP]
  exact (MvPowerSeries.aevalOfCommute_eq_trunc' _ _ b hb f).trans
    (MvPowerSeries.aevalOfCommute_coe _ _ _ _).symm

/-- Series in the dots commute with the images of the sequence idempotents. -/
theorem commute_mkAlgHom_e_dotPowerSeriesEval (hP : P.IsHomogeneous) (i : Fin n → I)
    (f : MvPowerSeries (Fin n) k) :
    Commute (mkAlgHom (Λ := Λ) (e i)) (dotPowerSeriesEval hP f) := by
  have hf : dotPowerSeriesEval (Λ := Λ) hP f ∈
      Algebra.adjoin k (Set.range fun r : Fin n => mkAlgHom (Λ := Λ) (y (P := P) r)) :=
    MvPowerSeries.aevalOfCommute_mem_adjoin _ _ _ f
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hf ?_
  rintro _ ⟨r, rfl⟩
  exact (commute_y_e r i).symm.map mkAlgHom

/-- The resolution intertwiner swaps the adjacent variables of a series in the dots. -/
theorem mkAlgHom_resolutionIntertwiner_mul_dotPowerSeriesEval (hP : P.IsHomogeneous)
    (r : Fin (n - 1)) (f : MvPowerSeries (Fin n) k) :
    mkAlgHom (Λ := Λ) (resolutionIntertwiner P r) * dotPowerSeriesEval hP f =
      dotPowerSeriesEval hP (MvPowerSeries.rename (Equiv.swap (strand r) (strandSucc r)) f) *
        mkAlgHom (resolutionIntertwiner P r) := by
  refine MvPowerSeries.semiconjBy_aevalOfCommute_rename _ _ _ _ _ _ _ _ (fun t => ?_) f
  simpa only [SemiconjBy, ← map_mul] using
    congrArg (mkAlgHom (P := P) (Λ := Λ)) (resolutionIntertwiner_mul_y r t)

/-- An unequal-colour crossing transposes the variables in a power series on its source
sequence idempotent. -/
theorem mkAlgHom_psi_mul_dotPowerSeriesEval_mul_e_of_ne (hP : P.IsHomogeneous)
    (r : Fin (n - 1)) (i : Fin n → I) (hi : i (strand r) ≠ i (strandSucc r))
    (f : MvPowerSeries (Fin n) k) :
    mkAlgHom (Λ := Λ) (psi (P := P) r) * dotPowerSeriesEval hP f * mkAlgHom (e i) =
      dotPowerSeriesEval hP (MvPowerSeries.rename (Equiv.swap (strand r) (strandSucc r)) f) *
        mkAlgHom (psi r) * mkAlgHom (e i) := by
  have hi' := resolutionIntertwiner_mul_e (P := P) r i
  simp only [ite_eq_right hi] at hi'
  have hmul : mkAlgHom (Λ := Λ) (resolutionIntertwiner P r) * mkAlgHom (e i) =
      mkAlgHom (psi r) * mkAlgHom (e i) := by
    simpa only [map_mul] using congrArg (mkAlgHom (Λ := Λ)) hi'
  have hc := (commute_mkAlgHom_e_dotPowerSeriesEval (Λ := Λ) hP i f).eq
  -- Compare the crossing and the resolution intertwiner on the source idempotent.
  have hsource : mkAlgHom (psi r) * dotPowerSeriesEval (Λ := Λ) hP f * mkAlgHom (e i) =
      mkAlgHom (resolutionIntertwiner P r) * dotPowerSeriesEval hP f * mkAlgHom (e i) := by
    rw [mul_assoc, ← hc, ← mul_assoc, ← hmul, mul_assoc, hc, ← mul_assoc]
  rw [hsource, mkAlgHom_resolutionIntertwiner_mul_dotPowerSeriesEval, mul_assoc, hmul, ← mul_assoc]

end CyclotomicQuiverHeckeAlgebra

namespace ContentCyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra CyclotomicQuiverHeckeAlgebra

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

/-- A series with unit constant coefficient evaluates to a unit in the fixed-content algebra. -/
theorem isUnit_dotPowerSeriesEval
    (hP : (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).IsHomogeneous)
    {f : MvPowerSeries (Fin ν.degree) k} (hf : IsUnit (MvPowerSeries.constantCoeff f)) :
    IsUnit (dotPowerSeriesEval (Λ := Λ) hP f) :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr hf).map (dotPowerSeriesEval hP)

end ContentCyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
