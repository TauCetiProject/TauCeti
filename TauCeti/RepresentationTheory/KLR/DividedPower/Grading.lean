/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DividedPower.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal
public import TauCeti.Algebra.NilHecke.DividedPower.Grading
public import TauCeti.RepresentationTheory.KLR.SingleColour.Grading
public import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Graded divided-power projectives of quiver Hecke algebras

The divided-power idempotent at a constant colour sequence has degree zero: its staircase
of dots cancels the degree of the longest crossing. Its left ideal therefore inherits the
algebra grading. Shifting this ideal up by `d_c * choose n 2` gives the normalized
projective `P(c^(n))`. This normalization uses the symmetrizer of the chosen colour, so it
also applies to nonsimply laced data.

The graded projective `P(cⁿ) = Rₙ e(cⁿ)` is the direct sum of the shifts
`P(c^(n))⟨d_c (choose n 2 - 2|a|)⟩` over the Artin exponents `a`
(`TauCeti.KLR.QuiverHeckeAlgebra.nonempty_iso_directSumObj_dividedPowerModule`). The shifts are
the exponents of the quantum factorial `[n]_c!`, so this is the graded form of
`P(cⁿ) ≅ P(c^(n))^(⊕[n]_c!)`, which refines the ungraded `n!` copies. It is obtained by
transporting the homogeneous splitting of the regular nilHecke module along the corner
isomorphism `e(cⁿ) Rₙ e(cⁿ) ≅ NHₙ`, which multiplies degrees by `d_c`.

The degree-zero statement holds for all parameters as membership in the coloured-word
span. The graded module constructions require homogeneous parameters. No nonzero-ring or
positive-strand hypothesis is imposed.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for divided-power projectives and their shifts.
* R. Rouquier, *2-Kac–Moody algebras*, §4.1.1.
* The graded decomposition follows `TauCeti.NilHeckeAlgebra.regularModuleIsoDividedPower`.
* The module and shift API follows `TauCeti.NilHeckeAlgebra.dividedPowerModule` in
  `TauCeti.Algebra.NilHecke.Polynomial.DividedPower`.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial CategoryTheory

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (c : I)

/-- The divided-power idempotent has degree zero: the staircase has degree
`2d_c * choose n 2` and the longest crossing has the opposite degree. -/
theorem dividedPowerIdempotent_mem_gradedPiece :
    dividedPowerIdempotent P n c ∈ gradedPiece P n 0 := by
  obtain ⟨ω, hω, hw⟩ := (permCoxeterSystem n).exists_isReduced Fin.revPerm
  have hp := orderedProdEval_mul_e_mem_gradedPiece_of_isWeightedHomogeneous P (fun _ => c)
    (isWeightedHomogeneous_staircase k (2 * (A.symmetrizer c : ℤ)) n)
  have hψ := psi_prod_mul_e_mem_gradedPiece P ω (fun _ => c)
  rw [A.wordDegree_eq_permutationDegree ω hω, ← hw, A.permutationDegree_const,
    permCoxeterSystem_length_revPerm] at hψ
  have he : e (P := P) (fun _ : Fin n => c) *
      ((ω.map psi).prod * e (fun _ => c)) = (ω.map psi).prod * e (fun _ => c) := by
    rw [← mul_assoc, e_mul_psi_prod, mul_assoc]
    simp [Function.comp_def]
  have h := SetLike.mul_mem_graded hp hψ
  rw [mul_assoc (orderedProdEval y _) (e _) _, he, ← mul_assoc] at h
  have hd : (n.choose 2 : ℕ) • (2 * (A.symmetrizer c : ℤ)) +
      -2 * (A.symmetrizer c : ℤ) * n.choose 2 = 0 := by simp; ring
  rw [hd] at h
  rw [dividedPowerIdempotent_eq P n c ω hω hw.symm]
  simpa only [smul_eq_mul, Algebra.smul_def, map_pow, map_neg, map_one] using
    (gradedPiece P n 0).smul_mem ((-1 : k) ^ n.choose 2) h

/-- The homogeneous nilHecke splitting of `1`, transported into the corner `e(cⁿ) Rₙ e(cⁿ)`,
where degrees are multiplied by `d_c`. -/
private theorem exists_homogeneous_splitting :
    ∃ G T : ArtinExponent n → QuiverHeckeAlgebra P n,
      (∀ a, G a * dividedPowerIdempotent P n c = G a) ∧
      (∀ a b, T a * G b = if a = b then dividedPowerIdempotent P n c else 0) ∧
      ∑ a, G a * T a = e (fun _ => c) ∧ (∀ a, T a * e (fun _ => c) = T a) ∧
      (∀ a, G a ∈ gradedPiece P n
        ((A.symmetrizer c : ℤ) * (2 * ∑ r : Fin n, (a r : ℤ) - 2 * n.choose 2))) ∧
      (∀ a, T a ∈ gradedPiece P n
        (-((A.symmetrizer c : ℤ) * (2 * ∑ r : Fin n, (a r : ℤ) - 2 * n.choose 2)))) := by
  obtain ⟨g, t, hg, htg, hgt, hgdeg, htdeg⟩ :=
    NilHeckeAlgebra.exists_mul_eq_ite_and_sum_mul_eq_one k n
  refine ⟨fun a ↦ ((cornerNilHeckeEquiv P n c).symm (g a)).val,
    fun a ↦ ((cornerNilHeckeEquiv P n c).symm (t a)).val, fun a ↦ ?_, fun a b ↦ ?_, ?_,
    fun a ↦ IsIdempotentElem.corner_val_mul _ _,
    fun a ↦ val_cornerNilHeckeEquiv_symm_mem_gradedPiece P n c (hgdeg a), fun a ↦ ?_⟩
  · rw [dividedPowerIdempotent_def, ← val_cornerNilHeckeEquiv_symm_mul, hg]
  · rw [← val_cornerNilHeckeEquiv_symm_mul, htg]
    split_ifs
    · exact (dividedPowerIdempotent_def P n c).symm
    · rw [map_zero, IsIdempotentElem.Corner.val_zero]
  · have h := congrArg (fun z => (isIdempotentElem_e P n fun _ => c).cornerValLinearMap (R := k)
      ((cornerNilHeckeEquiv P n c).symm z)) hgt
    simpa only [map_sum, val_cornerNilHeckeEquiv_symm_mul,
      IsIdempotentElem.cornerValLinearMap_apply, map_one, IsIdempotentElem.Corner.val_one] using h
  · convert val_cornerNilHeckeEquiv_symm_mem_gradedPiece P n c (htdeg a) using 2
    ring

variable [Fact P.IsHomogeneous]

/-- The left ideal `Rₙ e(c^(n))`, with the inherited grading. -/
abbrev dividedPowerIdealModule : GradedModuleCat (gradedPiece P n) :=
  GradedModuleCat.ofIdeal (gradedPiece P n) (Ideal.span {dividedPowerIdempotent P n c})
    (Ideal.isHomogeneous_span_singleton _ ⟨0, dividedPowerIdempotent_mem_gradedPiece P n c⟩)

/-- Degree in the divided-power ideal is degree in the quiver Hecke algebra. -/
theorem mem_dividedPowerIdealModule_piece_iff
    {z : dividedPowerIdealModule P n c} {p : ℤ} :
    z ∈ (dividedPowerIdealModule P n c).grading.piece p ↔
      (z : QuiverHeckeAlgebra P n) ∈ gradedPiece P n p :=
  GradedModuleCat.mem_ofIdeal_piece_iff _

/-- The divided-power ideal is a projective object in the graded module category. -/
instance : Projective (dividedPowerIdealModule P n c) :=
  GradedModuleCat.projective_ofIdeal_span_singleton
    (isIdempotentElem_dividedPowerIdempotent P n c) _

/-- The normalized divided-power projective `P(c^(n))`, shifted up by `d_c * choose n 2`. -/
abbrev dividedPowerModule : GradedModuleCat (gradedPiece P n) :=
  (dividedPowerIdealModule P n c).shiftObj ((A.symmetrizer c : ℤ) * n.choose 2)

/-- The normalized degree differs from the algebra degree by `d_c * choose n 2`. -/
@[simp]
theorem mem_dividedPowerModule_piece_iff {z : dividedPowerModule P n c} {p : ℤ} :
    z ∈ (dividedPowerModule P n c).grading.piece p ↔
      (z : QuiverHeckeAlgebra P n) ∈
        gradedPiece P n (p - (A.symmetrizer c : ℤ) * n.choose 2) := by
  rw [GradedModuleCat.mem_shiftObj_piece_iff, mem_dividedPowerIdealModule_piece_iff]

/-- Normalization preserves projectivity of the divided-power module. -/
instance : Projective (dividedPowerModule P n c) :=
  GradedModuleCat.projective_shiftObj (dividedPowerIdealModule P n c) _

/-- The left ideal `Rₙ e(𝐢)` of a colour sequence `𝐢`, with the inherited grading: the graded
projective module `P(𝐢)`. -/
abbrev sequenceIdealModule (i : Fin n → I) : GradedModuleCat (gradedPiece P n) :=
  GradedModuleCat.ofIdeal (gradedPiece P n) (Ideal.span {e i})
    (Ideal.isHomogeneous_span_singleton _ ⟨0, e_mem_gradedPiece P i⟩)

/-- Degree in the sequence ideal is degree in the quiver Hecke algebra. -/
theorem mem_sequenceIdealModule_piece_iff {i : Fin n → I}
    {z : sequenceIdealModule P n i} {p : ℤ} :
    z ∈ (sequenceIdealModule P n i).grading.piece p ↔
      (z : QuiverHeckeAlgebra P n) ∈ gradedPiece P n p :=
  GradedModuleCat.mem_ofIdeal_piece_iff _

/-- The sequence ideal `Rₙ e(𝐢)` is a projective object in the graded module category. -/
instance (i : Fin n → I) : Projective (sequenceIdealModule P n i) :=
  GradedModuleCat.projective_ofIdeal_span_singleton (isIdempotentElem_e P n i) _

/-- **`P(cⁿ) ≅ ⊕ₐ P(c^(n))⟨d_c (n(n-1)/2 - 2|a|)⟩`.** As graded left `Rₙ`-modules, the
projective `Rₙ e(cⁿ)` is the direct sum, over the Artin exponents `a`, of the normalized
divided-power projective `P(c^(n))` shifted by `d_c (choose n 2 - 2|a|)`. These shifts are the
exponents of the quantum factorial `[n]_c!` in `q_c = q^(d_c)`, so on graded classes
`[P(cⁿ)] = [n]_c! [P(c^(n))]`. -/
theorem nonempty_iso_directSumObj_dividedPowerModule :
    Nonempty (sequenceIdealModule P n (fun _ => c) ≅
      GradedModuleCat.directSumObj (fun a : ArtinExponent n ↦
        (dividedPowerModule P n c).shiftObj
          ((A.symmetrizer c : ℤ) * ((n.choose 2 : ℤ) - 2 * ∑ r : Fin n, (a r : ℤ))))) := by
  classical
  obtain ⟨G, T, hG, hTG, hGT, hT, hGdeg, hTdeg⟩ := exists_homogeneous_splitting P n c
  let Ψ := (piSpanSingletonLinearEquiv hG hTG hGT hT
    (isIdempotentElem_dividedPowerIdempotent P n c)).trans
      (DirectSum.linearEquivFunOnFintype (QuiverHeckeAlgebra P n) (ArtinExponent n)
        (fun a ↦ (dividedPowerModule P n c).shiftObj
          ((A.symmetrizer c : ℤ) * ((n.choose 2 : ℤ) - 2 * ∑ r : Fin n, (a r : ℤ))))).symm
  refine ⟨GradedModuleCat.isoMk Ψ fun p x ↦ ?_⟩
  have hx : (x : QuiverHeckeAlgebra P n) * e (fun _ => c) = (x : QuiverHeckeAlgebra P n) :=
    (mem_span_singleton_iff_mul_eq_self (isIdempotentElem_e P n _)).1 x.property
  rw [mem_sequenceIdealModule_piece_iff, InternalGrading.directSum_piece,
    InternalGrading.mem_directSumPiece_iff,
    GradedAlgebra.mem_iff_forall_mul_mem_of_sum_mul_eq (gradedPiece P n) hGdeg hTdeg hGT hx]
  refine forall_congr' fun a ↦ ?_
  have hΨ : (Ψ x a : QuiverHeckeAlgebra P n) = x * G a := by
    rw [← coe_piSpanSingletonLinearEquiv_apply hG hTG hGT hT
      (isIdempotentElem_dividedPowerIdempotent P n c) x a]
    -- The direct-sum summands are the ideals `Rₙ e(c^(n))` up to the reducible shift wrappers,
    -- which block `DirectSum.linearEquivFunOnFintype_symm_coe` as a rewrite.
    exact congrArg Subtype.val (congrFun ((DirectSum.linearEquivFunOnFintype
      (QuiverHeckeAlgebra P n) (ArtinExponent n) _).apply_symm_apply _) a)
  rw [GradedModuleCat.mem_shiftObj_piece_iff, mem_dividedPowerModule_piece_iff, hΨ,
    show p - (A.symmetrizer c : ℤ) * ((n.choose 2 : ℤ) - 2 * ∑ r : Fin n, (a r : ℤ)) -
        (A.symmetrizer c : ℤ) * n.choose 2 =
      p + (A.symmetrizer c : ℤ) * (2 * ∑ r : Fin n, (a r : ℤ) - 2 * n.choose 2) by ring]

end TauCeti.KLR.QuiverHeckeAlgebra
