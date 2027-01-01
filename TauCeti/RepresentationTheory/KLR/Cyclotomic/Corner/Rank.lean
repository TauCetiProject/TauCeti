/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.SequenceCorner
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Scalars
public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Homogeneous
public import TauCeti.Algebra.Module.GradedModule.Basis
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.GradedModule.Finite.Rank
import TauCeti.RingTheory.Idempotents.Corner.Grading
import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Grading
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Graded ranks of cyclotomic sequence corners

The graded dimensions of the individual corners `e(j) R^Λₙ e(i)` give the entries of the
pairing on sequence projectives. They are independent of the field and of the homogeneous
parameters. As for fixed-content blocks, we compare ranks over Rouquier's universal
coefficient ring. Compression by the two degree-zero idempotents splits the corner off
the algebra, and commutes with specialization even when the coefficient map is nonflat.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §§4 and 6.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra (e)

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) {n : ℕ} (i j : Fin n → I)

private abbrev cornerProj :=
  isProj_mulLeftRight_cornerSubmodule k (isIdempotentElem_mkAlgHom_e P n Λ j)
    (isIdempotentElem_mkAlgHom_e P n Λ i)

section Grading

variable [DirectSum.Decomposition (gradedPiece P n Λ)]

/-- The grading inherited by the cyclotomic corner from source sequence `i` to target `j`. -/
def sequenceCornerGrading :
    InternalGrading k (cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))) ℤ :=
  (InternalGrading.ofDecomposition (gradedPiece P n Λ)).submodule _
    ((InternalGrading.isHomogeneous_ofDecomposition_piece_iff _ _).2
      (isHomogeneous_cornerSubmodule (mkAlgHom_e_mem_gradedPiece j)
        (mkAlgHom_e_mem_gradedPiece i)))

/-- The degree of a corner element is measured in the ambient cyclotomic algebra. -/
@[simp]
theorem mem_sequenceCornerGrading_piece_iff {d : ℤ}
    {x : cornerSubmodule k (mkAlgHom (Λ := Λ) (e (P := P) j)) (mkAlgHom (e i))} :
    x ∈ (sequenceCornerGrading P Λ i j).piece d ↔
      (x : CyclotomicQuiverHeckeAlgebra P n Λ) ∈ gradedPiece P n Λ d := by
  rw [sequenceCornerGrading, InternalGrading.mem_submodule_piece,
    InternalGrading.ofDecomposition_piece]

private theorem map_cornerProj_gradedPiece (d : ℤ) :
    (gradedPiece P n Λ d).map (cornerProj P Λ i j).codRestrict =
      (sequenceCornerGrading P Λ i j).piece d := by
  ext x
  rw [Submodule.mem_map, mem_sequenceCornerGrading_piece_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.IsProj.codRestrict_apply, LinearMap.mulLeftRight_apply]
    simpa only [zero_add, add_zero] using SetLike.mul_mem_graded
      (SetLike.mul_mem_graded (mkAlgHom_e_mem_gradedPiece j) hy) (mkAlgHom_e_mem_gradedPiece i)
  · exact fun hx ↦ ⟨x, hx, LinearMap.IsProj.codRestrict_apply_cod _ _⟩

/-- Each degree of a cyclotomic sequence corner is finite over the coefficients. -/
instance instFiniteSequenceCornerPiece (d : ℤ) :
    Module.Finite k ((sequenceCornerGrading P Λ i j).piece d) := by
  apply +allowSynthFailures InternalGrading.moduleFinite_piece
  rw [cornerSubmodule_def]
  infer_instance

/-- Each degree of a cyclotomic sequence corner is projective over the coefficients. -/
instance instProjectiveSequenceCornerPiece (d : ℤ) :
    Module.Projective k ((sequenceCornerGrading P Λ i j).piece d) := by
  have h := cornerProj P Λ i j
  let := Module.Projective.of_split (cornerSubmodule k (mkAlgHom (Λ := Λ)
    (e (P := P) j)) (mkAlgHom (e i))).subtype h.codRestrict
    (LinearMap.ext fun x ↦ h.codRestrict_apply_cod x)
  exact Module.Projective.directSum_iff.mp (Module.Projective.of_equiv'
    (DirectSum.decomposeLinearEquiv (sequenceCornerGrading P Λ i j).piece)) d

section BaseChange

variable [Algebra k k'] {P} {P' : Parameters A k'}
  {Λ} [DirectSum.Decomposition (gradedPiece P' n Λ)] (hP : P.map (algebraMap k k') = P')

/-- The scalar-extension comparison on sequence corners preserves each homogeneous piece. -/
theorem map_baseChange_sequenceCornerGrading_piece (d : ℤ) :
    (((sequenceCornerGrading P Λ i j).piece d).baseChange k').map
      (baseChangeSequenceCornerEquiv hP j i).toLinearMap =
        (sequenceCornerGrading P' Λ i j).piece d := by
  have hcomp : (baseChangeSequenceCornerEquiv (Λ := Λ) hP j i).toLinearMap.comp
      ((cornerProj P Λ i j).codRestrict.baseChange k') =
      (cornerProj P' Λ i j).codRestrict.comp (baseChangeAlgEquiv hP).toLinearMap := by
    apply LinearMap.ext_one_tmul
    intro x
    apply Subtype.ext
    simp [LinearMap.mulLeftRight_apply]
  rw [← map_cornerProj_gradedPiece, Submodule.baseChange_map, ← Submodule.map_comp, hcomp,
    Submodule.map_comp, map_baseChange_gradedPiece, map_cornerProj_gradedPiece]

/-- Extension of scalars commutes with taking a degree of a cyclotomic sequence corner. -/
def sequenceCornerPieceBaseChangeEquiv (d : ℤ) :
    k' ⊗[k] (sequenceCornerGrading P Λ i j).piece d ≃ₗ[k']
      (sequenceCornerGrading P' Λ i j).piece d :=
  (sequenceCornerGrading P Λ i j).isInternal.summandBaseChangeEquiv
    (baseChangeSequenceCornerEquiv hP j i) (map_baseChange_sequenceCornerGrading_piece i j hP d)

/-- On pure tensors the degreewise comparison agrees with the full corner comparison. -/
@[simp]
theorem coe_sequenceCornerPieceBaseChangeEquiv_tmul (d : ℤ) (a : k')
    (x : (sequenceCornerGrading P Λ i j).piece d) :
    (sequenceCornerPieceBaseChangeEquiv i j hP d (a ⊗ₜ[k] x) :
      cornerSubmodule k' (mkAlgHom (Λ := Λ) (e (P := P') j)) (mkAlgHom (e i))) =
        baseChangeSequenceCornerEquiv hP j i (a ⊗ₜ[k] (x : _)) := by
  rw [sequenceCornerPieceBaseChangeEquiv, DirectSum.IsInternal.coe_summandBaseChangeEquiv_tmul]

end BaseChange

end Grading

variable [Fact P.IsHomogeneous]

private local instance : Fact (Parameters.universalHomogeneous A).IsHomogeneous :=
  ⟨Parameters.isHomogeneous_universalHomogeneous A⟩

/-- The rank of a corner in a given degree at any prime equals its generic rank over
the universal homogeneous coefficient ring. -/
private theorem rankAtStalk_sequenceCornerPiece_eq_universalHomogeneous
    (d : ℤ) (p : PrimeSpectrum k) :
    Module.rankAtStalk ((sequenceCornerGrading P Λ i j).piece d) p =
      Module.finrank (HomogeneousCoefficients A)
        ((sequenceCornerGrading (Parameters.universalHomogeneous A) Λ i j).piece d) := by
  let : Algebra (HomogeneousCoefficients A) k := P.homogeneousSpecialization.toAlgebra
  have hP : (Parameters.universalHomogeneous A).map (algebraMap (HomogeneousCoefficients A) k) =
      P := by
    rw [RingHom.algebraMap_toAlgebra]
    exact P.map_universalHomogeneous_homogeneousSpecialization_of_isHomogeneous Fact.out
  rw [Module.rankAtStalk_eq_of_equiv
    (sequenceCornerPieceBaseChangeEquiv (Λ := Λ) i j hP d).symm,
    Module.rankAtStalk_baseChange (M :=
      ↥((sequenceCornerGrading (Parameters.universalHomogeneous A) Λ i j).piece d)) p,
    Module.rankAtStalk_eq_finrank_of_isDomain]

/-- The degreewise ranks of a sequence corner agree across all homogeneous specializations
and all choices of primes. -/
theorem rankAtStalk_sequenceCornerPiece_eq (P' : Parameters A k') [Fact P'.IsHomogeneous]
    (d : ℤ) (p : PrimeSpectrum k) (p' : PrimeSpectrum k') :
    Module.rankAtStalk ((sequenceCornerGrading P Λ i j).piece d) p =
      Module.rankAtStalk ((sequenceCornerGrading P' Λ i j).piece d) p' := by
  rw [rankAtStalk_sequenceCornerPiece_eq_universalHomogeneous,
    rankAtStalk_sequenceCornerPiece_eq_universalHomogeneous]

/-- The graded dimension of the cyclotomic sequence corner from `i` to `j` is independent
of the field and of the homogeneous parameters. -/
theorem gradedDimension_sequenceCorner_eq {K K' : Type*} [Field K] [Field K']
    (Q : Parameters A K) (Q' : Parameters A K') [Fact Q.IsHomogeneous] [Fact Q'.IsHomogeneous] :
    gradedDimension K (fun d ↦ (sequenceCornerGrading Q Λ i j).piece d)
        (sequenceCornerGrading Q Λ i j).hasFiniteLaurentSupport =
      gradedDimension K' (fun d ↦ (sequenceCornerGrading Q' Λ i j).piece d)
        (sequenceCornerGrading Q' Λ i j).hasFiniteLaurentSupport := by
  ext d
  rw [coeff_gradedDimension, coeff_gradedDimension]
  apply congrArg Nat.cast
  simpa only [Module.rankAtStalk_eq_finrank_of_isDomain] using
    rankAtStalk_sequenceCornerPiece_eq Q Λ i j Q' d ⊥ ⊥

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
