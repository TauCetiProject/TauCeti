/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Scalars
public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Homogeneous
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.BaseChange.Grading
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Graded ranks of cyclotomic quiver Hecke blocks

For a fixed Cartan datum, cyclotomic weight and content, each degree of the cyclotomic
block has the same rank at every prime for every homogeneous parameter family. In particular
the graded dimension over a field is independent of the characteristic and the parameters.

The universal homogeneous coefficient ring is a domain. The homogeneous pieces over it
are finite projective by the projectivity argument of Kang and Kashiwara, so their ranks
pull back along arbitrary specializations, including reduction modulo a prime. This refines
the total rank comparison in `Cyclotomic.Scalars` using `contentGradedPieceBaseChangeEquiv`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.5 and Remark 4.20(ii).
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3, for universal parameters.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k k' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} (P : Parameters A k) (P' : Parameters A k')
  [Fact P.IsHomogeneous] [Fact P'.IsHomogeneous] (Λ : I → ℕ)

/-- The rank of a homogeneous piece at any prime is its generic rank over the universal
homogeneous coefficient ring. -/
theorem rankAtStalk_contentGradedPiece_eq_universalHomogeneous (n : ℕ) (ν : I →₀ ℕ) (d : ℤ)
    (p : PrimeSpectrum k) :
    Module.rankAtStalk (contentGradedPiece P Λ (n := n) ν d) p =
      Module.finrank (HomogeneousCoefficients A)
        (contentGradedPiece (Parameters.universalHomogeneous A) Λ (n := n) ν d) := by
  let : Algebra (HomogeneousCoefficients A) k := P.homogeneousSpecialization.toAlgebra
  have : Fact (Parameters.universalHomogeneous A).IsHomogeneous :=
    ⟨Parameters.isHomogeneous_universalHomogeneous A⟩
  have hP : (Parameters.universalHomogeneous A).map (algebraMap (HomogeneousCoefficients A) k) =
      P := by
    rw [RingHom.algebraMap_toAlgebra]
    exact P.map_universalHomogeneous_homogeneousSpecialization_of_isHomogeneous Fact.out
  rw [Module.rankAtStalk_eq_of_equiv
    (contentGradedPieceBaseChangeEquiv (n := n) (Λ := Λ) hP ν d).symm,
    Module.rankAtStalk_baseChange (M :=
      ↥(contentGradedPiece (Parameters.universalHomogeneous A) Λ (n := n) ν d)) p,
    Module.rankAtStalk_eq_finrank_of_isDomain]

/-- Homogeneous cyclotomic blocks over any two coefficient rings have equal ranks in each
degree at any pair of primes. -/
theorem rankAtStalk_contentGradedPiece_eq (n : ℕ) (ν : I →₀ ℕ) (d : ℤ)
    (p : PrimeSpectrum k) (p' : PrimeSpectrum k') :
    Module.rankAtStalk (contentGradedPiece P Λ (n := n) ν d) p =
      Module.rankAtStalk (contentGradedPiece P' Λ (n := n) ν d) p' := by
  rw [rankAtStalk_contentGradedPiece_eq_universalHomogeneous,
    rankAtStalk_contentGradedPiece_eq_universalHomogeneous]

/-- The Laurent polynomial giving the graded dimension of a cyclotomic block is independent
of the field and of the homogeneous parameters. -/
theorem gradedDimension_contentGradedPiece_eq {K K' : Type*} [Field K] [Field K']
    (Q : Parameters A K) (Q' : Parameters A K') [Fact Q.IsHomogeneous] [Fact Q'.IsHomogeneous]
    (n : ℕ) (ν : I →₀ ℕ) :
    gradedDimension K (fun d => contentGradedPiece Q Λ (n := n) ν d)
        (hasFiniteLaurentSupport_contentGradedPiece Q Λ ν) =
      gradedDimension K' (fun d => contentGradedPiece Q' Λ (n := n) ν d)
        (hasFiniteLaurentSupport_contentGradedPiece Q' Λ ν) := by
  ext d
  rw [coeff_gradedDimension, coeff_gradedDimension]
  apply congrArg Nat.cast
  simpa only [Module.rankAtStalk_eq_finrank_of_isDomain] using
    rankAtStalk_contentGradedPiece_eq Q Q' Λ n ν d ⊥ ⊥

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
