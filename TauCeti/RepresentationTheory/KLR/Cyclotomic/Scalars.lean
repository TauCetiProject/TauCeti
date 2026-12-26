/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.GradedFinite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Projective
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Projective

/-!
# Cyclotomic quiver Hecke algebras over their coefficient rings

The cyclotomic algebra on finitely many colours and each of its content blocks are finite
projective over the coefficient ring. This follows by restricting scalars along the
successive initial-block actions, starting with the ground ring on zero strands. The content
blocks are idempotent corners, so their projectivity is the general instance
`IsIdempotentElem.projective_corner`. For homogeneous parameters, each homogeneous piece of
the algebra and of each block is projective.

Each fixed-content block has the same rank at every prime of every coefficient ring for a
fixed Cartan datum, content and cyclotomic weight. Base change identifies its rank at a prime
with the rank at the corresponding prime of the universal parameter ring. That ring is a domain,
and the universal block is finite projective, so its rank equals its rank at the zero prime.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.5 and Remark 4.20(ii), for projectivity by induction.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3, for universal parameters.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ}

/-- Cyclotomic quiver Hecke algebras on finitely many colours are projective over their
coefficient ring, for all parameters. -/
instance instProjectiveCoefficients (n : ℕ) :
    Module.Projective k (CyclotomicQuiverHeckeAlgebra P n Λ) := by
  induction n with
  | zero => exact Module.Projective.of_equiv' (zeroStrandAlgEquiv P Λ).symm.toLinearEquiv
  | succ n ih =>
    let := initialBlockModule P Λ n (n + 1) (Nat.le_succ n)
    let := initialBlockModule_isScalarTower P Λ n (n + 1) (Nat.le_succ n)
    let : Module.Projective k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ :=
      Module.Projective.of_equiv' (MulOpposite.opLinearEquiv k)
    let := projective_initialBlockModule P Λ n
    exact Module.Projective.trans k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ _

/-- For homogeneous parameters, each degree of the cyclotomic algebra is projective over the
coefficient ring. -/
instance instProjectiveGradedPiece [Fact P.IsHomogeneous] (n : ℕ) (d : ℤ) :
    Module.Projective k (gradedPiece P n Λ d) :=
  Module.Projective.directSum_iff.mp
    (Module.Projective.of_equiv' (DirectSum.decomposeLinearEquiv (gradedPiece P n Λ))) d

/-- For homogeneous parameters, each degree of a fixed-content cyclotomic block is projective
over the coefficient ring. -/
instance instProjectiveContentGradedPiece [Fact P.IsHomogeneous] {n : ℕ} (ν : I →₀ ℕ) (d : ℤ) :
    Module.Projective k (contentGradedPiece P Λ (n := n) ν d) :=
  Module.Projective.directSum_iff.mp
    (Module.Projective.of_equiv'
      (DirectSum.decomposeLinearEquiv (contentGradedPiece P Λ (n := n) ν))) d

variable (P Λ)

/-- The rank of a fixed-content cyclotomic block at any prime is the generic rank of the
universal block. It is therefore independent of the coefficient ring and the parameters. -/
theorem rankAtStalk_content_eq_universal (n : ℕ) (ν : I →₀ ℕ) (p : PrimeSpectrum k) :
    Module.rankAtStalk
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (Λ := Λ) (n := n) ν).Corner p =
      Module.rankAtStalk (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := Parameters.universal A) (Λ := Λ) (n := n) ν).Corner
        ⟨(⊥ : Ideal (UniversalCoefficients A)), Ideal.isPrime_bot⟩ := by
  let : Algebra (UniversalCoefficients A) k := P.specialization.toAlgebra
  have hP : (Parameters.universal A).map (algebraMap (UniversalCoefficients A) k) = P := by
    rw [RingHom.algebraMap_toAlgebra, Parameters.map_universal_specialization]
  rw [Module.rankAtStalk_eq_of_equiv
    (contentBaseChangeAlgEquiv (n := n) (Λ := Λ) hP ν).symm.toLinearEquiv,
    Module.rankAtStalk_baseChange]
  exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat _ bot_le).symm

/-- Fixed-content cyclotomic blocks for two parameter families over arbitrary coefficient rings
have equal ranks at every pair of primes. -/
theorem rankAtStalk_content_eq {k' : Type*} [CommRing k'] (P' : Parameters A k')
    (n : ℕ) (ν : I →₀ ℕ) (p : PrimeSpectrum k) (p' : PrimeSpectrum k') :
    Module.rankAtStalk
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (Λ := Λ) (n := n) ν).Corner p =
      Module.rankAtStalk
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (Λ := Λ) (n := n) ν).Corner p' :=
  (rankAtStalk_content_eq_universal P Λ n ν p).trans
    (rankAtStalk_content_eq_universal P' Λ n ν p').symm

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
