/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.GradedFinite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Projective

/-!
# Projectivity over the coefficients of cyclotomic quiver Hecke algebras

The cyclotomic algebra on finitely many colours and each of its content blocks are finite
projective over the coefficient ring. This follows by restricting scalars along the
successive initial-block actions, starting with the ground ring on zero strands. For
homogeneous parameters, each homogeneous piece of the algebra and of each block is projective.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.5 and Remark 4.20(ii).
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

/-- A fixed-content cyclotomic block is projective over the coefficient ring. -/
instance instProjectiveContent {n : ℕ} (ν : I →₀ ℕ) :
    Module.Projective k
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν).Corner :=
  let h := isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) ν
  Module.Projective.of_split h.cornerValLinearMap h.compressLinearMap
    h.compressLinearMap_comp_cornerValLinearMap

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

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
