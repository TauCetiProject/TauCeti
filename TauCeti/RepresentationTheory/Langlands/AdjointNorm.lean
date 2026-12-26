/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
public import TauCeti.RepresentationTheory.Langlands.NormDiagonal

/-!
# The norm diagonal acts on the monodromy of an algebraic homomorphism by the norm

Let `d(r) = diag(√r, 1/√r)` be the norm diagonal in `SL₂(ℂ)` and let `e` be the upper matrix unit
in `Lie(SL₂)`. For every homomorphism `η : SL₂ → G` of affine groups over `ℂ`,

  `Ad(η(d(r))) dη(e) = r • dη(e)`.

With `r = ‖w‖` the norm of a Weil group element, this is the relation between the Weil group and
the monodromy operator `N = dη(e)` in a Weil–Deligne parameter. The homomorphism is given by the
bialgebra map `φ : O(G) → O(SL₂)`; its differential is `derivationComp φ` and its effect on points
is `BialgHom.mapDomain φ`. For `G = GLₙ` the relation is an identity of matrices.

## Main results

* `TauCeti.Langlands.adDerivation_normDiagonal`: the relation in `Lie(SL₂)`.
* `BialgHom.adDerivation_mapDomain_normDiagonal`: the relation for an algebraic homomorphism from
  `SL₂` to any affine group.
* `BialgHom.conj_tangentMatrix_normDiagonal`: the relation for `SL₂ → GLₙ`, in matrices.

## References

* B. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §2.1.
* T. Haines, *The stable Bernstein center and test functions for Shimura varieties*, §5.1.
-/

public section

open TauCeti TauCeti.Langlands

namespace TauCeti.Langlands

/-- The norm diagonal scales the upper root vector of `Lie(SL₂)` by the norm under the adjoint
action. -/
theorem adDerivation_normDiagonal (r : Units.posSubgroup ℝ) :
    Derivation.adDerivation ℂ
        ((SpecialLinear.counitPointsMulEquiv (R := ℂ) (B := ℂ) 2).symm (normDiagonal r))
        ((SpecialLinear.tangentLieEquivSl (R := ℂ) (B := ℂ) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)) =
      ((r.val : ℝ) : ℂ) • (SpecialLinear.tangentLieEquivSl (R := ℂ) (B := ℂ) 2).symm
        (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1) := by
  have hE : Matrix.single 0 1 1 = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine (SpecialLinear.adDerivation_eq_smul_iff 2 _ _ _).mpr ?_
  rw [MulEquiv.apply_symm_apply, ← SpecialLinear.tangentLieEquivSl_apply, LieEquiv.apply_symm_apply,
    LieAlgebra.SpecialLinear.val_single, hE]
  exact normDiagonal_conj_upper r

end TauCeti.Langlands

namespace BialgHom

/-- For an algebraic homomorphism `η` from `SL₂` to an affine group, given by the bialgebra map
`φ`, the adjoint action of `η(diag(√r, 1/√r))` scales `dη(e)` by `r`. -/
theorem adDerivation_mapDomain_normDiagonal {A : Type*} [CommRing A] [HopfAlgebra ℂ A]
    (φ : A →ₐc[ℂ] SpecialLinear.coordinateHopfAlgebra ℂ 2) (r : Units.posSubgroup ℝ) :
    Derivation.adDerivation ℂ
        (BialgHom.mapDomain (A := Bialgebra.CounitAlgebra ℂ A ℂ) φ
          ((SpecialLinear.counitPointsMulEquiv (R := ℂ) (B := ℂ) 2).symm (normDiagonal r)))
        (derivationComp (B := ℂ) φ ((SpecialLinear.tangentLieEquivSl (R := ℂ) (B := ℂ) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1))) =
      ((r.val : ℝ) : ℂ) • derivationComp (B := ℂ) φ
        ((SpecialLinear.tangentLieEquivSl (R := ℂ) (B := ℂ) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)) := by
  rw [← derivationComp_adDerivation, adDerivation_normDiagonal, map_smul]

/-- For an algebraic homomorphism `η : SL₂ → GLₙ`, given by the bialgebra map `φ`, conjugation by
the matrix `η(diag(√r, 1/√r))` scales the matrix `dη(e)` by `r`. -/
theorem conj_tangentMatrix_normDiagonal {n : ℕ}
    (φ : GeneralLinear.coordinateHopfAlgebra ℂ n →ₐc[ℂ] SpecialLinear.coordinateHopfAlgebra ℂ 2)
    (r : Units.posSubgroup ℝ) :
    (GeneralLinear.counitPointsMulEquiv (R := ℂ) (B := ℂ) n
        (BialgHom.mapDomain
          (A := Bialgebra.CounitAlgebra ℂ (GeneralLinear.coordinateHopfAlgebra ℂ n) ℂ) φ
          ((SpecialLinear.counitPointsMulEquiv (R := ℂ) (B := ℂ) 2).symm (normDiagonal r)))).val *
      GeneralLinear.tangentMatrix n (derivationComp (B := ℂ) φ
        ((SpecialLinear.tangentLieEquivSl (R := ℂ) (B := ℂ) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1))) *
      (GeneralLinear.counitPointsMulEquiv (R := ℂ) (B := ℂ) n
        (BialgHom.mapDomain
          (A := Bialgebra.CounitAlgebra ℂ (GeneralLinear.coordinateHopfAlgebra ℂ n) ℂ) φ
          ((SpecialLinear.counitPointsMulEquiv (R := ℂ) (B := ℂ) 2).symm (normDiagonal r))))⁻¹.val =
      ((r.val : ℝ) : ℂ) • GeneralLinear.tangentMatrix n (derivationComp (B := ℂ) φ
        ((SpecialLinear.tangentLieEquivSl (R := ℂ) (B := ℂ) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1))) := by
  rw [← GeneralLinear.tangentMatrix_adDerivation, adDerivation_mapDomain_normDiagonal, map_smul]

end BialgHom
