/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal.Complex
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal.Matrix
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal.Rotation
public import TauCeti.RepresentationTheory.GKModule.Compatible.Constructions
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Orthogonal
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Topology.Algebra.Matrix.OrthogonalGroup.FinTwo

/-!
# Compatibility of the action of `O(2)` with the action of `𝔤𝔩₂(ℂ)`

The rotation `r_θ = exp(θJ)`, `J = !![0, 1; -1, 0]`, acts on the compact weight vector `v_ℓ` by
`e^{iℓθ}`, and `J` acts on it by `iℓ`. This file proves the resulting statement for the whole
`(𝔤𝔩₂(ℂ), O(2))`-module of compact weights, `TauCeti.CompactWeightModule.gkModule k μ`: its action
of `O(2)` is smooth, and its differential at `1` is the action of the Lie algebra of `O(2)` through
the differentiated inclusion `TauCeti.orthogonalLieInclusion` in `𝔤𝔩₂(ℂ)`. So it is compatible in
the sense of `TauCeti.GKModule.IsCompatible`. The smoothness is on both components of `O(2)`, where
`g` acts on `v_ℓ` by `z(g) ^ (ε ℓ) v_{ε ℓ}`, `ε = det g`.

The characters `TauCeti.orthogonalSignChar δ` of `O(2)` are locally constant
(`TauCeti.isLocallyConstant_orthogonalSignChar`), so they give twists that are again compatible
(`TauCeti.GKModule.IsCompatible.charTwist_of_isLocallyConstant`).

## Main results

* `TauCeti.orthogonalLieInclusion_fin_two`: `Lie O(2)` maps into the real multiples of `J`.
* `TauCeti.orthogonalLieInclusion_orthogonalRotationTangent`: the tangent vector of the rotations
  maps to `J`.
* `TauCeti.CompactWeightModule.isCompatible_gkModule`: the `(𝔤𝔩₂(ℂ), O(2))`-module of compact
  weights is compatible.
* `TauCeti.CompactWeightModule.isCompatible_of_coe_ρ_apply_eq`: so is every `(𝔤𝔩₂(ℂ), O(2))`-module
  on a Lie submodule of it with the action of `O(2)` twisted by `det^δ`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

open Complex Manifold Matrix
open scoped ContDiff Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti

/-- **`Lie O(2)` maps into the real multiples of `J`**: a tangent vector `ξ` to `O(2)` at `1`, with
real matrix `!![0, a; -a, 0]`, maps to `a J` in `𝔤𝔩₂(ℂ)`, `J = !![0, 1; -1, 0]`. -/
theorem orthogonalLieInclusion_fin_two
    (ξ : GroupLieAlgebra (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (orthogonalGroup (Fin 2) ℝ)) :
    orthogonalLieInclusion (Fin 2) ξ =
      (((Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) :
        ℂ) • gl2RotationGenerator := by
  rw [orthogonalLieInclusion_apply, lieAlgebraEquiv_orthogonalGroup_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2RotationGenerator_def]

/-- The differentiated inclusion `Lie O(2) → 𝔤𝔩₂(ℂ)` sends the tangent vector of the rotations to
`J`. -/
theorem orthogonalLieInclusion_orthogonalRotationTangent :
    orthogonalLieInclusion (Fin 2) orthogonalRotationTangent = gl2RotationGenerator := by
  have hsm : MDifferentiableAt (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ))
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      (Complex.ofRealAm.mapMatrix (m := Fin 2)).toLinearMap.toContinuousLinearMap
    have hL : (fun g : orthogonalGroup (Fin 2) ℝ ↦
        (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ)) = L ∘ Subtype.val := by
      funext g
      simp [L, coe_orthogonalComplexMatrix]
    rw [hL]
    exact (L.contMDiff.comp Unitary.contMDiff_val).mdifferentiable (by simp) 1
  rw [← mfderiv_orthogonalComplexMatrix_one_apply]
  refine (hasDerivAt_comp_orthogonalRotation hsm).unique ?_
  have h : (fun θ : ℝ ↦ (orthogonalComplexMatrix (orthogonalRotation θ) :
      Matrix (Fin 2) (Fin 2) ℂ)) = fun θ ↦ (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin θ : ℂ) • gl2RotationGenerator := by
    funext θ
    rw [coe_orthogonalComplexMatrix, coe_orthogonalRotation, gl2RotationGenerator_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  simpa using ((Real.hasDerivAt_cos 0).ofReal_comp.smul_const
    (1 : Matrix (Fin 2) (Fin 2) ℂ)).fun_add
      ((Real.hasDerivAt_sin 0).ofReal_comp.smul_const gl2RotationGenerator)

namespace CompactWeightModule

variable {k μ : ℂ}

/-! ### Matrix coefficients as polynomials in the matrix entries -/

/-- The polynomial in the entries of a real matrix that restricts to `z(g) ^ ℓ` on `O(2)`. -/
private def phasePoly (ℓ : ℤ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((M 0 0 : ℂ) - I * (M 1 0 : ℂ)) ^ ℓ.toNat * ((M 0 0 : ℂ) + I * (M 1 0 : ℂ)) ^ (-ℓ).toNat

private theorem phasePoly_coe (ℓ : ℤ) (g : orthogonalGroup (Fin 2) ℝ) :
    phasePoly ℓ g = orthogonalPhase g ^ ℓ := by
  rw [phasePoly, ← inv_orthogonalPhase, ← orthogonalPhase_def]
  obtain ⟨n, rfl | rfl⟩ := ℓ.eq_nat_or_neg <;> simp

/-- The matrix coefficient of `v_ℓ`, for a functional with values `c` at `v_ℓ` and `d` at
`v_{-ℓ}`, as a polynomial in the entries: `(1 + det) / 2` and `(1 - det) / 2` are the indicator
functions of the two components of `O(2)`. -/
private def coeffPoly (ℓ : ℤ) (c d : ℂ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  (1 + ((M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0)) / 2 * phasePoly ℓ M * c +
    (1 - ((M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0)) / 2 * phasePoly (-ℓ) M * d

private theorem apply_orthogonalRep_weightVector (f : Module.Dual ℂ (CompactWeightModule k μ))
    (ℓ : ℤ) (g : orthogonalGroup (Fin 2) ℝ) :
    f (orthogonalRep k μ g (weightVector k μ ℓ)) =
      coeffPoly ℓ (f (weightVector k μ ℓ)) (f (weightVector k μ (-ℓ))) g := by
  have hdet : ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
        ((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) := by
    rw [det_fin_two]
    push_cast
    ring
  rw [orthogonalRep_weightVector, map_smul, smul_eq_mul, coeffPoly, hdet, phasePoly_coe,
    phasePoly_coe]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with hg | hg
  · rw [orthogonalSign_of_det_eq_one hg, hg]
    norm_num
  · rw [orthogonalSign_of_det_eq_neg_one hg, hg]
    norm_num

private theorem contDiff_coeffPoly (ℓ : ℤ) (c d : ℂ) : ContDiff ℝ ∞ (coeffPoly ℓ c d) := by
  have h (i j : Fin 2) : ContDiff ℝ ∞ fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M i j : ℂ) :=
    (ofRealCLM.comp (entryLinearMap ℝ ℝ i j).toContinuousLinearMap).contDiff
  unfold coeffPoly phasePoly
  fun_prop

/-- The derivative of the matrix coefficient at `1` along `a J`: only the rotation component
contributes, and `z(1 + t a J) = 1 + i a t` gives the factor `i ℓ a`. -/
private theorem fderiv_coeffPoly (ℓ : ℤ) (c d : ℂ) (a : ℝ) :
    fderiv ℝ (coeffPoly ℓ c d) 1 !![0, a; -a, 0] = a * (I * ℓ * c) := by
  rw [← ((contDiff_coeffPoly ℓ c d).differentiable (by simp) 1).lineDeriv_eq_fderiv, lineDeriv]
  have hF : (fun t : ℝ ↦ coeffPoly ℓ c d (1 + t • !![0, a; -a, 0])) = fun t : ℝ ↦
      (1 + (1 + (t * a : ℂ) ^ 2)) / 2 *
        ((1 + I * a * t) ^ ℓ.toNat * (1 - I * a * t) ^ (-ℓ).toNat) * c +
      (1 - (1 + (t * a : ℂ) ^ 2)) / 2 *
        ((1 + I * a * t) ^ (-ℓ).toNat * (1 - I * a * t) ^ (- -ℓ).toNat) * d := by
    funext t
    simp [coeffPoly, phasePoly]
    ring
  have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := ofRealCLM.hasDerivAt
  have hs : HasDerivAt (fun t : ℝ ↦ (1 + (t * a : ℂ) ^ 2)) 0 0 := by
    simpa using ((ht.mul_const (a : ℂ)).fun_pow 2).const_add 1
  have hu (n : ℕ) : HasDerivAt (fun t : ℝ ↦ (1 + I * a * t : ℂ) ^ n) (n * (I * a)) 0 := by
    simpa using ((ht.const_mul (I * a)).const_add 1).fun_pow n
  have hw (n : ℕ) : HasDerivAt (fun t : ℝ ↦ (1 - I * a * t : ℂ) ^ n) (n * (-(I * a))) 0 := by
    simpa using ((ht.const_mul (I * a)).const_sub 1).fun_pow n
  have hℓ : ((ℓ.toNat : ℤ) : ℂ) - (((-ℓ).toNat : ℤ) : ℂ) = ℓ := by
    exact_mod_cast Int.toNat_sub_toNat_neg ℓ
  have h₁ := (((hs.const_add 1).div_const 2).fun_mul
    ((hu ℓ.toNat).fun_mul (hw (-ℓ).toNat))).mul_const c
  have h₂ := (((hs.const_sub 1).div_const 2).fun_mul
    ((hu (-ℓ).toNat).fun_mul (hw (- -ℓ).toNat))).mul_const d
  rw [hF, (h₁.fun_add h₂).deriv]
  push_cast at hℓ
  simp only [ofReal_zero]
  linear_combination (a * I * c) * hℓ

/-! ### Compatibility -/

/-- **The `(𝔤𝔩₂(ℂ), O(2))`-module of compact weights is compatible**: the action of `O(2)` is smooth
with differential the action of `Lie O(2) ⊆ 𝔤𝔩₂(ℂ)`. On `v_ℓ` this says that the derivative of
`r_θ v_ℓ = e^{iℓθ} v_ℓ` at `θ = 0` is `J v_ℓ = iℓ v_ℓ`. -/
theorem isCompatible_gkModule (k μ : ℂ) :
    (gkModule k μ).IsCompatible (orthogonalLieInclusion (Fin 2)) := by
  refine .of_span_eq_top (weightBasis k μ).span_eq ?_ ?_
  · rintro f _ ⟨ℓ, rfl⟩
    simp only [gkModule_ρ, weightBasis_apply, apply_orthogonalRep_weightVector]
    exact (contDiff_coeffPoly ℓ _ _).contMDiff.comp Unitary.contMDiff_val
  · rintro f _ ⟨ℓ, rfl⟩ ξ
    have h := mfderiv_congr (I := Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (I' := 𝓘(ℝ, ℂ))
      (x := 1) (f := fun g ↦ f ((gkModule k μ).ρ g (weightBasis k μ ℓ)))
      (f' := fun g : orthogonalGroup (Fin 2) ℝ ↦
        coeffPoly ℓ (f (weightVector k μ ℓ)) (f (weightVector k μ (-ℓ))) g)
      (funext fun g ↦ by rw [weightBasis_apply, gkModule_ρ, apply_orthogonalRep_weightVector])
    refine ((DFunLike.congr_fun h ξ).trans (Unitary.mfderiv_comp_val_one_apply
      ((contDiff_coeffPoly ℓ _ _).differentiable (by simp) 1) ξ)).trans ?_
    rw [weightBasis_apply, lieAlgebraEquiv_orthogonalGroup_fin_two, orthogonalLieInclusion_fin_two,
      smul_lie, lie_gl2RotationGenerator_weightVector, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact fderiv_coeffPoly _ _ _ _

/-- **Compatibility of the modules of compact weight vectors.** Let `P` be a
`(𝔤𝔩₂(ℂ), O(2))`-module on a Lie submodule of `TauCeti.CompactWeightModule k μ`, on which `O(2)`
acts by the twist by `det^δ` of `TauCeti.CompactWeightModule.orthogonalRep k μ`. Then `P` is
compatible, since `det^δ` is locally constant. -/
theorem isCompatible_of_coe_ρ_apply_eq {δ : ZMod 2}
    {N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)}
    {P : GKModule (orthogonalAd (Fin 2)) N}
    (hP : ∀ g (v : N), (P.ρ g v : CompactWeightModule k μ) =
      ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k μ g v) :
    P.IsCompatible (orthogonalLieInclusion (Fin 2)) :=
  ((isCompatible_gkModule k μ).charTwist_of_isLocallyConstant
    (isLocallyConstant_orthogonalSignChar δ)).of_injective
    ⟨N.incl, fun g v ↦ by
      rw [GKModule.charTwist_ρ, gkModule_ρ, Representation.charTwist_apply_apply,
        coe_orthogonalSignChar_apply]
      exact hP g v⟩
    Subtype.val_injective

end CompactWeightModule

end TauCeti
