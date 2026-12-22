/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.ComplexOrthogonal
public import TauCeti.RepresentationTheory.GKModule.Compatible.Constructions
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Orthogonal
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Compatibility of the action of `O(2)` with the action of `𝔤𝔩₂(ℂ)`

The rotation `r_θ = exp(θJ)`, `J = !![0, 1; -1, 0]`, acts on the compact weight vector `v_ℓ` by
`e^{iℓθ}`, and `J` acts on it by `iℓ`. This file proves the resulting statement for the whole
`(𝔤𝔩₂(ℂ), O(2))`-module of compact weights, `TauCeti.CompactWeightModule.gkModule k μ`: its action
of `O(2)` is smooth, and its differential at `1` is the action of the Lie algebra of `O(2)` through
the differentiated inclusion `TauCeti.orthogonalLieInclusion` in `𝔤𝔩₂(ℂ)`. So it is compatible in
the sense of `TauCeti.GKModule.IsCompatible`. The smoothness is on both components of `O(2)`, where
`g` acts on `v_ℓ` by `z(g) ^ (ε ℓ) v_{ε ℓ}`, `ε = det g`.

The locally constant characters `TauCeti.orthogonalSignChar δ` of `O(2)` give twists that are again
compatible (`TauCeti.GKModule.IsCompatible.charTwist_of_isLocallyConstant`).

## Main results

* `TauCeti.orthogonalLieInclusion_fin_two`: `Lie O(2)` maps to the multiples of `J`.
* `TauCeti.CompactWeightModule.isCompatible_gkModule`: the `(𝔤𝔩₂(ℂ), O(2))`-module of compact
  weights is compatible.
* `TauCeti.isLocallyConstant_orthogonalSignChar`: `g ↦ (det g) ^ δ` is locally constant on `O(2)`.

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

/-- The real matrix of a tangent vector to `O(2)` at `1` is a multiple of `J`. -/
private theorem lieAlgebraEquiv_orthogonalGroup_fin_two
    (ξ : GroupLieAlgebra (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (orthogonalGroup (Fin 2) ℝ)) :
    (Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, (Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
        -(Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) 0 1,
        0] := by
  have h := transpose_lieAlgebraEquiv_orthogonalGroup ξ
  generalize (Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) = A
    at h ⊢
  have h00 : A 0 0 = 0 := by simpa [self_eq_neg] using congr($h 0 0)
  have h11 : A 1 1 = 0 := by simpa [self_eq_neg] using congr($h 1 1)
  have h10 : A 1 0 = -A 0 1 := by simpa using congr($h 0 1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h10]

/-- **`Lie O(2)` consists of the multiples of `J`**: a tangent vector `ξ` to `O(2)` at `1`, with
real matrix `!![0, a; -a, 0]`, maps to `a J` in `𝔤𝔩₂(ℂ)`, `J = !![0, 1; -1, 0]`. -/
theorem orthogonalLieInclusion_fin_two
    (ξ : GroupLieAlgebra (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) (orthogonalGroup (Fin 2) ℝ)) :
    orthogonalLieInclusion (Fin 2) ξ =
      (((Unitary.lieAlgebraEquiv (Matrix (Fin 2) (Fin 2) ℝ) ξ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) :
        ℂ) • gl2RotationGenerator := by
  rw [orthogonalLieInclusion_apply, lieAlgebraEquiv_orthogonalGroup_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2RotationGenerator_def]

/-- The characters `g ↦ (det g) ^ δ` of `O(2)` are locally constant. -/
theorem isLocallyConstant_orthogonalSignChar (δ : ZMod 2) :
    IsLocallyConstant (orthogonalSignChar δ) := by
  have hdet : Continuous fun g : orthogonalGroup (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ).det :=
    continuous_subtypeVal.matrix_det
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun g ↦ ?_
  have hε : (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with h | h <;> simp [h]
  have hmem : ∀ᶠ h : orthogonalGroup (Fin 2) ℝ in nhds g,
      0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det * (h : Matrix (Fin 2) (Fin 2) ℝ).det :=
    (continuous_const.mul hdet).continuousAt.eventually_const_lt (mul_self_pos.2 hε)
  filter_upwards [hmem] with h hh
  have hs : orthogonalSign h = orthogonalSign g := by
    rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with h₁ | h₁ <;>
      rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup h.property with h₂ | h₂ <;>
      first
      | rw [orthogonalSign_of_det_eq_one h₁, orthogonalSign_of_det_eq_one h₂]
      | rw [orthogonalSign_of_det_eq_neg_one h₁, orthogonalSign_of_det_eq_neg_one h₂]
      | norm_num [h₁, h₂] at hh
  exact Units.ext (by simp [hs])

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
    ring_nf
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
  simp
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
    have key (φ : orthogonalGroup (Fin 2) ℝ → ℂ) (hφ : φ = fun g : orthogonalGroup (Fin 2) ℝ ↦
        coeffPoly ℓ (f (weightVector k μ ℓ)) (f (weightVector k μ (-ℓ))) g) :
        mfderiv (Unitary.model (Matrix (Fin 2) (Fin 2) ℝ)) 𝓘(ℝ, ℂ) φ 1 ξ =
          f ⁅orthogonalLieInclusion (Fin 2) ξ, weightVector k μ ℓ⁆ := by
      subst hφ
      refine (Unitary.mfderiv_comp_val_one_apply
        ((contDiff_coeffPoly ℓ _ _).differentiable (by simp) 1) ξ).trans ?_
      rw [lieAlgebraEquiv_orthogonalGroup_fin_two, orthogonalLieInclusion_fin_two, smul_lie,
        lie_gl2RotationGenerator_weightVector, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact fderiv_coeffPoly _ _ _ _
    rw [weightBasis_apply]
    exact key _ (funext fun g ↦ by rw [gkModule_ρ, apply_orthogonalRep_weightVector])

end CompactWeightModule

end TauCeti
