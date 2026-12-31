/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuasiCharacter
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Induction.GeneralLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular
import TauCeti.NumberTheory.LocalField.Haar.ParabolicModulus

/-!
# The trace on the principal series of `GL₂` of a local field

Let `F` be a nonarchimedean local field, `A` and `N` the diagonal and the upper unitriangular
subgroup of `GL₂(F)`, and `K = GL₂(𝒪[F])`. For characters `μ`, `ν` of `Fˣ` and `s : ℂ` let `π` be
the normalized induction to `GL₂(F)` of the character `μ|·|^{s/2} ⊗ ν|·|^{-s/2}` of `A`. The trace
of a test function `f` on `π` is, up to a positive constant depending on the Haar measures,

`∫_A μ(α) ν(β) |α/β|^{(1+s)/2} ∫_K ∫_N f(k⁻¹ a n k) dn dk da`, for `a = diag(α, β)`

(`TauCeti.SmoothRep.traceDistribution_normalizedParabolicIndGL_fin_two`). The exponent `(1 + s)/2`
is the exponent `s/2` of the inducing character and the exponent `1/2` of the square root of the
modulus character.

In particular the trace vanishes for all `μ`, `ν` and `s` if the averaged constant term of `f` does:
this is `TauCeti.SmoothRep.traceDistribution_normalizedParabolicIndGL_obj_eq_zero`.

## References

* R. P. Langlands, *Base change for GL(2)*, Annals of Mathematics Studies 96, Princeton University
  Press, 1980.
* G. van Dijk, *Computation of certain induced characters of `𝔭`-adic groups*, Math. Ann. 199
  (1972), 229–240.
-/

public section

noncomputable section

open HeckeRing.GLn LocallyConstant Matrix MeasureTheory Representation Set
  TauCeti.HaarMeasureWithValues ValuativeRel

namespace TauCeti

universe v w

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The square root of the modulus character of the upper triangular subgroup of `GL₂(F)`** is
`diag(α, β) ↦ |α/β|^{1/2}` on the diagonal subgroup, for the positive square root `r` of the order
of the residue field. -/
theorem blockModulusChar_fin_two_apply_inclusion {r : ℂˣ}
    (hr : (r : ℂ) = (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) (a : leviSubgroup (id : Fin 2 → Fin 2) F) :
    blockModulusChar F (id : Fin 2 → Fin 2) r
        (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup a) =
      normalizedAbsCpowCharacter F (1 / 2)
        ((piUnitsEquivLeviSubgroup Function.injective_id).symm a 0 /
          (piUnitsEquivLeviSubgroup Function.injective_id).symm a 1) := by
  set t := (piUnitsEquivLeviSubgroup (R := F) Function.injective_id).symm a with ht
  have ha : (a : GL (Fin 2) F) ∈ upperTriangularGroup (Fin 2) F := by
    rw [← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
    exact leviSubgroup_le_blockTriangularGroup a.property
  have hd : UpperTriangularGroup.diag ⟨a, ha⟩ = t := by
    ext i
    simp [ht]
  have h : blockRadicalAdDet F (id : Fin 2 → Fin 2)
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup a) = t 0 / t 1 := by
    refine (blockRadicalAdDet_id (R := F) (m := Fin 2) ⟨a, ha⟩).trans ?_
    have h₀ : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun x ↦ x.1 < x.2) = {(0, 1)} := by
      decide
    rw [hd, borelModulusChar_apply, h₀, Finset.prod_singleton, div_eq_mul_inv]
    rfl
  ext
  rw [Units.blockModulusChar_apply, h, coe_normalizedAbsCpowCharacter_apply_eq_zpow,
    Units.val_zpow_eq_zpow_val, hr, _root_.zpow_neg, Complex.cpow_neg, _root_.inv_zpow]

namespace SmoothRep

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

/-- **The trace on the principal series of `GL₂(F)`.** Let `μ`, `ν` be characters of `Fˣ`, let
`s : ℂ`, and let `W` be a smooth representation of the diagonal subgroup with character
`diag(α, β) ↦ μ(α)|α|^{s/2} ν(β)|β|^{-s/2}`, that is, a line on which the diagonal subgroup acts by
this character. The trace of a test function `f` on the normalized induction of `W` from the upper
triangular subgroup is, up to a constant depending only on the Haar measures, the integral over the
diagonal subgroup of the averaged constant term `∫_K ∫_N f(k⁻¹ a n k) dn dk` with the weight
`μ(α) ν(β) |α/β|^{(1+s)/2}` at `a = diag(α, β)`. Here `K = GL₂(𝒪[F])`, and `r` is the positive
square root of the order of the residue field, by which the induction is normalized. -/
theorem traceDistribution_normalizedParabolicIndGL_fin_two {r : ℂˣ}
    (hr : (r : ℂ) = (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) (μ ν : Fˣ →* ℂˣ) (s : ℂ)
    (W : SmoothRep.{max v w} ℂ (leviSubgroup (id : Fin 2 → Fin 2) F)) [FiniteDimensional ℂ W.obj]
    (hW : ∀ t : Fin 2 → Fˣ, W.obj.ρ.character (piUnitsEquivLeviSubgroup Function.injective_id t) =
      μ (t 0) * normalizedAbsCpowCharacter F (s / 2) (t 0) *
        (ν (t 1) * normalizedAbsCpowCharacter F (-(s / 2)) (t 1)))
    (hG : HasCofinalUnitProOrder ℂ (GL (Fin 2) F))
    (μG : Measure (GL (Fin 2) F)) [μG.IsHaarMeasure]
    (μA : Measure (leviSubgroup (id : Fin 2 → Fin 2) F)) [μA.IsHaarMeasure]
    (μN : Measure (unitriangularSubgroup (id : Fin 2 → Fin 2) F)) [μN.IsHaarMeasure]
    (κ : Measure (integralGL 𝒪[F] F (Fin 2))) [κ.IsHaarMeasure]
    (f : compactlySupported ℂ (GL (Fin 2) F) ℂ) :
    ((normalizedParabolicIndGL.{0, v, 0, w} ℂ (id : Fin 2 → Fin 2) r).obj
        W).obj.ρ.traceDistribution hG f (ofMeasureRCLike ℂ μG) =
      ((μG.real (integralGL 𝒪[F] F (Fin 2)) / (κ.real univ *
          (μA.real ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (leviSubgroup id F)) *
            μN.real ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (unitriangularSubgroup id F)))) : ℝ) :
              ℂ) *
        ∫ a : leviSubgroup (id : Fin 2 → Fin 2) F,
          (μ ((piUnitsEquivLeviSubgroup Function.injective_id).symm a 0) *
            ν ((piUnitsEquivLeviSubgroup Function.injective_id).symm a 1) *
            normalizedAbsCpowCharacter F ((1 + s) / 2)
              ((piUnitsEquivLeviSubgroup Function.injective_id).symm a 0 /
                (piUnitsEquivLeviSubgroup Function.injective_id).symm a 1)) *
          ∫ k : integralGL 𝒪[F] F (Fin 2), ∫ n : unitriangularSubgroup (id : Fin 2 → Fin 2) F,
            (f : LocallyConstant (GL (Fin 2) F) ℂ) ((k : GL (Fin 2) F)⁻¹ * (a * n) * k)
              ∂μN ∂κ ∂μA := by
  refine (traceDistribution_normalizedParabolicIndGL_obj.{0, v, 0, w} r W hG μG μA μN κ f).trans
    (congrArg (_ * ·) (integral_congr_ae (.of_forall fun a ↦ congrArg (· * _) ?_)))
  have h := hW ((piUnitsEquivLeviSubgroup Function.injective_id).symm a)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  have hs : (1 + s) / 2 = 1 / 2 + s / 2 := by ring
  rw [blockModulusChar_fin_two_apply_inclusion hr, h]
  simp only [hs, normalizedAbsCpowCharacter_add, normalizedAbsCpowCharacter_neg,
    mul_apply, inv_apply, map_div, Units.val_mul,
    Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
  field_simp

end SmoothRep

end TauCeti
