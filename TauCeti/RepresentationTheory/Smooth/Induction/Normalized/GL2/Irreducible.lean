/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuasiCharacter
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GL2.PrincipalSeries
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GL2
import TauCeti.RepresentationTheory.Smooth.GL2.BorelEigenfunctional
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator
import TauCeti.RepresentationTheory.Smooth.Dual.Induction.GeneralLinear
import TauCeti.RepresentationTheory.Smooth.Dual.Twist
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Irreducibility of the principal series of `GL₂` over a local field

Let `F` be a nonarchimedean local field with residue field of order `q`, of any characteristic, and
`r` a complex number with `r² = q`. For smooth complex characters `χ₁` and `χ₂` of `Fˣ`, this file
proves that the normalized principal series `I(χ₁, χ₂)` (`TauCeti.gl2SmoothPrincipalSeries`) is
irreducible exactly when `χ₁ / χ₂` is neither `|·|` nor `|·|⁻¹`.

Evaluation at `1` is a linear form on `I(χ₁, χ₂)` on which the upper triangular matrices act by the
character `η₁ ⊗ η₂`, for `η₁ = χ₁ |·|^{1/2}` and `η₂ = χ₂ |·|^{-1/2}`. Here `|·|^{1/2}` is the
character `x ↦ r ^ (-v(x))`. So the irreducibility is a case of
`Representation.isIrreducible_of_borelEigenfunctional`. If `χ₁ / χ₂ = |·|⁻¹`, then `η₁ = η₂`, and
the function `η₁ ∘ det` spans a stable line. This is not the whole space, because the Jacquet module
of `I(χ₁, χ₂)` has dimension two. The case `χ₁ / χ₂ = |·|` follows, since the smooth dual of
`I(χ₁, χ₂)` is `I(χ₁⁻¹, χ₂⁻¹)`.

The field `F` is in the lowest universe, because the comparison with normalized parabolic induction
needs `F` and `ℂ` in the same one.

## Main results

* `TauCeti.isIrreducible_gl2SmoothPrincipalSeries_iff`: the criterion for the irreducibility of
  `I(χ₁, χ₂)`.
* `TauCeti.isIrreducible_normalizedParabolicIndGL_gl2LeviChar_iff`: the same criterion for the
  value of the functor `TauCeti.SmoothRep.normalizedParabolicIndGL` at `χ₁ ⊗ χ₂`.
* `TauCeti.isIrreducible_gl2SmoothPrincipalSeries_of_norm_eq`: `I(χ₁, χ₂)` is irreducible if
  `|χ₁| = |χ₂|`, for instance for `χ₁ = χ₂`, for unitary characters and if `χ₁ / χ₂` has finite
  order.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

open CategoryTheory Matrix Representation TauCeti.SmoothRep ValuativeRel

namespace TauCeti

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {χ₁ χ₂ : Fˣ →* ℂˣ} {r : ℂˣ}

/-- The covariance of the functions in `I(χ₁, χ₂)` in terms of `|·|^{1/2}`. -/
private theorem coe_mul_zpow_eq (a d : Fˣ) :
    ((χ₁ a * χ₂ d * r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) : ℂˣ) :
      ℂ) = (χ₁ * (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ)) a *
        (χ₂ * (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ)⁻¹) d := by
  rw [← Units.val_mul]
  congr 1
  simp only [mul_apply, inv_apply, MonoidHom.coe_ofClass, unramifiedCharacter_apply,
    _root_.inv_zpow, _root_.zpow_sub, inv_inv]
  exact (congrArg _ (mul_comm _ _)).trans (mul_mul_mul_comm _ _ _ _)

/-- The irreducible case of `isIrreducible_gl2SmoothPrincipalSeries_iff`. -/
private theorem isIrreducible_gl2SmoothPrincipalSeries (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (hχ₁ : IsSmoothCharacter χ₁) (hχ₂ : IsSmoothCharacter χ₂)
    (h₁ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ))
    (h₂ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹) :
    IsIrreducible (V := GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)
      (gl2SmoothPrincipalSeries r χ₁ χ₂) := by
  have : Nontrivial (GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) :=
    have hη := isSmoothCharacter_gl2InducingChar (r := r) hχ₁ hχ₂
    -- The space of `hη.smoothRep` is `ℂ`, and the functor gives the space of `I(χ₁, χ₂)`.
    have : Nontrivial hη.smoothRep.obj := inferInstanceAs (Nontrivial ℂ)
    nontrivial_indFunctor_obj.{0, 0, 0} hη.smoothRep
  have hμ := unramifiedCharacter_inv_sq_eq_normalizedAbsCpowCharacter_one hr
  let l : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂ →ₗ[ℂ] ℂ :=
    LinearMap.proj 1 ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _
  have hl (g : GL (Fin 2) F) (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) :
      l (gl2SmoothPrincipalSeries r χ₁ χ₂ g φ) = φ.val.val g := by
    simp [l]
  refine isIrreducible_of_borelEigenfunctional _ (l := l)
    (η₁ := χ₁ * (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ))
    (η₂ := χ₂ * (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ)⁻¹)
    (fun a d b φ ↦ ?_) (fun φ hφ ↦ ?_) (fun he ↦ h₂ ?_) fun he ↦ h₁ ?_
  · rw [hl, ← coe_mul_zpow_eq, ← mul_one (GL2Borel.mk a d b),
      gl2SmoothPrincipalSeries_val_val_mk_mul]
    simp [l]
  · exact Subtype.ext (Subtype.ext (funext fun g ↦ (hl g φ).symm.trans (hφ g)))
  -- Solve `he`, an equality of characters, for `χ₁ / χ₂`.
  all_goals
    ext1 x
    have h := DFunLike.congr_fun he x
    simp only [← hμ, mul_apply, div_apply, inv_apply, pow_apply] at h ⊢
    rw [div_eq_iff_eq_mul', eq_mul_inv_of_mul_eq h]
    group

/-- The two descriptions of `I(χ₁, χ₂)` are irreducible at the same time. -/
private theorem isIrreducible_normalizedParabolicIndGL_iff (hχ₁ : IsSmoothCharacter χ₁)
    (hχ₂ : IsSmoothCharacter χ₂) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj
      (isSmoothCharacter_gl2LeviChar hχ₁ hχ₂).smoothRep).obj.ρ.IsIrreducible ↔
        IsIrreducible (V := GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)
          (gl2SmoothPrincipalSeries r χ₁ χ₂) :=
  (Rep.simple_iff_isIrreducible _).symm.trans <|
    (Simple.iff_of_iso ((SmoothRep.ι ℂ _).mapIso (gl2SmoothPrincipalSeriesIso hχ₁ hχ₂))).symm.trans
      (Rep.simple_iff_isIrreducible _)

/-- The space of `I(χ₁, χ₂)` has dimension at least two, since its Jacquet module has. -/
private theorem two_le_finrank {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* ℂˣ}
    (hχ : IsSmoothCharacter χ) (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) [Module.Finite ℂ
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj] :
    2 ≤ Module.finrank ℂ
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj := by
  have : Module.Finite ℂ ((resBlockTriangular ℂ id).obj
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep)).obj :=
    -- The restriction to the upper triangular matrices has the same space.
    inferInstanceAs (Module.Finite ℂ
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj)
  -- The space of the normalized Jacquet module is the module of coinvariants, because the twist
  -- does not change it.
  exact (finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_smoothRep.{0, 0}
    (r := r) (hr ▸ r.isUnit.pow 2) hχ).symm.le.trans <|
      LinearMap.finrank_le_finrank_of_surjective (Coinvariants.mk_surjective
        ((((resBlockTriangular ℂ (id : Fin 2 → Fin 2)).obj
          ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep)).obj.ρ.comp
            ((unitriangularSubgroup (id : Fin 2 → Fin 2) F).subgroupOf
              (blockTriangularGroup F id)).subtype)))

/-- If `χ₁ / χ₂ = |·|⁻¹`, then the function `(χ₁ |·|^{1/2}) ∘ det` spans a stable line in
`I(χ₁, χ₂)`. -/
private theorem exists_ne_zero_forall_exists_apply_eq_smul (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (hχ₁ : IsSmoothCharacter χ₁)
    (h : χ₁ / χ₂ = (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹) :
    ∃ φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂, φ ≠ 0 ∧
      ∀ g, ∃ c : ℂ, gl2SmoothPrincipalSeries r χ₁ χ₂ g φ = c • φ := by
  let μ : Fˣ →* ℂˣ := unramifiedCharacter F r⁻¹
  have hμ : χ₁ * μ = χ₂ * μ⁻¹ := by
    rw [← div_mul_cancel χ₁ χ₂, h,
      ← unramifiedCharacter_inv_sq_eq_normalizedAbsCpowCharacter_one hr, mul_comm _ χ₂, mul_assoc]
    ext1 x
    simp [μ, sq]
  let ψ : GL (Fin 2) F →* ℂˣ := (χ₁ * μ).comp GeneralLinearGroup.det
  have hψ : IsSmoothCharacter ψ :=
    (hχ₁.mul (isSmoothCharacter_unramifiedCharacter F r⁻¹)).comp GeneralLinearGroup.continuous_det
  let φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂ := gl2SmoothPrincipalSeriesMk (fun g ↦ (ψ g : ℂ))
    (fun a d b g ↦ by
      rw [coe_mul_zpow_eq, ← DFunLike.congr_fun hμ d, map_mul, MonoidHom.comp_apply,
        GL2Borel.det_mk, map_mul, Units.val_mul, Units.val_mul])
    (Subgroup.isOpen_mono (fun k hk ↦ mem_rightTranslationStabilizer.2 fun x ↦ by
      rw [map_mul, MonoidHom.mem_ker.1 hk, mul_one]) (isSmoothCharacter_iff.1 hψ))
  have hφ (g : GL (Fin 2) F) : φ.val.val g = ψ g :=
    congrFun (gl2SmoothPrincipalSeriesMk_val_val ..) g
  refine ⟨φ, fun h0 ↦ (ψ 1).ne_zero (by rw [← hφ, h0]; simp), fun g ↦ ⟨ψ g, ?_⟩⟩
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  rw [gl2SmoothPrincipalSeries_apply_val_val, hφ, map_mul, Units.val_mul, mul_comm, ← hφ x]
  simp

/-- If `χ₁ / χ₂ = |·|⁻¹`, then `I(χ₁, χ₂)` is not irreducible. The character `χ` is `χ₁ ⊗ χ₂`. It is
a variable, so that the lemma applies to the inverse of `χ₁⁻¹ ⊗ χ₂⁻¹`. -/
private theorem not_isIrreducible_of_div_eq_inv (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (hχ₁ : IsSmoothCharacter χ₁) (hχ₂ : IsSmoothCharacter χ₂)
    (h : χ₁ / χ₂ = (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹)
    {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (hχ' : χ = gl2LeviChar χ₁ χ₂) :
    ¬ ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ.IsIrreducible := by
  subst hχ'
  intro hirr
  obtain ⟨φ, hφ0, hφ⟩ := exists_ne_zero_forall_exists_apply_eq_smul hr hχ₁ h
  -- Move the line to the normalized parabolic induction.
  let e := gl2SmoothPrincipalSeriesIso (r := r) hχ₁ hχ₂
  have he : Function.Injective e.hom.hom.hom := fun φ φ' h ↦
    Subtype.ext <| Subtype.ext <| funext fun g ↦ by
      rw [← gl2SmoothPrincipalSeriesIso_hom_hom_hom_apply_val_val hχ₁ hχ₂ φ g, h,
        gl2SmoothPrincipalSeriesIso_hom_hom_hom_apply_val_val]
  have h1 := hirr.finrank_eq_one_of_forall_exists_apply_eq_smul ((map_ne_zero_iff _ he).2 hφ0)
    fun g ↦ (hφ g).imp fun c hc ↦ by
      rw [← map_smul, ← hc]
      exact (Rep.hom_comm_apply e.hom.hom g φ).symm
  have := Module.finite_of_finrank_eq_succ h1
  exact absurd ((two_le_finrank _ hr).trans h1.le) (by decide)

/-- **The irreducibility of the principal series of `GL₂`**, for normalized parabolic induction: for
smooth characters `χ₁` and `χ₂` of `Fˣ`, the normalized parabolic induction of the character
`χ₁ ⊗ χ₂` of the diagonal matrices is irreducible if and only if `χ₁ / χ₂` is neither `|·|` nor
`|·|⁻¹`. -/
theorem isIrreducible_normalizedParabolicIndGL_gl2LeviChar_iff
    (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) (hχ₁ : IsSmoothCharacter χ₁) (hχ₂ : IsSmoothCharacter χ₂) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj
      (isSmoothCharacter_gl2LeviChar hχ₁ hχ₂).smoothRep).obj.ρ.IsIrreducible ↔
      χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ) ∧
        χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹ := by
  refine ⟨fun hirr ↦ ⟨fun h ↦ ?_,
      fun h ↦ not_isIrreducible_of_div_eq_inv hr hχ₁ hχ₂ h _ rfl hirr⟩,
    fun ⟨h₁, h₂⟩ ↦ (isIrreducible_normalizedParabolicIndGL_iff hχ₁ hχ₂).2
      (isIrreducible_gl2SmoothPrincipalSeries hr hχ₁ hχ₂ h₁ h₂)⟩
  have hχ := isSmoothCharacter_gl2LeviChar hχ₁ hχ₂
  have hG : HasCofinalUnitProOrder ℂ (GL (Fin 2) F) :=
    GeneralLinear.hasCofinalUnitProOrder_of_charZero F (Fin 2)
  obtain ⟨U₀, hU₀, hA, -⟩ := hasCofinalUnitProOrder_iff.1 hG Set.univ Filter.univ_mem
  have : IsAdmissible ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ :=
    have : IsAdmissible hχ.smoothRep.obj.ρ := by
      have := isSmooth_ofLinearCharacter_iff.2 hχ
      rw [hχ.smoothRep_obj_ρ]
      infer_instance
    isAdmissible_twistedParabolicInd_obj.{0, 0, 0, 0} _ isClosed_blockTriangularGroup
      isOpenQuotientMap_continuousLeviProjection.isOpenMap _
  -- The smooth dual of `I(χ₁, χ₂)` is `I(χ₁⁻¹, χ₂⁻¹)`, and it is irreducible too.
  let e := smoothDualNormalizedParabolicIndGLIso.{0} hU₀ hA (id : Fin 2 → Fin 2) hr hχ.smoothRep ≪≫
    (normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).mapIso hχ.smoothDualSmoothRepIso
  have : Simple ((SmoothRep.ι ℂ _).obj (smoothDualObj.{0}
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep))) :=
    (Rep.simple_iff_isIrreducible _).2 ((IsAdmissible.isIrreducible_smoothDual_iff hG).2 hirr)
  have hdual : ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj
      hχ.inv.smoothRep).obj.ρ.IsIrreducible :=
    (Rep.simple_iff_isIrreducible _).1 (Simple.of_iso ((SmoothRep.ι ℂ _).mapIso e.symm))
  refine not_isIrreducible_of_div_eq_inv hr hχ₁.inv hχ₂.inv ?_ hχ.inv (gl2LeviChar_inv χ₁ χ₂) hdual
  rw [← h]
  ext1 x
  simp only [div_apply, inv_apply, inv_div_inv, inv_div]

/-- **The irreducibility of the principal series of `GL₂`.** For smooth characters `χ₁` and `χ₂` of
`Fˣ`, the normalized principal series `I(χ₁, χ₂)` is irreducible if and only if `χ₁ / χ₂` is neither
`|·|` nor `|·|⁻¹`. -/
theorem isIrreducible_gl2SmoothPrincipalSeries_iff (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (hχ₁ : IsSmoothCharacter χ₁) (hχ₂ : IsSmoothCharacter χ₂) :
    IsIrreducible (V := GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)
      (gl2SmoothPrincipalSeries r χ₁ χ₂) ↔
      χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ) ∧
        χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹ :=
  (isIrreducible_normalizedParabolicIndGL_iff hχ₁ hχ₂).symm.trans
    (isIrreducible_normalizedParabolicIndGL_gl2LeviChar_iff hr hχ₁ hχ₂)

/-- **The principal series `I(χ₁, χ₂)` is irreducible if `|χ₁| = |χ₂|`**, for instance if `χ₁ = χ₂`,
if both characters are unitary, or if `χ₁ / χ₂` has finite order. -/
theorem isIrreducible_gl2SmoothPrincipalSeries_of_norm_eq (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (hχ₁ : IsSmoothCharacter χ₁) (hχ₂ : IsSmoothCharacter χ₂)
    (hn : ∀ x, ‖(χ₁ x : ℂ)‖ = ‖(χ₂ x : ℂ)‖) :
    IsIrreducible (V := GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)
      (gl2SmoothPrincipalSeries r χ₁ χ₂) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have h1 : ‖((χ₁ / χ₂) ϖ : ℂ)‖ = 1 := by
    rw [div_apply, Units.val_div_eq_div_val, norm_div, hn,
      div_self (norm_ne_zero_iff.2 (Units.ne_zero _))]
  have hν : ‖((normalizedAbsCpowCharacter F 1 ϖ : ℂˣ) : ℂ)‖ ≠ 1 := by
    have hq : Nat.card 𝓀[F] ≠ 1 := one_lt_natCard_residueField.ne'
    simpa [coe_normalizedAbsCpowCharacter_apply_of_isUniformizer 1 hϖ, Complex.cpow_neg] using hq
  refine (isIrreducible_gl2SmoothPrincipalSeries_iff hr hχ₁ hχ₂).2
    ⟨fun h' ↦ hν ?_, fun h' ↦ hν ?_⟩
  · simpa only [h', MonoidHom.coe_ofClass] using h1
  · simpa only [h', inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_eq_one,
      MonoidHom.coe_ofClass] using h1

end TauCeti
