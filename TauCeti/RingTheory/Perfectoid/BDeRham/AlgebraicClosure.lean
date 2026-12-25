/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Action
public import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.FormallyEtale
import TauCeti.RingTheory.Perfectoid.BDeRham.Section
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed

/-!
# The algebraic closure of `ℚ_p` inside `B_dR⁺`

Since `PadicAlgCl p` is formally étale over `ℤ_p`, there is exactly one ring homomorphism
`PadicAlgCl p → B_dR⁺` that lifts the inclusion
into `ℂ_p` and extends the structure map `ℤ_p → W(𝓞♭) → B_dR⁺`. Being unique, it commutes with the
Galois group.

## Main definitions and results

* `PadicAlgCl.toBDeRhamPlus`: the embedding `PadicAlgCl p → B_dR⁺`.
* `PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus`, `PadicAlgCl.toBDeRhamPlus_padicInt`,
  `PadicAlgCl.eq_toBDeRhamPlus`: its two defining properties and its uniqueness.
* `PadicAlgCl.smul_toBDeRhamPlus`: it commutes with `Gal(PadicAlgCl p / K)`.
* `PadicAlgCl.deRhamAlgebra`, `PadicAlgCl.algebraMap_bDeRham_apply`: the rational
  scalars on B_dR obtained from the embedding into B_dR⁺.
* `PadicAlgCl.smul_algebraMap_bDeRham`, `PadicAlgCl.smulCommClass_bDeRham`: the Galois
  action fixes these scalars, and pulling back the action gives a ℚₚ-linear action.

## Provenance

Adapted from `New.Period.thetaBdR_algebraMap_padicAlgCl` and
`New.Period.BdR.smul_algebraMap_padicAlgCl` in `src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §1.5.
-/

public section

open Ideal WittVector

namespace PadicAlgCl

open TauCeti TauCeti.PadicComplexInt

variable (p : ℕ) [Fact p.Prime]

local notation "O" => 𝓞_ℂ_[p]

private theorem existsUnique_toBDeRhamPlus :
    ∃! f : PadicAlgCl p →+* BDeRhamPlus O p,
      (∀ c : ℤ_[p], f (algebraMap ℚ_[p] (PadicAlgCl p) c) =
        toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p) c)) ∧
      ∀ a, bDeRhamPlusResidue O p ℂ_[p] (f a) = (a : ℂ_[p]) := by
  have hθ : Function.Surjective (fontaineTheta O p) :=
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
  let e := (bDeRhamPlusResidueEquiv O p ℂ_[p]).symm
  have he := bDeRhamPlusResidueEquiv_symm_apply O p ℂ_[p]
  let w : ℤ_[p] →+* Localization.Away (p : WittVector p (PreTilt O p)) :=
    (algebraMap (WittVector p (PreTilt O p)) _).comp
      (TauCeti.WittVector.padicIntHom p (PreTilt O p))
  let s : PadicAlgCl p →+* Localization.Away (p : O) :=
    e.toRingHom.comp (algebraMap (PadicAlgCl p) ℂ_[p])
  let : Algebra ℤ_[p] (Localization.Away (p : WittVector p (PreTilt O p))) := w.toAlgebra
  let : Algebra ℤ_[p] (BDeRhamPlus O p) := ((algebraMap _ (BDeRhamPlus O p)).comp w).toAlgebra
  let : Algebra ℤ_[p] (Localization.Away (p : O)) :=
    (s.comp (algebraMap ℤ_[p] (PadicAlgCl p))).toAlgebra
  have : IsScalarTower ℤ_[p] (Localization.Away (p : WittVector p (PreTilt O p)))
    (BDeRhamPlus O p) := .of_algebraMap_eq fun _ ↦ rfl
  have := formallyEtale_padicInt p
  have hi (c : ℤ_[p]) : algebraMap ℤ_[p] (PadicAlgCl p) c =
      algebraMap ℚ_[p] (PadicAlgCl p) c := IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] _ c
  have hw (c : ℤ_[p]) : algebraMap ℤ_[p] (BDeRhamPlus O p) c =
      toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p) c) :=
    (toBDeRhamPlus_apply O p _).symm
  have hres (c : ℤ_[p]) : bDeRhamPlusResidue O p ℂ_[p]
      (toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p) c)) =
        algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℤ_[p] _ c) := by
    rw [hi, TauCeti.bDeRhamPlusResidue_toBDeRhamPlus,
      PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap]
    exact PadicComplex.integralCoefficientMap_coe p c
  have hcomp (c : ℤ_[p]) : fontaineThetaInvertP O p (algebraMap ℤ_[p] _ c) =
      algebraMap ℤ_[p] (Localization.Away (p : O)) c := by
    refine (fontaineThetaBDeRhamPlus_of O p _).symm.trans ?_
    refine (congrArg (fontaineThetaBDeRhamPlus O p) (toBDeRhamPlus_eq_of O p _).symm).trans ?_
    exact (he _).symm.trans (congrArg e (hres c))
  obtain ⟨f, hf, huniq⟩ := existsUnique_lift_bDeRhamPlus (A := ℤ_[p]) p
    (surjective_fontaineThetaInvertP O p hθ) hcomp { s with commutes' := fun _ ↦ rfl }
  refine ⟨f, ⟨fun c ↦ ?_, fun a ↦ e.injective ?_⟩, fun g hg ↦ ?_⟩
  · rw [← hi]
    exact (f.commutes c).trans (hw c)
  · rw [he]
    exact hf a
  · have := huniq { g with
      commutes' := fun c ↦ (congrArg g (hi c)).trans <| (hg.1 c).trans (hw c).symm } fun a ↦
      (he _).symm.trans (congrArg e (hg.2 a))
    exact congrArg AlgHom.toRingHom this

/-- **The embedding `PadicAlgCl p → B_dR⁺`**: the only ring homomorphism that lifts the inclusion
into `ℂ_p` along `θ` and extends the structure map `ℤ_p → W(𝓞♭) → B_dR⁺`. -/
noncomputable def toBDeRhamPlus : PadicAlgCl p →+* BDeRhamPlus O p :=
  (existsUnique_toBDeRhamPlus p).choose

/-- The embedding `PadicAlgCl p → B_dR⁺` is the structure map on `ℤ_p`. -/
@[simp]
theorem toBDeRhamPlus_padicInt (c : ℤ_[p]) :
    toBDeRhamPlus p (algebraMap ℚ_[p] (PadicAlgCl p) c) =
      TauCeti.toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p) c) :=
  (existsUnique_toBDeRhamPlus p).choose_spec.1.1 c

/-- The embedding into `B_dR⁺` lifts the inclusion of `PadicAlgCl p` in `ℂ_p` along `θ`. -/
@[simp]
theorem bDeRhamPlusResidue_toBDeRhamPlus (a : PadicAlgCl p) :
    bDeRhamPlusResidue O p ℂ_[p] (toBDeRhamPlus p a) = (a : ℂ_[p]) :=
  (existsUnique_toBDeRhamPlus p).choose_spec.1.2 a

variable {p}

/-- The embedding `PadicAlgCl p → B_dR⁺` is determined by its values on `ℤ_p` and modulo the
kernel of `θ`. -/
theorem eq_toBDeRhamPlus {f : PadicAlgCl p →+* BDeRhamPlus O p}
    (hf : ∀ c : ℤ_[p], f (algebraMap ℚ_[p] (PadicAlgCl p) c) =
      TauCeti.toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p) c))
    (hθ : ∀ a, bDeRhamPlusResidue O p ℂ_[p] (f a) = (a : ℂ_[p])) : f = toBDeRhamPlus p :=
  (existsUnique_toBDeRhamPlus p).choose_spec.2 f ⟨hf, hθ⟩

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The embedding `PadicAlgCl p → B_dR⁺` commutes with `Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem smul_toBDeRhamPlus (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (a : PadicAlgCl p) :
    σ • toBDeRhamPlus p a = toBDeRhamPlus p (σ a) := by
  let f : PadicAlgCl p →+* BDeRhamPlus O p :=
    ((MulSemiringAction.toRingHom _ (BDeRhamPlus O p) σ).comp (toBDeRhamPlus p)).comp
      (σ⁻¹ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p).toRingEquiv.toRingHom
  have hf (b : PadicAlgCl p) : f b = σ • toBDeRhamPlus p (σ⁻¹ b) := rfl
  have h : f = toBDeRhamPlus p := eq_toBDeRhamPlus
    (fun c ↦ by
      rw [hf, IsScalarTower.algebraMap_apply ℚ_[p] K (PadicAlgCl p), AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply, toBDeRhamPlus_padicInt, BDeRhamPlus.smul_toBDeRhamPlus,
        WittVector.smul_def, TauCeti.WittVector.map_padicIntHom])
    (fun b ↦ by
      rw [hf, PadicComplexInt.bDeRhamPlusResidue_smul, bDeRhamPlusResidue_toBDeRhamPlus,
        UniformSpace.Completion.algEquiv_smul_coe, ← AlgEquiv.mul_apply, mul_inv_cancel,
        AlgEquiv.one_apply])
  rw [← congrArg (· (σ a)) h]
  exact congrArg (σ • toBDeRhamPlus p ·) (σ.symm_apply_apply a).symm

section

variable (p)
local notation "B" => BDeRham O p
local notation "B₀" => BDeRhamPlus O p

/-- The scalar structure from ℚₚ through its algebraic closure and B_dR⁺. -/
noncomputable abbrev deRhamAlgebra : Algebra ℚ_[p] B :=
  ((algebraMap B₀ B).comp ((toBDeRhamPlus p).comp (algebraMap ℚ_[p] (PadicAlgCl p)))).toAlgebra

attribute [local instance] deRhamAlgebra

/-- The structure map ℚₚ → B_dR factors through the algebraic closure and B_dR⁺. -/
theorem algebraMap_bDeRham_apply (x : ℚ_[p]) :
    algebraMap ℚ_[p] B x =
      algebraMap B₀ B (toBDeRhamPlus p (algebraMap ℚ_[p] (PadicAlgCl p) x)) := rfl

/-- The canonical Galois action on the period field fixes the rational scalars. -/
@[simp]
theorem smul_algebraMap_bDeRham (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : ℚ_[p]) :
    σ • algebraMap ℚ_[p] B x = algebraMap ℚ_[p] B x := by
  rw [algebraMap_bDeRham_apply, BDeRham.smul_algebraMap_eq_algebraMap_smul,
    smul_toBDeRhamPlus, AlgEquiv.commutes]

/-- The action on B_dR pulled back through j is ℚₚ-linear. -/
theorem smulCommClass_bDeRham {Γ : Type*} [Monoid Γ]
    (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    letI := MulSemiringAction.compHom B j
    SMulCommClass Γ ℚ_[p] B := by
  let := MulSemiringAction.compHom B j
  constructor
  intro g a x
  -- Expose the original action so the multiplicativity lemma uses its instance.
  have hsmul (y : B) : g • y = j g • y := rfl
  rw [hsmul, hsmul, Algebra.smul_def, Algebra.smul_def, smul_mul', smul_algebraMap_bDeRham]

end

end PadicAlgCl
