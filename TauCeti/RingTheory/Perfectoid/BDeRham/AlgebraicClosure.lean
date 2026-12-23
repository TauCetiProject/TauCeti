/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Perfectoid.BDeRham.Section
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed

/-!
# The algebraic closure of `ℚ_p` inside `B_dR⁺`

The residue map `θ : B_dR⁺ → ℂ_p` has no Galois-equivariant section, but it has one over the
algebraic closure `PadicAlgCl p` of `ℚ_p` in `ℂ_p`: since `PadicAlgCl p` is formally étale over
`ℤ_p`, there is exactly one ring homomorphism `PadicAlgCl p → B_dR⁺` that lifts the inclusion
into `ℂ_p` and extends the structure map `ℤ_p → W(𝓞♭) → B_dR⁺`. Being unique, it commutes with the
Galois group.

## Main definitions and results

* `TauCeti.bDeRhamPlusResidue_smul`, `TauCeti.PadicComplexInt.bDeRhamPlusResidue_smul`:
  `θ : B_dR⁺ → C` is equivariant for a group acting on `C` and on its valuation ring, and
  `θ : B_dR⁺ → ℂ_p` for `Gal(PadicAlgCl p / K)`.
* `PadicAlgCl.toBDeRhamPlus`: the embedding `PadicAlgCl p → B_dR⁺`.
* `PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus`, `PadicAlgCl.toBDeRhamPlus_padicInt`,
  `PadicAlgCl.eq_toBDeRhamPlus`: its two defining properties and its uniqueness.
* `PadicAlgCl.smul_toBDeRhamPlus`: it commutes with `Gal(PadicAlgCl p / K)`.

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

namespace TauCeti

section Residue

variable (p : ℕ) [Fact p.Prime] (C : Type*) [Field C] [CharZero C] (R : ValuationSubring C)
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

omit [CharZero C] in
/-- Up to a power of `p` and an element of the kernel of `θ`, every element of `B_dR⁺` comes from
`W(R♭)`. -/
private theorem exists_pow_mul_sub_toBDeRhamPlus_mem_ker (x : BDeRhamPlus R p) :
    ∃ (n : ℕ) (w : WittVector p (PreTilt R p)),
      (p : BDeRhamPlus R p) ^ n * x - toBDeRhamPlus R p w ∈
        RingHom.ker (fontaineThetaBDeRhamPlus R p) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p)) x)
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (p : WittVector p (PreTilt R p)) y
  refine ⟨n, w, ?_⟩
  have h : fontaineThetaBDeRhamPlus R p (toBDeRhamPlus R p w) =
      fontaineThetaInvertP R p (algebraMap _ _ w) := by
    rw [toBDeRhamPlus_eq_of]
    exact fontaineThetaBDeRhamPlus_of R p _
  rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast,
    fontaineThetaBDeRhamPlus_eq_of_evalOneₐ R p x y hy.symm, h, ← hw, map_mul, map_pow,
    map_natCast, map_natCast, mul_comm, sub_self]

/-- The residue map `θ : B_dR⁺ → C` is equivariant for a group acting compatibly on `C` and on its
valuation subring `R`. -/
theorem bDeRhamPlusResidue_smul {G : Type*} [Group G] [MulSemiringAction G C]
    [MulSemiringAction G R] (hR : ∀ (g : G) (r : R), ((g • r : R) : C) = g • (r : C)) (g : G)
    (x : BDeRhamPlus R p) :
    bDeRhamPlusResidue p C R (g • x) = g • bDeRhamPlusResidue p C R x := by
  obtain ⟨n, w, hw⟩ := exists_pow_mul_sub_toBDeRhamPlus_mem_ker p C R x
  have hgw : g • ((p : BDeRhamPlus R p) ^ n * x - toBDeRhamPlus R p w) ∈
      RingHom.ker (fontaineThetaBDeRhamPlus R p) := by
    rw [RingHom.mem_ker] at hw ⊢
    rw [fontaineThetaBDeRhamPlus_smul, hw, map_zero]
  have hnat : g • (p : BDeRhamPlus R p) = p :=
    map_natCast (MulSemiringAction.toRingHom G (BDeRhamPlus R p) g) p
  have hnat' : g • (p : C) = p := map_natCast (MulSemiringAction.toRingHom G C g) p
  rw [← ker_bDeRhamPlusResidue p C R, RingHom.mem_ker] at hw hgw
  rw [smul_sub, smul_mul', smul_pow', hnat, BDeRhamPlus.smul_toBDeRhamPlus] at hgw
  simp only [map_sub, map_mul, map_pow, map_natCast, bDeRhamPlusResidue_of, sub_eq_zero] at hw hgw
  refine mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ?_
  rw [hgw, fontaineTheta_smul]
  refine (hR g _).trans ?_
  rw [← hnat', ← smul_pow', ← smul_mul']
  exact congrArg (g • ·) hw.symm

/-- For `C` algebraically closed, `θ : B_dR⁺ → C` and `θ : B_dR⁺ → R[1/p]` differ by an
isomorphism `C ≃ R[1/p]`. -/
private theorem exists_ringEquiv_bDeRhamPlusResidue [IsAlgClosed C]
    (hθ : Function.Surjective (fontaineTheta R p)) :
    ∃ e : C ≃+* Localization.Away (p : R),
      ∀ x, e (bDeRhamPlusResidue p C R x) = fontaineThetaBDeRhamPlus R p x :=
  ⟨((RingHom.quotientKerEquivOfSurjective (surjective_bDeRhamPlusResidue p C R)).symm.trans
      (Ideal.quotEquivOfEq (ker_bDeRhamPlusResidue p C R))).trans
      (RingHom.quotientKerEquivOfSurjective (surjective_fontaineThetaBDeRhamPlus R p hθ)),
    fun x ↦ by simp⟩

end Residue

end TauCeti

namespace PadicAlgCl

open TauCeti TauCeti.PadicComplexInt

variable (p : ℕ) [Fact p.Prime]

local notation "O" => 𝓞_ℂ_[p]

private theorem formallyEtale_padicInt : Algebra.FormallyEtale ℤ_[p] (PadicAlgCl p) :=
  have : Algebra.FormallyEtale ℤ_[p] ℚ_[p] := .of_isLocalization (nonZeroDivisors ℤ_[p])
  have : Algebra.FormallyEtale ℚ_[p] (PadicAlgCl p) := .of_isSeparable _ _
  .comp ℤ_[p] ℚ_[p] (PadicAlgCl p)

private theorem existsUnique_toBDeRhamPlus :
    ∃! f : PadicAlgCl p →+* BDeRhamPlus O p,
      (∀ c : ℤ_[p], f (algebraMap ℚ_[p] (PadicAlgCl p) c) =
        toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p) c)) ∧
      ∀ a, bDeRhamPlusResidue p ℂ_[p] O (f a) = (a : ℂ_[p]) := by
  have hθ : Function.Surjective (fontaineTheta O p) :=
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
  obtain ⟨e, he⟩ := exists_ringEquiv_bDeRhamPlusResidue p ℂ_[p] O hθ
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
  have hres (c : ℤ_[p]) : bDeRhamPlusResidue p ℂ_[p] O
      (toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p) c)) =
        algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℤ_[p] _ c) := by
    rw [hi, bDeRhamPlusResidue_of,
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

/-- The embedding `PadicAlgCl p → B_dR⁺` is a section of `θ : B_dR⁺ → ℂ_p`. -/
@[simp]
theorem bDeRhamPlusResidue_toBDeRhamPlus (a : PadicAlgCl p) :
    bDeRhamPlusResidue p ℂ_[p] O (toBDeRhamPlus p a) = (a : ℂ_[p]) :=
  (existsUnique_toBDeRhamPlus p).choose_spec.1.2 a

variable {p}

/-- The embedding `PadicAlgCl p → B_dR⁺` is determined by its values on `ℤ_p` and modulo the
kernel of `θ`. -/
theorem eq_toBDeRhamPlus {f : PadicAlgCl p →+* BDeRhamPlus O p}
    (hf : ∀ c : ℤ_[p], f (algebraMap ℚ_[p] (PadicAlgCl p) c) =
      TauCeti.toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p) c))
    (hθ : ∀ a, bDeRhamPlusResidue p ℂ_[p] O (f a) = (a : ℂ_[p])) : f = toBDeRhamPlus p :=
  (existsUnique_toBDeRhamPlus p).choose_spec.2 f ⟨hf, hθ⟩

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- `θ : B_dR⁺ → ℂ_p` commutes with `Gal(PadicAlgCl p / K)`. -/
@[simp]
theorem _root_.TauCeti.PadicComplexInt.bDeRhamPlusResidue_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : BDeRhamPlus O p) :
    bDeRhamPlusResidue p ℂ_[p] O (σ • x) = σ • bDeRhamPlusResidue p ℂ_[p] O x :=
  TauCeti.bDeRhamPlusResidue_smul p ℂ_[p] O
    (fun g r ↦ by rw [smul_eq_galoisEquiv, galoisEquiv_apply_coe]) σ x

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

end PadicAlgCl
