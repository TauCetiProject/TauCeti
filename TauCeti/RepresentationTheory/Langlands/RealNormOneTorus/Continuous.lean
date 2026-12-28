/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.NonabelianH1
public import TauCeti.RepresentationTheory.Langlands.RealNormOneTorus.Restriction

/-!
# Continuous parameters of the real norm-one torus

Restriction identifies dual-torus conjugacy classes of continuous splittings with
continuous characters of the complex units trivial on the real units. Continuity
on the complex Weil group suffices because it is open in the real Weil group.
-/

public section

open SemidirectProduct
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilGroupReal

namespace TauCeti.Langlands.RealNormOneTorus

/-- Only the dual coordinate on the complex Weil group needs to be tested for continuity. -/
theorem continuous_iff_restriction
    (φ : (toGroupExtension (galoisAction.comp (toGalois : WeilGroupReal →* _))).Splitting) :
    Continuous φ ↔ Continuous fun z ↦ (φ (includeComplex z)).left := by
  refine (continuous_iff_continuous_comp_includeComplex (G := WeilLGroup)
    φ.toMonoidHom).trans ?_
  rw [SemidirectProduct.continuous_iff]
  refine and_iff_left ?_
  change Continuous fun z ↦ (φ (includeComplex z)).right
  simpa only [right_splitting] using continuous_includeComplex

open GroupExtension.ContinuousConjClasses

/-- The dual character of a continuous parameter class, trivial on real units. -/
noncomputable def restriction :
    (toGroupExtension (galoisAction.comp (toGalois : WeilGroupReal →* _))).ContinuousConjClasses →
      {χ : ℂˣ →ₜ* ℂˣ // ∀ r : ℝˣ, χ (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r) = 1} := by
  let f (φ : (toGroupExtension (galoisAction.comp (toGalois : WeilGroupReal →* _))).Splitting)
      (hφ : Continuous φ) :
      {χ : ℂˣ →ₜ* ℂˣ // ∀ r : ℝˣ, χ (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r) = 1} := by
    let χ : ℂˣ →ₜ* ℂˣ :=
      { toFun := fun z ↦ (φ (includeComplex z)).left
        map_one' := by simp
        map_mul' := by intros; simp [right_splitting]
        continuous_toFun := (continuous_iff_restriction φ).mp hφ }
    exact ⟨χ, (exists_splitting_iff χ.toMonoidHom).mp ⟨φ, fun _ ↦ rfl⟩⟩
  refine GroupExtension.ContinuousConjClasses.lift f ?_
  intro φ ψ hφ hψ h
  exact Subtype.ext (ContinuousMonoidHom.ext ((isConj_iff_restriction_eq φ ψ).mp
    (GroupExtension.IsConj.symm _ h)))

@[simp]
theorem restriction_mk_apply
    (φ : (toGroupExtension (galoisAction.comp (toGalois : WeilGroupReal →* _))).Splitting)
    (hφ : Continuous φ) (z : ℂˣ) :
    (restriction (GroupExtension.ContinuousConjClasses.mk φ hφ)).val z =
      (φ (includeComplex z)).left := by
  unfold restriction
  rw [lift_mk]
  rfl

/-- Restriction for the real norm-one torus identifies continuous parameter classes
with continuous characters of the complex units trivial on the real units. -/
noncomputable def restrictionEquiv :
    (toGroupExtension (galoisAction.comp (toGalois : WeilGroupReal →* _))).ContinuousConjClasses ≃
      {χ : ℂˣ →ₜ* ℂˣ // ∀ r : ℝˣ, χ (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r) = 1} := by
  refine Equiv.ofBijective restriction ⟨?_, ?_⟩
  · intro x y
    induction x using induction_on with
    | mk φ hφ =>
      induction y using induction_on with
      | mk ψ hψ =>
        intro h
        rw [mk_eq_mk_iff]
        apply (isConj_iff_restriction_eq ψ φ).mpr
        intro z
        simpa only [restriction_mk_apply] using congrArg (fun χ ↦ χ.val z) h.symm
  · rintro ⟨χ, hχ⟩
    obtain ⟨σ, hσ⟩ := (exists_splitting_iff χ.toMonoidHom).mpr hχ
    have hc : Continuous σ := (continuous_iff_restriction σ).mpr
      (χ.continuous.congr fun z ↦ (hσ z).symm)
    refine ⟨GroupExtension.ContinuousConjClasses.mk σ hc, ?_⟩
    refine Subtype.ext (ContinuousMonoidHom.ext fun z ↦ ?_)
    rw [restriction_mk_apply]
    exact hσ z

@[simp]
theorem restrictionEquiv_apply
    (x :
    (toGroupExtension (galoisAction.comp (toGalois : WeilGroupReal →* _))).ContinuousConjClasses) :
    restrictionEquiv x = restriction x := by rfl

end TauCeti.Langlands.RealNormOneTorus
