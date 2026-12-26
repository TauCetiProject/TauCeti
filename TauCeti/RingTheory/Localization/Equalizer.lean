/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.Algebra.Subalgebra.Equalizer

/-!
# Localization of equalizers

Let `ε₁ ε₂ : A →ₐ[R] B` be two algebra maps and `M` a submonoid of their equalizer. If both maps
extend to the localization `A'` of `A` at the image of `M`, the equalizer of the extensions is the
localization at `M` of the equalizer of `ε₁` and `ε₂` (`AlgHom.isLocalizationMap_equalizerMap`).
The target `B` is not localized: the extensions exist only if `ε₁` and `ε₂` send `M` to units.
-/

public section

namespace AlgHom

variable {R A A' B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring A'] [Semiring B]
  [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra A A'] [IsScalarTower R A A']
  {ε₁ ε₂ : A →ₐ[R] B} {ε₁' ε₂' : A' →ₐ[R] B}

/-- **Equalizers commute with localization at a submonoid of the equalizer.** Let `M` be a
submonoid of the equalizer of `ε₁ ε₂ : A →ₐ[R] B`, let `A'` be the localization of `A` at the image
of `M`, and let `ε₁' ε₂' : A' →ₐ[R] B` restrict to `ε₁` and `ε₂` on `A`. Then the equalizer of `ε₁'`
and `ε₂'` is the localization at `M` of the equalizer of `ε₁` and `ε₂`. -/
theorem isLocalizationMap_equalizerMap (h₁ : ε₁'.comp (IsScalarTower.toAlgHom R A A') = ε₁)
    (h₂ : ε₂'.comp (IsScalarTower.toAlgHom R A A') = ε₂) (M : Submonoid (equalizer ε₁ ε₂))
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A'] :
    M.IsLocalizationMap (equalizerMap (IsScalarTower.toAlgHom R A A') (AlgHom.id R B)
      (h₁.trans (id_comp ε₁).symm) (h₂.trans (id_comp ε₂).symm)) := by
  subst h₁ h₂
  refine ⟨fun d ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · refine isUnit_of_map_unit (equalizer ε₁' ε₂').val _ ?_
    rw [Subalgebra.val_apply, coe_equalizerMap_apply, IsScalarTower.coe_toAlgHom']
    exact IsLocalization.map_units A'
      (⟨_, Algebra.mem_algebraMapSubmonoid_of_mem d⟩ : Algebra.algebraMapSubmonoid A M)
  · obtain ⟨⟨a, _, d, hd, rfl⟩, ha⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid A M) (z : A')
    simp only [Subalgebra.algebraMap_def, Algebra.algebraMap_self_apply] at ha
    have hz := (mem_equalizer _ _ _).mp z.property
    have hd' := (mem_equalizer _ _ _).mp d.property
    simp only [comp_apply, IsScalarTower.coe_toAlgHom'] at hd'
    refine ⟨(⟨a, ?_⟩, ⟨d, hd⟩), Subtype.ext ?_⟩
    · simp only [mem_equalizer, comp_apply, IsScalarTower.coe_toAlgHom', ← ha, map_mul, hz, hd']
    · simpa only [Subalgebra.coe_mul, coe_equalizerMap_apply, IsScalarTower.coe_toAlgHom'] using ha
  · have hxy' := congrArg Subtype.val hxy
    simp only [coe_equalizerMap_apply, IsScalarTower.coe_toAlgHom'] at hxy'
    obtain ⟨⟨_, d, hd, rfl⟩, h⟩ :=
      IsLocalization.exists_of_eq (M := Algebra.algebraMapSubmonoid A M) hxy'
    exact ⟨⟨d, hd⟩, Subtype.ext h⟩

end AlgHom
