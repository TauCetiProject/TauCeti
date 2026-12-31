/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.Hecke.Module
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator

/-!
# Smoothing linear forms by test functions

Let `G` be a Hausdorff topological group in which the compact open subgroups of pro-order invertible
in the coefficients `A` form a neighbourhood basis of `1`, as for `A = ℂ` and `G` locally profinite.
Let `ρ` be a smooth representation of `G` on an `A`-module `V`, `μ` a Haar measure with values in
`A` and `ℓ` a linear form on `V`, not necessarily smooth. For a test function `f` the linear form

`ℓ ∘ ρ(f) : v ↦ ∫ f(g) ℓ (ρ(g) v) dμ(g)`

is invariant under a small open subgroup, so it lies in the smooth dual `V^∨`. This gives a linear
map from the test functions to `V^∨`, which is equivariant for right translation up to the modular
character of `G`. It is how a linear form that is only equivariant under a subgroup, such as a
Whittaker functional, enters the representation theory of `G`.

## Main definitions

* `Representation.smoothing`: the bilinear map `(ℓ, f) ↦ ℓ ∘ ρ(f)` with values in `V^∨`.

## Main results

* `Representation.smoothing_compactlySupportedRightRep`: equivariance for right translation.
* `Representation.smoothing_convolution`: compatibility with the product of test functions.
* `Representation.smoothing_injective`: `ℓ` is determined by the forms `ℓ ∘ ρ(f)`, if `μ` gives some
  compact open subgroup a unit volume. Over a field this means `μ ≠ 0`.
* `Representation.smoothing_surjective`: over a field, if `ρ` is irreducible and admissible, `ℓ ≠ 0`
  and `μ ≠ 0`, every smooth linear form is of the form `ℓ ∘ ρ(f)`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §2.
-/

public section

open LocallyConstant Module TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

section CommSemiring

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommMonoid V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]
  (μ : HaarMeasureWithValues A G)

private theorem comp_integratedAction_mem_smoothVectors (hG : HasCofinalUnitProOrder A G)
    (ℓ : Dual A V) (f : compactlySupported A G A) :
    ℓ ∘ₗ integratedAction μ ρ f ∈ ρ.dual.smoothVectors := by
  obtain ⟨U₀, hU₀, h₀, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  refine mem_smoothVectors_iff.2 (Subgroup.isOpen_mono (H₁ := U₀.toSubgroup ⊓
    (compactlySupportedRightRep A G A).stabilizer f) (fun u hu ↦ ?_)
      (U₀.isOpen.inter (IsSmooth.isOpen_stabilizer f)))
  refine mem_stabilizer.2 (LinearMap.ext fun v ↦ ?_)
  have h := integratedAction_compactlySupportedRightRep_eq_smul μ ρ hU₀ h₀ u f v
  rw [mem_stabilizer.1 hu.2, rightTranslationCharacter_apply_of_mem hU₀ h₀ hU₀ hu.1, inv_one,
    one_smul] at h
  simp [dual_apply, Dual.transpose_apply, h]

/-- **Smoothing of linear forms.** The bilinear map `(ℓ, f) ↦ ℓ ∘ ρ(f)` from linear forms on a
smooth representation and test functions to the smooth dual. The compact open subgroups of `G` of
pro-order invertible in `A` are assumed to form a neighbourhood basis of `1`. -/
noncomputable def smoothing (hG : HasCofinalUnitProOrder A G) :
    Dual A V →ₗ[A] compactlySupported A G A →ₗ[A] ρ.dual.smoothVectors.toSubmodule :=
  LinearMap.mk₂ A
    (fun ℓ f ↦ ⟨ℓ ∘ₗ integratedAction μ ρ f, comp_integratedAction_mem_smoothVectors ρ μ hG ℓ f⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.add_comp _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.smul_comp _ _ _))
    (fun _ _ _ ↦ Subtype.ext (by simp [LinearMap.comp_add]))
    (fun _ _ _ ↦ Subtype.ext (by simp [LinearMap.comp_smul]))

variable {ρ μ} (hG : HasCofinalUnitProOrder A G)

/-- The value of the smoothing map at `ℓ` and a test function `f` is the linear form `ℓ ∘ ρ(f)`. -/
@[simp]
theorem coe_smoothing_apply (ℓ : Dual A V) (f : compactlySupported A G A) :
    (ρ.smoothing μ hG ℓ f : Dual A V) = ℓ ∘ₗ integratedAction μ ρ f :=
  (rfl)

/-- Left translation of the test function: `ℓ ∘ ρ(l_g f) = (ℓ ∘ ρ(g)) ∘ ρ(f)`. -/
theorem smoothing_compactlySupportedRep (ℓ : Dual A V) (g : G) (f : compactlySupported A G A) :
    ρ.smoothing μ hG ℓ (compactlySupportedRep A G G A g f) = ρ.smoothing μ hG (ℓ ∘ₗ ρ g) f := by
  ext v
  simp [integratedAction_compactlySupportedRep]

/-- **Equivariance for right translation**, up to the character `χ_G` of right translation of Haar
measures: `ℓ ∘ ρ(r_g f) = χ_G(g)⁻¹ ρ^∨(g) (ℓ ∘ ρ(f))` for `(r_g f)(x) = f(x g)`. -/
theorem smoothing_compactlySupportedRightRep {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (h₀ : HasUnitProOrder A U₀) (ℓ : Dual A V) (g : G)
    (f : compactlySupported A G A) :
    ρ.smoothing μ hG ℓ (compactlySupportedRightRep A G A g f) =
      (rightTranslationCharacter A hU₀ h₀ g)⁻¹ • ρ.smoothDual g (ρ.smoothing μ hG ℓ f) := by
  ext v
  simp [integratedAction_compactlySupportedRightRep_eq_smul μ ρ hU₀ h₀, Units.smul_def, dual_apply,
    Dual.transpose_apply]

/-- **Equivariance for right translation by an element which preserves the Haar measure.** If
`μ(K g) = μ(K)` for all compact open `K`, then `ℓ ∘ ρ(r_g f) = ρ^∨(g) (ℓ ∘ ρ(f))`. -/
theorem smoothing_compactlySupportedRightRep_of_rightTranslation_eq {g : G}
    (hg : rightTranslation A A G g μ = μ) (ℓ : Dual A V) (f : compactlySupported A G A) :
    ρ.smoothing μ hG ℓ (compactlySupportedRightRep A G A g f) =
      ρ.smoothDual g (ρ.smoothing μ hG ℓ f) := by
  have hg' : rightTranslation A A G g⁻¹ μ = μ := (inv_apply_eq_iff _).2 hg.symm
  ext v
  simp [integratedAction_compactlySupportedRightRep, hg', dual_apply, Dual.transpose_apply]

/-- **Compatibility with convolution**: `ℓ ∘ ρ(f₁ ⋆ f₂) = (ℓ ∘ ρ(f₁)) ∘ ρ(f₂)`. -/
theorem smoothing_convolution (ℓ : Dual A V) (f₁ f₂ : compactlySupported A G A) :
    ρ.smoothing μ hG ℓ (μ.convolution f₁ f₂) =
      ρ.smoothing μ hG (ρ.smoothing μ hG ℓ f₁ : Dual A V) f₂ := by
  ext v
  simp [integratedAction_convolution]

/-- If the Haar measure `μ` gives some compact open subgroup a unit volume, then a linear form `ℓ`
is determined by the smooth linear forms `ℓ ∘ ρ(f)`. Over a field it is enough that `μ ≠ 0`
(`TauCeti.HaarMeasureWithValues.apply_toCompactOpens_ne_zero`). -/
theorem smoothing_injective {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) : Function.Injective (ρ.smoothing μ hG) := by
  refine fun ℓ₁ ℓ₂ h ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨e, he⟩ := exists_forall_integratedAction_eq_self μ ρ hG hU₀ h₀
    ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
  rw [← he v fun u hu ↦ mem_stabilizer.1 hu, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← coe_smoothing_apply hG, ← coe_smoothing_apply hG, h]

end CommSemiring

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  {μ : HaarMeasureWithValues k G} (hG : HasCofinalUnitProOrder k G)

/-- **Every smooth linear form is a smoothing of `ℓ`**, for a nonzero linear form `ℓ` on an
irreducible admissible representation over a field `k` and a nonzero Haar measure `μ`. The compact
open subgroups of `G` of pro-order invertible in `k` are assumed to form a neighbourhood basis of
`1`. -/
theorem smoothing_surjective [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hμ : μ ≠ 0) {ℓ : Dual k V} (hℓ : ℓ ≠ 0) : Function.Surjective (ρ.smoothing μ hG ℓ) := by
  obtain ⟨U₀, hU₀, h₀, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  have hunit := isUnit_iff_ne_zero.2 (apply_toCompactOpens_ne_zero hU₀ h₀ hμ)
  have := hρ.smoothDual hG
  let S : Subrepresentation ρ.smoothDual := ⟨LinearMap.range (ρ.smoothing μ hG ℓ), by
    rintro g _ ⟨f, rfl⟩
    refine ⟨(rightTranslationCharacter k hU₀ h₀ g : k) • compactlySupportedRightRep k G k g f, ?_⟩
    rw [map_smul, smoothing_compactlySupportedRightRep hG hU₀ h₀, ← Units.smul_def,
      smul_inv_smul]⟩
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun h ↦
    hℓ <| (map_eq_zero_iff _ (smoothing_injective hG hU₀ hunit)).1 <| LinearMap.range_eq_bot.1 <|
      congrArg Subrepresentation.toSubmodule h
  exact LinearMap.range_eq_top.1 (congrArg Subrepresentation.toSubmodule hS)

end Field

end Representation
