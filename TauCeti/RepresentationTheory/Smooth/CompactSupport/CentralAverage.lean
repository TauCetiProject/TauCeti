/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.CosetIntegral
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.CentralCharacter
import TauCeti.Topology.LocallyConstant.Distribution.Basic

/-!
# Averaging test functions against a central character

Let `Z` be a closed subgroup of a Hausdorff topological group `G`, for instance the centre, let
`χ : Z →* Aˣ` be a smooth character with values in a commutative semiring `A`, and let `ν` be a left
Haar measure on `Z` with values in `A`. For a locally constant function `f : G → A` with compact
support, the average

`f^χ(g) = ∫_Z χ(z)⁻¹ f(g z) dν(z)`

satisfies `f^χ(g z) = χ(z) f^χ(g)` and has compact support modulo `Z`. So `f ↦ f^χ` is a linear
map from `C_c^∞(G)` to the space `LocallyConstant.compactlySupportedMod χ` of test functions with
central character `χ`. If `ν` gives some compact open subgroup of `Z` a unit volume and `G` is
nonarchimedean, the map is surjective. This is how statements about functions with compact support
are transferred to functions with a fixed central character, whose support is only compact modulo
the centre.

For a central subgroup `Z` and coefficients in a field, `f^χ` has the same values as the twisted
integral `TauCeti.twistedIntegral`, which is a map to a compactly induced representation.

## Main definitions

* `TauCeti.HaarMeasureWithValues.averageMod`: the map `f ↦ f^χ`.

## Main results

* `TauCeti.HaarMeasureWithValues.averageMod_apply`: the value of `f^χ` as an integral over `Z`.
* `TauCeti.HaarMeasureWithValues.averageMod_compactlySupportedRep`: averaging commutes with left
  translation by `G`.
* `TauCeti.HaarMeasureWithValues.averageMod_compactlySupportedRightRep_apply`: averaging commutes
  with right translation by the elements that commute with `Z`, so by all of `G` if `Z` is central.
* `TauCeti.HaarMeasureWithValues.averageMod_smulLocallyConstant_apply`: the average of the product
  of `f` with a function that has a central character `θ`, with the twist by a smooth character of
  `G` and the projection formula as special cases.
* `TauCeti.HaarMeasureWithValues.toQuotient_averageMod_one`: for the trivial character, the average
  is the integral along the cosets of `Z`.
* `TauCeti.HaarMeasureWithValues.averageMod_surjective`: averaging is surjective if `G` is
  nonarchimedean and `ν` gives some compact open subgroup of `Z` a unit volume.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.4.
-/

public section

open Function LocallyConstant LocallyConstant.compactlySupported TauCeti

namespace TauCeti.HaarMeasureWithValues

section Average

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Subgroup G} {χ : Z →* Aˣ} (hχ : IsSmoothCharacter χ) (ν : HaarMeasureWithValues A Z)

/-- The linear form `F ↦ ∫_Z F(z) χ(z)⁻¹ dν(z)` on test functions on `Z`: the product of the
distribution `ν` with the locally constant function `χ⁻¹`. -/
private noncomputable def integralCharacter : compactlySupported A Z A →ₗ[A] A :=
  LocallyConstantDistribution.equivLinearMap A Z A (hχ.inv.toLocallyConstant •
    (LocallyConstantDistribution.equivLinearMap A Z A).symm ν.integral)

private theorem integralCharacter_apply (F : compactlySupported A Z A) :
    integralCharacter hχ ν F = ν.integral (smulLocallyConstant F hχ.inv.toLocallyConstant) := by
  simp [integralCharacter]

variable [T2Space G] [IsClosed (Z : Set G)]

/-- **Averaging test functions against a character** `χ` of a closed subgroup `Z`: the linear map
`f ↦ (g ↦ ∫_Z χ(z)⁻¹ f(g z) dν(z))` from test functions on `G` to test functions with central
character `χ`. -/
noncomputable def averageMod : compactlySupported A G A →ₗ[A] compactlySupportedMod χ where
  toFun f :=
    ⟨⟨fun g ↦ integralCharacter hχ ν (cosetSlice A A Z g f),
        (isLocallyConstant_cosetSlice f).comp (integralCharacter hχ ν)⟩,
      mem_compactlySupportedMod_of_support_subset_mul
        (hasCentralCharacter_iff.2 fun z g ↦ by
          simp only [LocallyConstant.coe_mk]
          rw [cosetSlice_mul_coe, integralCharacter_apply,
            smulLocallyConstant_compactlySupportedRep, map_smul, integral_compactlySupportedRep,
            integralCharacter_apply]
          simp)
        (hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 f.property))
        fun g hg ↦ by
          by_contra h
          refine hg ((congrArg (integralCharacter hχ ν) (cosetSlice_eq_zero ?_)).trans (map_zero _))
          rintro ⟨x, hx, hxg⟩
          exact h ⟨x, hx, _, QuotientGroup.eq.1 hxg, by simp⟩⟩
  map_add' f f' := by ext; simp
  map_smul' c f := by ext; simp

/-- The average of `f` at `g` is the integral of `z ↦ f(g z) χ(z)⁻¹` over `Z`. -/
@[simp]
theorem averageMod_apply (f : compactlySupported A G A) (g : G) :
    (averageMod hχ ν f : LocallyConstant G A) g =
      ν.integral (smulLocallyConstant (cosetSlice A A Z g f) hχ.inv.toLocallyConstant) :=
  integralCharacter_apply hχ ν _

/-- Averaging is additive in the Haar measure on `Z`. -/
@[simp]
theorem averageMod_add_measure (ν' : HaarMeasureWithValues A Z) :
    averageMod hχ (ν + ν') = averageMod hχ ν + averageMod hχ ν' := by
  ext f g
  simp [averageMod_apply, CompactOpensAddContent.integral_add_measure]

/-- Averaging is homogeneous in the Haar measure on `Z`. -/
@[simp]
theorem averageMod_smul_measure (c : A) :
    averageMod hχ (c • ν) = c • averageMod hχ ν := by
  ext f g
  simp [averageMod_apply, CompactOpensAddContent.integral_smul_measure]

/-- **Averaging commutes with left translation by `G`.** -/
@[simp]
theorem averageMod_compactlySupportedRep (x : G) (f : compactlySupported A G A) :
    averageMod hχ ν (compactlySupportedRep A G G A x f) =
      compactlySupportedModRep χ x (averageMod hχ ν f) := by
  ext g
  simp [averageMod_apply, cosetSlice_compactlySupportedRep]

/-- **Averaging commutes with right translation by the centralizer of `Z`**: if `x` commutes with
`Z`, then the average of `y ↦ f(y x)` at `g` is the average of `f` at `g x`. -/
theorem averageMod_compactlySupportedRightRep_apply {x : G}
    (hx : x ∈ Subgroup.centralizer (Z : Set G)) (f : compactlySupported A G A) (g : G) :
    (averageMod hχ ν (compactlySupportedRightRep A G A x f) : LocallyConstant G A) g =
      (averageMod hχ ν f : LocallyConstant G A) (g * x) := by
  rw [averageMod_apply, averageMod_apply]
  congr 2
  ext z
  simp [mul_assoc, Subgroup.mem_centralizer_iff.1 hx z z.property]

/-- If `Z` is commutative, translating a test function on the right by `z ∈ Z` multiplies its
average by `χ(z)`. -/
theorem averageMod_compactlySupportedRightRep [IsMulCommutative Z] (z : Z)
    (f : compactlySupported A G A) :
    averageMod hχ ν (compactlySupportedRightRep A G A (z : G) f) =
      (χ z : A) • averageMod hχ ν f := by
  ext g
  rw [averageMod_compactlySupportedRightRep_apply hχ ν (Subgroup.le_centralizer Z z.property),
    compactlySupportedMod.apply_mul]
  simp

/-- **Products with functions that have a central character.** If `F` has central character `θ` and
`χ' = χ θ`, then the average against `χ'` of the product of a test function `f` with `F` is the
product of the average of `f` against `χ` with `F`. -/
theorem averageMod_smulLocallyConstant_apply {χ' θ : Z →* Aˣ} (hχ' : IsSmoothCharacter χ')
    (h : ∀ z, χ' z = χ z * θ z) (f : compactlySupported A G A) {F : LocallyConstant G A}
    (hF : HasCentralCharacter Z θ F) (g : G) :
    (averageMod hχ' ν (smulLocallyConstant f F) : LocallyConstant G A) g =
      (averageMod hχ ν f : LocallyConstant G A) g * F g := by
  rw [averageMod_apply, averageMod_apply, mul_comm, ← smul_eq_mul, ← map_smul]
  congr 1
  ext z
  have hz : (θ z : A) * ((χ' z)⁻¹ : Aˣ) = ((χ z)⁻¹ : Aˣ) := by
    rw [← Units.val_mul, h, mul_inv_rev, mul_inv_cancel_left]
  simp only [smulLocallyConstant_apply, cosetSlice_apply, IsSmoothCharacter.coe_toLocallyConstant,
    inv_apply, hF.apply_mul, ← hz, smul_eq_mul, SetLike.val_smul, smul_apply]
  ring

/-- **Twisting.** Averaging against `χ' = χ ψ|_Z` the product of `f` with a smooth character `ψ` of
`G` gives the product of the average of `f` with `ψ`. -/
theorem averageMod_smulLocallyConstant_eq_mulCharacter {χ' : Z →* Aˣ}
    (hχ' : IsSmoothCharacter χ') {ψ : G →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (h : ∀ z : Z, χ' z = χ z * ψ z) (f : compactlySupported A G A) :
    averageMod hχ' ν (smulLocallyConstant f hψ.toLocallyConstant) =
      compactlySupportedMod.mulCharacter hψ h (averageMod hχ ν f) := by
  ext g
  rw [averageMod_smulLocallyConstant_apply hχ ν hχ' (θ := ψ.comp Z.subtype) h f
    (by simpa using hasCentralCharacter_val Z ψ), compactlySupportedMod.mulCharacter_apply,
    hψ.coe_toLocallyConstant]

/-- For the trivial character, the average is the integral along the cosets of `Z`. -/
@[simp]
theorem toQuotient_averageMod_one (f : compactlySupported A G A) :
    compactlySupportedMod.toQuotient (averageMod isSmoothCharacter_one ν f) =
      cosetIntegral A ν f := by
  ext q
  induction q using QuotientGroup.induction_on
  rw [compactlySupportedMod.toQuotient_apply_mk, averageMod_apply, cosetIntegral_apply_mk]
  congr 1
  ext z
  simp

/-- **Projection formula.** If `F` has central character `χ`, then the average against `χ` of the
product of a test function `f` with `F` is `F` times the integral of `f` along the cosets of `Z`. -/
theorem averageMod_smulLocallyConstant_apply_eq_cosetIntegral_mul
    (f : compactlySupported A G A) {F : LocallyConstant G A}
    (hF : HasCentralCharacter Z χ F) (g : G) :
    (averageMod hχ ν (smulLocallyConstant f F) : LocallyConstant G A) g =
      (cosetIntegral A ν f : LocallyConstant (G ⧸ Z) A) g * F g := by
  rw [averageMod_smulLocallyConstant_apply isSmoothCharacter_one ν hχ (by simp) f hF,
    ← toQuotient_averageMod_one, compactlySupportedMod.toQuotient_apply_mk]

end Average

section Surjective

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] {Z : Subgroup G} [IsClosed (Z : Set G)]
  {χ : Z →* Aˣ} (hχ : IsSmoothCharacter χ) {ν : HaarMeasureWithValues A Z} {U₀ : OpenSubgroup Z}
  {hU₀ : IsCompact (U₀ : Set Z)}

/-- **Averaging is surjective**: if `G` is nonarchimedean and `ν` gives some compact open subgroup
of `Z` a unit volume, then every test function with central character `χ` is the average of a test
function with compact support. -/
theorem averageMod_surjective (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) :
    Surjective (averageMod hχ ν) := fun F ↦ by
  have hF := compactlySupportedMod.hasCentralCharacter F
  obtain ⟨f, hf⟩ := exists_forall_cosetIntegral_eq_one_of_isOpen h₀
    (compactlySupportedMod.isCompact_image_support F) hF.isClopen_image_support.isOpen
  refine ⟨smulLocallyConstant f F, ?_⟩
  ext g
  rw [averageMod_smulLocallyConstant_apply_eq_cosetIntegral_mul hχ ν f hF]
  by_cases hg : (F : LocallyConstant G A) g = 0
  · simp [hg]
  · rw [hf g ⟨g, hg, rfl⟩, one_mul]

end Surjective

end TauCeti.HaarMeasureWithValues
