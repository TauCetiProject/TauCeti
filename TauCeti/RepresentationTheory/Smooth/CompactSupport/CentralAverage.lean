/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.CosetIntegral
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.CentralCharacter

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
* `TauCeti.HaarMeasureWithValues.toQuotient_averageMod_one`: for the trivial character, the average
  is the integral along the cosets of `Z`.
* `TauCeti.HaarMeasureWithValues.averageMod_surjective`: averaging is surjective.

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

/-- The linear form `F ↦ ∫_Z F(z) χ(z)⁻¹ dν(z)` on test functions on `Z`. -/
private noncomputable def integralCharacter : compactlySupported A Z A →ₗ[A] A where
  toFun F := ν.integral (smulLocallyConstant F hχ.inv.toLocallyConstant)
  map_add' F F' := by
    rw [← map_add]
    congr 1
    ext
    simp [add_mul]
  map_smul' c F := by
    rw [← map_smul]
    congr 1
    ext
    simp [mul_assoc]

private theorem integralCharacter_apply (F : compactlySupported A Z A) :
    integralCharacter hχ ν F = ν.integral (smulLocallyConstant F hχ.inv.toLocallyConstant) :=
  rfl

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
          have h (F : compactlySupported A Z A) :
              smulLocallyConstant (compactlySupportedRep A Z Z A z⁻¹ F)
                hχ.inv.toLocallyConstant = (χ z : A) • compactlySupportedRep A Z Z A z⁻¹
                  (smulLocallyConstant F hχ.inv.toLocallyConstant) := by
            ext x
            simp [mul_left_comm (χ z : A)]
          rw [cosetSlice_mul_coe, integralCharacter_apply, h, map_smul,
            integral_compactlySupportedRep, smul_eq_mul, integralCharacter_apply])
        (hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 f.property))
        fun g hg ↦ by
          by_contra h
          refine hg ((congrArg (integralCharacter hχ ν) (cosetSlice_eq_zero ?_)).trans (map_zero _))
          rintro ⟨x, hx, hxg⟩
          exact h ⟨x, hx, _, QuotientGroup.eq.1 hxg, by simp⟩⟩
  map_add' f f' := by ext; simp
  map_smul' c f := by ext; simp

/-- The average of `f` at `g` is the integral of `z ↦ f(g z) χ(z)⁻¹` over `Z`. -/
theorem averageMod_apply (f : compactlySupported A G A) (g : G) :
    (averageMod hχ ν f : LocallyConstant G A) g =
      ν.integral (smulLocallyConstant (cosetSlice A A Z g f) hχ.inv.toLocallyConstant) :=
  (rfl)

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

/-- Translating a test function on the right by a central element `z ∈ Z` multiplies its average by
`χ(z)`. -/
theorem averageMod_compactlySupportedRightRep (hZG : Z ≤ Subgroup.center G) (z : Z)
    (f : compactlySupported A G A) :
    averageMod hχ ν (compactlySupportedRightRep A G A (z : G) f) =
      (χ z : A) • averageMod hχ ν f := by
  have h : compactlySupportedRightRep A G A (z : G) f =
      compactlySupportedRep A G G A (z : G)⁻¹ f := by
    ext x
    simp [Subgroup.mem_center_iff.1 (hZG z.property) x]
  rw [h, averageMod_compactlySupportedRep]
  ext x
  simp [(compactlySupportedMod.hasCentralCharacter (averageMod hχ ν f)).apply_mul_left hZG]

/-- **Twisting.** Averaging against `χ' = χ ψ|_Z` the product of `f` with a smooth character `ψ` of
`G` gives the product of the average of `f` with `ψ`. -/
theorem averageMod_smulLocallyConstant {χ' : Z →* Aˣ} (hχ' : IsSmoothCharacter χ') {ψ : G →* Aˣ}
    (hψ : IsSmoothCharacter ψ) (h : ∀ z : Z, χ' z = χ z * ψ z) (f : compactlySupported A G A) :
    averageMod hχ' ν (smulLocallyConstant f hψ.toLocallyConstant) =
      compactlySupportedMod.mulCharacter hψ h (averageMod hχ ν f) := by
  ext g
  rw [averageMod_apply, compactlySupportedMod.mulCharacter_apply, averageMod_apply, mul_comm,
    ← smul_eq_mul, ← map_smul]
  congr 1
  ext z
  have hz : ((χ' z)⁻¹ : Aˣ) = (χ z)⁻¹ * (ψ z)⁻¹ := by rw [h, mul_inv]
  simp only [smulLocallyConstant_apply, cosetSlice_apply, IsSmoothCharacter.coe_toLocallyConstant,
    inv_apply, hz, map_mul, Units.val_mul, smul_eq_mul, SetLike.val_smul, smul_apply]
  rw [show ∀ a b c d e : A, a * (b * c) * (d * e) = b * (a * d) * (c * e) by intros; ring,
    Units.mul_inv, mul_one]

/-- For the trivial character, the average is the integral along the cosets of `Z`. -/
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
theorem averageMod_smulLocallyConstant_apply_of_hasCentralCharacter
    (f : compactlySupported A G A) {F : LocallyConstant G A}
    (hF : HasCentralCharacter Z χ F) (g : G) :
    (averageMod hχ ν (smulLocallyConstant f F) : LocallyConstant G A) g =
      (cosetIntegral A ν f : LocallyConstant (G ⧸ Z) A) g * F g := by
  rw [averageMod_apply, cosetIntegral_apply_mk, mul_comm, ← smul_eq_mul, ← map_smul]
  congr 1
  ext z
  simp only [smulLocallyConstant_apply, cosetSlice_apply, IsSmoothCharacter.coe_toLocallyConstant,
    inv_apply, hF.apply_mul, smul_eq_mul, SetLike.val_smul, smul_apply]
  rw [show ∀ a b c d : A, a * (b * c) * d = c * a * (b * d) by intros; ring,
    Units.mul_inv, mul_one]

end Average

section Surjective

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] {Z : Subgroup G} [IsClosed (Z : Set G)]
  {χ : Z →* Aˣ} (hχ : IsSmoothCharacter χ) {ν : HaarMeasureWithValues A Z} {U₀ : OpenSubgroup Z}
  {hU₀ : IsCompact (U₀ : Set Z)}

/-- **Averaging is surjective**: if `ν` gives some compact open subgroup of `Z` a unit volume, then
every test function with central character `χ` is the average of a test function with compact
support. -/
theorem averageMod_surjective (h₀ : IsUnit (ν (U₀.toCompactOpens hU₀))) :
    Surjective (averageMod hχ ν) := fun F ↦ by
  have hS := compactlySupportedMod.isCompact_image_support F
  obtain hF | ⟨x, hx⟩ := (support (F : LocallyConstant G A)).eq_empty_or_nonempty
  · refine ⟨0, ?_⟩
    ext g
    simp [congrFun (support_eq_empty_iff.1 hF) g]
  -- A nonzero `F` makes `G ⧸ Z`, and hence `G`, locally compact.
  have : LocallyCompactSpace Z :=
    hU₀.locallyCompactSpace_of_mem_nhds_of_group (U₀.isOpen.mem_nhds U₀.one_mem)
  have : LocallyCompactSpace G := QuotientGroup.locallyCompactSpace_of_isCompact_of_mem_nhds hS
    (QuotientGroup.isOpenMap_coe.image_mem_nhds ((isClopen_support _).isOpen.mem_nhds hx))
  obtain ⟨f, hf⟩ := exists_forall_cosetIntegral_eq_one h₀ hS
  refine ⟨smulLocallyConstant f F, ?_⟩
  ext g
  rw [averageMod_smulLocallyConstant_apply_of_hasCentralCharacter hχ ν f
    (compactlySupportedMod.hasCentralCharacter F)]
  by_cases hg : (F : LocallyConstant G A) g = 0
  · simp [hg]
  · rw [hf g ⟨g, hg, rfl⟩, one_mul]

end Surjective

end TauCeti.HaarMeasureWithValues
