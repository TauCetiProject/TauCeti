/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.CharacterIdempotent
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CentralCharacter
import TauCeti.GroupTheory.Coset.Card

/-!
# The trace of the idempotent attached to a character of a subgroup

Let `Z` be a closed normal subgroup of a topological group `G`, for instance its centre, let `H` be
an open subgroup of `G` which contains `Z` and is compact modulo `Z`, and let `ψ` be a smooth
character of `H` with values in `ℝ` or `ℂ`. For a Haar measure `μ` on `G ⧸ Z`, the function

`e_H^ψ(g) = ψ(g)⁻¹ / vol(H / Z)` for `g ∈ H`, and `e_H^ψ(g) = 0` otherwise

(`Subgroup.characterIdempotent`) is a test function with central character `ω⁻¹`, where `ω` is the
restriction of `ψ` to `Z`. On a smooth representation `ρ` of `G` on which `Z` acts through `ω`, it
acts as a projection onto the space of vectors on which `H` acts through `ψ`. So its trace is the
dimension of this space, if `ρ` has finite-dimensional invariants.

## Main definitions

* `Subgroup.characterIdempotentMod`: the function `e_H^ψ` as an element of
  `LocallyConstant.compactlySupportedMod ω⁻¹`.

## Main results

* `Representation.isProj_integratedActionMod_characterIdempotentMod`: `ρ(e_H^ψ)` is a projection
  onto the space of vectors on which `H` acts through `ψ`.
* `Representation.traceDistributionMod_characterIdempotentMod`: the trace of `ρ(e_H^ψ)` is the
  dimension of this space, which is finite
  (`Representation.finiteDimensional_of_isProj_leftSmoothEnd`).

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.
-/

public section

noncomputable section

open LocallyConstant MeasureTheory TauCeti TauCeti.HaarMeasureWithValues TopologicalSpace

variable {G 𝕜 : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] {Z H : Subgroup G}
  [MeasurableSpace (G ⧸ Z)] {ψ : H →* 𝕜ˣ} {ω : Z →* 𝕜ˣ}

namespace Subgroup

/-- The function `e_H^ψ` is locally constant if `H` is open and `ψ` is smooth. -/
theorem isLocallyConstant_characterIdempotent [SeparatelyContinuousMul G] (μ : Measure (G ⧸ Z))
    (hH : IsOpen (H : Set G)) (hψ : IsSmoothCharacter ψ) :
    IsLocallyConstant (characterIdempotent H μ ψ) := by
  refine OpenSubgroup.isLocallyConstant_of_forall_mul_eq
    ⟨ψ.ker.map H.subtype, hH.isOpenMap_subtypeVal _ (isSmoothCharacter_iff.1 hψ)⟩ ?_
  rintro _ ⟨u, hu, rfl⟩ g
  rw [subtype_apply, characterIdempotent_mul_left, MonoidHom.mem_ker.1 hu, inv_one, Units.val_one,
    one_mul]

variable [SeparatelyContinuousMul G] (μ : Measure (G ⧸ Z)) (hH : IsOpen (H : Set G))
  (hHc : IsCompact ((↑) '' (H : Set G) : Set (G ⧸ Z))) (hψ : IsSmoothCharacter ψ) (hZ : Z ≤ H)
  (hω : ∀ z : Z, ω z = ψ ⟨z, hZ z.property⟩)

/-- **The idempotent `e_H^ψ` as a test function with a central character.** Here `H` is an open
subgroup of `G` which contains `Z` and is compact modulo `Z`, and `ψ` is a smooth character of `H`
with restriction `ω` to `Z`. -/
def characterIdempotentMod : compactlySupportedMod ω⁻¹ :=
  ⟨⟨characterIdempotent H μ ψ, isLocallyConstant_characterIdempotent μ hH hψ⟩, by
    have h : HasCentralCharacter Z ω⁻¹ (characterIdempotent H μ ψ) :=
      hasCentralCharacter_iff.2 fun z g ↦ by
        rw [inv_apply, hω, ← characterIdempotent_mul_right]
    refine mem_compactlySupportedMod.2 ⟨h, hHc.of_isClosed_subset
      (HasCentralCharacter.isClopen_image_support (f := ⟨_, _⟩) h).isClosed (Set.image_mono ?_)⟩
    exact fun g hg ↦ by_contra fun h ↦ hg (characterIdempotent_apply_of_notMem h)⟩

@[simp]
theorem coe_characterIdempotentMod :
    ⇑(characterIdempotentMod μ hH hHc hψ hZ hω : LocallyConstant G 𝕜) =
      characterIdempotent H μ ψ :=
  (rfl)

/-- Left translation by `h ∈ H` multiplies `e_H^ψ` by `ψ(h)`. -/
theorem characterIdempotentMod_mem_charEigenspace :
    characterIdempotentMod μ hH hHc hψ hZ hω ∈
      Representation.charEigenspace ((compactlySupportedModRep ω⁻¹).comp H.subtype) ψ := by
  refine (Representation.mem_charEigenspace_iff _ _).2 fun h ↦ compactlySupportedMod.ext fun g ↦ ?_
  simpa using characterIdempotent_mul_left (μ := μ) (ψ := ψ) h⁻¹ g

end Subgroup

namespace Representation

open Subgroup

variable [IsTopologicalGroup G] [Z.Normal] [T2Space (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {V : Type*}
  [AddCommGroup V] [Module 𝕜 V] (ρ : Representation 𝕜 G V) [ρ.IsSmooth]
  (hρ : ∀ (z : Z) v, ρ z v = ω z • v) (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure]
  (hH : IsOpen (H : Set G)) (hHc : IsCompact ((↑) '' (H : Set G) : Set (G ⧸ Z)))
  (hψ : IsSmoothCharacter ψ) (hZ : Z ≤ H) (hω : ∀ z : Z, ω z = ψ ⟨z, hZ z.property⟩)

/-- **The idempotent `e_H^ψ` acts as a projection** onto the space of vectors on which `H` acts
through `ψ`. -/
theorem isProj_integratedActionMod_characterIdempotentMod :
    LinearMap.IsProj (charEigenspace (ρ.comp H.subtype) ψ)
      ((ofMeasureRCLike 𝕜 μ).integratedActionMod ρ hρ
        (characterIdempotentMod μ hH hHc hψ hZ hω)) where
  map_mem := integratedActionMod_mem_charEigenspace _ ρ hρ
    (characterIdempotentMod_mem_charEigenspace μ hH hHc hψ hZ hω)
  map_id v hv := by
    have ho := QuotientGroup.isOpenMap_coe (N := Z) _ hH
    have hmem (g : G) : (g : G ⧸ Z) ∈ ((↑) '' (H : Set G) : Set (G ⧸ Z)) ↔ g ∈ H :=
      mk_mem_image_iff_of_forall_mul_mem fun _ hk _ hz ↦ H.mul_mem hk (hZ hz)
    have hv0 : ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.2 <| ENNReal.toReal_ne_zero.2
        ⟨(ho.measure_pos μ ⟨_, 1, one_mem _, rfl⟩).ne', hHc.measure_ne_top⟩
    rw [integratedActionMod_eq_smul_of_forall (ofMeasureRCLike 𝕜 μ) ⟨⟨_, hHc⟩, ho⟩
      (w := ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ • v) (fun g hg ↦ ?_) fun g hg ↦ ?_,
      ofMeasureRCLike_apply]
    · exact smul_inv_smul₀ hv0 v
    · lift g to H using (hmem g).1 hg
      rw [coe_characterIdempotentMod, characterIdempotent_apply_coe, mul_smul]
      congr 1
      exact (mem_charEigenspace_iff_inv_smul _ _).1 hv g
    · rw [coe_characterIdempotentMod, characterIdempotent_apply_of_notMem (mt (hmem g).2 hg),
        zero_smul]

variable [ρ.HasFiniteProjectiveInvariants] (hG : HasCofinalUnitProOrder 𝕜 G)

/-- **The trace of the idempotent `e_H^ψ`** on `ρ` is the dimension of the space of vectors on which
`H` acts through `ψ`. -/
theorem traceDistributionMod_characterIdempotentMod :
    ρ.traceDistributionMod hρ hG (characterIdempotentMod μ hH hHc hψ hZ hω) (ofMeasureRCLike 𝕜 μ) =
      Module.finrank 𝕜 (charEigenspace (ρ.comp H.subtype) ψ) := by
  rw [traceDistributionMod_apply]
  exact smoothTrace_eq_finrank_of_isProj hG
    (ρ.isProj_integratedActionMod_characterIdempotentMod hρ μ hH hHc hψ hZ hω)

end Representation
