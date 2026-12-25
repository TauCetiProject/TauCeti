/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.Ideal.Operations
import TauCeti.Algebra.Star.Subring

/-!
# Uniformizer coordinates on maximal-ideal graded pieces

Let `R` be a discrete valuation ring with maximal ideal `𝔪` and residue field `k`. Fixing a
uniformizer `π` identifies `k` with the graded piece `𝔪^m / 𝔪^(m+1)` by sending the residue
of `x` to the class of `x * π ^ m`. This file constructs that identification explicitly and
computes how it changes when the uniformizer is replaced.

If `π' = π * a` for a unit `a` of `R`, then the identification for `π'` is the identification
for `π` precomposed with multiplication by the residue of `a ^ m`. Thus it is independent of
the uniformizer up to multiplication by a unit of the residue field.

The explicit principal-power equivalence below follows the construction of Mathlib's
`Ideal.quotEquivPowQuotPowSucc`, retaining a specified generator in order to expose the
change-of-uniformizer formula.

## Main results

* `TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer`: the identification of the residue
  field with a maximal-ideal graded piece determined by a uniformizer.
* `TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer_change`: changing the uniformizer
  scales the residue coordinate by the residue of the `m`th power of the change unit.
* `TauCeti.exists_unit_star_coe_eq_of_irreducible`: an involution preserving a discrete
  valuation subring sends a uniformizer to a unit multiple of itself.
* `Irreducible.exists_algebraMap_eq_of_involutive`: an involution of an extension `A` of `R`, for
  instance of a fraction ring, that maps `R` into itself sends irreducible elements of `R`, such as
  uniformizers, to irreducible elements of `R`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

public section
noncomputable section

open IsLocalRing

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The unique unit `a` such that `π * a = π'`, for two uniformizers `π` and `π'` of a discrete
valuation ring. -/
noncomputable def uniformizerChangeUnit (π π' : R) (hπ : Irreducible π)
    (hπ' : Irreducible π') : Rˣ :=
  (IsDiscreteValuationRing.associated_of_irreducible R hπ hπ').choose

/-- The unit `uniformizerChangeUnit π π'` carries `π` to `π'`. -/
@[simp]
theorem mul_uniformizerChangeUnit (π π' : R) (hπ : Irreducible π)
    (hπ' : Irreducible π') :
    π * (uniformizerChangeUnit π π' hπ hπ' : R) = π' :=
  (IsDiscreteValuationRing.associated_of_irreducible R hπ hπ').choose_spec

/-- The change unit from a uniformizer to itself is one. -/
@[simp]
theorem uniformizerChangeUnit_self (π : R) (hπ : Irreducible π) :
    uniformizerChangeUnit π π hπ hπ = 1 := by
  apply Units.ext
  exact mul_left_cancel₀ hπ.ne_zero (by simp)

/-- Change units compose when passing through a third uniformizer. -/
theorem uniformizerChangeUnit_mul (π₁ π₂ π₃ : R) (h₁ : Irreducible π₁)
    (h₂ : Irreducible π₂) (h₃ : Irreducible π₃) :
    uniformizerChangeUnit π₁ π₂ h₁ h₂ * uniformizerChangeUnit π₂ π₃ h₂ h₃ =
      uniformizerChangeUnit π₁ π₃ h₁ h₃ := by
  apply Units.ext
  apply mul_left_cancel₀ h₁.ne_zero
  rw [Units.val_mul, ← mul_assoc, mul_uniformizerChangeUnit, mul_uniformizerChangeUnit,
    mul_uniformizerChangeUnit]

section Star

variable {K : Type*} [CommRing K] [StarRing K] {O : Subring K} [IsDomain O]
  [IsDiscreteValuationRing O]

/-- An involution of `K` preserving a discrete valuation subring `O` sends a uniformizer `ϖ` of
`O` to a unit multiple `w ϖ` of itself, since it restricts to a ring automorphism of `O`. -/
theorem exists_unit_star_coe_eq_of_irreducible (hO : ∀ ⦃a : K⦄, a ∈ O → star a ∈ O) {ϖ : O}
    (hϖ : Irreducible ϖ) : ∃ w : Oˣ, star (ϖ : K) = ((w * ϖ : O) : K) := by
  let : StarRing O := (O.toStarSubsemiring fun _ ha ↦ hO ha).starRing
  obtain ⟨w, hw⟩ :=
    IsDiscreteValuationRing.associated_of_irreducible O hϖ (hϖ.map (starMulAut : O ≃* O))
  refine ⟨w, ?_⟩
  rw [mul_comm]
  exact (congrArg Subtype.val hw).symm

end Star

end TauCeti

/-- An involution `σ` of an extension `A` of `R`, for instance of a fraction ring of `R`, that maps
`R` into itself sends irreducible elements of `R` to irreducible elements of `R`, since it
restricts to an automorphism of `R`. -/
theorem Irreducible.exists_algebraMap_eq_of_involutive {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [FaithfulSMul R A] {σ : A →+* A}
    (hσ : ∀ r, σ (algebraMap R A r) ∈ Set.range (algebraMap R A)) (hσ₂ : Function.Involutive σ)
    {t : R} (ht : Irreducible t) :
    ∃ t' : R, Irreducible t' ∧ algebraMap R A t' = σ (algebraMap R A t) := by
  choose f hf using hσ
  have hinj := FaithfulSMul.algebraMap_injective R A
  have hff (r : R) : f (f r) = r := hinj (by rw [hf, hf, hσ₂])
  let φ : R ≃* R :=
    { toFun := f
      invFun := f
      left_inv := hff
      right_inv := hff
      map_mul' := fun r s ↦ hinj (by rw [map_mul, hf, hf, hf, map_mul, map_mul]) }
  exact ⟨f t, ht.map φ, hf t⟩

namespace RingHom

open TauCeti

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

/-- A ring homomorphism preserving irreducibility of `π` and `π'` carries
`uniformizerChangeUnit π π'` to the change unit between their images. -/
theorem unitsMap_uniformizerChangeUnit (f : R →+* S) (π π' : R)
    (hπ : Irreducible π) (hπ' : Irreducible π')
    (hfπ : Irreducible (f π)) (hfπ' : Irreducible (f π')) :
    Units.map f.toMonoidHom (uniformizerChangeUnit π π' hπ hπ') =
      uniformizerChangeUnit (f π) (f π') hfπ hfπ' := by
  apply Units.ext
  apply mul_left_cancel₀ hfπ.ne_zero
  simp only [mul_uniformizerChangeUnit, Units.coe_map, toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, ← map_mul]

end RingHom

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private noncomputable def uniformizerPowToMaximalIdealGraded (π : R)
    (hπ : Irreducible π) (m : ℕ) :
    R →ₗ[R] (maximalIdeal R ^ m : Ideal R) ⧸
      (maximalIdeal R • ⊤ : Submodule R (maximalIdeal R ^ m : Ideal R)) :=
  (Submodule.mkQ _).comp <|
    (LinearMap.mulRight R (π ^ m)).codRestrict _
      (Ideal.mul_pow_mem_pow
        ((mem_maximalIdeal π).2 hπ.not_isUnit) m)

private theorem uniformizerPowToMaximalIdealGraded_apply (π : R)
    (hπ : Irreducible π) (m : ℕ) (x : R) :
    uniformizerPowToMaximalIdealGraded π hπ m x =
      Submodule.Quotient.mk
        ⟨x * π ^ m, Ideal.mul_pow_mem_pow
        ((mem_maximalIdeal π).2 hπ.not_isUnit) m x⟩ :=
  rfl

private theorem ker_uniformizerPowToMaximalIdealGraded (π : R)
    (hπ : Irreducible π) (m : ℕ) :
    LinearMap.ker (uniformizerPowToMaximalIdealGraded π hπ m) = maximalIdeal R := by
  ext x
  -- The class of `x * π ^ m` vanishes iff `x * π ^ m ∈ 𝔪 * 𝔪 ^ m`.
  simp only [LinearMap.mem_ker, uniformizerPowToMaximalIdealGraded_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff, smul_eq_mul]
  -- Cancel the uniformizer power `π ^ m`.
  refine ⟨fun h ↦ ?_, fun hx ↦ Ideal.mul_mem_mul hx <|
    Ideal.pow_mem_pow ((mem_maximalIdeal π).2 hπ.not_isUnit) m⟩
  rw [← pow_succ'] at h
  exact IsDiscreteValuationRing.mem_maximalIdeal_of_mul_pow_mem_maximalIdeal_pow_succ hπ h

private theorem uniformizerPowToMaximalIdealGraded_surjective (π : R)
    (hπ : Irreducible π) (m : ℕ) :
    Function.Surjective (uniformizerPowToMaximalIdealGraded π hπ m) := by
  rintro ⟨x, hx⟩
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, congrArg Submodule.Quotient.mk (Subtype.ext (mul_comm y _))⟩

/-- Multiplication by a chosen uniformizer to the `m`th power identifies the residue field with
the `m`th graded piece `𝔪^m / 𝔪^(m+1)` of the maximal-ideal filtration. -/
noncomputable def residueFieldEquivMaximalIdealGradedOfUniformizer (π : R)
    (hπ : Irreducible π) (m : ℕ) :
    ResidueField R ≃ₗ[R] (maximalIdeal R ^ m : Ideal R) ⧸
      (maximalIdeal R • ⊤ : Submodule R (maximalIdeal R ^ m : Ideal R)) :=
  (Submodule.quotEquivOfEq _ _ (ker_uniformizerPowToMaximalIdealGraded π hπ m).symm).trans <|
    (uniformizerPowToMaximalIdealGraded π hπ m).quotKerEquivOfSurjective
      (uniformizerPowToMaximalIdealGraded_surjective π hπ m)

/-- The explicit principal-power equivalence sends the residue of `x` to the class of
`x * π ^ m`. -/
@[simp]
theorem residueFieldEquivMaximalIdealGradedOfUniformizer_mk (π : R)
    (hπ : Irreducible π) (m : ℕ) (x : R) :
    residueFieldEquivMaximalIdealGradedOfUniformizer π hπ m (residue R x) =
      Submodule.Quotient.mk
        ⟨x * π ^ m, Ideal.mul_pow_mem_pow
        ((mem_maximalIdeal π).2 hπ.not_isUnit) m x⟩ := by
  -- `residue R x` is the class of `x` in `R ⧸ 𝔪`.
  rw [residue_def, ← Ideal.Quotient.mk_eq_mk]
  -- The equivalence is a composite out of `R ⧸ 𝔪`, while its stated domain is the definition
  -- `ResidueField R`; `rw [LinearEquiv.trans_apply]` cannot see through that definition, so the
  -- composite is split by unification and each factor is computed by its `_mk` lemma.
  exact (LinearEquiv.trans_apply ..).trans <| (congrArg _ (Submodule.quotEquivOfEq_mk ..)).trans <|
    (LinearMap.quotKerEquivOfSurjective_apply_mk ..).trans
      (uniformizerPowToMaximalIdealGraded_apply π hπ m x)

/-- Replacing `π` by `π' = π * a` in the principal-power equivalence is the same as first
multiplying the residue coordinate by `a ^ m`. -/
theorem residueFieldEquivMaximalIdealGradedOfUniformizer_change (π π' : R)
    (hπ : Irreducible π) (hπ' : Irreducible π') (m : ℕ)
    (x : ResidueField R) :
    residueFieldEquivMaximalIdealGradedOfUniformizer π' hπ' m x =
      residueFieldEquivMaximalIdealGradedOfUniformizer π hπ m
        (residue R (uniformizerChangeUnit π π' hπ hπ' : R) ^ m * x) := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [← map_pow, ← map_mul, residueFieldEquivMaximalIdealGradedOfUniformizer_mk,
    residueFieldEquivMaximalIdealGradedOfUniformizer_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  dsimp only
  conv_lhs => rw [← mul_uniformizerChangeUnit π π' hπ hπ']
  ring

/-- In inverse coordinates, when `π' = π * a`, the coordinate relative to `π` equals the
residue of `a ^ m` times the coordinate relative to `π'`. -/
theorem residueFieldEquivMaximalIdealGradedOfUniformizer_symm_change (π π' : R)
    (hπ : Irreducible π) (hπ' : Irreducible π') (m : ℕ)
    (z : (maximalIdeal R ^ m : Ideal R) ⧸
      (maximalIdeal R • ⊤ : Submodule R (maximalIdeal R ^ m : Ideal R))) :
    (residueFieldEquivMaximalIdealGradedOfUniformizer π hπ m).symm z =
      residue R (uniformizerChangeUnit π π' hπ hπ' : R) ^ m *
        (residueFieldEquivMaximalIdealGradedOfUniformizer π' hπ' m).symm z := by
  apply (residueFieldEquivMaximalIdealGradedOfUniformizer π hπ m).injective
  rw [← residueFieldEquivMaximalIdealGradedOfUniformizer_change]
  simp

end TauCeti
