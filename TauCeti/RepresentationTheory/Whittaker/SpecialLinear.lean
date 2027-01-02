/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Whittaker.UpperUnitriangular
import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SimpleRoot
import TauCeti.NumberTheory.LocalField.AddChar.PontryaginDual
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.Topology.Algebra.PontryaginDual.Profinite

/-!
# Whittaker data for the special linear group

A tuple `b` of units of a field `F` consists of the values `tⱼ / tⱼ₊₁` of the simple roots at a
diagonal matrix `t` of determinant one exactly when `∏ⱼ bⱼ ^ (j + 1)` is an `(n + 1)`-th power
(`Matrix.SpecialLinearGroup.mem_simpleRootValues_range_toGL_iff`).
So over a local field the Whittaker data of `SLₙ₊₁(F)` are indexed by `Fˣ ⧸ (Fˣ)ⁿ⁺¹`: the class of
`∏ⱼ aⱼ ^ (j + 1)` corresponds to the character `u ↦ ψ (∑ⱼ aⱼ uⱼ,ⱼ₊₁)`. For `SL₂` these are the
square classes of `F`, and there are four of them for a nonarchimedean local field of odd residue
characteristic, two for `ℝ` and one for `ℂ`.

## Main declarations

* `TauCeti.WhittakerDatum.specialLinearGroupEquiv`: the Whittaker data of `SLₙ₊₁(F)` are indexed by
  `Fˣ ⧸ (Fˣ)ⁿ⁺¹`.
* `TauCeti.WhittakerDatum.natCard_specialLinearGroup_two_localField`,
  `natCard_specialLinearGroup_two_real`, `natCard_specialLinearGroup_complex`: the number of
  Whittaker data.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §9.
-/

public section

open Matrix Topology ValuativeRel

namespace TauCeti

namespace WhittakerDatum

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
  {ψ : AddChar F Circle}

/-- **The Whittaker data of `SLₙ₊₁(F)` are indexed by `Fˣ ⧸ (Fˣ)ⁿ⁺¹`**, if every continuous unitary
character of `F` is a shift of the nontrivial continuous character `ψ`. The class of
`∏ⱼ aⱼ ^ (j + 1)` corresponds to the character `u ↦ ψ (∑ⱼ aⱼ uⱼ,ⱼ₊₁)`. -/
noncomputable def specialLinearGroupEquiv (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) :
    Fˣ ⧸ (powMonoidHom (n + 1) : Fˣ →* Fˣ).range ≃
      OfHom ((SpecialLinearGroup.toGLContinuousMonoidHom :
        SpecialLinearGroup (Fin (n + 1)) F →ₜ* GL (Fin (n + 1)) F) :
          SpecialLinearGroup (Fin (n + 1)) F →* GL (Fin (n + 1)) F) :=
  ((SpecialLinearGroup.quotientSimpleRootValuesEquiv F n).symm.trans
    (QuotientGroup.quotientMulEquivOfEq
      (by rw [SpecialLinearGroup.toMonoidHom_toGLContinuousMonoidHom]))).toEquiv.trans
    (equivOfIsInducing hψ h1 hsurj
      (by
        rw [SpecialLinearGroup.coe_toGLContinuousMonoidHom]
        exact SpecialLinearGroup.isEmbedding_toGL.isInducing)
      upperUnitriangularGroup_le_range_toGLContinuousMonoidHom)

/-- The class of `∏ⱼ aⱼ ^ (j + 1)` corresponds to the Whittaker datum with coefficients `a`. -/
theorem specialLinearGroupEquiv_mk_prod (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) (a : Fin n → Fˣ) :
    specialLinearGroupEquiv hψ h1 hsurj ((∏ j, a j ^ (j + 1 : ℕ) : Fˣ) : Fˣ ⧸ _) =
      ofCoeff hψ h1 upperUnitriangularGroup_le_range_toGLContinuousMonoidHom a := by
  rw [← SpecialLinearGroup.quotientSimpleRootValuesEquiv_mk, specialLinearGroupEquiv]
  simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk, equivOfIsInducing_mk]

/-- For `SL₂`, the square class of `x` corresponds to the character `u ↦ ψ (x u₀₁)`. -/
theorem specialLinearGroupEquiv_two_mk (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) (x : Fˣ) :
    specialLinearGroupEquiv (n := 1) hψ h1 hsurj (x : Fˣ ⧸ _) =
      ofCoeff hψ h1 upperUnitriangularGroup_le_range_toGLContinuousMonoidHom fun _ ↦ x := by
  rw [← specialLinearGroupEquiv_mk_prod hψ h1 hsurj]
  simp

/-- `SLₙ₊₁(K)` has as many Whittaker data as `Kˣ ⧸ (Kˣ)ⁿ⁺¹` has elements, for a nonarchimedean
local field `K`. -/
theorem natCard_specialLinearGroup_localField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    Nat.card (OfHom (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin (n + 1)) K →* GL (Fin (n + 1)) K)) =
      Nat.card (Kˣ ⧸ (powMonoidHom (n + 1) : Kˣ →* Kˣ).range) := by
  obtain ⟨_, hψ, h1⟩ := AddChar.exists_continuous_ne_one_of_nonarchimedean K
  rw [← SpecialLinearGroup.toMonoidHom_toGLContinuousMonoidHom,
    Nat.card_congr (specialLinearGroupEquiv hψ h1
      fun _ ↦ AddChar.exists_eq_mulShift_of_continuous hψ h1)]

/-- **`SL₂(K)` has four Whittaker data** for a nonarchimedean local field `K` in which `2` is a unit
of the ring of integers, such as `ℚ_p` for odd `p`. -/
theorem natCard_specialLinearGroup_two_localField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2 : IsUnit (2 : 𝒪[K])) :
    Nat.card (OfHom (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) K →* GL (Fin 2) K)) = 4 :=
  (natCard_specialLinearGroup_localField K 1).trans (card_squareClasses_of_isUnit h2)

/-- **`SL₂(ℝ)` has two Whittaker data.** -/
theorem natCard_specialLinearGroup_two_real :
    Nat.card (OfHom (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) ℝ →* GL (Fin 2) ℝ)) = 2 := by
  rw [← SpecialLinearGroup.toMonoidHom_toGLContinuousMonoidHom,
    ← Nat.card_congr (specialLinearGroupEquiv (n := 1) Real.continuous_fourierChar
      Real.fourierChar_ne_one fun _ ↦ Real.exists_eq_mulShift_fourierChar),
    ← natCard_units_quotient_square_real, square_eq_range_powMonoidHom]

/-- `SLₙ₊₁(ℂ)` has exactly one Whittaker datum. -/
theorem natCard_specialLinearGroup_complex (n : ℕ) :
    Nat.card (OfHom (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin (n + 1)) ℂ →* GL (Fin (n + 1)) ℂ)) = 1 := by
  rw [← SpecialLinearGroup.toMonoidHom_toGLContinuousMonoidHom,
    ← Nat.card_congr (specialLinearGroupEquiv continuous_complexTraceChar
      complexTraceChar_ne_one fun _ hχ ↦ (existsUnique_eq_mulShift_complexTraceChar hχ).exists),
    ← Subgroup.index_eq_card, Subgroup.index_eq_one]
  exact MonoidHom.range_eq_top.2 (IsRootableBy.surjective_pow ℂˣ ℕ n.succ_ne_zero)

end WhittakerDatum

end TauCeti
