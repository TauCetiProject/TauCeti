/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.NumberTheory.Padics.Complex.CharacterPeriod.Basic
public import TauCeti.RepresentationTheory.PeriodRing.ScalarCharacter
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RingTheory.TensorProduct.MulRight

/-!
# `B_max`-admissibility of characters trivial on inertia

Let `ℓ` be a prime, `j : Γ → Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` an open embedding of topological groups and
`ν : Γ → ℚ_ℓᵃˡᵍˣ` a continuous character which is trivial on the inertia group near `1`. By Lang's
equation in `W(𝓞_ℂ_ℓ♭)` (`TauCeti.PadicComplexInt.exists_period_of_character`), `ν` has a period
in `W(𝓞_ℂ_ℓ♭) ⊗ O` for a finite coefficient ring `O`. Its image `z` in `B_max ⊗ ℚ_ℓᵃˡᵍ` is a unit
fixed by `φ ^ m ∘ s` for every Weil pair `(s, m)`, on which `g` near `1` acts as `1 ⊗ ν(g)⁻¹`.
So the line of `ν` is potentially `B_max`-admissible, and on its potential periods every
`B_max`-linear Frobenius at a Weil pair `(s, m)` is multiplication by `ν s`.

## Main results

* `TauCeti.GaloisRep.exists_bMax_period_of_character`: the `B_max` period of `ν`.
* `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_ofLinearCharacter`: the line of `ν` is
  potentially `B_max`-admissible.
* `TauCeti.GaloisRep.IsLinearFrob.eq_baseChange_lsmul_ofLinearCharacter`: a linear Frobenius at
  a Weil pair `(s, m)` on the line of `ν` is multiplication by `ν s`.

## Provenance

Adapted from `New.Period.exists_period_of_character`,
`New.Period.IsPotentiallyCrystalline.of_unramified_char` and the period computation in
`New.Period.isKilledBy_X_sub_C_of_unramified_char` in `src/Lib/PadicHodge/Characters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open TauCeti.Perfectoid TauCeti.PadicComplexInt TensorProduct Topology Filter

namespace TauCeti.GaloisRep

open scoped TauCeti.Perfectoid.ACris

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The map `W(𝓞_ℂ_ℓ♭) ⊗ O → B_max ⊗ ℚ_ℓᵃˡᵍ` for a coefficient ring `O`. -/
def periodTensorMap (O : PadicAlgCl.CoeffRing ℓ) :
    WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ) ⊗[ℤ_[ℓ]] O.val →ₐ[ℤ_[ℓ]] BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℤ_[ℓ] _ (BMax ℓ)) O.val.val

/-- `periodTensorMap` on pure tensors. -/
@[simp]
theorem periodTensorMap_tmul (O : PadicAlgCl.CoeffRing ℓ) (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ))
    (t : O.val) :
    periodTensorMap O (w ⊗ₜ t) = algebraMap _ (BMax ℓ) w ⊗ₜ[ℤ_[ℓ]] (t : PadicAlgCl ℓ) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- `periodTensorMap` intertwines `φ ^ m ∘ s` on Witt vectors with `frobGal ℓ m s`. -/
theorem periodTensorMap_frobeniusTensor_pow_mapTensor (O : PadicAlgCl.CoeffRing ℓ) (m : ℕ)
    (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (y : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ) ⊗[ℤ_[ℓ]] O.val) :
    periodTensorMap O ((TauCeti.WittVector.frobeniusTensor ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ) O.val ^ m)
        (TauCeti.WittVector.mapTensor ℓ O.val (PreTilt.map ℓ (galoisEquiv s).toRingHom) y)) =
      (frobGal ℓ m s).toLinearMap.rTensor (PadicAlgCl ℓ) (periodTensorMap O y) := by
  induction y using TensorProduct.inductionOn with
  | tmul w t =>
    rw [TauCeti.WittVector.mapTensor_tmul, TauCeti.WittVector.frobeniusTensor_pow_tmul,
      periodTensorMap_tmul, periodTensorMap_tmul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, frobGal_algebraMap]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]

/-- **A `B_max` period of a character trivial on inertia near `1`.** Let `j : Γ → Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`
be an open embedding and `ν` a continuous character of `Γ` with `ν g = 1` for `g` near `1` in
inertia. There is a unit `z` of `B_max ⊗ ℚ_ℓᵃˡᵍ` fixed by `φ ^ m ∘ s` for every Weil pair
`(s, m)`, on which `g` near `1` acts as multiplication by `1 ⊗ ν g⁻¹`. -/
theorem exists_bMax_period_of_character {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl ℓ)ˣ} (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1) :
    ∃ z : BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ, IsUnit z ∧
      (∀ s m, IsWeilPair ℓ s m → (frobGal ℓ m s).toLinearMap.rTensor (PadicAlgCl ℓ) z = z) ∧
      ∀ᶠ g : Γ in 𝓝 1, (frobGal ℓ 0 (j g)).toLinearMap.rTensor (PadicAlgCl ℓ) z =
        (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((ν g⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) * z := by
  obtain ⟨O, y, hy, hweil, hnear⟩ := exists_period_of_character hj hν hν_inertia
  refine ⟨periodTensorMap O y, hy.map (periodTensorMap O).toRingHom, fun s m hs ↦ ?_,
    hnear.mono fun g ⟨o, ho, hov⟩ ↦ ?_⟩
  · rw [← periodTensorMap_frobeniusTensor_pow_mapTensor, hweil s m (isWeilPair_iff.1 hs)]
  · have h := periodTensorMap_frobeniusTensor_pow_mapTensor O 0 (j g) y
    rw [pow_zero, AlgHom.one_apply, ho, map_mul] at h
    rw [← h, ← hov, periodTensorMap_tmul, map_one]

section Character

variable {Γ : Type*} [Group Γ] {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
  {ν : Γ →* (PadicAlgCl ℓ)ˣ}

/-- If every `g` with `j g` near `1` acts on `z ∈ B_max ⊗ ℚ_ℓᵃˡᵍ` as `1 ⊗ ν g⁻¹`, every
`(1 ⊗ x) * z` is a potential period of the line of `ν`. -/
theorem one_tmul_mul_mem_potentialPeriods {z : BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ}
    (hz : ∀ᶠ g in (𝓝 1).comap j, (frobGal ℓ 0 (j g)).toLinearMap.rTensor (PadicAlgCl ℓ) z =
      (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((ν g⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) * z)
    (x : PadicAlgCl ℓ) :
    (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] x * z ∈
      potentialPeriods j ((Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ]) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  have hρ : ∀ (g : Γ) (y : PadicAlgCl ℓ),
      (Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ] g y =
        ((ν g : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) • y := fun g y ↦ by
    rw [Representation.restrictScalars_apply, Representation.ofLinearCharacter_apply, smul_eq_mul]
  have hab : ∀ g : Γ, ((ν g : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) *
      ((ν g⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = 1 := fun g ↦ by
    rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hz' : ∀ᶠ g in (𝓝 1).comap j,
      (MulSemiringAction.toAlgHom ℤ_[ℓ] (BMax ℓ) g).toLinearMap.rTensor (PadicAlgCl ℓ) z =
        (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] (((ν g⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) • (1 : PadicAlgCl ℓ)) *
          z := by
    refine hz.mono fun g hg ↦ ?_
    rw [toAlgHom_bMaxAction, hg, smul_eq_mul, mul_one]
  have h := Representation.one_tmul_mul_mem_periodInvariantsFilter (BMax ℓ) ℤ_[ℓ]
    (.of_forall hρ) (.of_forall hab) hz' x
  rw [mem_potentialPeriods_iff]
  rw [Representation.mem_periodInvariantsFilter_iff] at h
  filter_upwards [h] with g hg
  rw [← periodAction_bMaxAction_apply]
  exact hg

/-- **Characters trivial on inertia near `1` are potentially `B_max`-admissible.** -/
theorem isPotentiallyMaxAdmissible_ofLinearCharacter [TopologicalSpace Γ] (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1) :
    IsPotentiallyMaxAdmissible j ((Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ]) := by
  obtain ⟨z, hz, -, hnear⟩ := exists_bMax_period_of_character hj hν hν_inertia
  rw [hj.nhds_eq_comap, map_one] at hnear
  refine isPotentiallyMaxAdmissible_iff_span_eq_top.2 <|
    top_unique ((Algebra.TensorProduct.span_range_one_tmul_mul_eq_top hz).ge.trans
      (Submodule.span_mono ?_))
  rintro _ ⟨x, rfl⟩
  exact one_tmul_mul_mem_potentialPeriods hnear x

end Character

section CharacterFrob

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ν : Γ →* (PadicAlgCl ℓ)ˣ}

/-- A linear Frobenius of `(s, m)` on the line of a character trivial on inertia near `1` is
multiplication by `ν s`. -/
theorem IsLinearFrob.eq_baseChange_lsmul_ofLinearCharacter (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m)
    {β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ)}
    (hβ : IsLinearFrob j ((Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ]) s m β) :
    β = (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (PadicAlgCl ℓ)
      ((ν s : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)).baseChange (BMax ℓ) := by
  obtain ⟨z, hz, hweil, hnear⟩ := exists_bMax_period_of_character hj hν hν_inertia
  rw [hj.nhds_eq_comap, map_one] at hnear
  exact Algebra.TensorProduct.eq_lsmul_baseChange_of_unit_period (φ := frobGal ℓ m (j s))
    (fun x ↦ by rw [Representation.restrictScalars_apply, Representation.ofLinearCharacter_apply,
      smul_eq_mul]) hz (hweil _ m hs)
    fun x ↦ isLinearFrob_iff.1 hβ _ (one_tmul_mul_mem_potentialPeriods hnear x)

end CharacterFrob

end TauCeti.GaloisRep
