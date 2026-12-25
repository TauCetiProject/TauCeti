/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.FiniteExtension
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

The existence of the linear Frobenius and the inertia criterion for `B_max`-admissibility are
stated as the hypotheses `LinearFrobInput` and `InertiaCriterionInput`. Under them, the line of
`ν` is `B_max`-admissible and `X - ν s` kills `s` at every Weil pair `(s, m)`.

## Main definitions

* `TauCeti.GaloisRep.LinearFrobInput`: every potentially `B_max`-admissible representation has a
  linear Frobenius at every Weil pair.
* `TauCeti.GaloisRep.InertiaCriterionInput`: a potentially `B_max`-admissible representation
  whose linear Frobenius at every element of inertia is the identity is `B_max`-admissible.

## Main results

* `TauCeti.GaloisRep.exists_bMax_period_of_character`: the `B_max` period of `ν`.
* `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_ofLinearCharacter`: the line of `ν` is
  potentially `B_max`-admissible.
* `TauCeti.GaloisRep.isKilledBy_X_sub_C_ofLinearCharacter`,
  `TauCeti.GaloisRep.isMaxAdmissible_ofLinearCharacter`: under the hypotheses above, `X - ν s`
  kills `s` at every Weil pair and the line of `ν` is `B_max`-admissible.

## Provenance

Adapted from `New.Period.exists_period_of_character`,
`New.Period.IsPotentiallyCrystalline.of_unramified_char` and
`New.Period.isKilledBy_X_sub_C_of_unramified_char` in `src/Lib/PadicHodge/Characters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
`LinearFrobInput` and `InertiaCriterionInput` are the statements of `New.Period.linearFrob_apply`
and `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes` in
`src/Lib/PadicHodge/Crystalline/Regularity.lean` there.
-/

public section

noncomputable section

open TauCeti.Perfectoid TauCeti.PadicComplexInt TensorProduct Topology Filter Polynomial

namespace TauCeti.GaloisRep

open scoped TauCeti.Perfectoid.ACris

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- On the image of `W(𝓞_ℂ_ℓ♭)`, the Galois action on `B_max` is the map induced on Witt vectors. -/
theorem bMaxGaloisAction_algebraMap (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    bMaxGaloisAction ℓ s (algebraMap _ (BMax ℓ) w) =
      algebraMap _ (BMax ℓ) (WittVector.map (PreTilt.map ℓ (galoisEquiv s).toRingHom) w) := by
  rw [IsScalarTower.algebraMap_apply _ (AMax ℓ (periodRootSystem ℓ)) (BMax ℓ),
    IsScalarTower.algebraMap_apply (AMax ℓ (periodRootSystem ℓ)) (BMaxPlus ℓ (periodRootSystem ℓ))
      (BMax ℓ), bMaxGaloisAction_apply, BMaxAwayPeriod.mapMonoidHom_algebraMap,
    BMaxPlus.mapMonoidHom_algebraMap, AMax.mapMonoidHom_algebraMap,
    ← MulSemiringAction.toRingHom_apply, PreTilt.toRingHom_wittVector_eq_map,
    toRingHom_eq_galoisEquiv, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- On the image of `W(𝓞_ℂ_ℓ♭)`, the Frobenius of `B_max` is the Witt vector Frobenius. -/
theorem bMaxFrobenius_algebraMap (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ) (algebraMap _ (BMax ℓ) w) =
      algebraMap _ (BMax ℓ) (WittVector.frobenius w) := by
  rw [IsScalarTower.algebraMap_apply (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ))
      (BMaxPlus ℓ (periodRootSystem ℓ)) (BMax ℓ),
    BMaxAwayPeriod.frobenius, bMaxAwayFrobenius_algebraMap,
    BMaxPlus.frobenius_algebraMap_wittVector, WittVector.frobeniusEquiv_apply,
    ← IsScalarTower.algebraMap_apply]

/-- `φ ^ m` on the image of `W(𝓞_ℂ_ℓ♭)` in `B_max` is the `m`-th iterate of the Witt vector
Frobenius. -/
theorem bMaxFrobenius_pow_algebraMap (m : ℕ) (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    (BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ) ^ m) (algebraMap _ (BMax ℓ) w) =
      algebraMap _ (BMax ℓ) (WittVector.frobenius^[m] w) := by
  induction m generalizing w with
  | zero => rfl -- `φ ^ 0` and `frobenius^[0]` are the identity
  | succ m ih =>
    rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, bMaxFrobenius_algebraMap, ih,
      Function.iterate_succ_apply]

/-- `frobGal ℓ m s` on the image of `W(𝓞_ℂ_ℓ♭)`: the Witt vector Frobenius iterated `m` times after
the map induced by `s`. -/
theorem frobGal_algebraMap (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (w : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    frobGal ℓ m s (algebraMap _ (BMax ℓ) w) = algebraMap _ (BMax ℓ)
      (WittVector.frobenius^[m] (WittVector.map (PreTilt.map ℓ (galoisEquiv s).toRingHom) w)) := by
  rw [frobGal_apply, bMaxGaloisAction_algebraMap, bMaxFrobenius_pow_algebraMap]

/-- The map `W(𝓞_ℂ_ℓ♭) ⊗ O → B_max ⊗ ℚ_ℓᵃˡᵍ` for a coefficient ring `O`. -/
def periodTensorMap (O : PadicAlgCl.CoeffRing ℓ) :
    WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ) ⊗[ℤ_[ℓ]] O.val →ₐ[ℤ_[ℓ]] BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℤ_[ℓ] _ (BMax ℓ)) O.val.val

/-- `periodTensorMap` on pure tensors. -/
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

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ν : Γ →* (PadicAlgCl ℓ)ˣ}

omit [TopologicalSpace Γ] in
/-- With the action of `Γ` on `B_max` through `j`, `g` acts by `frobGal ℓ 0 (j g)`. -/
theorem toAlgHom_bMaxAction (g : Γ) :
    letI := bMaxAction j
    haveI := smulCommClass_bMaxAction j
    MulSemiringAction.toAlgHom ℤ_[ℓ] (BMax ℓ) g = frobGal ℓ 0 (j g) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  refine AlgHom.ext fun x ↦ ?_
  rw [MulSemiringAction.toAlgHom_apply, bMaxAction_smul_def, frobGal_apply, pow_zero]
  -- `φ ^ 0` is the identity, `1 * σ = σ` as algebra maps.
  rfl

/-- If `z` is a unit of `B_max ⊗ ℚ_ℓᵃˡᵍ` on which every `g` near `1` acts as `1 ⊗ ν g⁻¹`, every
`(1 ⊗ x) * z` is a potential period of the line of `ν`. -/
theorem one_tmul_mul_mem_potentialPeriods (hj : IsOpenEmbedding j)
    {z : BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ}
    (hz : ∀ᶠ g : Γ in 𝓝 1, (frobGal ℓ 0 (j g)).toLinearMap.rTensor (PadicAlgCl ℓ) z =
      (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((ν g⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) * z)
    (x : PadicAlgCl ℓ) :
    (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] x * z ∈
      potentialPeriods j ((Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ]) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  have hnhds : (𝓝 (1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)).comap j = 𝓝 1 := by
    simpa [map_one] using (hj.nhds_eq_comap 1).symm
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
    rw [hnhds]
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
theorem isPotentiallyMaxAdmissible_ofLinearCharacter (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1) :
    IsPotentiallyMaxAdmissible j ((Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ]) := by
  obtain ⟨z, hz, -, hnear⟩ := exists_bMax_period_of_character hj hν hν_inertia
  refine isPotentiallyMaxAdmissible_iff_span_eq_top.2 <|
    top_unique ((Algebra.TensorProduct.span_range_one_tmul_mul_eq_top hz).ge.trans
      (Submodule.span_mono ?_))
  rintro _ ⟨x, rfl⟩
  exact one_tmul_mul_mem_potentialPeriods hj hnear x

end Character

variable (ℓ) in
/-- **Existence of the linear Frobenius** (`ShortGRH/CrystallineRepresentationsAndKisinModules`
3.7). For every open embedding `j : Γ → Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`, every potentially `B_max`-admissible
representation `ρ` of `Γ` over `ℤ_ℓ` has a linear Frobenius at every Weil pair `(j s, m)`. This is
`New.Period.linearFrob_apply` of the source (see Provenance); the Tau Ceti proof of 3.7 will
discharge it. -/
def LinearFrobInput : Prop :=
  ∀ (Γ V : Type) [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]
    (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V) (s : Γ)
    (m : ℕ), IsOpenEmbedding j → IsPotentiallyMaxAdmissible j ρ → IsWeilPair ℓ (j s) m →
      ∃ β, IsLinearFrob j ρ s m β

variable (ℓ) in
/-- **The inertia criterion** (`ShortGRH/CrystallineRepresentationsAndKisinModules` 3.5 and 3.7).
For every open embedding `j : Γ → Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`, a potentially `B_max`-admissible
representation `ρ` of `Γ` over `ℤ_ℓ` whose linear Frobenius at every element `s` of inertia is the
identity is `B_max`-admissible. This is
`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes` of the source (see
Provenance); the Tau Ceti proof of 3.5 and 3.7 will discharge it. -/
def InertiaCriterionInput : Prop :=
  ∀ (Γ V : Type) [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]
    (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V),
    IsOpenEmbedding j → IsPotentiallyMaxAdmissible j ρ →
      (∀ s, IsWeilPair ℓ (j s) 0 → IsLinearFrob j ρ s 0 1) → IsMaxAdmissible j ρ

/-- The coefficient action on `B_max ⊗ ℚ_ℓᵃˡᵍ` is the base change of multiplication. -/
theorem baseChangeToModuleEnd_eq_baseChangeHom_comp_lsmul :
    baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) (PadicAlgCl ℓ) =
      ((Module.End.baseChangeHom ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ)).comp
        (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (PadicAlgCl ℓ))).toRingHom := by
  refine RingHom.ext fun a ↦ LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [baseChangeToModuleEnd_apply, LinearMap.baseChange_tmul, DistribSMul.toLinearMap_apply]
    -- The right side is `b ⊗ (a • v)`: `lsmul` and `baseChangeHom` unfold to it.
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

section CharacterFrob

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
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
  exact Algebra.TensorProduct.eq_lsmul_baseChange_of_unit_period (φ := frobGal ℓ m (j s))
    (fun x ↦ by rw [Representation.restrictScalars_apply, Representation.ofLinearCharacter_apply,
      smul_eq_mul]) hz (hweil _ m hs)
    fun x ↦ isLinearFrob_iff.1 hβ _ (one_tmul_mul_mem_potentialPeriods hj hnear x)

/-- **Frobenius on the line of a character trivial on inertia near `1`** (assuming CRKM 3.7): for
every Weil pair `(j s, m)`, `X - ν s` kills `(s, m)`. -/
theorem isKilledBy_X_sub_C_ofLinearCharacter (hLF : LinearFrobInput ℓ) (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m) :
    IsKilledBy j ((Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ]) s m
      (X - C ((ν s : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) := by
  have hpot := isPotentiallyMaxAdmissible_ofLinearCharacter hj hν hν_inertia
  obtain ⟨β, hβ⟩ := hLF Γ (PadicAlgCl ℓ) j _ s m hj hpot hs
  obtain ⟨z, hz, hweil, hnear⟩ := exists_bMax_period_of_character hj hν hν_inertia
  refine hβ.isKilledBy hpot ?_
  rw [baseChangeToModuleEnd_eq_baseChangeHom_comp_lsmul]
  exact (Algebra.TensorProduct.eval₂_X_sub_C_eq_zero_of_unit_period
    (φ := frobGal ℓ m (j s)) (fun x ↦ by rw [Representation.restrictScalars_apply,
      Representation.ofLinearCharacter_apply, smul_eq_mul]) hz (hweil _ m hs)
    fun x ↦ isLinearFrob_iff.1 hβ _ (one_tmul_mul_mem_potentialPeriods hj hnear x))

/-- **Characters trivial on inertia are `B_max`-admissible** (assuming CRKM 3.5 and 3.7). -/
theorem isMaxAdmissible_ofLinearCharacter (hLF : LinearFrobInput ℓ)
    (hIC : InertiaCriterionInput ℓ) (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ g : Γ,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1) :
    IsMaxAdmissible j ((Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ]) := by
  have hν' : ∀ᶠ g : Γ in 𝓝 1, (PadicAlgCl.integerValuationSubring ℓ).IsFrob
      (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1 := .of_forall hν_inertia
  have hpot := isPotentiallyMaxAdmissible_ofLinearCharacter hj hν hν'
  refine hIC Γ (PadicAlgCl ℓ) j _ hj hpot fun s hs ↦ ?_
  obtain ⟨β, hβ⟩ := hLF Γ (PadicAlgCl ℓ) j _ s 0 hj hpot hs
  have h := hβ.eq_baseChange_lsmul_ofLinearCharacter hj hν hν' hs
  rw [hν_inertia s (by simpa using isWeilPair_iff.1 hs), Units.val_one, map_one,
    LinearMap.baseChange_one] at h
  exact h ▸ hβ

end CharacterFrob

end TauCeti.GaloisRep
