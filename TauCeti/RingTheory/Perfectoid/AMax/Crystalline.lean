/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Galois
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RingTheory.WittVector.PadicInt
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem

/-!
# Crystalline representations through `B_max`

Let `ℓ` be a prime, `B_max = B⁺_max[1/t]` Colmez's period ring of `𝓞_ℂ_ℓ` for a chosen compatible
system of primitive `ℓ`-power roots of unity (`TauCeti.Perfectoid.BMaxAwayPeriod`), with its action
of `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` and its Frobenius `φ`. Let `ρ` be a representation of a group `Γ` on a
`ℤ_ℓ`-module `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j : Γ →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. This file defines
the crystalline conditions on `ρ` that the local conditions on Galois representations of number
fields use.

## Main definitions

* `TauCeti.GaloisRep.IsCrystalline j ρ`: the periods of `ρ`, the elements of `B_max ⊗ V` fixed by
  every `j g ⊗ ρ g`, span `B_max ⊗ V` over `B_max`.
* `TauCeti.GaloisRep.potentialPeriods j ρ`: the elements of `B_max ⊗ V` fixed by `j g ⊗ ρ g` for
  all `g` with `j g` near `1`.
* `TauCeti.GaloisRep.IsPotentiallyCrystalline j ρ`: the potential periods span `B_max ⊗ V`.
* `TauCeti.GaloisRep.IsWeilPair ℓ s m`: `s⁻¹` is a Frobenius element for `ℓ ^ m`.
* `TauCeti.GaloisRep.linearFrob j ρ s m`: a chosen `B_max`-linear endomorphism of `B_max ⊗ V`
  that agrees with `φ ^ m (j s) ⊗ ρ s` on the potential periods.
* `TauCeti.GaloisRep.IsKilledBy j ρ s m P`: `ρ` is potentially crystalline and `P` vanishes at
  `linearFrob j ρ s m`.

## References

Adapted from `New.Period.IsCrystalline`, `New.Period.IsPotentiallyCrystalline`, `New.Period.Dpcris`,
`New.Period.IsWeilPair`, `New.Period.linearFrob`, `New.Period.coeffEnd` and
`New.Period.IsKilledBy` in `src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There `Γ`
carries a class `OverGp` with the map `j`; here `j` is an argument, and `B_max` is main's
`BMaxAwayPeriod`.
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The structure map `ℤ_ℓ → W(𝓞_ℂ_ℓ♭)` as an algebra. -/
abbrev tiltWittAlgebra : Algebra ℤ_[ℓ] (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :=
  (TauCeti.WittVector.padicIntHom ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)).toAlgebra

attribute [local instance] tiltWittAlgebra

/-- A chosen compatible system `ε` of primitive `ℓ`-power roots of unity in the tilt of `𝓞_ℂ_ℓ`. -/
def periodRootSystem : PreTilt 𝓞_ℂ_[ℓ] ℓ :=
  (PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[ℓ]) (p := ℓ)).choose

/-- `periodRootSystem ℓ` is a compatible system of primitive `ℓ`-power roots of unity. -/
theorem isPrimitiveRootSystem_periodRootSystem : (periodRootSystem ℓ).IsPrimitiveRootSystem :=
  (PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[ℓ]) (p := ℓ)).choose_spec

/-- Colmez's period ring `B_max = B⁺_max[1/t]` for `𝓞_ℂ_ℓ`, at the chosen `ε`. -/
abbrev BMax : Type _ := BMaxAwayPeriod ℓ (periodRootSystem ℓ)

/-- The action of `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` on `B_max`. -/
def bMaxGaloisAction : (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) →* (BMax ℓ →+* BMax ℓ) :=
  BMaxAwayPeriod.mapMonoidHom _
    (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period
      (isPrimitiveRootSystem_periodRootSystem ℓ))

variable {ℓ} {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

/-- `Γ` acts on `B_max` through `j : Γ →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
@[instance_reducible]
def bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) : MulSemiringAction Γ (BMax ℓ) :=
  MulSemiringAction.compHom (BMax ℓ) ((bMaxGaloisAction ℓ).comp j)

/-- The action of `Γ` on `B_max` is `ℤ_ℓ`-linear. -/
theorem smulCommClass_bMaxAction (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) :
    letI := bMaxAction j
    SMulCommClass Γ ℤ_[ℓ] (BMax ℓ) :=
  letI := bMaxAction j
  ⟨fun g c x ↦ by
    have h (y : BMax ℓ) : c • y = algebraMap _ _ c * y := Algebra.smul_def c y
    change bMaxGaloisAction ℓ (j g) (c • x) = c • bMaxGaloisAction ℓ (j g) x
    rw [h, h, map_mul, bMaxGaloisAction, BMaxAwayPeriod.mapMonoidHom_algebraMap_padicInt]⟩

/-- `ρ`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`, is **crystalline**: the `B_max`-periods of `ρ`, the
elements of `B_max ⊗ V` fixed by every `j g ⊗ ρ g`, span `B_max ⊗ V` over `B_max`. -/
def IsCrystalline (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V) :
    Prop :=
  letI := bMaxAction j
  haveI := smulCommClass_bMaxAction j
  Submodule.span (BMax ℓ) (ρ.periodInvariants (BMax ℓ) ℤ_[ℓ] : Set (BMax ℓ ⊗[ℤ_[ℓ]] V)) = ⊤

variable (ℓ) in
/-- Frobenius on `B_max` is `ℤ_ℓ`-linear. -/
theorem bMax_frobenius_algebraMap (c : ℤ_[ℓ]) :
    BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ) (algebraMap ℤ_[ℓ] (BMax ℓ) c) =
      algebraMap ℤ_[ℓ] (BMax ℓ) c := by
  rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) (BMax ℓ),
    IsScalarTower.algebraMap_apply (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ))
      (BMaxPlus ℓ (periodRootSystem ℓ)) (BMax ℓ),
    BMaxAwayPeriod.frobenius, bMaxAwayFrobenius_algebraMap,
    BMaxPlus.frobenius_algebraMap_wittVector, WittVector.frobeniusEquiv_apply,
    RingHom.algebraMap_toAlgebra, TauCeti.WittVector.frobenius_padicIntHom]

variable (ℓ) in
/-- `(s, m)` is a **Weil pair**: `s⁻¹` is a Frobenius element for `ℓ ^ m` at the valuation ring of
`ℚ_ℓᵃˡᵍ`; `m = 0` means that `s` is in the inertia group. -/
def IsWeilPair (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (m : ℕ) : Prop :=
  (PadicAlgCl.integerValuationSubring ℓ).IsFrob (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (ℓ ^ m) s⁻¹

variable (ℓ) in
/-- The `ℤ_ℓ`-linear endomorphism `φ ^ m ∘ s` of `B_max`, for `s ∈ Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
def frobGal (m : ℕ) (s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : BMax ℓ →ₗ[ℤ_[ℓ]] BMax ℓ where
  toFun x := (BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ))^[m] (bMaxGaloisAction ℓ s x)
  map_add' x y := by simp only [map_add, iterate_map_add]
  map_smul' c x := by
    have h (y : BMax ℓ) : c • y = algebraMap _ _ c * y := Algebra.smul_def c y
    have hφ (n : ℕ) : (BMaxAwayPeriod.frobenius ℓ (periodRootSystem ℓ))^[n]
        (algebraMap ℤ_[ℓ] (BMax ℓ) c) = algebraMap ℤ_[ℓ] (BMax ℓ) c := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, bMax_frobenius_algebraMap]
    rw [RingHom.id_apply, h, h, map_mul, bMaxGaloisAction,
      BMaxAwayPeriod.mapMonoidHom_algebraMap_padicInt, iterate_map_mul, hφ]

/-- The **potential periods** of `ρ`: the elements of `B_max ⊗ V` fixed by `j g ⊗ ρ g` for all `g`
with `j g` near `1`. -/
def potentialPeriods (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) : Set (BMax ℓ ⊗[ℤ_[ℓ]] V) :=
  {x | ∀ᶠ g in (𝓝 1).comap j, TensorProduct.map (frobGal ℓ 0 (j g)) (ρ g) x = x}

/-- `ρ` is **potentially crystalline**: its potential periods span `B_max ⊗ V` over `B_max`. -/
def IsPotentiallyCrystalline (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) : Prop :=
  Submodule.span (BMax ℓ) (potentialPeriods j ρ) = ⊤

/-- The action of `g` on `B_max ⊗ V` through `j` is `frobGal ℓ 0 (j g) ⊗ ρ g`. -/
theorem periodAction_bMaxAction_apply (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ))
    (ρ : Representation ℤ_[ℓ] Γ V) (g : Γ) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    letI := bMaxAction j
    haveI := smulCommClass_bMaxAction j
    ρ.periodAction (BMax ℓ) g x = TensorProduct.map (frobGal ℓ 0 (j g)) (ρ g) x := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [Representation.periodAction_tmul, TensorProduct.map_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Periods are potential periods. -/
theorem periodInvariants_subset_potentialPeriods
    (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V) :
    letI := bMaxAction j
    haveI := smulCommClass_bMaxAction j
    (ρ.periodInvariants (BMax ℓ) ℤ_[ℓ] : Set (BMax ℓ ⊗[ℤ_[ℓ]] V)) ⊆ potentialPeriods j ρ := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  intro x hx
  exact (Filter.Eventually.of_forall fun g ↦ (periodAction_bMaxAction_apply j ρ g x).symm.trans
    ((Representation.mem_periodInvariants_iff ρ).mp hx g) : ∀ᶠ g in (𝓝 1).comap j, _)

/-- A crystalline representation is potentially crystalline. -/
theorem IsCrystalline.isPotentiallyCrystalline
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation ℤ_[ℓ] Γ V}
    (h : IsCrystalline j ρ) : IsPotentiallyCrystalline j ρ :=
  eq_top_iff.mpr <| h.symm.le.trans <| Submodule.span_mono <|
    periodInvariants_subset_potentialPeriods j ρ

/-- The trivial representation is crystalline: the `1 ⊗ v` are periods, and they span. -/
theorem isCrystalline_trivial (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) :
    IsCrystalline j (Representation.trivial ℤ_[ℓ] Γ V) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  unfold IsCrystalline
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    have hv : (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] v ∈
        (Representation.trivial ℤ_[ℓ] Γ V).periodInvariants (BMax ℓ) ℤ_[ℓ] :=
      (Representation.mem_periodInvariants_iff _).mpr fun g ↦ by
        rw [Representation.periodAction_tmul,
          show g • (1 : BMax ℓ) = 1 from map_one (MulSemiringAction.toRingHom Γ (BMax ℓ) g),
          Representation.trivial_apply]
    have := Submodule.smul_mem _ b (Submodule.subset_span hv)
    rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
  | add x y hx hy => exact add_mem hx hy

/-- The **linear Frobenius** of `(s, m)`: a chosen `B_max`-linear endomorphism of `B_max ⊗ V` that
agrees with `φ ^ m (j s) ⊗ ρ s` on the potential periods, if there is one. -/
def linearFrob (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V)
    (s : Γ) (m : ℕ) : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V) :=
  Classical.epsilon fun β : Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V) ↦
    ∀ d ∈ potentialPeriods j ρ, β d = TensorProduct.map (frobGal ℓ m (j s)) (ρ s) d

variable {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [Module R V] [IsScalarTower ℤ_[ℓ] R V]

variable (ℓ V) in
/-- The coefficient action of `R` on `B_max ⊗ V`, through `V`. -/
def coeffEnd : R →+* Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V) :=
  (Module.End.baseChangeHom ℤ_[ℓ] (BMax ℓ) V).toRingHom.comp
    (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] V).toRingHom

/-- The polynomial `P` over `R` **kills** `(s, m)`: `ρ` is potentially crystalline and `P`,
evaluated at the linear Frobenius with coefficients acting through `V`, vanishes on `B_max ⊗ V`. -/
def IsKilledBy (j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)) (ρ : Representation ℤ_[ℓ] Γ V)
    (s : Γ) (m : ℕ) (P : Polynomial R) : Prop :=
  IsPotentiallyCrystalline j ρ ∧ P.eval₂ (coeffEnd ℓ V) (linearFrob j ρ s m) = 0

end TauCeti.GaloisRep
