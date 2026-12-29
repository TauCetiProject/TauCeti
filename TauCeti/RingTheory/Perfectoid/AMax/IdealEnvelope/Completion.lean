/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# The completed maximal period envelope of an ideal

Let `I` be an ideal of a commutative ring `A`. This file proves the basic properties of the
envelope `A[I/p] ⊆ A[1/p]` and of its `p`-adic completion: the fractions `x / p` with `x ∈ I`, the
absence of `p`-torsion, the universal property among `p`-torsion-free `p`-adically complete rings,
and uniqueness statements for ring homomorphisms out of the completion.

A ring homomorphism from the completion to a `p`-adically separated ring without `p`-torsion is
determined by its values on `A`; this is
`Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway`. If the target has `p`-torsion, two
homomorphisms which agree on `A` agree after multiplication by `p`, hence after inverting `p`.

## Main definitions

* `TauCeti.periodMaxEnvelopeOfIdeal.divP p I`,
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.divP p I`:
  the `A`-linear maps `x ↦ x / p` from `I` to `A[I/p]` and to its completion.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.lift`: the extension to the completion of a ring
  homomorphism `f : A →+* T` with `f(I) ⊆ p T`, for `T` complete and without `p`-torsion.

## Main results

* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.isSMulRegular_natCast`: the completion has no
  `p`-torsion.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.eq_divP_iff`: `x / p` is the unique `y` with
  `p * y = x`.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.lift_divP_eq_iff`,
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.eq_lift`: the values of the lift on the fractions
  `x / p`, and its uniqueness.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.ringHom_ext`: a homomorphism to any `p`-adically
  separated ring is determined by its values on `A` and on the fractions `x / p`.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.awayNatCastMap_eq_of_eq_on_algebraMap`:
  homomorphisms which agree on `A` induce the same map after inverting `p`.

## Provenance

The fraction `ξ / p` and the maps out of `A_max` follow `grh-lean`
(https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.Amax`, `New.Period.Amax.xiDivP`,
`New.Period.Amax.exists_lift`), generalized from the kernel of Fontaine's map for `O_C` to an
arbitrary ideal of a commutative ring.

## References

* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu **1** (2002), 331–439,
  §8.5.
-/

public noncomputable section

open Ideal

namespace TauCeti.periodMaxEnvelopeOfIdeal

variable (p : ℕ) {A : Type*} [CommRing A] (I : Ideal A)

/-- The `A`-linear map `x ↦ x / p` from `I` to `A[I/p]`. -/
def divP : I →ₗ[A] periodMaxEnvelopeOfIdeal p I where
  toFun x := ⟨Localization.divBy (x : A) (p : A), divBy_mem_affineBlowup x.property⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' a x := Subtype.ext (by simp [Localization.divBy_mul, Algebra.smul_def])

@[simp]
theorem coe_divP (x : I) :
    (divP p I x : Localization.Away (p : A)) = Localization.divBy (x : A) (p : A) :=
  (rfl)

/-- The defining relation `p * (x / p) = x` in `A[I/p]`. -/
@[simp]
theorem natCast_mul_divP (x : I) :
    (p : periodMaxEnvelopeOfIdeal p I) * divP p I x = algebraMap A _ (x : A) := by
  rw [← map_natCast (algebraMap A (periodMaxEnvelopeOfIdeal p I)) p]
  exact Subtype.ext (Localization.algebraMap_mul_divBy (x : A) (p : A))

/-- `A[I/p]` is generated as an `A`-algebra by the fractions `x / p` with `x ∈ I`. -/
theorem adjoin_range_divP : Algebra.adjoin A (Set.range (divP p I)) = ⊤ := by
  apply Subalgebra.map_injective (f := (periodMaxEnvelopeOfIdeal p I).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val]
  exact ((affineBlowup_def I (p : A) _).trans (congrArg _ (Set.image_eq_range _ _))).symm

namespace Completion

/-- The `A`-linear map `x ↦ x / p` from `I` to the completion of `A[I/p]`. -/
def divP : I →ₗ[A] Completion p I :=
  (IsScalarTower.toAlgHom A (periodMaxEnvelopeOfIdeal p I) (Completion p I)).toLinearMap ∘ₗ
    periodMaxEnvelopeOfIdeal.divP p I

@[simp]
theorem algebraMap_divP (x : I) :
    algebraMap (periodMaxEnvelopeOfIdeal p I) (Completion p I)
      (periodMaxEnvelopeOfIdeal.divP p I x) = divP p I x :=
  (rfl)

/-- The defining relation `p * (x / p) = x` in the completion of `A[I/p]`. -/
@[simp]
theorem natCast_mul_divP (x : I) :
    (p : Completion p I) * divP p I x = algebraMap A (Completion p I) (x : A) := by
  simpa only [map_mul, map_natCast, algebraMap_divP, ← IsScalarTower.algebraMap_apply] using
    congrArg (algebraMap _ (Completion p I)) (periodMaxEnvelopeOfIdeal.natCast_mul_divP p I x)

/-- The completion of `A[I/p]` has no `p`-torsion. -/
theorem isSMulRegular_natCast : IsSMulRegular (Completion p I) (p : Completion p I) :=
  Subalgebra.isSMulRegular_natCast_adicCompletion_localizationAway p _

/-- `p` is a nonzerodivisor of the completion of `A[I/p]`. -/
theorem natCast_mem_nonZeroDivisors : (p : Completion p I) ∈ nonZeroDivisors (Completion p I) :=
  (isSMulRegular_iff_mem_nonZeroDivisors _).mp (isSMulRegular_natCast p I)

/-- The completion of `A[I/p]` embeds in its localization at `p`. -/
theorem algebraMap_localizationAway_injective :
    Function.Injective
      (algebraMap (Completion p I) (Localization.Away (p : Completion p I))) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr (natCast_mem_nonZeroDivisors p I))

variable {I} in
/-- The fraction `x / p` is the unique `y` with `p * y = x`. -/
theorem eq_divP_iff {x : I} {y : Completion p I} :
    y = divP p I x ↔ (p : Completion p I) * y = algebraMap A (Completion p I) (x : A) := by
  rw [← natCast_mul_divP]
  exact (isSMulRegular_natCast p I).eq_iff.symm

/-- The ideal `I + (p)` generates an ideal contained in `(p)` in the completion of `A[I/p]`. -/
theorem map_algebraMap_sup_span_natCast_le :
    (I ⊔ span {(p : A)}).map (algebraMap A (Completion p I)) ≤ span {(p : Completion p I)} := by
  rw [Ideal.map_sup, Ideal.map_span_natCast, sup_le_iff, Ideal.map_le_iff_le_comap]
  exact ⟨fun x hx ↦ mem_span_singleton.mpr ⟨_, (natCast_mul_divP p I ⟨x, hx⟩).symm⟩, le_rfl⟩

section Ext

variable {p I} {T : Type*} [CommRing T] [IsHausdorff (span {(p : T)}) T]
  {g₁ g₂ : Completion p I →+* T}

/-- Ring homomorphisms from the completion of `A[I/p]` to a `p`-adically separated ring are equal
if they agree on `A` and on the fractions `x / p` with `x ∈ I`. If the target has no `p`-torsion,
agreement on `A` suffices: see `Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway`. -/
theorem ringHom_ext
    (hA : ∀ a : A, g₁ (algebraMap A (Completion p I) a) = g₂ (algebraMap A (Completion p I) a))
    (hdivP : ∀ x : I, g₁ (divP p I x) = g₂ (divP p I x)) : g₁ = g₂ := by
  refine AdicCompletion.ringHom_ext (J := span {(p : T)}) (Submodule.fg_span_singleton _)
    (by simp) (by simp) (RingHom.ext fun y ↦ ?_)
  induction (adjoin_range_divP p I ▸ Algebra.mem_top :
    y ∈ Algebra.adjoin A (Set.range (periodMaxEnvelopeOfIdeal.divP p I)))
    using Algebra.adjoin_induction with
  | mem _ hy =>
    obtain ⟨x, rfl⟩ := hy
    exact hdivP x
  | algebraMap a => simpa [← IsScalarTower.algebraMap_apply] using hA a
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- If two ring homomorphisms from the completion of `A[I/p]` to a `p`-adically separated ring
agree on `A`, then they agree after multiplication by `p`. The target may have `p`-torsion. -/
theorem natCast_mul_eq_of_eq_on_algebraMap
    (h : ∀ a : A, g₁ (algebraMap A (Completion p I) a) = g₂ (algebraMap A (Completion p I) a))
    (x : Completion p I) : (p : T) * g₁ x = p * g₂ x := by
  refine AdicCompletion.mul_eq_of_comp_mul_eq (J := span {(p : T)})
    (Submodule.fg_span_singleton _) (by simp) (by simp) (p : T) (fun y ↦ ?_) x
  induction (adjoin_range_divP p I ▸ Algebra.mem_top :
    y ∈ Algebra.adjoin A (Set.range (periodMaxEnvelopeOfIdeal.divP p I)))
    using Algebra.adjoin_induction with
  | mem _ hy =>
    obtain ⟨x, rfl⟩ := hy
    simpa only [algebraMap_divP, ← natCast_mul_divP, map_mul, map_natCast] using h x
  | algebraMap a => rw [← IsScalarTower.algebraMap_apply, h]
  | add _ _ _ _ hx hy => simp only [map_add, mul_add, hx, hy]
  | mul y z _ _ hy hz =>
    simp only [map_mul]
    linear_combination g₁ (algebraMap _ (Completion p I) z) * hy +
      g₂ (algebraMap _ (Completion p I) y) * hz

/-- If two ring homomorphisms from the completion of `A[I/p]` to a `p`-adically separated ring
agree on `A`, then they induce the same map after inverting `p`. The target may have
`p`-torsion. -/
theorem awayNatCastMap_eq_of_eq_on_algebraMap
    (h : ∀ a : A, g₁ (algebraMap A (Completion p I) a) = g₂ (algebraMap A (Completion p I) a)) :
    Localization.awayNatCastMap p g₁ = Localization.awayNatCastMap p g₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : Completion p I)) (RingHom.ext fun x ↦ ?_)
  simp only [RingHom.comp_apply, Localization.awayNatCastMap_algebraMap]
  apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : T))
    (p : T)).mul_left_cancel
  rw [← map_mul, ← map_mul, natCast_mul_eq_of_eq_on_algebraMap h x]

end Ext

section Lift

variable {p I} {T : Type*} [CommRing T] [IsAdicComplete (span {(p : T)}) T]
  (hp : IsSMulRegular T (p : T)) (f : A →+* T) (hf : I.map f ≤ span {(p : T)})

/-- **Universal property of the completion of `A[I/p]`.** A ring homomorphism `f : A →+* T` to a
`p`-adically complete ring without `p`-torsion extends to the completion if `p` divides `f x` for
every `x ∈ I`. The extension sends `x / p` to the element `y` with `p * y = f x`. -/
def lift : Completion p I →+* T :=
  letI := f.toAlgebra
  AdicCompletion.liftOfComplete (J := span {(p : T)})
    (affineBlowupLift I (p : A) (Localization.Away (p : A))
      (by simpa [RingHom.algebraMap_toAlgebra] using hf)
      (by rw [RingHom.algebraMap_toAlgebra, map_natCast]; exact hp)).toRingHom
    (by simp [Ideal.map_span])

@[simp]
theorem lift_algebraMap (a : A) : lift hp f hf (algebraMap A (Completion p I) a) = f a := by
  let := f.toAlgebra
  rw [IsScalarTower.algebraMap_apply A (periodMaxEnvelopeOfIdeal p I) (Completion p I), lift,
    AdicCompletion.liftOfComplete_algebraMap]
  exact AlgHom.commutes _ a

/-- The lift sends `x / p` to the unique element `y` with `f x = p * y`. -/
theorem lift_divP_eq_iff {x : I} {y : T} : lift hp f hf (divP p I x) = y ↔ f x = p * y := by
  rw [← hp.eq_iff, smul_eq_mul, smul_eq_mul, ← map_natCast (lift hp f hf), ← map_mul,
    natCast_mul_divP, lift_algebraMap, map_natCast]

/-- The lift is the only ring homomorphism which extends `f`. -/
theorem eq_lift {g : Completion p I →+* T} (hg : ∀ a, g (algebraMap A (Completion p I) a) = f a) :
    g = lift hp f hf :=
  Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway _ p hp (by simpa using hg)

end Lift

end Completion

end TauCeti.periodMaxEnvelopeOfIdeal
