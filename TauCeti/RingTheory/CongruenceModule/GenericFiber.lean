/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Unramified.Field
public import TauCeti.RingTheory.CongruenceModule.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.Localization.LocalizationLocalization

/-!
# Nonvanishing of the congruence ideal of an augmented algebra

For an augmentation `φ : A →ₐ[O] O` over a domain, write `I = ker φ` and
`η = φ (Ann I)`. When `I` is finitely generated, `η ≠ 0` exactly when the local ring
`A_I` is a field. In particular, this holds for a finite type algebra with étale generic
fibre. This tests the chosen factor even when the integral algebra has no projector onto it.

## References

* S. B. Iyengar, C. B. Khare, J. Manning, *Congruence modules and the Wiles–Lenstra–Diamond
  numerical criterion in higher codimensions*, Invent. Math. 238 (2024), §2.2,
  Proposition 2.10, for the congruence functor in codimension zero.
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace AlgHom

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] (φ : A →ₐ[O] O)

attribute [local instance] RingHom.ker_isPrime

/-- For a finitely generated augmentation ideal, the congruence ideal is nonzero exactly
when the local ring at the augmentation ideal is a field. -/
theorem congruenceIdeal_ne_bot_iff_isField [IsDomain O]
    (hfg : (RingHom.ker (φ : A →+* O)).FG) :
    φ.congruenceIdeal ≠ ⊥ ↔ IsField (Localization.AtPrime (RingHom.ker (φ : A →+* O))) := by
  rw [Ne, congruenceIdeal_def, Ideal.map_eq_bot_iff_le_ker]
  exact Ideal.annihilator_not_le_iff_isField_localization_atPrime _ hfg

/-- If the augmentation ideal is finitely generated and the generic fibre is reduced and
zero-dimensional, the congruence ideal is nonzero. The algebra can have torsion over the base. -/
theorem congruenceIdeal_ne_bot_of_isReduced_genericFiber (K : Type*)
    [Field K] [Algebra O K] [IsFractionRing O K]
    [Ring.KrullDimLE 0 (K ⊗[O] A)] [IsReduced (K ⊗[O] A)]
    (hfg : (RingHom.ker (φ : A →+* O)).FG) : φ.congruenceIdeal ≠ ⊥ := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain (algebraMap O K)
  let B := K ⊗[O] A
  let : Algebra A B := Algebra.TensorProduct.rightAlgebra
  let S := Algebra.algebraMapSubmonoid A O⁰
  have : IsLocalization S B := IsLocalization.tensorRight K _
  let I := RingHom.ker (φ : A →+* O)
  have hd : Disjoint (S : Set A) (I : Set A) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ h
    exact nonZeroDivisors.ne_zero hx (by simpa [I, RingHom.mem_ker] using h)
  -- The generic prime above I has the same local ring.
  obtain ⟨J, _, -, ⟨e⟩⟩ :=
    S.exists_algEquiv_localization_atPrime B (Localization.AtPrime I) I hd
  have : Ring.KrullDimLE 0 (Localization.AtPrime J) :=
    .of_isLocalization J J.mem_minimalPrimes_of_krullDimLE_zero _
  exact (φ.congruenceIdeal_ne_bot_iff_isField hfg).mpr
    (e.toMulEquiv.isField Ring.KrullDimLE.isField_of_isReduced)

/-- For a finite type algebra with formally unramified generic fibre (in particular a finite
generically étale Hecke algebra), every augmentation has nonzero congruence ideal. -/
theorem congruenceIdeal_ne_bot_of_formallyUnramified_genericFiber (K : Type*)
    [Field K] [Algebra O K] [IsFractionRing O K] [Algebra.FiniteType O A]
    [Algebra.FormallyUnramified K (K ⊗[O] A)] : φ.congruenceIdeal ≠ ⊥ := by
  have := Algebra.FormallyUnramified.finite_of_free K (K ⊗[O] A)
  have := IsArtinianRing.of_finite K (K ⊗[O] A)
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[O] A)
  exact φ.congruenceIdeal_ne_bot_of_isReduced_genericFiber K φ.fg_ker_of_finiteType

end AlgHom
