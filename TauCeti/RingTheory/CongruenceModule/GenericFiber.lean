/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Unramified.Field
public import TauCeti.RingTheory.CongruenceModule.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.CongruenceModule.Cotangent
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Ideal.Idempotent.Radical
import TauCeti.RingTheory.Localization.AtPrime.Basic

/-!
# Nonvanishing of the congruence ideal of an augmented algebra

For an augmentation `φ : A →ₐ[O] O`, write `I = ker φ` and `η = φ (Ann I)`. When `O` is a domain
and `I` is finitely generated, `η ≠ 0` exactly when the local ring `A_I` is a field. Over any base,
`η ≠ 0` for a finite type algebra with an étale fibre over some field, such as the generic fibre.
This tests the chosen factor even when the integral algebra has no projector onto it.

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

/-- If the augmentation ideal `I` is finitely generated and, for some field `K` over `O`, the fibre
`K ⊗[O] A` is reduced and zero-dimensional, then the congruence ideal is nonzero. The case of
interest is the generic fibre, but `O` need not be a domain, and the algebra can have torsion over
the base.

Every ideal of `K ⊗[O] A` is idempotent, so `K ⊗[O] (I ⧸ I²) = 0`. Hence the zeroth Fitting ideal of
`I ⧸ I²`, which lies in the congruence ideal, is nonzero. -/
theorem congruenceIdeal_ne_bot_of_isReduced_genericFiber (K : Type*)
    [Field K] [Algebra O K] [Ring.KrullDimLE 0 (K ⊗[O] A)] [IsReduced (K ⊗[O] A)]
    (hfg : (RingHom.ker (φ : A →+* O)).FG) : φ.congruenceIdeal ≠ ⊥ := by
  set I := RingHom.ker (φ : A →+* O) with hI
  have : Module.Finite A I := Module.Finite.iff_fg.mpr hfg
  -- The `O`-linear map `a ↦ [a - φ a]` restricts to the canonical map `I → I ⧸ I²`.
  let θ : A →ₗ[O] I.Cotangent := I.toCotangent.restrictScalars O ∘ₗ
    (LinearMap.id - Algebra.linearMap O A ∘ₗ φ.toLinearMap).codRestrict (I.restrictScalars O)
      fun a ↦ by simp [hI, RingHom.mem_ker]
  have hθ (x : I) : θ x = I.toCotangent x :=
    congrArg I.toCotangent <| Subtype.ext <| show (x : A) - algebraMap O A (φ x) = x by
      rw [show φ (x : A) = 0 from x.property, map_zero, sub_zero]
  -- Its base change to `K` vanishes on the extension of `I²`.
  have hsq {t : K ⊗[O] A} (ht : t ∈ (I * I).map
      (Algebra.TensorProduct.includeRight : A →ₐ[O] K ⊗[O] A)) (s : K ⊗[O] A) :
      θ.baseChange K (s * t) = 0 := by
    induction ht using Submodule.span_induction generalizing s with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, ← mul_assoc, hx]
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      induction s with
      | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
      | tmul c a =>
        have ha : a * y ∈ I * I := Ideal.mul_mem_left _ a hy
        have h0 : θ (a * y) = 0 := (hθ ⟨a * y, Ideal.mul_le_left ha⟩).trans
          ((I.toCotangent_eq_zero _).mpr (pow_two I ▸ ha))
        simp [h0]
  have : Subsingleton (K ⊗[O] I.Cotangent) := by
    refine subsingleton_of_forall_eq 0 fun t ↦ ?_
    induction t with
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul c n =>
      obtain ⟨x, rfl⟩ := I.toCotangent_surjective n
      have hx := hsq (s := c ⊗ₜ 1) (t := 1 ⊗ₜ (x : A)) (by
        rw [Ideal.map_mul, (Ideal.isIdempotentElem_of_isReduced_of_krullDimLE_zero _).eq]
        exact Ideal.mem_map_of_mem _ x.property)
      simpa [hθ] using hx
  intro h
  have hF := (TauCeti.fittingIdeal_zero_map_eq_top_iff (R := O) (M := I.Cotangent) K).mpr this
  rw [le_bot_iff.mp (φ.fittingIdeal_cotangent_ker_zero_le_congruenceIdeal.trans h.le),
    Ideal.map_bot] at hF
  exact bot_ne_top hF

/-- For a finite type algebra with a formally unramified fibre over some field (in particular a
finite generically étale Hecke algebra), every augmentation has nonzero congruence ideal. -/
theorem congruenceIdeal_ne_bot_of_formallyUnramified_genericFiber (K : Type*)
    [Field K] [Algebra O K] [Algebra.FiniteType O A]
    [Algebra.FormallyUnramified K (K ⊗[O] A)] : φ.congruenceIdeal ≠ ⊥ := by
  have := Algebra.FormallyUnramified.finite_of_free K (K ⊗[O] A)
  have := IsArtinianRing.of_finite K (K ⊗[O] A)
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[O] A)
  exact φ.congruenceIdeal_ne_bot_of_isReduced_genericFiber K φ.fg_ker_of_finiteType

end AlgHom
