/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Completion
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra

/-!
# Functoriality of the completed maximal period envelope

Let `I` and `J` be ideals of commutative rings `A` and `B`. A ring homomorphism `f : A →+* B` with
`f(I) ⊆ J + (p)` extends uniquely to the `p`-adic completions of `A[I/p]` and `B[J/p]`. The
extension is the one given by the universal property `Completion.lift`, so it is determined by `f`
and is functorial.

A Frobenius lift `φ` on `A` satisfies `φ(x) ≡ x ^ p` modulo `p`, so `φ(I) ⊆ I + (p)` for every
ideal `I`. Hence `φ` extends to the completion even if it does not preserve `I`.

## Main definitions

* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.map`: the extension of `f`.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.frobeniusLift`: the extension of a Frobenius lift.

## Main results

* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.map_id`,
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.map_comp`: functoriality.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.frobeniusLift_map`: the extensions of the Frobenius
  lifts are natural.
* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.frobeniusLift_eq_of_natCast_mul_eq`: if
  `φ(a) = a ^ p` and `y = a / p`, then `φ(y) = p ^ (p - 1) y ^ p`.

## References

* O. Brinon, *On the injectivity of Frobenius on `p`-adic period rings*, Proc. Amer. Math. Soc.
  **150** (2022), 75–78.
-/

public noncomputable section

open Ideal

namespace TauCeti.periodMaxEnvelopeOfIdeal.Completion

variable (p : ℕ) {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  {I : Ideal A} {J : Ideal B} {K : Ideal C}

section Map

variable (f : A →+* B) (hf : I.map f ≤ J ⊔ span {(p : B)})

/-- The extension to the completed envelopes of a ring homomorphism `f` with `f(I) ⊆ J + (p)`. -/
def map : Completion p I →+* Completion p J :=
  lift (isSMulRegular_natCast p J) ((algebraMap B (Completion p J)).comp f)
    (by
      rw [← Ideal.map_map]
      exact (Ideal.map_mono hf).trans (map_algebraMap_sup_span_natCast_le p J))

@[simp]
theorem map_algebraMap (a : A) :
    map p f hf (algebraMap A (Completion p I) a) = algebraMap B (Completion p J) (f a) :=
  lift_algebraMap ..

/-- The extension of `f` is the only ring homomorphism which extends it. -/
theorem eq_map {g : Completion p I →+* Completion p J}
    (hg : ∀ a, g (algebraMap A (Completion p I) a) = algebraMap B (Completion p J) (f a)) :
    g = map p f hf :=
  eq_lift _ _ _ hg

/-- If `f x ∈ J`, then the extension of `f` sends `x / p` to `f x / p`. -/
theorem map_divP (x : I) (hx : f x ∈ J) : map p f hf (divP p I x) = divP p J ⟨f x, hx⟩ := by
  rw [eq_divP_iff, ← map_natCast (map p f hf), ← map_mul, natCast_mul_divP, map_algebraMap]

/-- The extension of the identity is the identity. -/
@[simp]
theorem map_id (h : I.map (RingHom.id A) ≤ I ⊔ span {(p : A)}) :
    map p (RingHom.id A) h = RingHom.id (Completion p I) :=
  (eq_map p _ h (by simp)).symm

/-- The extension of a composite is the composite of the extensions. -/
theorem map_comp (g : B →+* C) (hg : J.map g ≤ K ⊔ span {(p : C)}) :
    map p (g.comp f) (by
        rw [← Ideal.map_map]
        refine (Ideal.map_mono hf).trans ?_
        rw [Ideal.map_sup, Ideal.map_span_natCast]
        exact sup_le hg le_sup_right) =
      (map p g hg).comp (map p f hf) :=
  (eq_map p _ _ (by simp)).symm

end Map

section Frobenius

variable (I) (φ : A →+* A) (hφ : DeltaRing.IsFrobeniusLift p φ)

/-- A Frobenius lift `φ` on `A` extends to the completion of `A[I/p]` for every ideal `I`. -/
def frobeniusLift : Completion p I →+* Completion p I :=
  map p φ (hφ.map_le_sup_span_natCast I)

@[simp]
theorem frobeniusLift_algebraMap (a : A) :
    frobeniusLift p I φ hφ (algebraMap A (Completion p I) a) =
      algebraMap A (Completion p I) (φ a) :=
  map_algebraMap ..

/-- The extension of a Frobenius lift is the only ring endomorphism which extends it. -/
theorem eq_frobeniusLift {g : Completion p I →+* Completion p I}
    (hg : ∀ a, g (algebraMap A (Completion p I) a) = algebraMap A (Completion p I) (φ a)) :
    g = frobeniusLift p I φ hφ :=
  eq_map p φ _ hg

variable {I} in
/-- If `f` commutes with Frobenius lifts on `A` and `B`, then its extension commutes with their
extensions. -/
theorem frobeniusLift_map (ψ : B →+* B) (hψ : DeltaRing.IsFrobeniusLift p ψ) (f : A →+* B)
    (hf : I.map f ≤ J ⊔ span {(p : B)}) (hcomm : ψ.comp f = f.comp φ) (x : Completion p I) :
    frobeniusLift p J ψ hψ (map p f hf x) = map p f hf (frobeniusLift p I φ hφ x) := by
  refine RingHom.congr_fun (f := (frobeniusLift p J ψ hψ).comp (map p f hf))
    (g := (map p f hf).comp (frobeniusLift p I φ hφ)) ?_ x
  refine Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway _ p
    (isSMulRegular_natCast p J) fun a ↦ ?_
  simpa using congrArg (algebraMap B (Completion p J)) (RingHom.congr_fun hcomm a)

/-- Let `φ` be a Frobenius lift with `φ(a) = a ^ p`, for example the Witt vector Frobenius and a
Teichmüller representative `a`. If `y` is the fraction `a / p`, that is, `p * y = a`, then
`φ(y) = p ^ (p - 1) * y ^ p`. -/
theorem frobeniusLift_eq_of_natCast_mul_eq [NeZero p] {a : A} (ha : φ a = a ^ p)
    {y : Completion p I} (hy : (p : Completion p I) * y = algebraMap A (Completion p I) a) :
    frobeniusLift p I φ hφ y = (p : Completion p I) ^ (p - 1) * y ^ p := by
  apply isSMulRegular_natCast p I
  calc (p : Completion p I) * frobeniusLift p I φ hφ y
      = frobeniusLift p I φ hφ (p * y) := by simp only [map_mul, map_natCast]
    _ = (p * y) ^ p := by rw [hy, frobeniusLift_algebraMap, ha, map_pow]
    _ = p * (p ^ (p - 1) * y ^ p) := by
      rw [mul_pow, ← mul_assoc, mul_pow_sub_one (NeZero.ne p)]

end Frobenius

end TauCeti.periodMaxEnvelopeOfIdeal.Completion
