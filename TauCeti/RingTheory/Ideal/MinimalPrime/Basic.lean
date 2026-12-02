/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Minimal primes, radicals and domains

The zero ideal is the unique minimal prime of an integral domain. Since the minimal primes over an
ideal `I` intersect in `I.radical` (`Ideal.sInf_minimalPrimes`), an element lies outside
`I.radical` if and only if it avoids some minimal prime over `I`. In particular, a reduced ring
embeds into the product of its quotients by its minimal primes. No finiteness of the set of
minimal primes is needed.

A reduced `P`-algebra `B` is torsion-free as soon as no nonzerodivisor of `P` vanishes in `B ⧸ p`
for any minimal prime `p` of `B`: each quotient `B ⧸ p` is then a torsion-free domain, and `B`
embeds into their product.

## Main results

* `IsDomain.uniqueMinimalPrimes`: an integral domain has a unique minimal prime.
* `Ideal.injective_pi_quotient_mk_minimalPrimes`: a reduced ring embeds into the product of its
  quotients by its minimal primes.
* `Ideal.notMem_radical_iff_exists_mem_minimalPrimes_notMem`: an element lies outside `I.radical`
  if and only if some minimal prime over `I` does not contain it.
* `Ideal.comap_mem_minimalPrimes_of_ringEquiv`, `minimalPrimes.equivOfRingEquiv`: a ring
  isomorphism `A ≃+* B` identifies the minimal primes of `B` with those of `A` by pulling back.
* `RingEquiv.fractionRingQuotientComap`: a ring isomorphism `f : A ≃+* B` identifies the fraction
  rings of `A ⧸ p.comap f` and `B ⧸ p`.
* `TauCeti.isTorsionFree_of_algebraMap_quotient_minimalPrimes_ne_zero`: a reduced algebra in whose
  components no nonzerodivisor of `P` vanishes is torsion-free over `P`.
-/

public section

/-- The zero ideal is the unique minimal prime of an integral domain. -/
instance IsDomain.uniqueMinimalPrimes (R : Type*) [CommSemiring R] [IsDomain R] :
    Unique (minimalPrimes R) where
  default := ⟨⊥, by simp [IsDomain.minimalPrimes_eq_singleton_bot]⟩
  uniq p := Subtype.ext <| by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using p.property

namespace Ideal

/-- A reduced ring embeds into the product of its quotients by its minimal primes: the
intersection of the minimal primes is the nilradical, which is `0`. -/
theorem injective_pi_quotient_mk_minimalPrimes (A : Type*) [CommRing A] [IsReduced A] :
    Function.Injective (RingHom.pi fun p : minimalPrimes A ↦ Ideal.Quotient.mk p.val) := by
  rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_Pi_Quotient_mk, iInf_subtype, ← sInf_eq_iInf,
    minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]

/-- An element lies outside the radical of an ideal `I` if and only if some minimal prime over `I`
does not contain it. -/
theorem notMem_radical_iff_exists_mem_minimalPrimes_notMem {A : Type*} [CommSemiring A]
    (I : Ideal A) {a : A} : a ∉ I.radical ↔ ∃ p ∈ I.minimalPrimes, a ∉ p := by
  simp only [← I.sInf_minimalPrimes, Ideal.mem_sInf, not_forall, exists_prop]

/-- The pullback of a minimal prime along a ring isomorphism is a minimal prime. -/
theorem comap_mem_minimalPrimes_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) {p : Ideal B} (hp : p ∈ minimalPrimes B) : p.comap f ∈ minimalPrimes A := by
  have h := Ideal.minimalPrimes_comap_of_surjective (I := ⊥) (f := (f : A →+* B)) f.surjective
    hp
  rwa [Ideal.comap_bot_of_injective (f : A →+* B) f.injective] at h

end Ideal

namespace minimalPrimes

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A ring isomorphism `f : A ≃+* B` identifies the minimal primes of `B` with those of `A` by
pulling back along `f`. -/
@[expose] def equivOfRingEquiv (f : A ≃+* B) : minimalPrimes B ≃ minimalPrimes A where
  toFun p := ⟨p.val.comap f, Ideal.comap_mem_minimalPrimes_of_ringEquiv f p.property⟩
  invFun p := ⟨p.val.comap f.symm, Ideal.comap_mem_minimalPrimes_of_ringEquiv f.symm p.property⟩
  left_inv p := Subtype.ext <| Ideal.ext fun x => by
    simp only [Ideal.mem_comap, RingEquiv.apply_symm_apply]
  right_inv p := Subtype.ext <| Ideal.ext fun x => by
    simp only [Ideal.mem_comap, RingEquiv.symm_apply_apply]

@[simp]
theorem coe_equivOfRingEquiv (f : A ≃+* B) (p : minimalPrimes B) :
    (equivOfRingEquiv f p).val = p.val.comap f :=
  (rfl)

@[simp]
theorem coe_equivOfRingEquiv_symm (f : A ≃+* B) (p : minimalPrimes A) :
    ((equivOfRingEquiv f).symm p).val = p.val.comap f.symm :=
  (rfl)

end minimalPrimes

namespace RingEquiv

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A ring isomorphism `f : A ≃+* B` identifies the fraction rings of `A ⧸ p.comap f` and
`B ⧸ p`. -/
noncomputable def fractionRingQuotientComap (f : A ≃+* B) (p : Ideal B) :
    FractionRing (A ⧸ p.comap f) ≃+* FractionRing (B ⧸ p) :=
  IsFractionRing.ringEquivOfRingEquiv
    (Ideal.quotientEquiv (p.comap f) p f
      (Ideal.map_comap_of_surjective (f : A →+* B) f.surjective p).symm)

/-- The identification of fraction rings reduces `f`. -/
@[simp]
theorem fractionRingQuotientComap_algebraMap_mk (f : A ≃+* B) (p : Ideal B) (a : A) :
    f.fractionRingQuotientComap p (algebraMap _ _ (Ideal.Quotient.mk (p.comap f) a)) =
      algebraMap _ _ (Ideal.Quotient.mk p (f a)) := by
  rw [fractionRingQuotientComap, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg _ (Ideal.quotientEquiv_mk _ _ _ _ a)

end RingEquiv

namespace TauCeti

/-- A reduced `P`-algebra `B` is torsion-free as soon as no nonzerodivisor of `P` vanishes in
`B ⧸ p` for any minimal prime `p` of `B`: each such quotient is then a torsion-free domain, and `B`
embeds into their product. -/
theorem isTorsionFree_of_algebraMap_quotient_minimalPrimes_ne_zero {P B : Type*} [CommRing P]
    [CommRing B] [Algebra P B] [IsReduced B]
    (h : ∀ p ∈ minimalPrimes B, ∀ a ∈ nonZeroDivisors P, algebraMap P (B ⧸ p) a ≠ 0) :
    Module.IsTorsionFree P B := by
  have (p : minimalPrimes B) : Module.IsTorsionFree P (B ⧸ p.val) := by
    have := p.property.1.1
    refine ⟨fun a ha ↦ ?_⟩
    rw [← isSMulRegular_algebraMap_iff (B ⧸ p.val)]
    exact .of_ne_zero (h p.val p.property a (isRegular_iff_mem_nonZeroDivisors.mp ha))
  exact (Ideal.injective_pi_quotient_mk_minimalPrimes B).moduleIsTorsionFree _
    fun a b ↦ map_smul (AlgHom.pi fun p : minimalPrimes B ↦ Ideal.Quotient.mkₐ P p.val) a b

end TauCeti
