/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.Ideal.Contraction

/-!
# Bounds on the number of primes in towers

A finite set of primes above a base ideal, together with a bound on the sizes of the fibres
of contraction, bounds the number of primes at the top (`Ideal.ncard_primesOver_le_mul_of_tower`).
Conversely, along an integral faithful extension, going-up gives a surjection from primes at the
top onto primes in the middle (`Ideal.ncard_primesOver_le_ncard_primesOver_of_tower`).

A finitely supported sum over the prime spectrum of an algebra is regrouped by contraction to the
base ring (`PrimeSpectrum.finsum_eq_finsum_primesOver`).
-/

public section

namespace PrimeSpectrum

/-- **Sums over primes, regrouped by contraction**: a finitely supported sum over the primes of an
`R`-algebra `S` is the sum over the primes `p` of `R` of the sums over the primes of `S` lying over
`p`. -/
theorem finsum_eq_finsum_primesOver (R : Type*) {S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommMonoid M] {f : PrimeSpectrum S → M} (hf : f.HasFiniteSupport) :
    ∑ᶠ P, f P = ∑ᶠ p : PrimeSpectrum R, ∑ᶠ P : p.asIdeal.primesOver S,
      f ⟨P.val, P.property.1⟩ := by
  rw [← TauCeti.finsum_fiberwise (PrimeSpectrum.comap (algebraMap R S)) f hf]
  refine finsum_congr fun p ↦ ?_
  let e : {P : PrimeSpectrum S // P.comap (algebraMap R S) = p} ≃ p.asIdeal.primesOver S :=
    { toFun P := ⟨P.val.asIdeal, P.val.isPrime, ⟨congrArg asIdeal P.property.symm⟩⟩
      invFun P := ⟨⟨P.val, P.property.1⟩, PrimeSpectrum.ext P.property.2.over.symm⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact finsum_comp_equiv e (f := fun P ↦ f ⟨P.val, P.property.1⟩)

end PrimeSpectrum

namespace Ideal

/-- In a tower, if `p` has finitely many primes above it in `S` and each has at most `d`
primes above it in `T`, then there are at most `p.primesOver S`'s cardinality times `d`
primes above `p` in `T`, in the sense of `Set.ncard`. -/
theorem ncard_primesOver_le_mul_of_tower {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (p : Ideal R) {d : ℕ} (hS : (p.primesOver S).Finite)
    (hT : ∀ q ∈ p.primesOver S, (primesOver q T).ncard ≤ d) :
    (p.primesOver T).ncard ≤ (p.primesOver S).ncard * d := by
  by_cases hfin : (p.primesOver T).Finite
  · let : Fintype (p.primesOver S) := hS.fintype
    let (q : p.primesOver S) : Finite (q.val.primesOver T) := hfin.subset fun r hr ↦ by
      have := hr.2
      have := q.property.2
      exact ⟨hr.1, LiesOver.trans r q.val p⟩
    let f (r : p.primesOver T) : Σ q : p.primesOver S, q.val.primesOver T :=
      ⟨⟨r.val.under S, r.property.1.comap _,
        ⟨r.property.2.over.trans (under_under (A := R) (B := S) r.val).symm⟩⟩,
        r, r.property.1, ⟨rfl⟩⟩
    have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.2.val) h)
    simp only [← Nat.card_coe_set_eq] at hT ⊢
    refine (Nat.card_le_card_of_injective f hf).trans ?_
    rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := p.primesOver S)]
    calc
      _ ≤ ∑ _ : p.primesOver S, d := Finset.sum_le_sum fun q _ ↦ hT q q.property
      _ = _ := by simp
  · rw [Set.Infinite.ncard hfin]
    exact Nat.zero_le _

/-- In a tower `R → S → T` where `T` is integral and faithful over `S`, if `p` has finitely many
primes above it in `T`, then `p` has at most as many primes above it in `S` as in `T`: every prime
of `S` over `p` extends to a prime of `T` over `p` by going-up. -/
theorem ncard_primesOver_le_ncard_primesOver_of_tower {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.IsIntegral S T] [FaithfulSMul S T]
    (p : Ideal R) (hT : (p.primesOver T).Finite) :
    (p.primesOver S).ncard ≤ (p.primesOver T).ncard := by
  rw [← image_comap_primesOver p (IsScalarTower.toAlgHom R S T)
    (FaithfulSMul.algebraMap_injective S T) Algebra.IsIntegral.isIntegral]
  exact Set.ncard_image_le hT

end Ideal
