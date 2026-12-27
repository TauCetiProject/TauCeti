/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RingTheory.IsTensorProduct.EqLocus

/-!
# Elements fixed by the partial Frobenius of `Ω ⊗ A`

Let `K` be a finite field with `q` elements, `A` a `K`-algebra, `Ω` a `K`-algebra with connected
spectrum, for instance a field, and `R = Ω ⊗[K] A`. The *partial Frobenius* of `R` is the
`A`-algebra endomorphism with `c ↦ c ^ q` for `c ∈ Ω`. Its fixed elements are those of `A`: they
are the base change to `A` of the elements of `Ω` with `c ^ q = c`, which are those of `K`.

## Main results

* `TauCeti.PartialFrobenius.apply_eq_self_iff_mem_range`: the elements of `Ω ⊗[K] A` fixed by the
  partial Frobenius are those of `A`.
-/

public section

namespace TauCeti.PartialFrobenius

/-- **Fixed elements of the partial Frobenius.** Let `R = Ω ⊗[K] A` for a field `K` with `q`
elements and a `K`-algebra `Ω` with connected spectrum. The elements of `R` fixed by the partial
Frobenius, the `A`-algebra endomorphism with `c ↦ c ^ q` on `Ω`, are those of `A`. -/
theorem apply_eq_self_iff_mem_range {K Ω A R : Type*} [Field K] [CommRing Ω]
    [PreconnectedSpace (PrimeSpectrum Ω)] [Algebra K Ω] [CommRing A] [Algebra K A] [CommRing R]
    [Algebra K R] [Algebra Ω R] [Algebra A R] [IsScalarTower K Ω R] [IsScalarTower K A R]
    [Algebra.IsPushout K Ω A R] (φ : R →ₐ[A] R)
    (hφ : ∀ c : Ω, φ (algebraMap Ω R c) = algebraMap Ω R (c ^ Nat.card K)) (r : R) :
    φ r = r ↔ r ∈ Set.range (algebraMap A R) := by
  cases finite_or_infinite K with
  | inr hK =>
    -- For `K` infinite, `hφ` reads `φ c = 1` for all `c`, so that `R` is zero.
    have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hφ 0)
    exact iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩
  | inl hK =>
  have := Fintype.ofFinite K
  have : Algebra.IsPushout K A Ω R := .symm inferInstance
  have h := RingHom.eqLocus_eq_range_of_isPushout (R := K) (R' := A) (A := Ω) (B := Ω) (A' := R)
    (B' := R) (t := (FiniteField.frobeniusAlgHom K Ω).toRingHom) (t' := φ.toRingHom)
    (by
      ext c
      rw [RingHom.mem_eqLocus, RingHom.mem_range, ← Set.mem_range,
        ← FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := K)]
      simp [eq_comm])
    (RingHom.ext fun c ↦ by simp [hφ]) (RingHom.ext fun a ↦ by simp)
  rw [← RingHom.coe_range, ← h]
  simp [eq_comm]

end TauCeti.PartialFrobenius
