/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.Subfield.Basic
public import TauCeti.Algebra.CharP.Frobenius.Image
public import TauCeti.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.IntermediateField

import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap

/-!
# Derivations and the Frobenius image

For a field `k` of prime characteristic `p`, every derivation out of `k` vanishes on the Frobenius
subfield `k ^ p = (frobenius k p).fieldRange`. Consequently, any `R`-derivation out of `k` maps
`k ^ p(range b)` into the `k`-span of its values on `b`, and two `R`-derivations out of `k`
agreeing on a family generating `k` over `k ^ p` are equal.

More generally, for an `R`-algebra `A`, whenever `(p : A) = 0`, every `R`-derivation out of `A`
vanishes on the Frobenius image `TauCeti.frobeniusImage R A p`, with no smoothness assumption on
`A`.

## Main results

* `Derivation.map_eq_zero_of_mem_fieldRange_frobenius`: any derivation out of `k` vanishes on
  `k ^ p`.
* `Derivation.map_mem_span_of_mem_adjoin`: derivatives on `k ^ p(range b)` lie in the `k`-span of
  the derivatives of `b`.
* `Derivation.ext_of_adjoin_fieldRange_frobenius_eq_top`: two `R`-derivations out of `k` into a
  `k`-module that agree on a generating family over `k ^ p` are equal.
* `TauCeti.map_mul_of_mem_frobeniusImage`: a linear map that commutes with multiplication by `p`-th
  powers is linear over `frobeniusImage R A p`.
* `TauCeti.exists_pow_eq_of_mem_frobeniusImage`: if the elements of `R` are `p`-th powers in `A`, so
  are those of `frobeniusImage R A p`.
* `TauCeti.apply_eq_zero_of_mem_frobeniusImage`: whenever `(p : A) = 0`, every `R`-derivation out
  of `A` vanishes on `frobeniusImage R A p`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, §5.
-/

public section

namespace Derivation

/-- Every element of the Frobenius subfield `k ^ p` is annihilated by any derivation out of `k`. -/
theorem map_eq_zero_of_mem_fieldRange_frobenius {p : ℕ} [Fact p.Prime] {R k M : Type*}
    [CommSemiring R] [Field k] [ExpChar k p] [Algebra R k] [AddCommMonoid M] [Module R M]
    [Module k M] (d : Derivation R k M) {x : k} (hx : x ∈ (frobenius k p).fieldRange) :
    d x = 0 := by
  have : CharP k p := (expChar_prime_iff k Fact.out).mp ‹_›
  obtain ⟨a, rfl⟩ := hx
  rw [frobenius_def, d.map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero k p)]

/-- For any family `b : ι → k` and any `R`-derivation `d : Derivation R k M` into a `k`-module,
every element of the intermediate field `k ^ p(range b)` has derivative in the `k`-linear span of
`{d (b i)}`. -/
theorem map_mem_span_of_mem_adjoin {p : ℕ} [Fact p.Prime] {R k M : Type*} [CommRing R]
    [Field k] [ExpChar k p] [Algebra R k] [AddCommGroup M] [Module R M] [Module k M]
    {ι : Type*} (d : Derivation R k M) (b : ι → k) {x : k}
    (hx : x ∈ IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b)) :
    d x ∈ Submodule.span k (Set.range fun i ↦ d (b i)) :=
  d.map_mem_of_mem_adjoin _ (fun c ↦ d.map_eq_zero_of_mem_fieldRange_frobenius c.property)
    (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩) hx

/-- Two `R`-derivations out of `k` into a `k`-module that agree on a family generating `k` over
`k ^ p` are equal. -/
theorem ext_of_adjoin_fieldRange_frobenius_eq_top {p : ℕ} [Fact p.Prime] {R k M : Type*}
    [CommRing R] [Field k] [ExpChar k p] [Algebra R k] [AddCommGroup M] [Module R M]
    [Module k M] {ι : Type*} {b : ι → k}
    (hadj : IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) = ⊤)
    {d₁ d₂ : Derivation R k M} (h : ∀ i, d₁ (b i) = d₂ (b i)) : d₁ = d₂ :=
  ext_of_intermediateField_adjoin_eq_top hadj
    (fun e ↦ (d₁.map_eq_zero_of_mem_fieldRange_frobenius e.property).trans
      (d₂.map_eq_zero_of_mem_fieldRange_frobenius e.property).symm)
    (by rintro _ ⟨i, rfl⟩; exact h i)

end Derivation

namespace TauCeti

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M]

/-- If every element of `R` becomes a `p`-th power in `A`, of exponential characteristic `p`, then
every element of `frobeniusImage R A p` is a `p`-th power. -/
theorem exists_pow_eq_of_mem_frobeniusImage {p : ℕ} [ExpChar A p]
    (hR : ∀ r : R, ∃ a : A, a ^ p = algebraMap R A r) {c : A} (hc : c ∈ frobeniusImage R A p) :
    ∃ a : A, a ^ p = c := by
  induction hc using frobeniusImage_induction with
  | pow a => exact ⟨a, rfl⟩
  | algebraMap r => exact hR r
  | add x y _ _ hx hy =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro hx hy
    exact ⟨a + b, add_pow_expChar ..⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro hx hy
    exact ⟨a * b, mul_pow ..⟩

/-- An `R`-linear map out of `A` that commutes with multiplication by `p`-th powers commutes with
multiplication by every element of `frobeniusImage R A p`. -/
theorem map_mul_of_mem_frobeniusImage [IsScalarTower R A M] {p : ℕ} (φ : A →ₗ[R] M)
    (hpow : ∀ a f : A, φ (a ^ p * f) = a ^ p • φ f) {c : A} (hc : c ∈ frobeniusImage R A p)
    (f : A) : φ (c * f) = c • φ f := by
  rw [frobeniusImage_def] at hc
  refine φ.toAddMonoidHom.map_smul_of_adjoin_eq_top
    (Algebra.adjoin_range_subtype_mk_eq_top (R := R) fun a : A ↦ a ^ p) ?_ ?_ ⟨c, hc⟩ f
  · intro r x
    rw [algebraMap_smul, algebraMap_smul]
    exact φ.map_smul r x
  · rintro _ ⟨a, rfl⟩ x
    exact hpow a x

/-- If `p` vanishes in `A`, an `R`-derivation vanishes on the Frobenius image. -/
theorem apply_eq_zero_of_mem_frobeniusImage (p : ℕ) (hp : (p : A) = 0)
    (D : Derivation R A M) {a : A} (ha : a ∈ frobeniusImage R A p) : D a = 0 := by
  have h : Set.EqOn D (0 : Derivation R A M) (Set.range fun a : A => a ^ p) := by
    rintro _ ⟨x, rfl⟩
    exact D.map_pow_eq_zero_of_natCast_eq_zero hp x
  rw [frobeniusImage_def] at ha
  simpa using D.eqOn_adjoin h ha

end TauCeti
