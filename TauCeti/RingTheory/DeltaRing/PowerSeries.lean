/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# Frobenius lifts on power series rings

Let `σ` be a Frobenius lift on a commutative ring `A`, that is `σ a ≡ a ^ p` modulo `p`. Then the
ring endomorphism of `A⟦X⟧` that applies `σ` to the coefficients and substitutes `X ^ p` for `X`,

```text
∑ aₙ Xⁿ ↦ ∑ σ(aₙ) X ^ (p n),
```

is again a Frobenius lift (`TauCeti.DeltaRing.IsFrobeniusLift.powerSeries`). For `A = W(k)` with
`k` perfect of characteristic `p` and `σ` the Witt-vector Frobenius, this is the Frobenius of the
Breuil–Kisin ring `𝔖 = W(k)⟦u⟧`, with `φ(u) = u ^ p`.

Modulo `p` the claim is the identity `(∑ bₙ Xⁿ) ^ p = ∑ bₙ ^ p X ^ (p n)` in characteristic `p`
(Mathlib's `PowerSeries.map_frobenius_expand`).

This Frobenius lift is not surjective: `X` is not in its image
(`TauCeti.DeltaRing.X_notMem_range_map_comp_expand`), so the Breuil–Kisin prism is not perfect.
-/

public section

open scoped PowerSeries

namespace TauCeti.DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A]

/-- If `σ` is a Frobenius lift on `A`, then `∑ aₙ Xⁿ ↦ ∑ σ(aₙ) X ^ (p n)` is a Frobenius lift on
`A⟦X⟧`. -/
theorem IsFrobeniusLift.powerSeries {σ : A →+* A} (hσ : IsFrobeniusLift p σ) :
    IsFrobeniusLift p
      ((PowerSeries.map σ).comp (PowerSeries.expand p hp.out.ne_zero : A⟦X⟧ →ₐ[A] A⟦X⟧)) := by
  set φ : A⟦X⟧ →+* A⟦X⟧ :=
    (PowerSeries.map σ).comp (PowerSeries.expand p hp.out.ne_zero : A⟦X⟧ →ₐ[A] A⟦X⟧)
  refine ⟨fun f ↦ ?_⟩
  by_cases hu : IsUnit (p : A)
  · exact (map_natCast (PowerSeries.C (R := A)) p ▸ hu.map PowerSeries.C).dvd
  have := CharP.quotient A p hu
  set q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hq : q.comp σ = (_root_.frobenius _ p).comp q :=
    RingHom.ext fun a ↦ by simpa [q, frobenius_def] using hσ.mk_eq a
  -- Modulo `p`, `φ f` is `(f mod p) ^ p` by Mathlib's `PowerSeries.map_frobenius_expand`.
  have hp₀ : p ≠ 0 := hp.out.ne_zero
  have hmap : PowerSeries.map q (φ f) = PowerSeries.map q f ^ p := calc
    PowerSeries.map q (φ f) = PowerSeries.map (_root_.frobenius _ p)
        (PowerSeries.map q (PowerSeries.expand p hp₀ f)) := by
      rw [← RingHom.comp_apply (PowerSeries.map (_root_.frobenius _ p)), ← PowerSeries.map_comp,
        ← hq, PowerSeries.map_comp]
      simp [φ]
    _ = PowerSeries.map q f ^ p := by
      rw [PowerSeries.map_expand, PowerSeries.map_frobenius_expand]
  have hcoeff (n : ℕ) : (p : A) ∣ PowerSeries.coeff n (φ f - f ^ p) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map,
      map_sub, map_pow, hmap, sub_self, map_zero]
  choose c hc using hcoeff
  refine ⟨PowerSeries.mk c, PowerSeries.ext fun n ↦ ?_⟩
  rw [hc, ← map_natCast (PowerSeries.C (R := A)), PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

omit hp in
/-- **`X` is not a Frobenius image**: for every ring endomorphism `σ` of a nontrivial ring `A`
and every `p ≠ 0, 1`, the coefficient of `X` in `σ(f(X ^ p))` vanishes, so `X` is not in the
image of `f ↦ σ(f(X ^ p))`. -/
theorem X_notMem_range_map_comp_expand [Nontrivial A] (σ : A →+* A) (hp₀ : p ≠ 0)
    (hp₁ : p ≠ 1) :
    PowerSeries.X ∉ Set.range
      ((PowerSeries.map σ).comp (PowerSeries.expand (R := A) p hp₀ : A⟦X⟧ →+* A⟦X⟧)) := by
  rintro ⟨f, hf⟩
  simpa [PowerSeries.coeff_expand_of_not_dvd _ _ _ (Nat.dvd_one.not.mpr hp₁)] using
    congrArg (PowerSeries.coeff 1) hf

end TauCeti.DeltaRing
