/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.SignedControl.Reciprocal
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.QuotSMulTop.Free

/-!
# Quotients of the Iwasawa algebra by the signed control elements

Let `O` be a commutative ring, complete for an ideal containing the prime `p`, let `Λ = O⟦X⟧`
with `γ = 1 + X`, and write `ω⁺ = ω_n⁺(γ)` and `ω⁻ = ω_n⁻(γ)` for the signed control
polynomials evaluated at `γ`. Each `ω^±(1 + X)` is a distinguished polynomial, so `Λ ⧸ (ω^±)` is
free over `O` of rank `deg ω_n^±`. The two ranks add up to `p ^ n`.

Duality replaces the action of `γ` by that of `γ⁻¹`: the Pontryagin dual of the `ω`-torsion of a
discrete `Λ`-module is the quotient of its dual by `ι(ω)`, where `ι` is the involution of `Λ`
inverting `γ`. Since `ω_n⁺` is reciprocal and `ω_n⁻` anti-reciprocal, any ring endomorphism
`σ` of `Λ` with `σ(γ) = γ⁻¹` carries `ω^±` to a unit multiple of itself. Hence for a free
`Λ`-module `M` of rank `m`, the quotient `M ⧸ σ(ω^±) M` is free over `O` of rank `m · deg ω_n^±`,
with no inversion of `p` and over ramified coefficient rings as well.

In signed local control for supersingular CM elliptic curves along the anticyclotomic
`ℤ_p`-extension, this computes the coranks of the `ω^±`-torsion of the signed local conditions
whose duals are free of rank one over `Λ`.

## Main results

* `TauCeti.Iwasawa.free_quotient_signedControlPlus`,
  `TauCeti.Iwasawa.finrank_quotient_signedControlPlus`: `Λ ⧸ (ω⁺)` is free over `O` of rank
  `deg ω_n⁺`, and likewise for `ω⁻`.
* `TauCeti.Iwasawa.finrank_quotient_signedControlPlus_add_finrank_quotient_signedControlMinus`:
  the two ranks add up to `p ^ n`.
* `TauCeti.Iwasawa.span_map_signedControlPlus_comp_X_add_one`: a ring endomorphism of `Λ`
  inverting `γ` preserves the ideal `(ω⁺)`, and likewise `(ω⁻)`.
* `TauCeti.Iwasawa.free_quotSMulTop_map_signedControlPlus`,
  `TauCeti.Iwasawa.finrank_quotSMulTop_map_signedControlPlus`: for such an endomorphism `σ` and a
  free `Λ`-module `M`, `M ⧸ σ(ω⁺) M` is free over `O` of rank `finrank Λ M · deg ω_n⁺`, and
  likewise for `ω⁻`.

## References

* A. Agboola and B. Howard, *Anticyclotomic Iwasawa theory of CM elliptic curves II*, Math. Res.
  Lett. 12 (2005), 611–621, §5, Lemma 5.1 and its proof, p. 618.
* A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, §6.0.2.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti.Iwasawa

variable {O : Type*} [CommRing O] {p : ℕ}

local notation "ω⁺[" A ", " q ", " m "]" =>
  (Polynomial.comp (signedControlPlus A q m) (X + 1) : PowerSeries A)
local notation "ω⁻[" A ", " q ", " m "]" =>
  (Polynomial.comp (signedControlMinus A q m) (X + 1) : PowerSeries A)

section Involution

/-- The image of `f(1 + X)` in `O⟦X⟧` is `f`, with coefficients mapped into `O⟦X⟧`, evaluated at
`γ = 1 + X`. -/
private theorem coe_comp_X_add_one_eq_eval_map (f : O[X]) :
    ((f.comp (X + 1) : O[X]) : O⟦X⟧) = (f.map PowerSeries.C).eval (1 + PowerSeries.X) := by
  rw [eval_map, ← coeToPowerSeries.ringHom_apply, comp, hom_eval₂]
  congr 1
  · ext; simp
  · simp [add_comm]

/-- The image of `ω_n⁺(1 + X)` in `O⟦X⟧` is the plus control polynomial over `O⟦X⟧` evaluated at
`γ = 1 + X`. -/
theorem coe_signedControlPlus_comp_X_add_one (n : ℕ) :
    ω⁺[O, p, n] = (signedControlPlus O⟦X⟧ p n).eval (1 + PowerSeries.X) := by
  rw [coe_comp_X_add_one_eq_eval_map, map_signedControlPlus]

/-- The image of `ω_n⁻(1 + X)` in `O⟦X⟧` is the minus control polynomial over `O⟦X⟧` evaluated at
`γ = 1 + X`. -/
theorem coe_signedControlMinus_comp_X_add_one (n : ℕ) :
    ω⁻[O, p, n] = (signedControlMinus O⟦X⟧ p n).eval (1 + PowerSeries.X) := by
  rw [coe_comp_X_add_one_eq_eval_map, map_signedControlMinus]

variable (hp : p ≠ 1) {σ : O⟦X⟧ →+* O⟦X⟧} (hσ : σ (1 + PowerSeries.X) * (1 + PowerSeries.X) = 1)
include hp hσ

/-- A ring endomorphism of `O⟦X⟧` sending `γ = 1 + X` to `γ⁻¹` carries `ω_n⁺(γ)` to a unit
multiple of itself, so it preserves the principal ideal `(ω_n⁺(γ))`. -/
theorem span_map_signedControlPlus_comp_X_add_one (n : ℕ) :
    Ideal.span {σ ω⁺[O, p, n]} = Ideal.span {ω⁺[O, p, n]} := by
  let γ : O⟦X⟧ˣ := ⟨1 + PowerSeries.X, σ (1 + PowerSeries.X), by rw [mul_comm, hσ], hσ⟩
  have h := map_span_eval_signedControlPlus hp γ σ rfl n
  rw [Ideal.map_span, Set.image_singleton] at h
  rwa [coe_signedControlPlus_comp_X_add_one]

/-- A ring endomorphism of `O⟦X⟧` sending `γ = 1 + X` to `γ⁻¹` carries `ω_n⁻(γ)` to a unit
multiple of itself, so it preserves the principal ideal `(ω_n⁻(γ))`. -/
theorem span_map_signedControlMinus_comp_X_add_one (n : ℕ) :
    Ideal.span {σ ω⁻[O, p, n]} = Ideal.span {ω⁻[O, p, n]} := by
  let γ : O⟦X⟧ˣ := ⟨1 + PowerSeries.X, σ (1 + PowerSeries.X), by rw [mul_comm, hσ], hσ⟩
  have h := map_span_eval_signedControlMinus hp γ σ rfl n
  rw [Ideal.map_span, Set.image_singleton] at h
  rwa [coe_signedControlMinus_comp_X_add_one]

end Involution

section Quotient

variable [Fact p.Prime] {I : Ideal O} [IsAdicComplete I O] (hp : (p : O) ∈ I)
include hp

/-- `O⟦X⟧ ⧸ (ω_n⁺(1 + X))` is a free `O`-module. -/
theorem free_quotient_signedControlPlus (n : ℕ) :
    Module.Free O (O⟦X⟧ ⧸ Ideal.span {ω⁺[O, p, n]}) :=
  (isDistinguishedAt_signedControlPlus_comp_X_add_one p hp n).isWeierstrassFactorizationAt
    |>.free_quotient

/-- `O⟦X⟧ ⧸ (ω_n⁻(1 + X))` is a free `O`-module. -/
theorem free_quotient_signedControlMinus (n : ℕ) :
    Module.Free O (O⟦X⟧ ⧸ Ideal.span {ω⁻[O, p, n]}) :=
  (isDistinguishedAt_signedControlMinus_comp_X_add_one p hp n).isWeierstrassFactorizationAt
    |>.free_quotient

variable [Nontrivial O]

/-- `O⟦X⟧ ⧸ (ω_n⁺(1 + X))` has rank `deg ω_n⁺` over `O`. -/
theorem finrank_quotient_signedControlPlus (n : ℕ) :
    Module.finrank O (O⟦X⟧ ⧸ Ideal.span {ω⁺[O, p, n]}) = (signedControlPlus O p n).natDegree := by
  rw [(isDistinguishedAt_signedControlPlus_comp_X_add_one p hp n).isWeierstrassFactorizationAt
    |>.finrank_quotient, ← C_1, ← taylor_apply, natDegree_taylor]

/-- `O⟦X⟧ ⧸ (ω_n⁻(1 + X))` has rank `deg ω_n⁻` over `O`. -/
theorem finrank_quotient_signedControlMinus (n : ℕ) :
    Module.finrank O (O⟦X⟧ ⧸ Ideal.span {ω⁻[O, p, n]}) =
      (signedControlMinus O p n).natDegree := by
  rw [(isDistinguishedAt_signedControlMinus_comp_X_add_one p hp n).isWeierstrassFactorizationAt
    |>.finrank_quotient, ← C_1, ← taylor_apply, natDegree_taylor]

/-- The ranks of `O⟦X⟧ ⧸ (ω_n⁺(1 + X))` and `O⟦X⟧ ⧸ (ω_n⁻(1 + X))` over `O` add up to `p ^ n`,
the rank of `O⟦X⟧ ⧸ ((1 + X) ^ p ^ n - 1)`. -/
theorem finrank_quotient_signedControlPlus_add_finrank_quotient_signedControlMinus (n : ℕ) :
    Module.finrank O (O⟦X⟧ ⧸ Ideal.span {ω⁺[O, p, n]}) +
      Module.finrank O (O⟦X⟧ ⧸ Ideal.span {ω⁻[O, p, n]}) = p ^ n := by
  rw [finrank_quotient_signedControlPlus hp, finrank_quotient_signedControlMinus hp,
    natDegree_signedControlPlus_add_natDegree_signedControlMinus]

end Quotient

section Module

variable [Fact p.Prime] {I : Ideal O} [IsAdicComplete I O] (hp : (p : O) ∈ I)
  {σ : O⟦X⟧ →+* O⟦X⟧} (hσ : σ (1 + PowerSeries.X) * (1 + PowerSeries.X) = 1)
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M]
  [Module.Free O⟦X⟧ M]
include hp hσ

/-- For a ring endomorphism `σ` of `O⟦X⟧` inverting `γ = 1 + X` and a free `O⟦X⟧`-module `M`,
the quotient `M ⧸ σ(ω_n⁺(γ)) M` is a free `O`-module. -/
theorem free_quotSMulTop_map_signedControlPlus (n : ℕ) :
    Module.Free O (QuotSMulTop (σ ω⁺[O, p, n]) M) := by
  have := free_quotient_signedControlPlus hp n
  rw [← span_map_signedControlPlus_comp_X_add_one (Fact.out : p.Prime).ne_one hσ n] at this
  exact QuotSMulTop.free_of_free _

/-- For a ring endomorphism `σ` of `O⟦X⟧` inverting `γ = 1 + X` and a free `O⟦X⟧`-module `M`,
the quotient `M ⧸ σ(ω_n⁻(γ)) M` is a free `O`-module. -/
theorem free_quotSMulTop_map_signedControlMinus (n : ℕ) :
    Module.Free O (QuotSMulTop (σ ω⁻[O, p, n]) M) := by
  have := free_quotient_signedControlMinus hp n
  rw [← span_map_signedControlMinus_comp_X_add_one (Fact.out : p.Prime).ne_one hσ n] at this
  exact QuotSMulTop.free_of_free _

variable [Nontrivial O]

/-- For a ring endomorphism `σ` of `O⟦X⟧` inverting `γ = 1 + X` and a free `O⟦X⟧`-module `M`,
the quotient `M ⧸ σ(ω_n⁺(γ)) M` has rank `finrank O⟦X⟧ M · deg ω_n⁺`
over `O`. -/
theorem finrank_quotSMulTop_map_signedControlPlus (n : ℕ) :
    Module.finrank O (QuotSMulTop (σ ω⁺[O, p, n]) M) =
      Module.finrank O⟦X⟧ M * (signedControlPlus O p n).natDegree := by
  have := free_quotient_signedControlPlus hp n
  have hspan := span_map_signedControlPlus_comp_X_add_one (Fact.out : p.Prime).ne_one hσ n
  rw [← hspan] at this
  rw [QuotSMulTop.finrank_eq_mul, hspan, finrank_quotient_signedControlPlus hp]

/-- For a ring endomorphism `σ` of `O⟦X⟧` inverting `γ = 1 + X` and a free `O⟦X⟧`-module `M`,
the quotient `M ⧸ σ(ω_n⁻(γ)) M` has rank `finrank O⟦X⟧ M · deg ω_n⁻`
over `O`. -/
theorem finrank_quotSMulTop_map_signedControlMinus (n : ℕ) :
    Module.finrank O (QuotSMulTop (σ ω⁻[O, p, n]) M) =
      Module.finrank O⟦X⟧ M * (signedControlMinus O p n).natDegree := by
  have := free_quotient_signedControlMinus hp n
  have hspan := span_map_signedControlMinus_comp_X_add_one (Fact.out : p.Prime).ne_one hσ n
  rw [← hspan] at this
  rw [QuotSMulTop.finrank_eq_mul, hspan, finrank_quotient_signedControlMinus hp]

end Module

end TauCeti.Iwasawa
