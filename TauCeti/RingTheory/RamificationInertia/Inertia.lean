/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.IntegralDomain
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Data.Nat.GCD
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Inertia degree and residue cardinality without ambient module finiteness

Mathlib's `Ideal.cardQuot_pow_inertiaDeg` and `Ideal.absNorm_pow_inertiaDeg` relate the residue
cardinality and absolute ideal norm via the inertia degree `q.inertiaDeg R`, assuming
`[Module.Finite R S]` (and `[Infinite R] [Infinite S]` for `absNorm`). In settings such as
localizations, `S`-integers, or completions, `S` need not be finite as an `R`-module, while the
residue ring `S ⧸ q` is still finite.

This file provides the quotient-finite counterparts `Ideal.cardQuot_pow_inertiaDeg_of_finite` and
`Ideal.absNorm_pow_inertiaDeg_of_finite` under `[Finite (S ⧸ q)]`. It also restates Mathlib's
`Ideal.cardQuot_pow_inertiaDeg` with `Nat.card` of the quotient rings, the form in which residue
cardinalities appear in arithmetic Frobenius conditions.

## Main results

* `Ideal.cardQuot_pow_inertiaDeg_of_finite`: `p.cardQuot ^ q.inertiaDeg R = q.cardQuot` when
  `S ⧸ q` is finite.
* `Ideal.natCard_quotient_eq_pow_inertiaDeg`: `Nat.card (S ⧸ q) = Nat.card (R ⧸ p) ^ q.inertiaDeg R`
  for maximal `q` over maximal `p` with `S` finite over `R`.
* `Ideal.nonempty_quotient_linearEquiv_pi_inertiaDeg`: `S ⧸ q ≃ (R ⧸ p) ^ q.inertiaDeg R` as
  `R`-modules, for maximal `q` over `p` with `S ⧸ q` finite over `R`.
* `Ideal.absNorm_pow_inertiaDeg_of_finite`: `p.absNorm ^ q.inertiaDeg R = q.absNorm` for nonzero
  ideals `p` and `q` when `S ⧸ q` is finite.
* `Ideal.inertiaDeg_eq_finrank_zmod`: for a maximal ideal `P` whose residue field is a
  `ZMod p`-algebra, `P.inertiaDeg ℤ = Module.finrank (ZMod p) (R ⧸ P)`.
* `IsDedekindDomain.HeightOneSpectrum.coprime_absNorm_pow_sub_one`: for a height-one prime `𝔭`
  over `p` and `h ≠ 0`, `N(𝔭) ^ h - 1` is prime to `p`.
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) (q : Ideal S)

/-- **Quotient-cardinality formula for the inertia degree** assuming only that `S ⧸ q` is finite,
without assuming `[Module.Finite R S]`. -/
theorem cardQuot_pow_inertiaDeg_of_finite [q.IsPrime] [q.LiesOver p] [Finite (S ⧸ q)] :
    p.cardQuot ^ q.inertiaDeg R = q.cardQuot := by
  have _ : p.IsPrime := isPrime_of_liesOver q p
  have _ : Finite (R ⧸ p) := finite_quotient_of_liesOver p q
  have _ : q.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (S ⧸ q))
  have _ : p.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (R ⧸ p))
  let _ : Field (R ⧸ p) := Quotient.field p
  have _ : Module.Finite (R ⧸ p) (S ⧸ q) := Module.Finite.of_finite
  rw [inertiaDeg_eq_of_isMaximal p q]
  exact Module.natCard_eq_pow_finrank.symm

/-- **Residue cardinality via the inertia degree.** For a maximal ideal `q` of `S` over a maximal
ideal `p` of `R`, with `S` finite over `R`, the residue ring `S ⧸ q` has `Nat.card (R ⧸ p)` to the
power `q.inertiaDeg R` elements. This is Mathlib's `Ideal.cardQuot_pow_inertiaDeg` stated with
`Nat.card` of the quotients rather than `Submodule.cardQuot`. -/
theorem natCard_quotient_eq_pow_inertiaDeg [Module.Finite R S] [p.IsMaximal] [q.IsMaximal]
    [q.LiesOver p] : Nat.card (S ⧸ q) = Nat.card (R ⧸ p) ^ q.inertiaDeg R := by
  rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, cardQuot_pow_inertiaDeg p q]

/-- For a maximal ideal `q` of `S` over an ideal `p` of `R`, with `S ⧸ q` finite over `R`, the
residue ring `S ⧸ q` is, as an `R`-module, a product of `q.inertiaDeg R` copies of `R ⧸ p`. -/
theorem nonempty_quotient_linearEquiv_pi_inertiaDeg [Module.Finite R (S ⧸ q)] [q.IsMaximal]
    [q.LiesOver p] :
    Nonempty ((S ⧸ q) ≃ₗ[R] (Fin (q.inertiaDeg R) → R ⧸ p)) := by
  have _ : Module.Finite (R ⧸ p) (S ⧸ q) := .of_restrictScalars_finite R _ _
  have _ : p.IsMaximal := Quotient.maximal_of_isField p <|
    isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective (R ⧸ p) (S ⧸ q))
      ((Quotient.maximal_ideal_iff_isField_quotient q).mp inferInstance)
  let _ : Field (R ⧸ p) := Quotient.field p
  exact ⟨(Module.finBasisOfFinrankEq _ _
    (inertiaDeg_eq_of_isMaximal p q).symm).equivFun.restrictScalars R⟩

/-- **Absolute-norm formula for the inertia degree** for nonzero ideals `p` and `q` assuming only
that `S ⧸ q` is finite, without assuming `[Module.Finite R S]`, `[Infinite R]`, or `[Infinite S]`.
-/
theorem absNorm_pow_inertiaDeg_of_finite [IsDedekindDomain R] [IsDedekindDomain S]
    [q.IsPrime] [q.LiesOver p] [Finite (S ⧸ q)] (hp : p ≠ ⊥) (hq : q ≠ ⊥) :
    p.absNorm ^ q.inertiaDeg R = q.absNorm := by
  rw [absNorm_of_ne_bot hp, absNorm_of_ne_bot hq, cardQuot_pow_inertiaDeg_of_finite p q]

section ZMod

variable {R : Type*} [CommRing R] {P : Ideal R} [hPmax : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]

/-- For a maximal ideal `P` whose residue field `R ⧸ P` is a `ZMod p`-algebra for a rational prime
`p` (so `p ∈ P`), `P.inertiaDeg ℤ` equals the `ZMod p`-dimension of `R ⧸ P`. -/
theorem inertiaDeg_eq_finrank_zmod [Algebra (ZMod p) (R ⧸ P)] :
    P.inertiaDeg ℤ = Module.finrank (ZMod p) (R ⧸ P) := by
  have hP : (p : R) ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 <| by
    rw [map_natCast, ← map_natCast (algebraMap (ZMod p) (R ⧸ P)), ZMod.natCast_self, map_zero]
  have _ : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hPmax.ne_top (Nat.prime_iff_prime_int.1 hp.out)).2 (by simpa using hP)
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) P]
  exact Algebra.finrank_eq_of_equiv_equiv (Int.quotientSpanNatEquivZMod p)
    (RingEquiv.refl (R ⧸ P)) (Ideal.Quotient.ringHom_ext (RingHom.ext_int _ _))

end ZMod

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

/-- For a height-one prime `𝔭` over `p` and `h ≠ 0`, the number `N(𝔭) ^ h - 1` is prime to `p`:
`N(𝔭) ^ h` is a positive power of `p`. -/
theorem coprime_absNorm_pow_sub_one {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
    [Module.Finite ℤ R] (𝔭 : HeightOneSpectrum R) {p : ℕ}
    [𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {h : ℕ} (hh : h ≠ 0) :
    (Ideal.absNorm 𝔭.asIdeal ^ h - 1).Coprime p := by
  have := 𝔭.isMaximal
  have hp : p.Prime := Ideal.prime_of_isMaximal_of_liesOver 𝔭.asIdeal
  have hf : 𝔭.asIdeal.inertiaDeg ℤ ≠ 0 := (Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ).ne'
  rw [← Ideal.pow_inertiaDeg p 𝔭.asIdeal, ← pow_mul]
  exact (Nat.coprime_pow_sub_one hp.ne_zero (Nat.mul_ne_zero hf hh)).symm

end IsDedekindDomain.HeightOneSpectrum
