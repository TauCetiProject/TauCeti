/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import TauCeti.RingTheory.Ideal.FiniteQuotient
import Mathlib.Data.ZMod.QuotientRing

/-!
# Residue-field Frobenius order and inertia degree

Let `p` be a rational prime and `P` a maximal ideal of a commutative ring `R` containing `p`.
When `R` is generated as a `ℤ`-algebra by `s` and `CharP (R ⧸ P) p`, the `n`-th iterate of
Frobenius fixes `R ⧸ P` iff it fixes `s` (`Ideal.forall_mk_pow_eq_iff_of_adjoin_eq_top`,
`Ideal.forall_pow_sub_mem_iff_of_adjoin_eq_top`). For any maximal `P` containing `p`, the
inertia degree `P.inertiaDeg ℤ` equals `Module.finrank (ZMod p) (R ⧸ P)`
(`Ideal.inertiaDeg_eq_finrank_zmod`); when `R ⧸ P` is finite, combining this with
`Ideal.finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq` (from `FiniteField.orderOf_frobeniusAlgHom`)
characterizes `P.inertiaDeg ℤ ∣ n` via Frobenius congruences on `R` or on `ℤ`-algebra generators.
For an infinite Dedekind domain `R` finite over `ℤ` (e.g. `𝓞 K`), this yields the degree-one norm
criterion `P.absNorm = p ↔ ∀ x, x ^ p - x ∈ P`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean`:
`New.FinPlace.inertiaDeg_dvd_iff_forall_pow_eq` and `New.QuadField.q_eq_iff_chiK_ne_neg_one`.
-/

public section

namespace Ideal

section QuotientFrobenius

variable {R : Type*} [CommRing R] {P : Ideal R} {p : ℕ} [hp : Fact p.Prime]

/-- When `R` is generated as a `ℤ`-algebra by `s` and `R ⧸ P` has prime characteristic `p`, the
`n`-th iterate of Frobenius fixes all of `R ⧸ P` iff it fixes every generator in `s`. -/
theorem forall_mk_pow_eq_iff_of_adjoin_eq_top [CharP (R ⧸ P) p] {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) (n : ℕ) :
    (∀ x : R, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x) ↔
      ∀ x ∈ s, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
  refine ⟨fun h x _ ↦ h x, fun h ↦ ?_⟩
  have heq : ((iterateFrobenius (R ⧸ P) p n).comp (Ideal.Quotient.mk P)).toIntAlgHom =
      (Ideal.Quotient.mk P).toIntAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs fun x hx ↦ by
      simpa [iterateFrobenius_def] using h x hx
  intro x
  simpa [iterateFrobenius_def] using AlgHom.congr_fun heq x

/-- Ideal-membership form of `Ideal.forall_mk_pow_eq_iff_of_adjoin_eq_top`: when
`Algebra.adjoin ℤ s = ⊤` and `CharP (R ⧸ P) p`, `x ^ p ^ n - x ∈ P` for all `x : R` iff for all
`x ∈ s`. -/
theorem forall_pow_sub_mem_iff_of_adjoin_eq_top [CharP (R ⧸ P) p] {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) (n : ℕ) :
    (∀ x : R, x ^ p ^ n - x ∈ P) ↔ ∀ x ∈ s, x ^ p ^ n - x ∈ P := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] using
    forall_mk_pow_eq_iff_of_adjoin_eq_top (P := P) (p := p) hs n

end QuotientFrobenius

section InertiaDeg

variable {R : Type*} [CommRing R] {P : Ideal R} [hPmax : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]

/-- For a maximal ideal `P` containing a rational prime `p`, `P.inertiaDeg ℤ` equals the
`ZMod p`-dimension of `R ⧸ P`. -/
theorem inertiaDeg_eq_finrank_zmod [Algebra (ZMod p) (R ⧸ P)] (hP : (p : R) ∈ P) :
    P.inertiaDeg ℤ = Module.finrank (ZMod p) (R ⧸ P) := by
  have _ : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hPmax.ne_top (Nat.prime_iff_prime_int.1 hp.out)).2 (by simpa using hP)
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) P]
  exact Algebra.finrank_eq_of_equiv_equiv (Int.quotientSpanNatEquivZMod p)
    (RingEquiv.refl (R ⧸ P)) (Ideal.Quotient.ringHom_ext (RingHom.ext_int _ _))

/-- **Frobenius-order criterion for inertia degree.** For a maximal ideal `P` containing a rational
prime `p` with finite residue field `R ⧸ P`, `P.inertiaDeg ℤ` divides `n` iff `x ^ p ^ n = x` in
`R ⧸ P` for every `x : R`. -/
theorem inertiaDeg_dvd_iff_forall_mk_pow_eq [Finite (R ⧸ P)] (hP : (p : R) ∈ P) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x : R, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
  have _ : CharP (R ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hP)
  let _ : Algebra (ZMod p) (R ⧸ P) := ZMod.algebra (R ⧸ P) p
  rw [inertiaDeg_eq_finrank_zmod hP]
  exact finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq (P := P) (p := p) n

/-- Ideal-membership form of `Ideal.inertiaDeg_dvd_iff_forall_mk_pow_eq`. -/
theorem inertiaDeg_dvd_iff_forall_pow_sub_mem [Finite (R ⧸ P)] (hP : (p : R) ∈ P) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x : R, x ^ p ^ n - x ∈ P := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] using
    inertiaDeg_dvd_iff_forall_mk_pow_eq hP n

/-- Generator form of `Ideal.inertiaDeg_dvd_iff_forall_pow_sub_mem`: when `Algebra.adjoin ℤ s = ⊤`,
`P.inertiaDeg ℤ ∣ n` iff `x ^ p ^ n - x ∈ P` for every `x ∈ s`. -/
theorem inertiaDeg_dvd_iff_of_adjoin_eq_top [Finite (R ⧸ P)] (hP : (p : R) ∈ P) {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x ∈ s, x ^ p ^ n - x ∈ P := by
  have _ : CharP (R ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hP)
  rw [inertiaDeg_dvd_iff_forall_pow_sub_mem hP, forall_pow_sub_mem_iff_of_adjoin_eq_top hs]

end InertiaDeg

section AbsNorm

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R] [Module.Finite ℤ R]
  {P : Ideal R} [hPmax : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]

/-- **Degree-one norm criterion via Frobenius.** For a maximal ideal `P` containing a rational prime
`p` in an infinite Dedekind domain finite over `ℤ`, `P.absNorm = p` iff `x ^ p - x ∈ P` for every
`x : R`. -/
theorem absNorm_eq_prime_iff_forall_pow_sub_mem (hP : (p : R) ∈ P) :
    P.absNorm = p ↔ ∀ x : R, x ^ p - x ∈ P := by
  have _ : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hPmax.ne_top (Nat.prime_iff_prime_int.1 hp.out)).2 (by simpa using hP)
  have _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero <| by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.pow_inertiaDeg p P]
    exact pow_ne_zero _ hp.out.ne_zero
  have hpow : P.absNorm = p ↔ P.inertiaDeg ℤ = 1 := by
    rw [← Ideal.pow_inertiaDeg p P]
    exact ⟨fun h ↦ Nat.pow_right_injective hp.out.two_le (h.trans (pow_one p).symm),
      fun h ↦ by rw [h, pow_one]⟩
  rw [hpow, ← Nat.dvd_one, inertiaDeg_dvd_iff_forall_pow_sub_mem hP 1, pow_one]

/-- Generator form of `Ideal.absNorm_eq_prime_iff_forall_pow_sub_mem`: when
`Algebra.adjoin ℤ s = ⊤`, `P.absNorm = p` iff `x ^ p - x ∈ P` for every `x ∈ s`. -/
theorem absNorm_eq_prime_iff_of_adjoin_eq_top (hP : (p : R) ∈ P) {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) :
    P.absNorm = p ↔ ∀ x ∈ s, x ^ p - x ∈ P := by
  have _ : CharP (R ⧸ P) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hP)
  rw [absNorm_eq_prime_iff_forall_pow_sub_mem hP]
  simpa only [pow_one] using forall_pow_sub_mem_iff_of_adjoin_eq_top (P := P) (p := p) hs 1

end AbsNorm

end Ideal
