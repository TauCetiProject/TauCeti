/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.NumberTheory.RamificationInertia.Inertia

/-!
# Residue-field Frobenius order and inertia degree

Let `p` be a rational prime and `P` a maximal ideal of a commutative ring `R` whose residue field
`R ⧸ P` is a finite `ZMod p`-algebra. Since `x ↦ x ^ p` generates `Gal((R ⧸ P) / 𝔽_p)` with order
`[R ⧸ P : 𝔽_p]` (`FiniteField.orderOf_frobeniusAlgHom`), `Module.finrank (ZMod p) (R ⧸ P) ∣ n` iff
`x ^ p ^ n ≡ x (mod P)` for all `x : R` (`Ideal.finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq`,
`Ideal.finrank_zmod_quotient_dvd_iff_forall_pow_sub_mem`); when `Algebra.adjoin ℤ s = ⊤`, it
suffices to test `s` (`Ideal.forall_pow_sub_mem_iff_of_adjoin_eq_top`). For an infinite Dedekind
domain `R` finite over `ℤ` (e.g. `𝓞 K`) and maximal `P` containing `p`, this identifies
`P.inertiaDeg ℤ = Module.finrank (ZMod p) (R ⧸ P)` (`Ideal.inertiaDeg_eq_finrank_zmod`) and
characterizes `P.inertiaDeg ℤ ∣ n` and `P.absNorm = p` via Frobenius congruences.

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
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  have hx : x ∈ Algebra.adjoin ℤ s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap r =>
    simp only [eq_intCast, map_intCast]
    have hfrob : ∀ m : ℕ, (r : R ⧸ P) ^ p ^ m = r := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_mul, ih, ← frobenius_def, map_intCast]
    exact hfrob n
  | add a b _ _ ha hb => rw [map_add, add_pow_char_pow, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, mul_pow, ha, hb]

/-- Ideal-membership form of `Ideal.forall_mk_pow_eq_iff_of_adjoin_eq_top`: when
`Algebra.adjoin ℤ s = ⊤` and `CharP (R ⧸ P) p`, `x ^ p ^ n - x ∈ P` for all `x : R` iff for all
`x ∈ s`. -/
theorem forall_pow_sub_mem_iff_of_adjoin_eq_top [CharP (R ⧸ P) p] {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) (n : ℕ) :
    (∀ x : R, x ^ p ^ n - x ∈ P) ↔ ∀ x ∈ s, x ^ p ^ n - x ∈ P := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] using
    forall_mk_pow_eq_iff_of_adjoin_eq_top (P := P) (p := p) hs n

/-- **Frobenius-order criterion for residue-field degree.** For a maximal ideal `P` of `R` whose
residue field `R ⧸ P` is a finite `ZMod p`-algebra, `Module.finrank (ZMod p) (R ⧸ P)` divides `n`
iff `x ^ p ^ n = x` in `R ⧸ P` for every `x : R`. -/
theorem finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq [P.IsMaximal] [Finite (R ⧸ P)]
    [Algebra (ZMod p) (R ⧸ P)] (n : ℕ) :
    Module.finrank (ZMod p) (R ⧸ P) ∣ n ↔
      ∀ x : R, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
  let _ : Field (R ⧸ P) := Ideal.Quotient.field P
  have _ : CharP (R ⧸ P) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (R ⧸ P)).injective p
  calc
    Module.finrank (ZMod p) (R ⧸ P) ∣ n
      ↔ FiniteField.frobeniusAlgHom (ZMod p) (R ⧸ P) ^ n = 1 := by
        rw [← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]
    _ ↔ ∀ x : R, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
        simp [AlgHom.ext_iff, Ideal.Quotient.mk_surjective.forall,
          FiniteField.coe_frobeniusAlgHom]

/-- Ideal-membership form of `Ideal.finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq`. -/
theorem finrank_zmod_quotient_dvd_iff_forall_pow_sub_mem [P.IsMaximal] [Finite (R ⧸ P)]
    [Algebra (ZMod p) (R ⧸ P)] (n : ℕ) :
    Module.finrank (ZMod p) (R ⧸ P) ∣ n ↔ ∀ x : R, x ^ p ^ n - x ∈ P := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] using
    finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq (P := P) (p := p) n

end QuotientFrobenius

section InertiaDeg

variable {R : Type*} [CommRing R] {P : Ideal R} [hPmax : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]

private lemma liesOver_span_of_natCast_mem (hP : (p : R) ∈ P) :
    P.LiesOver (Ideal.span {(p : ℤ)}) :=
  (Ideal.liesOver_span_iff hPmax.ne_top (Nat.prime_iff_prime_int.1 hp.out)).2 (by simpa using hP)

private lemma charP_quotient_of_natCast_mem (hP : (p : R) ∈ P) : CharP (R ⧸ P) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hP)

variable [IsDedekindDomain R] [Infinite R] [Module.Finite ℤ R]

private lemma finite_quotient_of_natCast_mem (hP : (p : R) ∈ P) : Finite (R ⧸ P) := by
  have _ := liesOver_span_of_natCast_mem hP
  exact Nat.finite_of_card_ne_zero <| by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.pow_inertiaDeg p P]
    exact pow_ne_zero _ hp.out.ne_zero

/-- For a maximal ideal `P` containing a rational prime `p` in an infinite Dedekind domain finite
over `ℤ`, `P.inertiaDeg ℤ` equals the `ZMod p`-dimension of `R ⧸ P`. -/
theorem inertiaDeg_eq_finrank_zmod [Algebra (ZMod p) (R ⧸ P)] (hP : (p : R) ∈ P) :
    P.inertiaDeg ℤ = Module.finrank (ZMod p) (R ⧸ P) := by
  let _ : Field (R ⧸ P) := Ideal.Quotient.field P
  have _ := liesOver_span_of_natCast_mem hP
  have _ := finite_quotient_of_natCast_mem hP
  have h1 : P.absNorm = p ^ P.inertiaDeg ℤ := (Ideal.pow_inertiaDeg p P).symm
  have h2 : P.absNorm = p ^ Module.finrank (ZMod p) (R ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  exact Nat.pow_right_injective hp.out.two_le (h1.symm.trans h2)

/-- **Frobenius-order criterion for inertia degree.** For a maximal ideal `P` containing a rational
prime `p` in an infinite Dedekind domain finite over `ℤ`, `P.inertiaDeg ℤ` divides `n` iff
`x ^ p ^ n = x` in `R ⧸ P` for every `x : R`. -/
theorem inertiaDeg_dvd_iff_forall_mk_pow_eq (hP : (p : R) ∈ P) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x : R, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
  let _ : Field (R ⧸ P) := Ideal.Quotient.field P
  have _ := charP_quotient_of_natCast_mem hP
  let _ : Algebra (ZMod p) (R ⧸ P) := ZMod.algebra (R ⧸ P) p
  have _ := finite_quotient_of_natCast_mem hP
  rw [inertiaDeg_eq_finrank_zmod hP]
  exact finrank_zmod_quotient_dvd_iff_forall_mk_pow_eq (P := P) (p := p) n

/-- Ideal-membership form of `Ideal.inertiaDeg_dvd_iff_forall_mk_pow_eq`. -/
theorem inertiaDeg_dvd_iff_forall_pow_sub_mem (hP : (p : R) ∈ P) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x : R, x ^ p ^ n - x ∈ P := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] using
    inertiaDeg_dvd_iff_forall_mk_pow_eq hP n

/-- Generator form of `Ideal.inertiaDeg_dvd_iff_forall_pow_sub_mem`: when `Algebra.adjoin ℤ s = ⊤`,
`P.inertiaDeg ℤ ∣ n` iff `x ^ p ^ n - x ∈ P` for every `x ∈ s`. -/
theorem inertiaDeg_dvd_iff_of_adjoin_eq_top (hP : (p : R) ∈ P) {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) (n : ℕ) :
    P.inertiaDeg ℤ ∣ n ↔ ∀ x ∈ s, x ^ p ^ n - x ∈ P := by
  have _ := charP_quotient_of_natCast_mem hP
  rw [inertiaDeg_dvd_iff_forall_pow_sub_mem hP, forall_pow_sub_mem_iff_of_adjoin_eq_top hs]

/-- **Degree-one norm criterion via Frobenius.** For a maximal ideal `P` containing a rational prime
`p` in an infinite Dedekind domain finite over `ℤ`, `P.absNorm = p` iff `x ^ p - x ∈ P` for every
`x : R`. -/
theorem absNorm_eq_prime_iff_forall_pow_sub_mem (hP : (p : R) ∈ P) :
    P.absNorm = p ↔ ∀ x : R, x ^ p - x ∈ P := by
  have _ := liesOver_span_of_natCast_mem hP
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
  have _ := charP_quotient_of_natCast_mem hP
  rw [absNorm_eq_prime_iff_forall_pow_sub_mem hP]
  simpa only [pow_one] using forall_pow_sub_mem_iff_of_adjoin_eq_top (P := P) (p := p) hs 1

end InertiaDeg

end Ideal
