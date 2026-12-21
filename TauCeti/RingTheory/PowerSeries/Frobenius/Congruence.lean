/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm

import Mathlib.Algebra.CharP.Quotient
import Mathlib.RingTheory.NormTrace
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Frobenius.Trace

/-!
# Congruences for Coleman's norm

Write `Y = 1 + X`, let `φ` substitute `Y ^ p - 1` for `X`, and let `N` be Coleman's norm on
`R⟦X⟧`, the determinant norm of `R⟦X⟧` as an algebra over itself through `φ`
(`PowerSeries.frobeniusAlgebra`). Most results assume that `R` is `p`-adically complete and that
`p` is a nonzerodivisor of `R`, as for `ℤ_[p]` or the integers of a finite unramified extension of
`ℚ_[p]`, so that `PowerSeries.frobeniusBasis` is available.
This file proves the `p`-adic congruences behind Coleman's norm-limit construction: the iterates
`N^[k] u` of a unit `u` converge coefficientwise, since consecutive iterates become congruent
modulo ever higher powers of `p`.

* Divisibility by powers of `p` is reflected by `φ`: `p ^ k ∣ φ f` if and only if `p ^ k ∣ f`.
* `N` preserves congruences modulo `p ^ k`, although it is not additive.
* If the Frobenius of `R ⧸ p` is the identity, that is `p ∣ r ^ p - r` for all `r : R`, then
  `p ∣ g ^ p - φ g` for every series `g`, and `N f ≡ f` modulo `p`. This hypothesis holds for
  `ℤ_[p]` by Fermat's little theorem (`PadicInt.dvd_pow_sub_self`). It fails for the integers of
  a nontrivial finite unramified extension of `ℚ_[p]`, and so does the conclusion: a Teichmüller
  constant `c` with `c ^ p ≠ c` has `N (C c) = C (c ^ p)`, which is not congruent to `C c`.
* If `p ^ k ∣ f - 1` with `k ≥ 1`, then `p ^ (k + 1) ∣ N f - 1`, and so
  `p ^ (k + r) ∣ N^[r] f - 1`. The proof expands the determinant to first order,
  `N (1 + p ^ k g) ≡ 1 + p ^ k τ g` modulo `p ^ (2 k)`, and uses that the trace `τ g` is divisible
  by `p`.
* For a unit `u` and `k₁ ≤ k₂`, `p ^ (k₁ + 1) ∣ N^[k₂] u - N^[k₁] u`.

## Main results

* `PowerSeries.natCast_pow_dvd_frobeniusSubst_iff`: `p ^ k ∣ φ f ↔ p ^ k ∣ f`.
* `PowerSeries.natCast_pow_dvd_norm_frobeniusAlgebra_sub`: `p ^ k ∣ f - g` implies
  `p ^ k ∣ N f - N g`.
* `PowerSeries.natCast_dvd_pow_sub_frobeniusSubst`: `p ∣ g ^ p - φ g` when the Frobenius of
  `R ⧸ p` is the identity.
* `PowerSeries.natCast_dvd_norm_frobeniusAlgebra_sub_self`: `p ∣ N f - f`, under the same
  hypothesis.
* `PowerSeries.natCast_pow_succ_dvd_norm_frobeniusAlgebra_sub_one`: `p ^ k ∣ f - 1` with `k ≠ 0`
  implies `p ^ (k + 1) ∣ N f - 1`.
* `PowerSeries.natCast_pow_add_dvd_iterate_norm_frobeniusAlgebra_sub_one`: `p ^ k ∣ f - 1` with
  `k ≠ 0` implies `p ^ (k + r) ∣ N^[r] f - 1`.
* `PowerSeries.natCast_pow_succ_dvd_iterate_norm_frobeniusAlgebra_sub`: for a unit `u` and
  `k₁ ≤ k₂`, `p ^ (k₁ + 1) ∣ N^[k₂] u - N^[k₁] u`.

## References

* R. F. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116, §2.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Lemma 10.11.
* J. Coates and R. Sujatha, *Cyclotomic Fields and Zeta Values*, Lemma 2.3.2 and
  Corollary 2.3.3.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ)

-- Keep the Frobenius algebra explicit throughout, since the ordinary self-algebra has rank one.
local notation "N" => @Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)

/-! ### Reflection of divisibility through the Frobenius substitution -/

/-- **Reflection of divisibility through `φ`.** If `p` is a nonzerodivisor of `R`, then `p ^ k`
divides `φ f` if and only if it divides `f`. -/
theorem natCast_pow_dvd_frobeniusSubst_iff [Fact p.Prime] (hp : IsSMulRegular R (p : R))
    {k : ℕ} {f : R⟦X⟧} :
    (p : R⟦X⟧) ^ k ∣ frobeniusSubst R p f ↔ (p : R⟦X⟧) ^ k ∣ f := by
  classical
  -- `φ f` is the Frobenius assembly of the coordinates `(f, 0, …, 0)`.
  let i₀ : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩
  have h : frobeniusSubst R p f = frobeniusAssembly R p (Pi.single i₀ f) := by
    rw [frobeniusAssembly_single]
    simp [i₀]
  rw [h, natCast_pow_dvd_frobeniusAssembly_iff p hp]
  refine ⟨fun h ↦ by simpa using h i₀, fun h i ↦ ?_⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · simpa using h
  · simp [hi]

/-! ### Congruences preserved by the norm -/

/-- **The norm preserves congruences.** If `p ^ k` divides `f - g`, then `p ^ k` divides
`N f - N g`, although `N` is not additive. -/
theorem natCast_pow_dvd_norm_frobeniusAlgebra_sub {k : ℕ} {f g : R⟦X⟧}
    (h : (p : R⟦X⟧) ^ k ∣ f - g) : (p : R⟦X⟧) ^ k ∣ N f - N g :=
  let := frobeniusAlgebra R p
  Ideal.mem_span_singleton.mp (Algebra.norm_sub_norm_mem_of_sub_mem_map
    (by simpa [Ideal.map_span, Ideal.mem_span_singleton] using h))

section Basis

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R))

include hp

/-- **Improvement of congruences at `1`.** If `p ^ k` divides `f - 1` for some `k ≠ 0`, then
`p ^ (k + 1)` divides `N f - 1`. -/
theorem natCast_pow_succ_dvd_norm_frobeniusAlgebra_sub_one {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧}
    (h : (p : R⟦X⟧) ^ k ∣ f - 1) : (p : R⟦X⟧) ^ (k + 1) ∣ N f - 1 := by
  let := frobeniusAlgebra R p
  let : Module R⟦X⟧ R⟦X⟧ := (frobeniusAlgebra R p).toModule
  have := Module.Free.of_basis (frobeniusBasis R p hp)
  have := Module.Finite.of_basis (frobeniusBasis R p hp)
  obtain ⟨g, hg⟩ := h
  -- To first order the norm of `1 + p ^ k • g` is `1 + p ^ k τ g`, and `p ∣ τ g`.
  obtain ⟨r, hr⟩ := Algebra.norm_one_add_smul ((p : R⟦X⟧) ^ k) g
  rw [frobeniusAlgebra_smul, map_pow, map_natCast, ← hg, add_sub_cancel] at hr
  rw [hr, trace_frobeniusAlgebra_eq_mul_repr_zero p hp, add_assoc, add_sub_cancel_left]
  refine dvd_add ?_ (dvd_mul_of_dvd_right ?_ _)
  · rw [mul_right_comm, ← pow_succ']
    exact dvd_mul_right _ _
  · rw [← pow_mul]
    exact pow_dvd_pow _ (by lia)

/-- **Iterated improvement of congruences at `1`.** If `p ^ k` divides `f - 1` for some `k ≠ 0`,
then `p ^ (k + r)` divides `N^[r] f - 1`. -/
theorem natCast_pow_add_dvd_iterate_norm_frobeniusAlgebra_sub_one {k : ℕ} (hk : k ≠ 0)
    {f : R⟦X⟧} (h : (p : R⟦X⟧) ^ k ∣ f - 1) (r : ℕ) :
    (p : R⟦X⟧) ^ (k + r) ∣ (⇑N)^[r] f - 1 := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact natCast_pow_succ_dvd_norm_frobeniusAlgebra_sub_one p hp (by lia) ih

/-! ### Congruences when the Frobenius of `R ⧸ p` is trivial -/

omit [IsAdicComplete (Ideal.span {(p : R)}) R] hp in
/-- **The Frobenius substitution modulo `p`.** If `p ∣ r ^ p - r` for every `r : R`, that is the
Frobenius of `R ⧸ p` is the identity, then `φ g` is congruent to `g ^ p` modulo `p`. -/
theorem natCast_dvd_pow_sub_frobeniusSubst (hF : ∀ r : R, (p : R) ∣ r ^ p - r) (g : R⟦X⟧) :
    (p : R⟦X⟧) ∣ g ^ p - frobeniusSubst R p g := by
  by_cases hu : IsUnit (p : R)
  · exact (map_natCast (C (R := R)) p ▸ hu.map C).dvd
  -- Modulo `p`, `φ` is the expansion by `p`, which is the `p`-th power map on series with
  -- coefficients fixed by Frobenius.
  have := CharP.quotient R p (mem_nonunits_iff.mpr hu)
  have hfrob : frobenius (R ⧸ Ideal.span {(p : R)}) p = RingHom.id _ := by
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def, RingHom.id_apply, ← map_pow,
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hF r
  rw [← map_natCast C, C_dvd_iff_map_mk_eq_zero, map_sub, map_pow, map_frobeniusSubst,
    frobeniusSubst_eq_expand p (CharP.cast_eq_zero _ p), ← map_frobenius_expand, hfrob, map_id,
    id_eq, sub_self]
  exact (Fact.out : p.Prime).ne_zero

/-- **Coleman's norm modulo `p`.** If `p ∣ r ^ p - r` for every `r : R`, as for `R = ℤ_[p]`,
then `p` divides `N f - f` for every series `f`. -/
theorem natCast_dvd_norm_frobeniusAlgebra_sub_self (hF : ∀ r : R, (p : R) ∣ r ^ p - r)
    (f : R⟦X⟧) : (p : R⟦X⟧) ∣ N f - f := by
  -- `N f ^ p = N (f ^ p) ≡ N (φ f) = f ^ p`, so `φ (N f) ≡ (N f) ^ p ≡ f ^ p ≡ φ f`.
  have hpow : (p : R⟦X⟧) ∣ N f ^ p - f ^ p := by
    have h := natCast_pow_dvd_norm_frobeniusAlgebra_sub p (k := 1)
      (by simpa using natCast_dvd_pow_sub_frobeniusSubst p hF f)
    rwa [pow_one, map_pow, norm_frobeniusAlgebra_frobeniusSubst p hp] at h
  have hφ : (p : R⟦X⟧) ∣ frobeniusSubst R p (N f - f) := by
    have h₁ := natCast_dvd_pow_sub_frobeniusSubst p hF (N f)
    have h₂ := natCast_dvd_pow_sub_frobeniusSubst p hF f
    rw [map_sub]
    convert dvd_add (dvd_sub hpow h₁) h₂ using 1
    ring
  simpa using (natCast_pow_dvd_frobeniusSubst_iff p hp (k := 1)).mp (by simpa using hφ)

/-- **Iterated norms are congruent modulo `p`.** If `p ∣ r ^ p - r` for every `r : R`, then `p`
divides `N^[d] f - f`. -/
theorem natCast_dvd_iterate_norm_frobeniusAlgebra_sub_self (hF : ∀ r : R, (p : R) ∣ r ^ p - r)
    (f : R⟦X⟧) (d : ℕ) : (p : R⟦X⟧) ∣ (⇑N)^[d] f - f := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ← sub_add_sub_cancel _ ((⇑N)^[d] f)]
    exact dvd_add (natCast_dvd_norm_frobeniusAlgebra_sub_self p hp hF _) ih

/-- **Coleman's norm iteration congruence.** If `p ∣ r ^ p - r` for every `r : R`, as for
`R = ℤ_[p]`, then for a unit `u` of `R⟦X⟧` and `k₁ ≤ k₂`, `p ^ (k₁ + 1)` divides
`N^[k₂] u - N^[k₁] u`. This is the estimate behind the coefficientwise convergence of the
iterated norms of `u`. -/
theorem natCast_pow_succ_dvd_iterate_norm_frobeniusAlgebra_sub
    (hF : ∀ r : R, (p : R) ∣ r ^ p - r) (u : R⟦X⟧ˣ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (p : R⟦X⟧) ^ (k₁ + 1) ∣ (⇑N)^[k₂] u - (⇑N)^[k₁] u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- The quotient `h = N^[d] u / u` is congruent to `1` modulo `p`, and
  -- `N^[k₁ + d] u = N^[k₁] h * N^[k₁] u`.
  set h := (⇑N)^[d] u * ↑u⁻¹ with hh
  have h₁ : (p : R⟦X⟧) ^ 1 ∣ h - 1 := by
    rw [pow_one, hh, ← u.mul_inv, ← sub_mul]
    exact dvd_mul_of_dvd_left (natCast_dvd_iterate_norm_frobeniusAlgebra_sub_self p hp hF _ d) _
  have hmul : (⇑N)^[k₁ + d] u = (⇑N)^[k₁] h * (⇑N)^[k₁] u := by
    rw [Function.iterate_add_apply, ← iterate_map_mul, hh, mul_assoc, u.inv_mul, mul_one]
  rw [hmul, ← sub_one_mul, add_comm k₁]
  exact dvd_mul_of_dvd_left
    (natCast_pow_add_dvd_iterate_norm_frobeniusAlgebra_sub_one p hp one_ne_zero h₁ k₁) _

end Basis

end PowerSeries
