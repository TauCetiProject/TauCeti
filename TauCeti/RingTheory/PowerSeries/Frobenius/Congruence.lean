/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
public import TauCeti.RingTheory.DeltaRing.Basic

import Mathlib.RingTheory.NormTrace
import TauCeti.RingTheory.DeltaRing.PowerSeries
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.PowerSeries.Frobenius.Trace
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Congruences for Coleman's norm

Write `Y = 1 + X`, let `φ` substitute `Y ^ p - 1` for `X`, and let `N` be Coleman's norm on
`R⟦X⟧`, the determinant norm of `R⟦X⟧` as an algebra over itself through `φ`
(`PowerSeries.frobeniusAlgebra`). Most results assume that `R` is `p`-adically complete and that
`p` is a nonzerodivisor of `R`, as for `ℤ_[p]` or the integers of a finite unramified extension of
`ℚ_[p]`, so that `PowerSeries.frobeniusBasis` is available.
For prime `p`, these congruences between iterates underlie the coefficientwise convergence
proved in `Frobenius/Limit.lean` (`PowerSeries.tendsto_iterate_correctedNorm`).

* `N` preserves congruences modulo `p ^ k`, although it is not additive.
* If the Frobenius of `R ⧸ p` is the identity, that is `p ∣ r ^ p - r` for all `r : R`, then
  `N f ≡ f` modulo `p`. The identity is then a coefficient Frobenius lift.
  This hypothesis holds for `ℤ_[p]` by Fermat's little theorem (`PadicInt.dvd_pow_sub_self`). It
  fails for the integers of a nontrivial finite unramified extension of `ℚ_[p]`, and so does the
  conclusion: a Teichmüller constant `c` with `c ^ p ≠ c` has `N (C c) = C (c ^ p)`, which is not
  congruent to `C c`.
* If `p ^ k ∣ f - 1` with `k ≥ 1`, then `p ^ (k + 1) ∣ N f - 1`, and so
  `p ^ (k + r) ∣ N^[r] f - 1`. The proof expands the determinant to first order,
  `N (1 + p ^ k g) ≡ 1 + p ^ k τ g` modulo `p ^ (2 k)`, and uses that the trace `τ g` is divisible
  by `p`.

## Main results

* `PowerSeries.natCast_pow_dvd_norm_frobeniusAlgebra_sub_norm`: `p ^ k ∣ f - g` implies
  `p ^ k ∣ N f - N g`.
* `PowerSeries.natCast_dvd_pow_sub_frobeniusSubst`: `p ∣ g ^ p - φ g` for trivial residue Frobenius.
* `PowerSeries.natCast_dvd_norm_frobeniusAlgebra_sub_self`: `p ∣ N f - f` when the Frobenius
  of `R ⧸ p` is the identity.
* `PowerSeries.natCast_pow_succ_dvd_norm_frobeniusAlgebra_sub_one`: `p ^ k ∣ f - 1` with `k ≠ 0`
  implies `p ^ (k + 1) ∣ N f - 1`.
* `PowerSeries.natCast_pow_add_dvd_iterate_norm_frobeniusAlgebra_sub_one`: `p ^ k ∣ f - 1` with
  `k ≠ 0` implies `p ^ (k + r) ∣ N^[r] f - 1`.
* `PowerSeries.natCast_pow_succ_dvd_iterate_norm_frobeniusAlgebra_sub_iterate`: for trivial residue
  Frobenius, a unit `u` and `k₁ ≤ k₂`, `p ^ (k₁ + 1) ∣ N^[k₂] u - N^[k₁] u`.

For injective residue Frobenius, the norm reduces to any coefficient Frobenius lift modulo p.
Correcting by an inverse automorphism improves positive precision on units. If it inverts
a Frobenius lift, iterates at `a ≥ b` agree modulo `p^(b+1)` and fixed units separate modulo p.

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

/-! ### Congruences preserved by the norm -/

/-- **The norm preserves congruences.** If `p ^ k` divides `f - g`, then `p ^ k` divides
`N f - N g`, although `N` is not additive. -/
theorem natCast_pow_dvd_norm_frobeniusAlgebra_sub_norm {k : ℕ} {f g : R⟦X⟧}
    (h : (p : R⟦X⟧) ^ k ∣ f - g) : (p : R⟦X⟧) ^ k ∣ N f - N g :=
  let := frobeniusAlgebra R p
  Ideal.mem_span_singleton.mp (Algebra.norm_sub_norm_mem_of_sub_mem_map
    (by simpa [Ideal.map_span, Ideal.mem_span_singleton] using h))

variable (σ : R ≃+* R) [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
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

/-! ### Congruences with a coefficient Frobenius lift -/

/-- A series congruent to a unit to positive precision gains a digit under the norm. -/
theorem natCast_pow_succ_dvd_norm_frobeniusAlgebra_sub_norm_coe_unit
    {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧}
    {u : R⟦X⟧ˣ} (h : (p : R⟦X⟧) ^ k ∣ f - ↑u) :
    (p : R⟦X⟧) ^ (k + 1) ∣ N f - N u := by
  have h' : (p : R⟦X⟧) ^ k ∣ f * ↑u⁻¹ - 1 := by
    simpa only [sub_mul, Units.mul_inv] using dvd_mul_of_dvd_left h (↑u⁻¹ : R⟦X⟧)
  have hd := natCast_pow_succ_dvd_norm_frobeniusAlgebra_sub_one p hp hk h'
  simpa only [sub_mul, one_mul, ← map_mul, mul_assoc, Units.inv_mul, mul_one] using
    dvd_mul_of_dvd_left hd (N u)

/-- When `σ` lifts injective Frobenius modulo `p`, the norm reduces to coefficient Frobenius. -/
theorem natCast_dvd_norm_frobeniusAlgebra_sub_map_of_injective_pow_of_isFrobeniusLift
    (hinj : Function.Injective fun x : R ⧸ Ideal.span {(p : R)} ↦ x ^ p)
    (σ : R →+* R) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ) (f : R⟦X⟧) :
    (p : R⟦X⟧) ∣ N f - map σ f := by
  by_cases hu : IsUnit (p : R)
  · rw [← map_natCast C]
    exact (hu.map C).dvd
  have := CharP.quotient R p hu
  have h := natCast_pow_dvd_norm_frobeniusAlgebra_sub_norm p (k := 1)
    (by simpa only [pow_one] using natCast_dvd_frobeniusSubst_map_sub_pow p σ hσ f)
  rw [pow_one, norm_frobeniusAlgebra_frobeniusSubst p hp, map_pow] at h
  rw [← map_natCast C, C_dvd_iff_map_mk_eq_zero, map_sub, sub_eq_zero] at h ⊢
  simp only [map_pow] at h
  apply expand_injective p (Fact.out : p.Prime).ne_zero
  apply map_injective (frobenius _ p) hinj
  rwa [map_frobenius_expand, map_frobenius_expand, eq_comm]

open Function

omit hp

variable (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)

include hp hσ in
/-- For a Frobenius lift, the corrected norm fixes units modulo p. -/
theorem natCast_dvd_correctedNorm_sub_self_of_isFrobeniusLift (u : R⟦X⟧ˣ) :
    (p : R⟦X⟧) ∣ ↑(correctedNorm p σ u) - (u : R⟦X⟧) := by
  have h := map_dvd (map σ.symm.toRingHom)
    (natCast_dvd_norm_frobeniusAlgebra_sub_map_of_injective_pow_of_isFrobeniusLift
      p hp hσ.pow_quotient_injective σ.toRingHom hσ u)
  simpa only [map_natCast, map_sub, coe_correctedNorm, RingEquiv.toRingHom_eq_coe,
    map_symm_map] using h

/-- Units agreeing modulo `p ^ k`, `k ≥ 1`, agree modulo `p ^ (k + n)` after `n` steps. -/
theorem natCast_pow_add_dvd_iterate_correctedNorm_sub_iterate
    (hp : IsSMulRegular R (p : R)) {u v : R⟦X⟧ˣ}
    {k : ℕ} (hk : k ≠ 0) (h : (p : R⟦X⟧) ^ k ∣ (u : R⟦X⟧) - v) (n : ℕ) :
    (p : R⟦X⟧) ^ (k + n) ∣
      ↑((correctedNorm p σ)^[n] u) - (↑((correctedNorm p σ)^[n] v) : R⟦X⟧) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hd := map_dvd (map σ.symm.toRingHom)
      (natCast_pow_succ_dvd_norm_frobeniusAlgebra_sub_norm_coe_unit p hp (by omega) ih)
    simpa only [map_pow, map_natCast, map_sub, iterate_succ_apply', Nat.add_succ,
      coe_correctedNorm] using hd

include hp hσ in
/-- Two corrected norm iterates agree to one more digit than the smaller index. -/
theorem natCast_pow_succ_dvd_iterate_correctedNorm_sub_iterate_of_isFrobeniusLift
    (u : R⟦X⟧ˣ) {a b : ℕ} (hab : b ≤ a) :
    (p : R⟦X⟧) ^ (b + 1) ∣
      ↑((correctedNorm p σ)^[a] u) - (↑((correctedNorm p σ)^[b] u) : R⟦X⟧) := by
  induction a, hab using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [← sub_add_sub_cancel _ (↑((correctedNorm p σ)^[a] u) : R⟦X⟧)]
    refine dvd_add ((pow_dvd_pow _ (Nat.succ_le_succ ha)).trans ?_) ih
    rw [iterate_succ_apply, ← Nat.one_add]
    exact natCast_pow_add_dvd_iterate_correctedNorm_sub_iterate p σ hp one_ne_zero
      (by rw [pow_one]; exact natCast_dvd_correctedNorm_sub_self_of_isFrobeniusLift p σ hp hσ u) a

/-- Reduction modulo p separates corrected norm fixed points. -/
theorem eq_of_correctedNorm_eq_self_of_dvd_sub (hp : IsSMulRegular R (p : R))
    {u v : R⟦X⟧ˣ}
    (hu : correctedNorm p σ u = u) (hv : correctedNorm p σ v = v)
    (h : (p : R⟦X⟧) ∣ (u : R⟦X⟧) - v) : u = v := by
  apply Units.ext
  refine eq_of_forall_C_pow_dvd_sub (p : R) fun n ↦ ?_
  simpa only [map_natCast, Nat.one_add, iterate_fixed hu, iterate_fixed hv] using
    natCast_pow_add_dvd_iterate_correctedNorm_sub_iterate p σ hp (u := u) (v := v) one_ne_zero
      (by rwa [pow_one]) n

/-- Among constants congruent to 1 modulo p, only 1 is fixed by the corrected norm. -/
theorem units_map_C_mem_correctedNormFixedUnits_iff_of_dvd_sub_one
    (hp : IsSMulRegular R (p : R)) (c : Rˣ) (hc : (p : R) ∣ (c : R) - 1) :
    Units.map (C : R →+* R⟦X⟧).toMonoidHom c ∈ correctedNormFixedUnits p σ ↔
      c = 1 := by
  rw [mem_correctedNormFixedUnits]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have e := eq_of_correctedNorm_eq_self_of_dvd_sub p σ hp h (map_one _)
    (by simpa using map_dvd (C : R →+* R⟦X⟧) hc)
  exact Units.ext (by simpa using congrArg (fun u : R⟦X⟧ˣ ↦ constantCoeff u.val) e)

/-! ### Congruences when the Frobenius of `R ⧸ p` is trivial -/

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- **The Frobenius substitution modulo `p`.** If `p ∣ r ^ p - r` for every `r : R`, that is the
Frobenius of `R ⧸ p` is the identity, then `φ g` is congruent to `g ^ p` modulo `p`. -/
theorem natCast_dvd_pow_sub_frobeniusSubst (hF : ∀ r : R, (p : R) ∣ r ^ p - r)
    (g : R⟦X⟧) : (p : R⟦X⟧) ∣ g ^ p - frobeniusSubst R p g := by
  rw [dvd_sub_comm]
  simpa only [map_id, id_eq] using
    natCast_dvd_frobeniusSubst_map_sub_pow p (RingHom.id R)
      (TauCeti.DeltaRing.isFrobeniusLift_id_iff.mpr hF) g

include hp

/-- **Coleman's norm modulo `p`.** If `p ∣ r ^ p - r` for every `r : R`, as for `R = ℤ_[p]`,
then `p` divides `N f - f` for every series `f`. -/
theorem natCast_dvd_norm_frobeniusAlgebra_sub_self (hF : ∀ r : R, (p : R) ∣ r ^ p - r)
    (f : R⟦X⟧) : (p : R⟦X⟧) ∣ N f - f := by
  have hid := TauCeti.DeltaRing.isFrobeniusLift_id_iff.mpr hF
  have hσ : TauCeti.DeltaRing.IsFrobeniusLift p (RingEquiv.refl R).toRingHom := by
    rwa [RingEquiv.toRingHom_refl']
  simpa only [map_id, id_eq] using
    natCast_dvd_norm_frobeniusAlgebra_sub_map_of_injective_pow_of_isFrobeniusLift
      p hp hσ.pow_quotient_injective
      (RingHom.id R) hid f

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
theorem natCast_pow_succ_dvd_iterate_norm_frobeniusAlgebra_sub_iterate
    (hF : ∀ r : R, (p : R) ∣ r ^ p - r) (u : R⟦X⟧ˣ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (p : R⟦X⟧) ^ (k₁ + 1) ∣ (⇑N)^[k₂] u - (⇑N)^[k₁] u := by
  simpa [coe_iterate_correctedNorm p _ hp] using
    natCast_pow_succ_dvd_iterate_correctedNorm_sub_iterate_of_isFrobeniusLift
      p (RingEquiv.refl R) hp
      (by rwa [RingEquiv.toRingHom_refl', TauCeti.DeltaRing.isFrobeniusLift_id_iff]) u hk

end PowerSeries
