/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.AdicCompletion.Quotient
public import TauCeti.RingTheory.Perfectoid.Integral.Torsion.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Integral perfectoid rings are reduced, and their torsion-free quotients

Let `A` be an integral perfectoid ring (`TauCeti.Perfectoid.IsIntegralPerfectoid`), with tilt
`A♭ = PreTilt A p` and sharp map `x ↦ x♯ = x.untilt`. This file shows that `A` is reduced
(`TauCeti.Perfectoid.IsIntegralPerfectoid.isReduced`), with no torsion-freeness assumption, and
that removing the `ϖ`-torsion of `A`, for `ϖ ^ p ∣ p` with `A` complete for `ϖ`, gives again an
integral perfectoid ring (`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsionBy`)
(Česnavičius–Scholze, *Purity for flat cohomology*, §2.1.3).

Reducedness is what makes torsion in `A` well behaved. In a reduced ring an element killed by a
power of `ϖ` is killed by `ϖ`, so `A[ϖ^∞] = A[ϖ]`
(`Submodule.torsion'_powers_eq_torsionBy_of_isReduced`), and all roots of a compatible system of
`p`-power roots of `ϖ` have the same annihilator (`Submodule.torsionBy_eq_of_succ_pow_eq`).

The argument uses two facts about `A`: for `t♯` associated to a divisor `π` of `p`, the sharp map
is an isomorphism `A♭[t] ≅ A[π]` (`PreTilt.torsionByEquiv`); and relative Frobenius
`A ⧸ (π) → A ⧸ (π ^ p)` is injective when `π ^ p ∣ p` and `A` is `π`-adically complete
(`TauCeti.Perfectoid.IsIntegralPerfectoid.frobeniusModPow_injective`).

* **Torsion consists of `p`-th powers of torsion.** If `π y = 0`, write `y = σ♯` with `t σ = 0`.
  As `A♭` is perfect, `σ = τ ^ p` with `t τ = 0`, since `(t τ) ^ p = t ^ (p - 1) t σ = 0` and `A♭`
  is reduced. So `y = w ^ p` with `w = τ♯` killed by `π`.
* **`A ⧸ A[p]` has no nonzero element with vanishing `p`-th power.** Choose `π` with `π ^ p`
  associated to `p`, a sharp of a `p`-th root in `A♭`. If `p x ^ p = 0`, write `x ^ p = w ^ p`
  with `p w = 0`. As `p` kills `w`, `(x - w) ^ p = x ^ p - w ^ p = 0`, so `π ∣ x - w`; writing
  `x - w = π z` gives `p z ^ p = 0`. Iterating, `p x` is divisible by every power of `π`, hence
  `p x = 0`.
* **Reducedness.** If `x ^ p = 0`, then `p x = 0` by the previous step, so `x = σ♯` with
  `t σ = 0`, and `(σ ^ p)♯ = x ^ p = 0`. The sharp map is injective on `t`-torsion, so `σ ^ p = 0`,
  hence `σ = 0` and `x = 0`.
* **Removing `ϖ`-torsion.** The quotient `A ⧸ A[ϖ]` is `ϖ`-adically complete
  (`IsAdicComplete.quotient_torsionBy`), and the class of `ϖ` is a nonzerodivisor there since `A`
  is reduced (`Submodule.mk_mem_nonZeroDivisors_quotient_torsionBy`). Relative Frobenius of the
  quotient is surjective because that of `A` is. It is injective: if `y ^ p - ϖ ^ p c` is killed
  by `ϖ`, it is `w ^ p` with `ϖ w = 0`, so `ϖ ^ p ∣ (y - w) ^ p` and `ϖ ∣ y - w`. The relative
  Frobenius criterion (`TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow`)
  concludes.

## Main results

* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_pow_eq_of_mul_eq_zero`: if `t♯` is associated
  to a divisor `π` of `p`, every element killed by `π` is the `p`-th power of one killed by `π`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_pow_eq_of_mul_eq_zero_of_pow_dvd`: if `ϖ ^ p ∣ p`
  and `A` is `ϖ`-adically complete, every element killed by `ϖ` is the `p`-th power of one killed by
  `ϖ` and `p`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.isReduced`: an integral perfectoid ring is reduced.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.isDomain_of_preValuationRing`: a nonzero integral
  perfectoid ring with total divisibility is a domain.
* `TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsionBy`: if `ϖ ^ p ∣ p` and `A` is
  `ϖ`-adically complete, then `A ⧸ A[ϖ]` is integral perfectoid.
* `TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsion'_powers`: under the same hypotheses,
  the `ϖ`-torsion-free quotient `A ⧸ A[ϖ^∞]` is integral perfectoid. The class of `ϖ` is a
  nonzerodivisor there (`Submodule.mk_mem_nonZeroDivisors_quotient_torsion'_powers`), and
  `A[ϖ^∞] = A[ϖ]` because `A` is reduced
  (`Submodule.torsion'_powers_eq_torsionBy_of_isReduced` with
  `TauCeti.Perfectoid.IsIntegralPerfectoid.isReduced`).

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.1.3.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.10.
-/

public section

open Ideal

namespace TauCeti.Perfectoid

namespace IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]

/-- **Torsion consists of `p`-th powers of torsion.** In an integral perfectoid ring `A`, let
`t : A♭` have `t♯` associated to a divisor `π` of `p`. Every element of `A` killed by `π` is the
`p`-th power of an element killed by `π`. -/
theorem exists_pow_eq_of_mul_eq_zero [Fact ¬IsUnit (p : A)] {t : PreTilt A p} {π : A}
    (ht : Associated t.untilt π) (hπ : π ∣ (p : A)) {y : A} (hy : π * y = 0) :
    ∃ w : A, π * w = 0 ∧ w ^ p = y := by
  -- Write `y = σ♯` with `t σ = 0`, and take the `p`-th root `τ` of `σ` in the perfect ring `A♭`.
  obtain ⟨σ, hσ, rfl⟩ := PreTilt.exists_mul_eq_zero_untilt_eq_of_associated ht hπ hy
  set τ := (frobeniusEquiv (PreTilt A p) p).symm σ
  have hτ : t * τ = 0 := TauCeti.mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing (p := p)
    (by rw [frobeniusEquiv_symm_pow_p]; exact hσ)
  obtain ⟨u, rfl⟩ := ht
  refine ⟨τ.untilt, ?_, ?_⟩
  · rw [mul_right_comm, ← map_mul, hτ, PreTilt.untilt_zero, zero_mul]
  · rw [← map_pow, frobeniusEquiv_symm_pow_p]

/-- **`ϖ`-torsion consists of `p`-th powers of `p`-torsion.** In an integral perfectoid ring `A`
that is `ϖ`-adically complete with `ϖ ^ p ∣ p`, every element killed by `ϖ` is the `p`-th power of
an element killed by both `ϖ` and `p`. -/
theorem exists_pow_eq_of_mul_eq_zero_of_pow_dvd {ϖ : A} (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] {w : A} (hw : ϖ * w = 0) :
    ∃ v : A, ϖ * v = 0 ∧ (p : A) * v = 0 ∧ v ^ p = w := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨w, hw, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  obtain ⟨t, -, ht⟩ := exists_associated_untilt hϖ
  have hϖp : ϖ ∣ (p : A) := (dvd_pow_self ϖ hp.out.ne_zero).trans hϖ
  obtain ⟨v, hv, rfl⟩ := exists_pow_eq_of_mul_eq_zero ht.symm hϖp hw
  obtain ⟨d, hd⟩ := hϖp
  exact ⟨v, hv, by rw [hd, mul_right_comm, hv, zero_mul], rfl⟩

/-- **`A ⧸ A[p]` has no nonzero element with vanishing `p`-th power.** In an integral perfectoid
ring, if `p` kills `x ^ p`, then `p` kills `x`. -/
private theorem natCast_mul_eq_zero_of_natCast_mul_pow_eq_zero {x : A} (hx : (p : A) * x ^ p = 0) :
    (p : A) * x = 0 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  -- `π` is a sharp with `π ^ p` associated to `p`, and `t` is the `p`-th power with `t♯ = π ^ p`.
  obtain ⟨s, hπ, _⟩ := exists_associated_untilt_pow_natCast (p := p) (A := A)
  have ht : Associated (s ^ p).untilt (p : A) := by rwa [map_pow]
  set π := s.untilt
  -- One step: `y = π z + w` with `p z ^ p = 0` and `p w = 0`.
  have step (y : A) (hy : (p : A) * y ^ p = 0) :
      ∃ z w : A, (p : A) * z ^ p = 0 ∧ (p : A) * w = 0 ∧ y = π * z + w := by
    obtain ⟨w, hw, hwy⟩ := exists_pow_eq_of_mul_eq_zero ht dvd_rfl hy
    have h0 : (y - w) ^ p = 0 := by
      rw [sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero hp.out hw, hwy, sub_self]
    obtain ⟨z, hz⟩ := (frobeniusModPow_injective_iff hπ.dvd).mp
      (frobeniusModPow_injective hπ.dvd) (y - w) (h0 ▸ dvd_zero _)
    refine ⟨z, w, ?_, hw, by rw [← hz, sub_add_cancel]⟩
    obtain ⟨u, hu⟩ := hπ
    rw [← hu, mul_right_comm, ← mul_pow, ← hz, h0, zero_mul]
  -- Iterating, every power of `π` divides `p y`.
  have key (n : ℕ) : ∀ y : A, (p : A) * y ^ p = 0 → π ^ n ∣ (p : A) * y := by
    induction n with
    | zero => exact fun _ _ ↦ (pow_zero π).symm ▸ one_dvd _
    | succ n ih =>
      intro y hy
      obtain ⟨z, w, hz, hw, rfl⟩ := step y hy
      rw [mul_add, hw, add_zero, mul_left_comm, pow_succ']
      exact mul_dvd_mul_left π (ih z hz)
  exact IsHausdorff.eq_zero_of_forall_pow_dvd π fun n ↦ key n x hx

variable (p) in
include p in
/-- **Integral perfectoid rings are reduced** (Česnavičius–Scholze, *Purity for flat cohomology*,
§2.1.3). No torsion-freeness is assumed. This is not an instance, as `p` cannot be inferred from
`IsReduced A`. -/
theorem isReduced : IsReduced A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · infer_instance
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  have := TauCeti.isReduced_of_perfectRing (PreTilt A p) p
  refine (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr fun x hx ↦ ?_
  have hpx : (p : A) * x = 0 :=
    natCast_mul_eq_zero_of_natCast_mul_pow_eq_zero (by rw [hx, mul_zero])
  obtain ⟨t, ht⟩ := exists_associated_untilt_natCast (p := p) (A := A)
  -- Write `x = σ♯` with `t σ = 0`; then `(σ ^ p)♯ = x ^ p = 0`, so `σ ^ p = 0`.
  let e := PreTilt.torsionByEquiv ht dvd_rfl
  obtain ⟨σ, hσ, rfl⟩ := PreTilt.exists_mul_eq_zero_untilt_eq_of_associated ht dvd_rfl hpx
  have hσp : t * σ ^ p = 0 := by
    rw [← pow_sub_one_mul hp.out.ne_zero, mul_left_comm, hσ, mul_zero]
  have h0 : e ⟨σ ^ p, Submodule.mem_torsionBy_self_iff.mpr hσp⟩ = 0 :=
    Subtype.ext (by simp only [e, PreTilt.coe_torsionByEquiv_apply, ZeroMemClass.coe_zero,
      map_pow, hx])
  have hσ0 : σ ^ p = 0 := congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp h0)
  rw [IsReduced.eq_zero σ ⟨p, hσ0⟩, PreTilt.untilt_zero]

variable (p A) in
include p in
/-- A nonzero integral perfectoid ring with total divisibility is a domain, since it is reduced. -/
theorem isDomain_of_preValuationRing [Nontrivial A] [PreValuationRing A] : IsDomain A :=
  have := isReduced p (A := A)
  PreValuationRing.isDomain_of_isReduced A

end IsIntegralPerfectoid

open IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]

/-- **Removing `ϖ`-torsion from an integral perfectoid ring** (Česnavičius–Scholze, *Purity for
flat cohomology*, §2.1.3). Let `A` be integral perfectoid and `ϖ`-adically complete with
`ϖ ^ p ∣ p`. Then the quotient `A ⧸ A[ϖ]` of `A` by its `ϖ`-torsion is integral perfectoid. As `A`
is reduced, `A[ϖ]` is all of the `ϖ`-power torsion
(`Submodule.torsion'_powers_eq_torsionBy_of_isReduced`), and the class of `ϖ` is a nonzerodivisor
of `A ⧸ A[ϖ]` (`Submodule.mk_mem_nonZeroDivisors_quotient_torsionBy`). -/
theorem isIntegralPerfectoid_quotient_torsionBy {ϖ : A} (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    IsIntegralPerfectoid p (A ⧸ Submodule.torsionBy A A ϖ) := by
  set T := Submodule.torsionBy A A ϖ
  have hdvd : Ideal.Quotient.mk T ϖ ^ p ∣ (p : A ⧸ T) := by
    simpa only [map_pow, map_natCast] using map_dvd (Ideal.Quotient.mk T) hϖ
  have := IsAdicComplete.quotient_torsionBy (ϖ := ϖ)
  have := isReduced p (A := A)
  refine of_bijective_frobeniusModPow (hdvd := hdvd)
    (Submodule.mk_mem_nonZeroDivisors_quotient_torsionBy ϖ) ⟨?_, ?_⟩
  · rw [frobeniusModPow_injective_iff]
    intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hy
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    -- `ϖ` kills `y ^ p - ϖ ^ p c`, which is therefore `w ^ p` for some `w` killed by `ϖ`.
    have hmem : ϖ * (y ^ p - ϖ ^ p * c) = 0 := by
      rwa [← map_pow, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_torsionBy_self_iff] at hc
    obtain ⟨w, hw, hpw, hwy⟩ := exists_pow_eq_of_mul_eq_zero_of_pow_dvd hϖ hmem
    -- As `p` kills `w`, `(y - w) ^ p = y ^ p - w ^ p = ϖ ^ p c`, so `ϖ ∣ y - w`.
    obtain ⟨d, hd⟩ := (frobeniusModPow_injective_iff hϖ).mp
      (IsIntegralPerfectoid.frobeniusModPow_injective hϖ) (y - w)
      ⟨c, by rw [sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero hp.out hpw, hwy, sub_sub_cancel]⟩
    refine ⟨Ideal.Quotient.mk T d, ?_⟩
    rw [← map_mul, ← hd, map_sub,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_torsionBy_self_iff.mpr hw), sub_zero]
  · rw [frobeniusModPow_surjective_iff]
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := (frobeniusModPow_surjective_iff hϖ).mp
      (IsIntegralPerfectoid.frobeniusModPow_surjective hϖ) x
    exact ⟨Ideal.Quotient.mk T y, by
      simpa only [map_pow, map_sub] using map_dvd (Ideal.Quotient.mk T) hy⟩

/-- **The `ϖ`-torsion-free quotient of an integral perfectoid ring** (Česnavičius–Scholze, *Purity
for flat cohomology*, §2.1.3). Let `A` be integral perfectoid and `ϖ`-adically complete with
`ϖ ^ p ∣ p`. Then the quotient `A ⧸ A[ϖ^∞]` of `A` by its `ϖ`-power torsion is integral
perfectoid, and the class of `ϖ` is a nonzerodivisor there
(`Submodule.mk_mem_nonZeroDivisors_quotient_torsion'_powers`). As `A` is reduced, this is the
quotient `A ⧸ A[ϖ]` of `TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsionBy`. -/
theorem isIntegralPerfectoid_quotient_torsion'_powers {ϖ : A} (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    IsIntegralPerfectoid p (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) := by
  have := isReduced p (A := A)
  rw [Submodule.torsion'_powers_eq_torsionBy_of_isReduced]
  exact isIntegralPerfectoid_quotient_torsionBy hϖ

end TauCeti.Perfectoid
