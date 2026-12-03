/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Pow
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt

/-!
# Compatible roots of `p` and iterated Frobenius in an integral perfectoid ring

Let `A` be an integral perfectoid ring (`TauCeti.Perfectoid.IsIntegralPerfectoid`). This file
computes the quotients of `A` by the roots of `p`, with no torsion-freeness assumption: `A` may have
`p`-torsion, zero divisors, or be the zero ring.

* **Roots of `p` and iterated Frobenius.** If `π ∈ A` satisfies `(π ^ p ^ n) = (p)`, then `π ∣ x`
  exactly when `p ∣ x ^ p ^ n`. So `(π)` is the inverse image of the kernel of the `n`-fold
  Frobenius `F^n` of `A ⧸ p`, and `x ↦ x ^ p ^ n` is a ring isomorphism `A ⧸ (π) ≃+* A ⧸ (p)`. This
  iterates the injectivity of relative Frobenius `A ⧸ (π) → A ⧸ (π ^ p)`
  (`TauCeti.Perfectoid.IsIntegralPerfectoid.frobeniusModPow_injective`) along `π ^ p ^ k`,
  `k < n`; the `p ^ n`-th power map is onto because Frobenius on `A ⧸ p` is.
* **A compatible tower of roots of `p`.** If `(π ^ p) = (p)`, there is `t : A♭` such that the
  elements `πₙ = (t ^ (1 / p ^ n))♯` satisfy `π₀ = t♯`, `πₙ₊₁ ^ p = πₙ`
  (`PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow`), `(πₙ ^ p ^ n) = (p)` and `π₁` is a unit
  multiple of `π`. Thus `(πₙ) = (F^n)⁻¹(0)` and `A ⧸ (πₙ) ≃+* A ⧸ (p)` for every `n`.

Every element of `A` is a `p`-th power modulo `p`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_natCast_dvd_sub_pow`), hence is `x ^ p + p y ^ p`
modulo `p ^ 2` (`TauCeti.exists_natCast_sq_dvd_sub_pow_add_natCast_mul_pow`) and a `p`-th power
modulo `π p` for every `π` with `π ^ p ∣ p` (`TauCeti.exists_mul_natCast_dvd_sub_pow`).

## Main definitions

* `TauCeti.Perfectoid.IsIntegralPerfectoid.iterateFrobeniusModPEquiv`: for `(π ^ p ^ n) = (p)`,
  the ring isomorphism `A ⧸ (π) ≃+* A ⧸ (p)`, `x ↦ x ^ p ^ n`.

## Main results

* `TauCeti.Perfectoid.IsIntegralPerfectoid.dvd_iff_natCast_dvd_pow_pow`: for `(π ^ p ^ n) = (p)`,
  `π ∣ x ↔ p ∣ x ^ p ^ n`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.span_singleton_eq_comap_ker_iterateFrobenius`: for
  `(π ^ p ^ n) = (p)`, `(π)` is the inverse image of `ker (F^n : A ⧸ p → A ⧸ p)`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_frobeniusEquiv_symm`: for
  `(π ^ p) = (p)`, some `t : A♭` has `(t ^ (1 / p))♯` associated to `π` and
  `((t ^ (1 / p ^ n))♯ ^ p ^ n) = (p)` for every `n`.

## References

* K. Česnavičius, *Purity for the Brauer group*, Remark 4.4.
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemmas 3.9 and 3.10.
-/

public section

open Ideal

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]

/-! ### Roots of `p` and iterated Frobenius -/

/-- An integral perfectoid ring is `π`-adically complete for every `π` with `(π ^ k) = (p)`,
`k ≠ 0`. -/
private theorem isAdicComplete_span_singleton_of_span_pow_eq {π : A} {k : ℕ} (hk : k ≠ 0)
    (hπ : span {π ^ k} = span {(p : A)}) : IsAdicComplete (span {π}) A :=
  have : IsAdicComplete (span {π} ^ k) A := by rw [span_singleton_pow, hπ]; infer_instance
  .of_pow hk

/-- **Roots of `p` detect divisibility through iterated Frobenius** (Česnavičius, *Purity for the
Brauer group*, Remark 4.4). In an integral perfectoid ring, if `(π ^ p ^ n) = (p)`, then `π ∣ x`
if and only if `p ∣ x ^ p ^ n`. -/
theorem dvd_iff_natCast_dvd_pow_pow {π : A} {n : ℕ} (hπ : span {π ^ p ^ n} = span {(p : A)})
    {x : A} : π ∣ x ↔ (p : A) ∣ x ^ p ^ n := by
  induction n generalizing π x with
  | zero =>
    simp only [pow_zero, pow_one] at hπ ⊢
    rw [← mem_span_singleton, hπ, mem_span_singleton]
  | succ n ih =>
    have hπp : span {(π ^ p) ^ p ^ n} = span {(p : A)} := by rwa [← pow_mul, ← pow_succ']
    rw [pow_succ' p n, pow_mul, ← ih hπp]
    -- It remains to see that `π ^ p ∣ x ^ p` forces `π ∣ x`: relative Frobenius
    -- `A ⧸ (π) → A ⧸ (π ^ p)` is injective, as `A` is `π`-adically complete.
    have hdvd : π ^ p ^ (n + 1) ∣ (p : A) := mem_span_singleton.mp (hπ ▸ mem_span_singleton_self _)
    have h : π ^ p ∣ (p : A) :=
      (pow_dvd_pow π (Nat.le_self_pow (Nat.succ_ne_zero n) p)).trans hdvd
    have := isAdicComplete_span_singleton_of_span_pow_eq (pow_ne_zero (n + 1) hp.out.ne_zero) hπ
    exact ⟨(pow_dvd_pow_of_dvd · p),
      (frobeniusModPow_injective_iff h).mp (frobeniusModPow_injective h) x⟩

variable [Fact ¬IsUnit (p : A)]

/-- **The ideal of a root of `p` is the kernel of iterated Frobenius** (Česnavičius, *Purity for
the Brauer group*, Remark 4.4). In an integral perfectoid ring, if `(π ^ p ^ n) = (p)`, then `(π)`
is the inverse image in `A` of the kernel of the `n`-fold Frobenius of `A ⧸ p`. -/
theorem span_singleton_eq_comap_ker_iterateFrobenius {π : A} {n : ℕ}
    (hπ : span {π ^ p ^ n} = span {(p : A)}) :
    span {π} = (RingHom.ker (iterateFrobenius (ModP A p) p n)).comap
      (Ideal.Quotient.mk (span {(p : A)})) := by
  ext x
  rw [mem_span_singleton, dvd_iff_natCast_dvd_pow_pow hπ, mem_comap, RingHom.mem_ker,
    iterateFrobenius_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]

/-- **Iterated Frobenius identifies `A ⧸ (π)` with `A ⧸ (p)`** (Česnavičius, *Purity for the Brauer
group*, Remark 4.4). In an integral perfectoid ring, if `(π ^ p ^ n) = (p)`, then `x ↦ x ^ p ^ n`
induces a ring isomorphism `A ⧸ (π) ≃+* A ⧸ (p)`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.iterateFrobeniusModPEquiv_mk`). -/
noncomputable def iterateFrobeniusModPEquiv {π : A} {n : ℕ}
    (hπ : span {π ^ p ^ n} = span {(p : A)}) : A ⧸ span {π} ≃+* ModP A p :=
  have hsurj : Function.Surjective
      ((iterateFrobenius (ModP A p) p n).comp (Ideal.Quotient.mk (span {(p : A)}))) := by
    rw [RingHom.coe_comp, coe_iterateFrobenius]
    exact (((surjective_frobenius_modP_iff A).mpr exists_natCast_dvd_sub_pow).iterate n).comp
      Ideal.Quotient.mk_surjective
  (quotEquivOfEq (by rw [span_singleton_eq_comap_ker_iterateFrobenius hπ, RingHom.comap_ker])).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

/-- `iterateFrobeniusModPEquiv` sends the class of `x` to the class of `x ^ p ^ n`. -/
@[simp]
theorem iterateFrobeniusModPEquiv_mk {π : A} {n : ℕ} (hπ : span {π ^ p ^ n} = span {(p : A)})
    (x : A) :
    iterateFrobeniusModPEquiv hπ (Ideal.Quotient.mk (span {π}) x) =
      Ideal.Quotient.mk (span {(p : A)}) (x ^ p ^ n) := by
  simp [iterateFrobeniusModPEquiv, iterateFrobenius_def]

/-- **A compatible tower of roots of `p` through a given root** (Česnavičius, *Purity for the
Brauer group*, Remark 4.4; Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.9). In an
integral perfectoid ring, if `(π ^ p) = (p)`, then some `t : A♭` has `(t ^ (1 / p))♯` a unit
multiple of `π`, and the roots `πₙ = (t ^ (1 / p ^ n))♯` satisfy `(πₙ ^ p ^ n) = (p)` for every
`n`. They are compatible, `πₙ₊₁ ^ p = πₙ` (`PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow`),
so `(πₙ)` is the inverse image of the kernel of `F^n` on `A ⧸ p` and `A ⧸ (πₙ) ≃+* A ⧸ (p)`. -/
theorem exists_associated_untilt_frobeniusEquiv_symm {π : A}
    (hπ : span {π ^ p} = span {(p : A)}) :
    ∃ t : PreTilt A p, Associated π ((frobeniusEquiv (PreTilt A p) p).symm t).untilt ∧
      ∀ n : ℕ, span {(((frobeniusEquiv (PreTilt A p) p).symm^[n]) t).untilt ^ p ^ n} =
        span {(p : A)} := by
  have hdvd : π ^ p ∣ (p : A) := mem_span_singleton.mp (hπ ▸ mem_span_singleton_self _)
  have := isAdicComplete_span_singleton_of_span_pow_eq hp.out.ne_zero hπ
  obtain ⟨ϖ, -, u, hu⟩ := exists_associated_untilt hdvd
  refine ⟨ϖ ^ p, by rw [frobeniusEquiv_symm_pow]; exact ⟨u, hu⟩, fun n ↦ ?_⟩
  rw [PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, map_pow, ← hu, mul_pow,
    span_singleton_mul_right_unit (u.isUnit.pow p), hπ]

end TauCeti.Perfectoid.IsIntegralPerfectoid
