/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Invariant.Basic
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.Algebra.Ring.SubOnePow

/-!
# Approximate roots by orbit products

For a group of order `p ^ k`, the orbit product turns an approximate `p ^ (k + 1)`-st
root of a fixed element into an invariant approximate `p`-th root. The loss of precision
is controlled by integral closedness, without dividing by the group order. Taking `R = A°`
gives the Frobenius step for finite group invariants of perfectoid Tate rings.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory, II: imperfect period rings*,
  Theorem 3.3.26.
-/

public section

namespace TauCeti

/-- Let `R` be integrally closed in `A`, and `a ∈ R` a unit in `A` with `a ^ |G| ∣ p`.
If `|G| = p ^ k` and `x` is fixed by `G`, then any `p ^ (k + 1)`-st root of `x` modulo `p`
has orbit product a `p`-th root of `x` modulo `a`. Neither `a` nor the root need be fixed. -/
theorem dvd_sub_orbitProd_pow_of_card_eq_prime_pow {R A G : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsIntegrallyClosedIn R A] [Group G] [Fintype G] [MulSemiringAction G R]
    {p k : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ k) {a x y : R}
    (ha : IsUnit (algebraMap R A a)) (hdvd : a ^ p ^ k ∣ (p : R))
    (hx : ∀ g : G, g • x = x) (hy : (p : R) ∣ x - y ^ p ^ (k + 1)) :
    a ∣ x - orbitProd G y ^ p := by
  have hp : p.Prime := Fact.out
  rw [pow_succ', pow_mul] at hy
  -- All translates of `y ^ p` have the same `p ^ k`-th power modulo `p`.
  have hcongr (g : G) : a ∣ g • (y ^ p) - y ^ p := by
    rw [smul_pow']
    apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero k hp.ne_zero) ha).mp
    refine hdvd.trans ((hp.dvd_sub_pow_iff_dvd_pow_sub_pow (.all ..) k).mpr ?_)
    have hg := map_dvd (MulSemiringAction.toRingHom G R g) hy
    simp only [map_natCast, map_sub, map_pow, MulSemiringAction.toRingHom_apply, hx] at hg
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hy hg
  -- Modulo `a`, multiplying the translates therefore gives `(y ^ p) ^ p ^ k`.
  have hap := (dvd_pow_self a (pow_ne_zero k hp.ne_zero)).trans hdvd
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  refine (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hap.trans hy))).trans ?_
  rw [← orbitProd_pow, orbitProd_def, map_prod, map_pow]
  rw [← hG, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact (Finset.prod_eq_pow_card fun g _ ↦
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hcongr g))).symm

end TauCeti
