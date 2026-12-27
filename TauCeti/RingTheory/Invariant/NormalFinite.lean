/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Invariant.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.Algebra.Ring.Action.Invariant
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Normality of finite group invariants

Localize at a prime of the fixed ring. Invariants commute with this localization and
the resulting local fixed ring embeds in a stalk upstairs, so it is a domain.
For an integral fraction of invariants, the denominator divides the numerator at
every maximal ideal upstairs by normality. The quotient is unique since the
denominator stays nonzero in every such stalk, hence it is itself invariant.
-/

public section

namespace TauCeti.FixedPoints

open _root_.FixedPoints Polynomial

variable (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A] [Finite G]

private theorem dvd_subring_of_eval_scaleRoots_eq_zero [IsDomain (subring A G)]
    (hA : ∀ (q : Ideal A) [q.IsMaximal],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q))
    {p : (subring A G)[X]} (hp : p.Monic) {a b : subring A G} (hb : b ≠ 0)
    (h : (p.scaleRoots b).eval a = 0) : b ∣ a := by
  let R := subring A G
  have hd : (b : A) ∣ (a : A) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.mem_of_localization_maximal
    intro q hq
    obtain ⟨_, _⟩ := hA q
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    let φ := (algebraMap A (Localization.AtPrime q)).comp R.subtype
    change φ b ∣ φ a
    apply IsIntegrallyClosed.dvd_of_eval_scaleRoots_eq_zero (hp.map φ)
    rw [← map_eval_scaleRoots φ (hp.natDegree_map φ) a b, h, map_zero]
  obtain ⟨c, hc⟩ := hd
  refine ⟨⟨c, mem_subring.mpr fun g ↦ ?_⟩, Subtype.ext hc⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro q hq
  have := (hA q).1
  let P := q.under R
  have hinj := localRingHom_injective P q rfl
  have hne : algebraMap A (Localization.AtPrime q) (b : A) ≠ 0 := by
    rw [show (b : A) = algebraMap R A b from rfl,
      ← Localization.localRingHom_to_map P q _ rfl, map_ne_zero_iff _ hinj]
    exact (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).mpr hb
  apply mul_left_cancel₀ hne
  rw [mul_zero, ← map_mul, mul_sub, ← mem_subring.mp b.property g, ← smul_mul',
    mem_subring.mp b.property g, ← hc, mem_subring.mp a.property g, sub_self, map_zero]

private theorem isIntegrallyClosed_subring_of_isDomain [IsDomain (subring A G)]
    (hA : ∀ (q : Ideal A) [q.IsMaximal],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) :
    IsIntegrallyClosed (subring A G) := by
  let R := subring A G
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr fun {z} ⟨p, hp, hz⟩ ↦ ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
  have h : (p.scaleRoots b).eval a = 0 := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [← eval₂_at_apply, map_zero]
    exact scaleRoots_eval₂_eq_zero_of_eval₂_div_eq_zero (IsFractionRing.injective R _) hz hb
  obtain ⟨c, hc⟩ := dvd_subring_of_eval_scaleRoots_eq_zero A G hA hp
    (nonZeroDivisors.ne_zero hb) h
  refine ⟨c, ?_⟩
  rw [eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb),
    ← map_mul, mul_comm, ← hc]

/-- The fixed ring of a finite group acting on a normal ring is normal. -/
theorem forall_isDomain_and_isIntegrallyClosed_subring_of_finite
    (hA : ∀ (q : Ideal A) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q))
    (p : Ideal (subring A G)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  let R := subring A G
  have := Algebra.IsInvariant.isIntegral R A G
  obtain ⟨q, hq, hqp⟩ := Classical.arbitrary (p.primesOver A)
  have := (hA q).1
  have hd := Function.Injective.isDomain _ (localRingHom_injective p q hqp.over)
  let M := Algebra.algebraMapSubmonoid A p.primeCompl
  let S := Localization M
  let e := (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
    (subring S G)).toRingEquiv
  have := e.symm.toMulEquiv.isDomain _
  have := isIntegrallyClosed_subring_of_isDomain S G fun Q _ ↦
    IsLocalization.forall_isDomain_and_isIntegrallyClosed M S hA Q
  exact ⟨hd, IsIntegrallyClosed.of_equiv e.symm⟩

end TauCeti.FixedPoints
