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
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Normality of finite group invariants

If every prime localization of A is an integrally closed domain, the same holds for
the fixed ring of a finite group acting on A
(`TauCeti.FixedPoints.forall_isDomain_and_isIntegrallyClosed_subring_of_finite`).
This gives normality of finite group quotients of schemes without a Noetherian hypothesis.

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
    have hdφ : φ b ∣ φ a := by
      apply IsIntegrallyClosed.dvd_of_eval_scaleRoots_eq_zero (hp.map φ)
      rw [← map_eval_scaleRoots φ (hp.natDegree_map φ) a b, h, map_zero]
    simpa only [φ, RingHom.comp_apply, Subring.subtype_apply] using hdφ
  apply (coe_dvd_coe_fixedPoints_subring_iff_of_isLeftRegular ?_).mp hd
  refine isLeftRegular_of_non_zero_divisor _ fun x hx ↦ eq_zero_of_localization x fun q hq ↦ ?_
  have := (hA q).1
  let P := q.under R
  have hinj := localRingHom_injective P q rfl
  have hne : algebraMap A (Localization.AtPrime q) (b : A) ≠ 0 := by
    rw [← Algebra.algebraMap_ofSubsemiring_apply (subring A G) b,
      ← Localization.localRingHom_to_map P q _ rfl, map_ne_zero_iff _ hinj]
    exact (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).mpr hb
  exact (mul_eq_zero.mp (by rw [← map_mul, hx, map_zero])).resolve_left hne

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
  have : IsIntegrallyClosed (subring S G) :=
    TauCeti.isIntegrallyClosed_iff_forall_dvd_of_eval_scaleRoots_eq_zero.mpr fun {_} hp {_ _} hb ↦
      dvd_subring_of_eval_scaleRoots_eq_zero S G (fun Q _ ↦
        IsLocalization.forall_isDomain_and_isIntegrallyClosed M S hA Q) hp
        (nonZeroDivisors.ne_zero hb)
  exact ⟨hd, IsIntegrallyClosed.of_equiv e.symm⟩

end TauCeti.FixedPoints
