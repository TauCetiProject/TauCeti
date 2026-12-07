/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.RingTheory.Perfectoid.PreTilt.Twisted.Basic
public import TauCeti.RingTheory.PowerSeries.Ideal
public import TauCeti.RingTheory.PowerSeries.TwistedTeichmuller

import TauCeti.RingTheory.Perfect.Basic

/-!
# Twisted pretilts of power series over a perfect ring

Let `S` be a perfect ring of characteristic `p`, let `f ≠ 0`, and let `Q` be a polynomial over
`S⟦X⟧` with `Q ≡ X ^ (p ^ f)` modulo `X`. In equal characteristic `S⟦X⟧` plays the role of the
ramified Witt vectors of `S`, and `Q` that of a lift of the `p ^ f`-power Frobenius. The
`Q`-Teichmüller lifts `[b]_Q` of `TauCeti.twistedTeichmuller` satisfy `Q([b]_Q) = [b ^ (p ^ f)]_Q`,
so `a ↦ ([a ^ (p ^ (-f n))]_Q)ₙ` is a `Q`-compatible system. This map is a ring isomorphism from
`S` onto the twisted pretilt of `S⟦X⟧` for `Q`, whose inverse is the constant coefficient of the
zeroth coordinate.

The ring structure on the twisted pretilt is the one transported from the perfection of
`S⟦X⟧ ⧸ (X) ≃ S`, and the isomorphism is the identification
`TauCeti.TwistedPreTilt.equivOfPerfectRing` of a twisted pretilt with a perfect residue ring. Its
content is that the lifted coordinates are the `Q`-Teichmüller lifts. In particular, although
`a ↦ [a]_Q` is neither additive nor multiplicative for general `Q`, it becomes a ring isomorphism
once its values are completed to `Q`-compatible systems.

## Main definitions

* `TauCeti.TwistedPreTilt.twistedTeichmullerEquiv p f Q`: the isomorphism from `S` to the twisted
  pretilt of `S⟦X⟧` for `Q`.

## Main results

* `TauCeti.TwistedPreTilt.coeff_twistedTeichmullerEquiv`: the `n`-th coordinate of the image of
  `a` is `[a ^ (p ^ (-f n))]_Q`.
* `TauCeti.TwistedPreTilt.coeff_zero_twistedTeichmullerEquiv`: the zeroth coordinate is `[a]_Q`.
* `TauCeti.TwistedPreTilt.twistedTeichmullerEquiv_symm_apply`: the inverse takes the constant
  coefficient of the zeroth coordinate.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), Proposition 2.1.2 and Remark 2.1.5, where the compatible systems of a
  perfect ring's Witt vectors are compared with the ring through Teichmüller lifts.
-/

public section

open PowerSeries

namespace TauCeti

namespace TwistedPreTilt

variable {S : Type*} [CommRing S] {p : ℕ} [Fact p.Prime] [CharP S p] [PerfectRing S p] {f : ℕ}
  [Fact (f ≠ 0)] {Q : Polynomial (S⟦X⟧)}
  [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {(X : S⟦X⟧)})) = Polynomial.X ^ (p ^ f))]

local notation "T" => TwistedPreTilt (Ideal.span {(X : S⟦X⟧)}) p f Q

omit [Fact p.Prime] [CharP S p] [PerfectRing S p] [Fact (f ≠ 0)] in
/-- The congruence `Q ≡ X ^ (p ^ f)` modulo `(X)`, read through the constant coefficient. -/
private theorem map_constantCoeff_eq_X_pow : Q.map constantCoeff = Polynomial.X ^ p ^ f := by
  have h : (constantCoeff : S⟦X⟧ →+* S) =
      (quotientSpanXAlgEquiv S S).toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _) :=
    RingHom.ext fun x ↦ (quotientSpanXAlgEquiv_mk x).symm
  rw [h, ← Polynomial.map_map,
    (Fact.out : Q.map (Ideal.Quotient.mk (Ideal.span {(X : S⟦X⟧)})) = Polynomial.X ^ p ^ f),
    Polynomial.map_pow, Polynomial.map_X]

variable (p f Q) in
/-- **The `Q`-Teichmüller identification.** A perfect ring `S` of characteristic `p` is
isomorphic to the twisted pretilt of `S⟦X⟧` for `Q`: the image of `a` is the `Q`-compatible
system of `Q`-Teichmüller lifts `[a ^ (p ^ (-f n))]_Q` (`coeff_twistedTeichmullerEquiv`). -/
noncomputable def twistedTeichmullerEquiv : S ≃+* T :=
  (quotientSpanXAlgEquiv S S).toRingEquiv.symm.trans equivOfPerfectRing.symm

/-- The inverse of the `Q`-Teichmüller identification is the constant coefficient of the zeroth
coordinate. -/
@[simp]
theorem twistedTeichmullerEquiv_symm_apply (x : T) :
    (twistedTeichmullerEquiv p f Q).symm x = constantCoeff (x.coeff 0) := by
  simp [twistedTeichmullerEquiv]

/-- The `n`-th coordinate of the image of `a` under the `Q`-Teichmüller identification is the
`Q`-Teichmüller lift of the `p ^ (f * n)`-th root of `a`. -/
@[simp]
theorem coeff_twistedTeichmullerEquiv (a : S) (n : ℕ) :
    (twistedTeichmullerEquiv p f Q a).coeff n =
      twistedTeichmuller p f Q ((iterateFrobeniusEquiv S p (f * n)).symm a) := by
  have hQ := map_constantCoeff_eq_X_pow (p := p) (f := f) (Q := Q)
  let t : T :=
    ⟨fun n ↦ twistedTeichmuller p f Q ((iterateFrobeniusEquiv S p (f * n)).symm a), fun n ↦ by
      rw [eval_twistedTeichmuller Fact.out hQ, mul_add, mul_one,
        iterateFrobeniusEquiv_symm_add_pow]⟩
  -- The residue isomorphism `S⟦X⟧ ⧸ (X) ≃ S` commutes with taking roots.
  have hroot (k : ℕ) (b : S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) :
      quotientSpanXAlgEquiv S S ((iterateFrobeniusEquiv _ p k).symm b) =
        (iterateFrobeniusEquiv S p k).symm (quotientSpanXAlgEquiv S S b) :=
    (quotientSpanXAlgEquiv S S).toRingEquiv.toRingHom.map_iterateFrobeniusEquiv_symm k b
  -- Both systems have the reduced coordinates `p ^ (f * m)`-th roots of `a`.
  have ht : twistedTeichmullerEquiv p f Q a = t :=
    ext_mk_coeff fun m ↦ (quotientSpanXAlgEquiv S S).injective <| by
      simp [twistedTeichmullerEquiv, t, mul_comm, hroot]
  rw [ht]

/-- The zeroth coordinate of the image of `a` under the `Q`-Teichmüller identification is the
`Q`-Teichmüller lift `[a]_Q`. -/
theorem coeff_zero_twistedTeichmullerEquiv (a : S) :
    (twistedTeichmullerEquiv p f Q a).coeff 0 = twistedTeichmuller p f Q a := by
  rw [coeff_twistedTeichmullerEquiv (p := p) (f := f) (Q := Q), mul_zero,
    iterateFrobeniusEquiv_symm_zero_apply]

end TwistedPreTilt

end TauCeti
