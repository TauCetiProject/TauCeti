/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.RingTheory.AdicCompletion.Perfection
public import TauCeti.RingTheory.Perfectoid.PreTilt.Twisted.FontaineTheta
public import TauCeti.RingTheory.WittVector.Ramified.PTypical

import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.WittVector.AdicLift
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# The ramified Fontaine map and Mathlib's `p`-typical Fontaine map

Let `R` be a ring with an ideal `I` containing `p`, complete both for `I` and for `(p)`, such
that `R ⧸ I` has characteristic `p`. For a polynomial `P ≡ X ^ (p ^ f)` modulo `I`, the twisted
pretilt `R^(♭,P)` of `P`-compatible systems in `R` is the perfection of `R ⧸ I`, which is also the
perfection of `R ⧸ p`, so it is isomorphic to Mathlib's tilt `PreTilt R p`
(`TauCeti.TwistedPreTilt.preTiltEquiv`). The untilt of the image of `x` is the multiplicative
Teichmüller lift of the reduction of `x` modulo `I`
(`TauCeti.TwistedPreTilt.untilt_preTiltEquiv`); for the power polynomial `P = X ^ (p ^ f)` it is
the zeroth coordinate `x⁽⁰⁾` (`TauCeti.TwistedPreTilt.untilt_preTiltEquiv_of_eq_X_pow`).

When the coefficient ring `O` has uniformizer `p` and residue field `𝔽_p`, for instance
`O = ℤ_[p]`, its ramified Witt vectors are Mathlib's `p`-typical Witt vectors
(`TauCeti.RamifiedWittVector.ringEquivWittVector`). For every `Q ≡ X ^ p` modulo `p`, the ramified
Fontaine map `θ_Q : W_O(R^(♭,Q)) → R` then agrees with Mathlib's `WittVector.fontaineTheta` on
`W(PreTilt R p)`, transported along these two identifications
(`TauCeti.RamifiedWittVector.fontaineTheta_eq_wittVector_fontaineTheta`). Both are ring maps out
of the Witt vectors of a perfect ring of characteristic `p` into a `p`-adically separated ring,
so they are determined by their reductions modulo `p` (`TauCeti.WittVector.eq_of_mk_comp_eq`).
Both reduce a Witt vector `w` to the untilt of the image of its zeroth coordinate `w₀`, which is
the Teichmüller lift of `w₀` modulo `p`. In particular `θ_Q` does not depend on `Q` in this case.

## Main definitions

* `TauCeti.TwistedPreTilt.preTiltEquiv`: the isomorphism `R^(♭,P) ≃+* PreTilt R p`.
* `TauCeti.RamifiedWittVector.wittVectorPreTiltEquiv`: the isomorphism
  `W_O(R^(♭,Q)) ≃+* W(PreTilt R p)`, for uniformizer `p` and residue field `𝔽_p`.

## Main results

* `TauCeti.TwistedPreTilt.untilt_preTiltEquiv`: the untilt of the image of `x` is the Teichmüller
  lift of the reduction of `x` modulo `I`.
* `TauCeti.TwistedPreTilt.untilt_preTiltEquiv_of_eq_X_pow`: for `P = X ^ (p ^ f)`, the untilt of
  the image of `x` is `x⁽⁰⁾`.
* `TauCeti.RamifiedWittVector.fontaineTheta_eq_wittVector_fontaineTheta`: for uniformizer `p` and
  residue field `𝔽_p`, `θ_Q` is Mathlib's `WittVector.fontaineTheta`. In terms of
  `wittVectorPreTiltEquiv`, this is
  `TauCeti.RamifiedWittVector.fontaineTheta_wittVectorPreTiltEquiv`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), §2.1.2 and Proposition 2.1.10.
* Mathlib's `Mathlib.RingTheory.Perfectoid.FontaineTheta`, the `p`-typical Fontaine map compared
  here.
-/

public section

namespace TauCeti

open IsLocalRing Polynomial

namespace TwistedPreTilt

variable {R : Type*} [CommRing R] {I : Ideal R} {p f : ℕ} {P : R[X]} [Fact p.Prime] [Fact (f ≠ 0)]
  [CharP (R ⧸ I) p] [IsAdicComplete I R] [Fact (P.map (Ideal.Quotient.mk I) = X ^ (p ^ f))]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "T" => TwistedPreTilt I p f P

/-- **The twisted pretilt is Mathlib's tilt.** Both `R^(♭,P)` and `PreTilt R p` are perfections of
quotients of `R`, by `I` and by `p`, and these perfections are identified by reduction since `R` is
complete for both ideals. The untilt of the image of `x` is the Teichmüller lift of its reduction
modulo `I` (`TauCeti.TwistedPreTilt.untilt_preTiltEquiv`). -/
noncomputable def preTiltEquiv : T ≃+* PreTilt R p :=
  equivPerfection.trans ((Perfection.quotientRingEquiv p
    ((Ideal.span_singleton_le_iff_mem I).2 (I.natCast_mem_of_charP_quotient p))).symm.trans
      PreTilt.equivPerfection.symm)

/-- **The untilt of the image of a compatible system** is the multiplicative Teichmüller lift of
its reduction modulo `I`. Applied to the `p ^ n`-th roots of `x`, this determines `preTiltEquiv x`
(`PreTilt.ext_untilt_iterate`). -/
@[simp]
theorem untilt_preTiltEquiv (x : T) :
    (preTiltEquiv x).untilt = Perfection.teichmuller₀ p I (equivPerfection x) := by
  rw [preTiltEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply,
    PreTilt.untilt_equivPerfection_symm, ← Perfection.teichmuller₀_quotientRingEquiv p
      ((Ideal.span_singleton_le_iff_mem I).2 (I.natCast_mem_of_charP_quotient p)),
    RingEquiv.apply_symm_apply]

/-- For the power polynomial `P = X ^ (p ^ f)`, the untilt of `preTiltEquiv x` is the zeroth
coordinate of the compatible system `x`. -/
theorem untilt_preTiltEquiv_of_eq_X_pow (hP : P = X ^ (p ^ f)) (x : T) :
    (preTiltEquiv x).untilt = x.coeff 0 := by
  subst hP
  rw [untilt_preTiltEquiv, coeff_zero_eq_teichmuller₀]

end TwistedPreTilt

namespace RamifiedWittVector

open TwistedPreTilt TwistedRamifiedWittVector

variable {O : Type*} [CommRing O] {p f : ℕ} [Fact p.Prime]
  {R : Type*} [CommRing R] [Algebra O R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- `R ⧸ span {algebraMap O R p}` is `ModP R p`, which has characteristic `p`; this is the form of
the characteristic assumption that `θ_Q` uses. -/
local instance charP_quotient_span_algebraMap : CharP (R ⧸ Ideal.span {algebraMap O R p}) p := by
  rw [map_natCast]
  infer_instance

/-- `R` is complete for `span {algebraMap O R p} = (p)`; this is the form of the completeness
assumption that `θ_Q` uses. -/
local instance isAdicComplete_span_algebraMap :
    IsAdicComplete (Ideal.span {algebraMap O R p}) R := by
  rw [map_natCast]
  infer_instance

variable [IsLocalRing O] [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {(p : O)})]
  [Fact ((p : O) ∈ nonZeroDivisors O)] [Fact (Nat.card (ResidueField O) = p ^ f)] [Fact (f ≠ 0)]
  {Q : O[X]}
  [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {(p : O)})) = X ^ Nat.card (ResidueField O))]

local notation "T" => TwistedPreTilt (Ideal.span {algebraMap O R p}) p f (Q.map (algebraMap O R))

/-- **`θ_Q` is Mathlib's Fontaine map.** Let `O` have uniformizer `p` and residue field `𝔽_p`, so
that its ramified Witt vectors are Mathlib's `p`-typical Witt vectors. Then, for every
`Q ≡ X ^ p` modulo `p`, `θ_Q : W_O(R^(♭,Q)) → R` is `WittVector.fontaineTheta R p`, after
identifying the Witt vectors (`TauCeti.RamifiedWittVector.ringEquivWittVector`) and the twisted
pretilt with `PreTilt R p` (`TauCeti.TwistedPreTilt.preTiltEquiv`). -/
theorem fontaineTheta_eq_wittVector_fontaineTheta (hq : Nat.card (ResidueField O) = p)
    (x : RamifiedWittVector (p : O) T) :
    fontaineTheta x = _root_.WittVector.fontaineTheta R p
      (_root_.WittVector.map (preTiltEquiv : T ≃+* PreTilt R p).toRingHom
        (ringEquivWittVector hq x)) := by
  -- Both sides are ring maps out of `W(R^(♭,Q))`, determined by their reductions modulo `p`, and
  -- both reduce to the untilt of the image of the zeroth coordinate.
  have h : (fontaineTheta (π := (p : O)) (R := R) (p := p) (f := f) (Q := Q)).toRingHom.comp
        (ringEquivWittVector hq).symm.toRingHom =
      (_root_.WittVector.fontaineTheta R p).comp
        (_root_.WittVector.map (preTiltEquiv : T ≃+* PreTilt R p).toRingHom) := by
    refine WittVector.eq_of_mk_comp_eq
      ((Ideal.span {algebraMap O R p}).natCast_mem_of_charP_quotient p) (RingHom.ext fun y ↦ ?_)
    have h₀ := coeff_equivPerfection (y.coeff 0) 0
    rw [zero_mul] at h₀
    have h₁ := _root_.WittVector.mk_fontaineTheta (R := R) (p := p)
      (_root_.WittVector.map (preTiltEquiv : T ≃+* PreTilt R p).toRingHom y)
    rw [_root_.WittVector.map_coeff, ← PreTilt.mk_untilt_eq_coeff_zero, Ideal.Quotient.eq,
      ← map_natCast (algebraMap O R), RingEquiv.coe_toRingHom,
      untilt_preTiltEquiv, ← Ideal.Quotient.eq, Perfection.mk_teichmuller₀, h₀] at h₁
    simpa [mk_fontaineTheta, coeff_ringEquivWittVector_symm] using h₁.symm
  simpa using RingHom.congr_fun h (ringEquivWittVector hq x)

local notation "W" => RamifiedWittVector (p : O) T
local notation "𝕎" => _root_.WittVector p (PreTilt R p)

/-- For uniformizer `p` and residue field `𝔽_p`, the isomorphism `W_O(R^(♭,Q)) ≃ W(PreTilt R p)`
along which `θ_Q` is Mathlib's Fontaine map. -/
noncomputable def wittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) : W ≃+* 𝕎 :=
  (ringEquivWittVector hq).trans (_root_.WittVector.mapEquiv preTiltEquiv)

/-- `wittVectorPreTiltEquiv` acts on each Witt coordinate by `preTiltEquiv`. -/
@[simp]
theorem coeff_wittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) (x : W) (n : ℕ) :
    (wittVectorPreTiltEquiv hq x).coeff n = preTiltEquiv (x.coeff n) := by
  rw [wittVectorPreTiltEquiv, RingEquiv.trans_apply, _root_.WittVector.coeff_mapEquiv,
    coeff_ringEquivWittVector]

/-- `wittVectorPreTiltEquiv` intertwines `θ_Q` with Mathlib's Fontaine map. -/
@[simp]
theorem fontaineTheta_wittVectorPreTiltEquiv (hq : Nat.card (ResidueField O) = p) (x : W) :
    _root_.WittVector.fontaineTheta R p (wittVectorPreTiltEquiv hq x) = fontaineTheta x := by
  rw [wittVectorPreTiltEquiv, RingEquiv.trans_apply, _root_.WittVector.mapEquiv_apply,
    fontaineTheta_eq_wittVector_fontaineTheta hq x, RingEquiv.toRingHom_eq_coe]

end RamifiedWittVector

end TauCeti
