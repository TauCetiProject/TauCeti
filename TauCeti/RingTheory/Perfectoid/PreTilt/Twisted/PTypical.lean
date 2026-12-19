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
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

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
so they are determined by their values on Teichmüller representatives `[a]`. There both are the
Teichmüller lift of `a` modulo `p`: `θ_Q([a])` lifts the zeroth coordinate of `a`, and its
`p ^ n`-th root `θ_Q([a ^ (1 / p ^ n)])` lifts the `n`-th one. In particular `θ_Q` does not depend
on `Q` in this case.

## Main definitions

* `TauCeti.TwistedPreTilt.preTiltEquiv`: the isomorphism `R^(♭,P) ≃+* PreTilt R p`.

## Main results

* `TauCeti.TwistedPreTilt.untilt_preTiltEquiv`: the untilt of the image of `x` is the Teichmüller
  lift of the reduction of `x` modulo `I`.
* `TauCeti.TwistedPreTilt.untilt_preTiltEquiv_of_eq_X_pow`: for `P = X ^ (p ^ f)`, the untilt of
  the image of `x` is `x⁽⁰⁾`.
* `TauCeti.RamifiedWittVector.fontaineTheta_eq_wittVector_fontaineTheta`: for uniformizer `p` and
  residue field `𝔽_p`, `θ_Q` is Mathlib's `WittVector.fontaineTheta`.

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

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {p f : ℕ}
  [Fact p.Prime] [Fact (maximalIdeal O = Ideal.span {(p : O)})]
  [Fact ((p : O) ∈ nonZeroDivisors O)] [Fact (Nat.card (ResidueField O) = p ^ f)] [Fact (f ≠ 0)]
  {Q : O[X]}
  [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {(p : O)})) = X ^ Nat.card (ResidueField O))]
  {R : Type*} [CommRing R] [Algebra O R] [CharP (R ⧸ Ideal.span {algebraMap O R p}) p]
  [IsAdicComplete (Ideal.span {algebraMap O R p}) R]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "T" => TwistedPreTilt (Ideal.span {algebraMap O R p}) p f (Q.map (algebraMap O R))

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- `θ_Q` sends the image of a Teichmüller representative `[a]` of Mathlib's `p`-typical Witt
vectors to the multiplicative Teichmüller lift of the reduction of `a` modulo `p`: it is a
multiplicative lift of `a` whose `p ^ n`-th root `θ_Q([a ^ (1 / p ^ n)])` lifts the `n`-th
coordinate. -/
private theorem fontaineTheta_ringEquivWittVector_symm_teichmuller
    (hq : Nat.card (ResidueField O) = p) (a : T) :
    fontaineTheta ((ringEquivWittVector hq).symm (_root_.WittVector.teichmuller p a)) =
      Perfection.teichmuller₀ p (Ideal.span {algebraMap O R p}) (equivPerfection a) := by
  refine (Perfection.teichmuller₀_spec fun n ↦ ⟨fontaineTheta ((ringEquivWittVector hq).symm
    (_root_.WittVector.teichmuller p ((frobeniusEquiv T p).symm^[n] a))), ?_, ?_⟩).symm
  · have h0 := coeff_equivPerfection ((frobeniusEquiv T p).symm^[n] a) 0
    rw [zero_mul] at h0
    rw [mk_fontaineTheta, coeff_ringEquivWittVector_symm, _root_.WittVector.teichmuller_coeff_zero,
      ← h0, ← RingEquiv.coe_toRingHom, RingHom.map_iterate_frobeniusEquiv_symm,
      Perfection.coeff_iterate_symm_frobeniusEquiv, zero_add, RingEquiv.coe_toRingHom]
  · rw [← map_pow, ← map_pow, ← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow]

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
  -- Both sides are ring maps out of `W(R^(♭,Q))`, determined by Teichmüller representatives.
  have h : (fontaineTheta (π := (p : O)) (R := R) (p := p) (f := f) (Q := Q)).toRingHom.comp
        (ringEquivWittVector hq).symm.toRingHom =
      (_root_.WittVector.fontaineTheta R p).comp
        (_root_.WittVector.map (preTiltEquiv : T ≃+* PreTilt R p).toRingHom) :=
    _root_.WittVector.ringHom_ext_teichmuller fun a ↦ by
      simp [fontaineTheta_ringEquivWittVector_symm_teichmuller hq]
  simpa using RingHom.congr_fun h (ringEquivWittVector hq x)

end RamifiedWittVector

end TauCeti
