/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.WittVector.Complete

import TauCeti.RingTheory.QuotSMulTop

/-!
# Reduction modulo `p` of quotients of Witt vectors

For a perfect ring `S` of characteristic `p` and an ideal `I` of `W(S)`, the zeroth Witt
coordinate induces an isomorphism
`(W(S) / I) / p ≃ S / constantCoeff(I)`.
For a principal ideal, `WittVector.quotientNatCastEquiv` identifies this reduction with
`S / (ξ.coeff 0)`. Frobenius on this reduction is surjective. These calculations are used to
recover the integral tilt of a quotient by a primitive Witt vector.

The construction composes Mathlib's `DoubleQuot.quotQuotEquivComm`,
`WittVector.quotientPEquiv`, and `Ideal.quotientEquiv`.
It does not require `I` to be primitive or principal.

For `I = 0` and any algebra structure on `W(S)` over a commutative ring `R`, such as `R = ℤ_[p]`,
the reduction of the `R`-module `W(S)` modulo `p` is additively `S`
(`WittVector.quotSMulTopPEquiv`, built from `QuotSMulTop.restrictScalarsEquiv`,
`QuotSMulTop.equivQuotSpanSingleton` and `WittVector.quotientPEquiv`); it sends a Witt vector to
its zeroth coordinate (`WittVector.quotSMulTopPEquiv_mk`).

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes,
  https://kskedlaya.org/papers/aws-notes.pdf, §2.3, Definition 2.3.14 and Remark 2.3.16, p. 56.
* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory II: Imperfect period rings*,
  arXiv:1602.06899, Lemma 3.3.7.
-/

public section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [CharP S p] [PerfectRing S p]

/-- **Reduction modulo `p` of the Witt vectors over a base ring.** For a perfect ring `S` of
characteristic `p` and any algebra structure on `W(S)` over a commutative ring `R` (for instance
`R = ℤ_[p]`), reducing the `R`-module `W(S)` modulo `p` gives `S`: it is reducing `W(S)` modulo
the ideal `(p)`, and `W(S) / (p) ≃ S` (`WittVector.quotientPEquiv`). -/
noncomputable def quotSMulTopPEquiv (R : Type*) [CommRing R] [Algebra R (WittVector p S)] :
    QuotSMulTop (p : R) (WittVector p S) ≃+ S :=
  (QuotSMulTop.restrictScalarsEquiv (A := WittVector p S) (p : R)).symm.toAddEquiv.trans <|
    (QuotSMulTop.equivQuotSpanSingleton _).toAddEquiv.trans <|
    ((Ideal.quotEquivOfEq (by rw [map_natCast])).trans quotientPEquiv).toAddEquiv

/-- The reduction modulo `p` sends a Witt vector to its zeroth coordinate. -/
@[simp]
theorem quotSMulTopPEquiv_mk (R : Type*) [CommRing R] [Algebra R (WittVector p S)]
    (x : WittVector p S) : quotSMulTopPEquiv p S R (Submodule.Quotient.mk x) = x.coeff 0 := by
  have h : (QuotSMulTop.restrictScalarsEquiv (A := WittVector p S) (p : R)).symm
      (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, QuotSMulTop.restrictScalarsEquiv_mk]
  -- unfold the three steps; the class of `x` in `QuotSMulTop` is its class in the quotient ring
  simp only [quotSMulTopPEquiv, RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_addEquiv_trans,
    AddEquiv.trans_apply, AddEquiv.coe_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
    LinearEquiv.coe_coe, LinearEquiv.invFun_eq_symm, LinearEquiv.symm_symm, Equiv.coe_fn_mk, h,
    Ideal.Quotient.mk_eq_mk, QuotSMulTop.equivQuotSpanSingleton_mk, RingEquiv.coe_toAddEquiv,
    Ideal.quotEquivOfEq_mk]
  -- `Ideal.Quotient.mk` is `Quot.mk` and `constantCoeff x` is `x.coeff 0`
  exact quotientPEquiv_mk x

end WittVector

namespace Ideal

open WittVector

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- **Reduction modulo `p` of a Witt quotient.** For perfect `S` of characteristic `p`,
`(W(S) / I) / p` is canonically `S / constantCoeff(I)`. -/
noncomputable def wittVectorQuotientPEquiv (I : Ideal (WittVector p S)) :
    (WittVector p S ⧸ I) ⧸ span {(p : WittVector p S ⧸ I)} ≃+*
      S ⧸ I.map constantCoeff :=
  (Ideal.quotEquivOfEq (by simp [Ideal.map_span])).trans
    ((DoubleQuot.quotQuotEquivComm I (span {(p : WittVector p S)})).trans
      (Ideal.quotientEquiv _ _ WittVector.quotientPEquiv (by
        rw [Ideal.map_map]
        exact congrArg (fun f : WittVector p S →+* S ↦ I.map f)
          (RingHom.ext fun x ↦ (WittVector.quotientPEquiv_mk x).symm))))

/-- The reduction isomorphism sends a Witt vector to its zeroth coordinate. -/
@[simp]
theorem wittVectorQuotientPEquiv_mk_mk (I : Ideal (WittVector p S)) (x : WittVector p S) :
    I.wittVectorQuotientPEquiv (Ideal.Quotient.mk _ (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk _ (x.coeff 0) := by
  have h := WittVector.quotientPEquiv_mk x
  simp only [Submodule.Quotient.quot_mk_eq_mk, Ideal.Quotient.mk_eq_mk,
    constantCoeff_apply] at h
  simpa [wittVectorQuotientPEquiv] using
    congrArg (Ideal.Quotient.mk (I.map constantCoeff)) h

/-- The inverse reduction isomorphism sends a scalar to its Teichmüller representative. -/
@[simp]
theorem wittVectorQuotientPEquiv_symm_mk (I : Ideal (WittVector p S)) (s : S) :
    I.wittVectorQuotientPEquiv.symm (Ideal.Quotient.mk _ s) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk I (teichmuller p s)) := by
  apply I.wittVectorQuotientPEquiv.injective
  simp

/-- **Frobenius on the reduction of a Witt quotient is surjective.** This applies, in
particular, to the quotient by any primitive ideal used to construct an untilt. -/
theorem surjective_pow_wittVector_quotient_span_natCast (I : Ideal (WittVector p S)) :
    Function.Surjective (fun x : (WittVector p S ⧸ I) ⧸ span {(p : WittVector p S ⧸ I)} ↦
      x ^ p) := by
  intro x
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I.wittVectorQuotientPEquiv x)
  refine ⟨I.wittVectorQuotientPEquiv.symm
    (Ideal.Quotient.mk _ ((_root_.frobeniusEquiv S p).symm s)), ?_⟩
  apply I.wittVectorQuotientPEquiv.injective
  rw [map_pow, RingEquiv.apply_symm_apply, ← map_pow,
    _root_.frobeniusEquiv_symm_pow_p, hs]

end Ideal

namespace WittVector

open Ideal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- Reduction modulo `p` of the quotient by a Witt vector `ξ` is the quotient of the
coefficient ring by `ξ₀`. This equivalence takes the class of a Witt vector to its zeroth
coordinate. -/
noncomputable def quotientNatCastEquiv (ξ : WittVector p S) :
    (WittVector p S ⧸ span {ξ}) ⧸ span {(p : WittVector p S ⧸ span {ξ})} ≃+*
      S ⧸ span {ξ.coeff 0} :=
  (span {ξ}).wittVectorQuotientPEquiv.trans (quotEquivOfEq (by simp [map_span]))

/-- The reduction equivalence acts by the zeroth Witt coordinate on representatives. -/
@[simp]
theorem quotientNatCastEquiv_mk_mk (ξ x : WittVector p S) :
    ξ.quotientNatCastEquiv (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (x.coeff 0) := by
  simp [quotientNatCastEquiv]

/-- The inverse of `quotientNatCastEquiv` sends the class of `a` to the class of its
Teichmüller lift modulo `ξ` and `p`. -/
@[simp]
theorem quotientNatCastEquiv_symm_mk (ξ : WittVector p S) (a : S) :
    ξ.quotientNatCastEquiv.symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (teichmuller p a)) := by
  rw [RingEquiv.symm_apply_eq, quotientNatCastEquiv_mk_mk, teichmuller_coeff_zero]

/-- The prime `p` is a nonunit in the quotient of `W(S)` by an element whose zeroth
coordinate is a nonunit. -/
theorem not_isUnit_natCast_quotient (ξ : WittVector p S) (hξ₀ : ¬IsUnit (ξ.coeff 0)) :
    ¬IsUnit (p : WittVector p S ⧸ span {ξ}) := by
  have : Nontrivial (S ⧸ span {ξ.coeff 0}) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt span_singleton_eq_top.mp hξ₀)
  have hq : Nontrivial ((WittVector p S ⧸ span {ξ}) ⧸ span {(p : WittVector p S ⧸ span {ξ})}) :=
    ξ.quotientNatCastEquiv.symm.injective.nontrivial
  exact fun hu ↦ Ideal.Quotient.nontrivial_iff.mp hq (span_singleton_eq_top.mpr hu)

end WittVector
