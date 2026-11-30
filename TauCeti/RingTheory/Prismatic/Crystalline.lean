/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.Prismatic.Prism
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Crystalline prisms

A prism `(B, J)` is *crystalline* if `J = (p)` (Bhatt and Scholze, Example 3.3). For a `δ`-ring
`B` in which `p` is a nonzerodivisor and which is derived `p`-complete, `(B, (p))` is a prism:
the ideal `(p)` is isomorphic to `B` since `p` is regular, and `p ∈ (p)`. A crystalline prism is
bounded, since `p = 0` in `B ⧸ (p)`.

The two basic examples are the `p`-adic integers and the Witt vectors of a perfect ring of
characteristic `p`. A Frobenius lift on a ring in which `p` is a nonzerodivisor determines the
`δ`-structure (`TauCeti.DeltaRing.ofFrobeniusLift`):

* on `ℤ_[p]` the identity is a Frobenius lift, as `x ^ p ≡ x` modulo `p` by Fermat's little
  theorem in `ℤ_[p] ⧸ (p) = ℤ/p`; the resulting prism `(ℤ_[p], (p))` is perfect and bounded;
* on `W(k)`, for a perfect ring `k` of characteristic `p`, the Witt vector Frobenius is a Frobenius
  lift, since both sides of `F x ≡ x ^ p` have zeroth coordinate `x₀ ^ p`; the resulting prism
  `(W(k), (p))` is perfect, since the Witt vector Frobenius is bijective.

## Main declarations

* `TauCeti.Prism.crystalline`: the crystalline prism `(B, (p))` of a `p`-regular derived
  `p`-complete `δ`-ring, with `TauCeti.Prism.crystalline_ideal` and
  `TauCeti.Prism.isBounded_crystalline`.
* `TauCeti.instDeltaRingPadicInt`, `TauCeti.frobenius_padicInt`, `TauCeti.isPerfect_padicInt`,
  `TauCeti.Prism.padicInt`: the prism `(ℤ_[p], (p))`, perfect and bounded.
* `TauCeti.instDeltaRingWittVector`, `TauCeti.frobenius_wittVector`,
  `TauCeti.isPerfect_wittVector`, `TauCeti.Prism.wittVector`: the perfect prism `(W(k), (p))`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 3.3.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime]

namespace Prism

variable {B : Type*} [CommRing B] [DeltaRing p B]

/-- The **crystalline prism** `(B, (p))` of a `δ`-ring `B` in which `p` is a nonzerodivisor and
which is derived `p`-complete (Bhatt and Scholze, Example 3.3). -/
def crystalline (hB : IsRegular (p : B)) (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) :
    Prism p B where
  ideal := Ideal.span {(p : B)}
  invertible := Module.Invertible.congr (LinearEquiv.toSpanSingletonOfInjective (p : B) hB.right)
  isDerivedComplete := by rwa [sup_idem]
  natCast_mem_sup := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

/-- The ideal of the crystalline prism is `(p)`. -/
@[simp]
theorem crystalline_ideal (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) :
    (crystalline hB hc).ideal = Ideal.span {(p : B)} :=
  (rfl)

/-- A prism whose ideal is `(p)` is bounded: `p = 0` in `B ⧸ (p)`. -/
theorem isBounded_of_ideal_eq (P : Prism p B) (h : P.ideal = Ideal.span {(p : B)}) :
    P.IsBounded :=
  isBounded_of_pow_eq_zero (n := 1) P <| by
    rw [pow_one, ← map_natCast (Ideal.Quotient.mk P.ideal), Ideal.Quotient.eq_zero_iff_mem, h]
    exact Ideal.mem_span_singleton_self _

/-- The crystalline prism is bounded. -/
theorem isBounded_crystalline (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) : (crystalline hB hc).IsBounded :=
  isBounded_of_ideal_eq _ (crystalline_ideal hB hc)

end Prism

section PadicInt

/-- `p` is a nonzerodivisor in `ℤ_[p]`. -/
theorem isRegular_natCast_padicInt : IsRegular (p : ℤ_[p]) :=
  IsRegular.of_ne_zero' (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- The identity of `ℤ_[p]` is a Frobenius lift: `x ^ p ≡ x` modulo `p`. -/
theorem isFrobeniusLift_id_padicInt : IsFrobeniusLift p (RingHom.id ℤ_[p]) := by
  refine (isFrobeniusLift_iff _).mpr fun x ↦ ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_sub, map_pow, RingHom.id_apply, ZMod.pow_card, sub_self]

/-- The `δ`-structure on `ℤ_[p]` whose Frobenius lift is the identity. -/
noncomputable instance instDeltaRingPadicInt : DeltaRing p ℤ_[p] :=
  ofFrobeniusLift isRegular_natCast_padicInt _ isFrobeniusLift_id_padicInt

/-- The Frobenius lift of `ℤ_[p]` is the identity. -/
theorem frobenius_padicInt : frobenius p ℤ_[p] = RingHom.id ℤ_[p] :=
  frobenius_ofFrobeniusLift isRegular_natCast_padicInt _ isFrobeniusLift_id_padicInt

/-- `ℤ_[p]` is a perfect `δ`-ring. -/
theorem isPerfect_padicInt : IsPerfect p ℤ_[p] := by
  rw [isPerfect_iff, frobenius_padicInt]
  exact Function.bijective_id

/-- The **crystalline prism** `(ℤ_[p], (p))`. -/
def Prism.padicInt : Prism p ℤ_[p] :=
  Prism.crystalline isRegular_natCast_padicInt IsDerivedComplete.of_isAdicComplete

/-- The ideal of the prism `(ℤ_[p], (p))` is `(p)`. -/
@[simp]
theorem Prism.padicInt_ideal : (Prism.padicInt (p := p)).ideal = Ideal.span {(p : ℤ_[p])} :=
  (rfl)

/-- The prism `(ℤ_[p], (p))` is bounded. -/
theorem Prism.isBounded_padicInt : (Prism.padicInt (p := p)).IsBounded :=
  Prism.isBounded_crystalline _ _

end PadicInt

section WittVector

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- `p` is a nonzerodivisor in the Witt vectors of a perfect ring of characteristic `p`. -/
theorem isRegular_natCast_wittVector : IsRegular (p : WittVector p k) :=
  have hr : IsRightRegular (p : WittVector p k) := fun x y h ↦ by
    rw [← sub_eq_zero]
    exact WittVector.eq_zero_of_p_mul_eq_zero (x - y) (by rw [sub_mul]; exact sub_eq_zero.mpr h)
  ⟨fun x y h ↦ hr (by simpa only [mul_comm] using h), hr⟩

/-- The Witt vector Frobenius is a Frobenius lift: `F x ≡ x ^ p` modulo `p`, as both sides have
zeroth coordinate `x₀ ^ p`. -/
theorem isFrobeniusLift_wittVectorFrobenius :
    IsFrobeniusLift p (WittVector.frobenius : WittVector p k →+* _) := by
  refine (isFrobeniusLift_iff _).mpr fun x ↦ ?_
  rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
    map_pow, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.coeff_frobenius_charP, sub_self]

/-- The `δ`-structure on `W(k)` whose Frobenius lift is the Witt vector Frobenius. -/
noncomputable instance instDeltaRingWittVector : DeltaRing p (WittVector p k) :=
  ofFrobeniusLift isRegular_natCast_wittVector _ isFrobeniusLift_wittVectorFrobenius

/-- The Frobenius lift of `W(k)` is the Witt vector Frobenius. -/
theorem frobenius_wittVector : frobenius p (WittVector p k) = WittVector.frobenius :=
  frobenius_ofFrobeniusLift isRegular_natCast_wittVector _ isFrobeniusLift_wittVectorFrobenius

/-- `W(k)` is a perfect `δ`-ring. -/
theorem isPerfect_wittVector : IsPerfect p (WittVector p k) := by
  rw [isPerfect_iff, frobenius_wittVector]
  exact WittVector.frobenius_bijective p k

/-- The **perfect crystalline prism** `(W(k), (p))`. -/
def Prism.wittVector : Prism p (WittVector p k) :=
  Prism.crystalline isRegular_natCast_wittVector IsDerivedComplete.of_isAdicComplete

/-- The ideal of the prism `(W(k), (p))` is `(p)`. -/
@[simp]
theorem Prism.wittVector_ideal :
    (Prism.wittVector (p := p) (k := k)).ideal = Ideal.span {(p : WittVector p k)} :=
  (rfl)

/-- The prism `(W(k), (p))` is bounded. -/
theorem Prism.isBounded_wittVector : (Prism.wittVector (p := p) (k := k)).IsBounded :=
  Prism.isBounded_crystalline _ _

end WittVector

end TauCeti
