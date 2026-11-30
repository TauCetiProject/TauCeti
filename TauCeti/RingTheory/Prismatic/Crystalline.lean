/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Prismatic.Prism
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Crystalline prisms

A prism `(B, J)` is *crystalline* if `J = (p)` (Bhatt and Scholze, Example 3.3). For a `δ`-ring
`B` in which `p` is a nonzerodivisor and which is derived `p`-complete, `(B, (p))` is a prism:
the ideal `(p)` is isomorphic to `B` since `p` is regular, and `p ∈ (p)`. A crystalline prism is
bounded, since `p = 0` in `B ⧸ (p)`.

The two basic examples are the `p`-adic integers and the Witt vectors of a perfect ring of
characteristic `p`, with the `δ`-structures of `TauCeti.instDeltaRingPadicInt` (Frobenius lift
the identity) and `TauCeti.instDeltaRingWittVector` (Frobenius lift the Witt vector Frobenius).
Both are perfect `δ`-rings (`TauCeti.isPerfect_padicInt`, `TauCeti.isPerfect_wittVector`), so
the prisms `(ℤ_[p], (p))` and `(W(k), (p))` are perfect, and they are bounded.

## Main declarations

* `TauCeti.Prism.crystalline`: the crystalline prism `(B, (p))` of a `p`-regular derived
  `p`-complete `δ`-ring, with `TauCeti.Prism.crystalline_ideal` and
  `TauCeti.Prism.isBounded_crystalline`.
* `TauCeti.Prism.isBounded_of_natCast_mem`: a prism whose ideal contains `p` is bounded.
* `TauCeti.Prism.padicInt`: the prism `(ℤ_[p], (p))`, bounded.
* `TauCeti.Prism.wittVector`: the prism `(W(k), (p))`, bounded.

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

/-- A prism whose ideal contains `p` is bounded: `p = 0` in `B ⧸ I`. -/
theorem isBounded_of_natCast_mem (P : Prism p B) (h : (p : B) ∈ P.ideal) : P.IsBounded :=
  isBounded_of_pow_eq_zero (n := 1) P <| by
    rw [pow_one, ← map_natCast (Ideal.Quotient.mk P.ideal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- The crystalline prism is bounded. -/
theorem isBounded_crystalline (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) : (crystalline hB hc).IsBounded :=
  isBounded_of_natCast_mem _ (Ideal.mem_span_singleton_self _)

end Prism

section PadicInt

/-- The **crystalline prism** `(ℤ_[p], (p))`. -/
def Prism.padicInt : Prism p ℤ_[p] :=
  Prism.crystalline PadicInt.isRegular_natCast_p IsDerivedComplete.of_isAdicComplete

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

/-- The **perfect crystalline prism** `(W(k), (p))`. -/
def Prism.wittVector : Prism p (WittVector p k) :=
  Prism.crystalline (isRegular_iff_mem_nonZeroDivisors.mpr WittVector.p_mem_nonZeroDivisors)
    IsDerivedComplete.of_isAdicComplete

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
