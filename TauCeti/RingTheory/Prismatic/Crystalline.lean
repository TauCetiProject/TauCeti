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
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.Prismatic.Bounded
import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Crystalline prisms

A prism `(B, J)` is *crystalline* if `J = (p)` (Bhatt and Scholze, Example 3.3). For a `δ`-ring
`B` in which `p` is a nonzerodivisor and which is derived `p`-complete, `(B, (p))` is a prism:
the ideal `(p)` is isomorphic to `B` since `p` is regular, and `p ∈ (p)`. A crystalline prism is
bounded, since `p = 0` in `B ⧸ (p)`. Conversely every crystalline prism is of this form: its
generator `p` is a nonzerodivisor, as is the generator of any oriented prism, and `B` is derived
`(p, (p)) = (p)`-complete. So crystalline prisms on `B` are exactly the prism `(B, (p))` for `B`
`p`-regular and derived `p`-complete.

The two basic examples are the `p`-adic integers and the Witt vectors of a perfect ring of
characteristic `p`, with the `δ`-structures of `TauCeti.instDeltaRingPadicInt` (Frobenius lift
the identity) and `TauCeti.instDeltaRingWittVector` (Frobenius lift the Witt vector Frobenius).
Both are perfect `δ`-rings (`TauCeti.isPerfect_padicInt`, `TauCeti.isPerfect_wittVector`), so
the prisms `(ℤ_[p], (p))` and `(W(k), (p))` are perfect, and they are bounded.

## Main declarations

* `TauCeti.Prism.crystalline`: the crystalline prism `(B, (p))` of a `p`-regular derived
  `p`-complete `δ`-ring, with `TauCeti.Prism.crystalline_ideal` and
  `TauCeti.Prism.isBounded_crystalline`.
* `TauCeti.Prism.isCrystalline_crystalline`: the crystalline prism is crystalline.
* `TauCeti.Prism.IsCrystalline.isRegular_natCast`, `TauCeti.Prism.IsCrystalline.isDerivedComplete`
  and `TauCeti.Prism.IsCrystalline.eq_crystalline`: a crystalline prism `(B, J)` has `p` a
  nonzerodivisor, `B` derived `p`-complete, and is the crystalline prism of `B`.
* `TauCeti.Prism.isCrystalline_iff_exists_eq_crystalline`: the characterization.
* `TauCeti.Prism.IsCrystalline.isAdicComplete`: the ring of a crystalline prism is classically
  `p`-adically complete, by `TauCeti.Prism.isAdicComplete_ideal`.
* `TauCeti.Prism.IsCrystalline.not_isTransversal`: a crystalline prism on a nonzero ring is not
  transversal.
* `TauCeti.Prism.padicInt`: the prism `(ℤ_[p], (p))`, bounded and crystalline.
* `TauCeti.Prism.wittVector`: the prism `(W(k), (p))`, bounded and crystalline.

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
which is derived `p`-complete (Bhatt and Scholze, Example 3.3): the prism of the distinguished
element `p`. -/
def crystalline (hB : IsRegular (p : B)) (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) :
    Prism p B :=
  ofIsDistinguished hB
    (isDistinguished_natCast_self (hc.le_jacobson (Ideal.mem_span_singleton_self _)))
    (by rwa [sup_idem])

/-- The ideal of the crystalline prism is `(p)`. -/
@[simp]
theorem crystalline_ideal (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) :
    (crystalline hB hc).ideal = Ideal.span {(p : B)} :=
  ofIsDistinguished_ideal _ _ _

/-- The crystalline prism is bounded. -/
theorem isBounded_crystalline (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) : (crystalline hB hc).IsBounded :=
  isBounded_of_natCast_mem _ (crystalline_ideal hB hc ▸ Ideal.mem_span_singleton_self _)

/-- The crystalline prism is crystalline. -/
theorem isCrystalline_crystalline (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) : (crystalline hB hc).IsCrystalline :=
  (isCrystalline_iff _).2 (crystalline_ideal hB hc)

namespace IsCrystalline

variable {P : Prism p B} (h : P.IsCrystalline)
include h

/-- **In a crystalline prism `p` is a nonzerodivisor**: it generates the ideal of the prism. -/
theorem isRegular_natCast : IsRegular (p : B) := by
  simpa using (Orientation.crystalline h).isRegular

/-- The ring of a crystalline prism is derived `p`-complete. -/
theorem isDerivedComplete : IsDerivedComplete (Ideal.span {(p : B)}) B := by
  have hc := P.isDerivedComplete
  rwa [P.isCrystalline_iff.mp h, sup_idem] at hc

/-- **The ring of a crystalline prism is classically `p`-adically complete**, as the ring of any
prism is classically complete for the ideal of the prism. -/
theorem isAdicComplete : IsAdicComplete (Ideal.span {(p : B)}) B := by
  simpa only [P.isCrystalline_iff.mp h] using P.isAdicComplete_ideal

/-- **A crystalline prism is the crystalline prism of its ring.** -/
theorem eq_crystalline : P = crystalline h.isRegular_natCast h.isDerivedComplete :=
  Prism.ext ((P.isCrystalline_iff.mp h).trans (crystalline_ideal _ _).symm)

/-- A crystalline prism `(B, (p))` with `B` nonzero is not transversal: `p` vanishes on
`B ⧸ (p)`, which is nonzero. -/
theorem not_isTransversal [Nontrivial B] : ¬ P.IsTransversal := fun hP ↦ by
  rw [isTransversal_iff_isSMulRegular, isSMulRegular_quotient_iff_mem_of_smul_mem] at hP
  have h1 : (1 : B) ∈ P.ideal := hP 1 <| by
    rw [P.isCrystalline_iff.mp h, smul_eq_mul, mul_one]
    exact Ideal.mem_span_singleton_self _
  exact (Ring.jacobson_lt_top B).ne ((Ideal.eq_top_iff_one _).mpr (P.ideal_le_jacobson h1))

end IsCrystalline

/-- **Crystalline prisms are exactly the prisms `(B, (p))`** for `B` a `δ`-ring in which `p` is a
nonzerodivisor and which is derived `p`-complete. -/
theorem isCrystalline_iff_exists_eq_crystalline (P : Prism p B) :
    P.IsCrystalline ↔ ∃ (hB : IsRegular (p : B))
      (hc : IsDerivedComplete (Ideal.span {(p : B)}) B), P = crystalline hB hc :=
  ⟨fun h ↦ ⟨h.isRegular_natCast, h.isDerivedComplete, h.eq_crystalline⟩,
    fun ⟨hB, hc, hP⟩ ↦ hP ▸ isCrystalline_crystalline hB hc⟩

end Prism

section PadicInt

/-- The **crystalline prism** `(ℤ_[p], (p))`. -/
def Prism.padicInt : Prism p ℤ_[p] :=
  Prism.crystalline PadicInt.isRegular_natCast_p IsDerivedComplete.of_isAdicComplete

/-- The ideal of the prism `(ℤ_[p], (p))` is `(p)`. -/
@[simp]
theorem Prism.padicInt_ideal : (Prism.padicInt (p := p)).ideal = Ideal.span {(p : ℤ_[p])} :=
  Prism.crystalline_ideal _ _

/-- The prism `(ℤ_[p], (p))` is bounded. -/
theorem Prism.isBounded_padicInt : (Prism.padicInt (p := p)).IsBounded :=
  Prism.isBounded_crystalline _ _

/-- The prism `(ℤ_[p], (p))` is crystalline. -/
theorem Prism.isCrystalline_padicInt : (Prism.padicInt (p := p)).IsCrystalline :=
  Prism.isCrystalline_crystalline _ _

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
  Prism.crystalline_ideal _ _

/-- The prism `(W(k), (p))` is bounded. -/
theorem Prism.isBounded_wittVector : (Prism.wittVector (p := p) (k := k)).IsBounded :=
  Prism.isBounded_crystalline _ _

/-- The prism `(W(k), (p))` is crystalline. -/
theorem Prism.isCrystalline_wittVector : (Prism.wittVector (p := p) (k := k)).IsCrystalline :=
  Prism.isCrystalline_crystalline _ _

end WittVector

end TauCeti
