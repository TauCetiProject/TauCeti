/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Prismatic.Log.PrelogPrism

/-!
# Teichmüller prelog prisms

Let `k` be a perfect ring of characteristic `p`. In the `δ`-ring `W(k)` every Teichmüller
representative has `δ [x] = 0` (`TauCeti.delta_teichmuller_wittVector`), so the Teichmüller map
`k → W(k)`, `x ↦ [x]`, a map of multiplicative monoids, carries the rank-one `δ_log`-structure
`δ_log = 0`. Hence every prism `(W(k), I)` becomes a rank-one prelog prism `(W(k), I, k)` with the
Teichmüller prelog structure (Koshikawa, Example 3.4 (3)).

The main example is the perfect prism `(A_inf(A), ker θ) = (W(A♭), ker θ)` of an integral
perfectoid ring `A` (`TauCeti.Prism.ainf`), with the prelog structure `A♭ → W(A♭)`, `x ↦ [x]`.
It is the target of the Kisin map of Breuil–Kisin prelog prisms, `u ↦ [π♭]`.

Restricting the Teichmüller map to a submonoid `S ⊆ k` gives the rank-one prelog prism
`(W(k), I, S)`. For a domain `k` and `S` its nonzerodivisors this is `(W(k), I, k∖{0})`, the prelog
prism `(A_inf, ker θ, O_C♭∖{0})` of Koshikawa, Example 1.3, whose monoid is integral.

## Main definitions

* `TauCeti.PrelogPrism.teichmuller`: the rank-one prelog prism `(W(k), I, k)` with the
  Teichmüller prelog structure, for a prism `(W(k), I)`.
* `TauCeti.PrelogPrism.teichmullerSubmonoid`: its restriction `(W(k), I, S)` to a submonoid
  `S ⊆ k`.

## Main results

* `TauCeti.PrelogPrism.isRankOne_teichmuller`: it has rank one.
* `TauCeti.PrelogPrism.isRankOne_teichmullerSubmonoid`: so does its restriction to a submonoid.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, §3, Example 3.4.
-/

public section

noncomputable section

namespace TauCeti

namespace PrelogPrism

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The **Teichmüller prelog prism** `(W(k), I, k)` of a prism `(W(k), I)`, for a perfect ring `k`
of characteristic `p`: the prelog structure is the Teichmüller map `x ↦ [x]`, and `δ_log = 0`
since `δ [x] = 0` (Koshikawa, Example 3.4 (3)). -/
def teichmuller (P : Prism p (WittVector p k)) :
    PrelogPrism p (WittVector.teichmuller p (R := k)) :=
  ofDeltaEqZero P delta_teichmuller_wittVector

variable (P : Prism p (WittVector p k))

@[simp]
theorem toPrism_teichmuller : (teichmuller P).toPrism = P :=
  toPrism_ofDeltaEqZero P _

/-- The Teichmüller prelog prism has rank one. -/
theorem isRankOne_teichmuller : (teichmuller P).IsRankOne :=
  isRankOne_ofDeltaEqZero P _

@[simp]
theorem deltaLog_teichmuller (x : k) : (teichmuller P).deltaLog x = 0 :=
  (DeltaLogStructure.isRankOne_iff _).1 (isRankOne_teichmuller P) x

/-- The **Teichmüller prelog prism on a submonoid** `S ⊆ k`: the rank-one prelog prism
`(W(k), I, S)` of a prism `(W(k), I)`, with prelog structure `x ↦ [x]` on `S` and `δ_log = 0`. For
a domain `k` and `S = nonZeroDivisors k` it is `(W(k), I, k∖{0})`, the prelog prism
`(A_inf, ker θ, O_C♭∖{0})` of Koshikawa, Example 1.3. -/
def teichmullerSubmonoid (S : Submonoid k) :
    PrelogPrism p ((WittVector.teichmuller p (R := k)).comp S.subtype) :=
  ofDeltaEqZero P fun x ↦ delta_teichmuller_wittVector (x : k)

@[simp]
theorem toPrism_teichmullerSubmonoid (S : Submonoid k) : (teichmullerSubmonoid P S).toPrism = P :=
  toPrism_ofDeltaEqZero P _

/-- The Teichmüller prelog prism on a submonoid has rank one. -/
theorem isRankOne_teichmullerSubmonoid (S : Submonoid k) :
    (teichmullerSubmonoid P S).IsRankOne :=
  isRankOne_ofDeltaEqZero P _

@[simp]
theorem deltaLog_teichmullerSubmonoid (S : Submonoid k) (x : S) :
    (teichmullerSubmonoid P S).deltaLog x = 0 :=
  (DeltaLogStructure.isRankOne_iff _).1 (isRankOne_teichmullerSubmonoid P S) x

end PrelogPrism

end TauCeti
