/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Cofinal
public import Mathlib.Order.Max
public import TauCeti.Order.PFilter.Iic
import TauCeti.SetTheory.Forcing.ChainCondition

/-!
# Atomless preorders of forcing conditions

A preorder `P` of forcing conditions, smaller conditions being stronger, is *atomless* when every
condition has two incompatible strengthenings (`TauCeti.Forcing.IsAtomless`). This is the
property that makes forcing add something new: in an atomless preorder no filter meets every dense
set, because the conditions outside a filter are dense
(`TauCeti.Forcing.IsAtomless.isCoinitial_compl`). Conversely, if some condition `p` has pairwise
compatible strengthenings, the conditions above `p` in the separative sense form a filter meeting
every dense set. So `P` is atomless exactly when no filter is generic for all of its dense sets
(`TauCeti.Forcing.isAtomless_iff_forall_not_isGeneric`).

Atomlessness is invariant under the constructions that do not change the forcing:

* along a dense map, that is a monotone map with dense range reflecting compatibility, a preorder
  is atomless exactly when its target is; in particular atomlessness is invariant under order
  isomorphisms;
* `P` is atomless exactly when its restriction `Set.Iic p` below every condition `p` is.

Equivalently, the pairs of incompatible conditions are dense in `P × P`; in product forcing this
dense set keeps the two coordinates of a generic filter apart. An atomless preorder has no minimal
condition. The converse fails: in the tails preorder `ℕᵒᵈ`,
with larger numbers stronger, no condition is minimal, yet any two conditions are compatible.

## Main declarations

* `TauCeti.Forcing.IsAtomless`: every condition has two incompatible strengthenings.
* `TauCeti.Forcing.IsAtomless.noMinOrder`: an atomless preorder has no minimal condition.
* `TauCeti.Forcing.isAtomless_iff_isCoinitial_setOf_not_compatible`: atomlessness as density of
  the incompatible pairs in `P × P`.
* `TauCeti.Forcing.isAtomless_iff_of_isCoinitial_range`, `OrderIso.isAtomless_iff`: invariance
  under dense maps and order isomorphisms.
* `TauCeti.Forcing.isAtomless_Iic_iff`, `TauCeti.Forcing.isAtomless_iff_forall_isAtomless_Iic`:
  atomlessness below a condition.
* `TauCeti.Forcing.IsAtomless.isCoinitial_compl`,
  `TauCeti.Forcing.isAtomless_iff_forall_not_isGeneric`: atomlessness and filters meeting every
  dense set.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (no filter of an atomless preorder meets every dense set).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

open Set Order

namespace TauCeti.Forcing

variable {P Q : Type*} [Preorder P] [Preorder Q]

variable (P) in
/-- A preorder of forcing conditions is *atomless* when every condition has two incompatible
strengthenings, that is, two strengthenings with no common strengthening. -/
def IsAtomless : Prop :=
  ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬∃ s, s ≤ q ∧ s ≤ r

/-- Atomlessness, restated. The body of `TauCeti.Forcing.IsAtomless` is not exposed outside this
module. -/
theorem isAtomless_iff : IsAtomless P ↔ ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ¬∃ s, s ≤ q ∧ s ≤ r :=
  Iff.rfl

/-- Equivalently, the pairs of incompatible conditions are dense in `P × P`; in product forcing this
dense set keeps the two coordinates of a generic filter apart. An atomless preorder has no minimal
condition. The converse fails for the tails preorder
`ℕᵒᵈ`, in which any two conditions are compatible. -/
theorem IsAtomless.noMinOrder (h : IsAtomless P) : NoMinOrder P where
  exists_lt p := by
    obtain ⟨q, hqp, r, hrp, hqr⟩ := h p
    exact ⟨q, lt_of_le_not_ge hqp fun hpq ↦ hqr ⟨r, hrp.trans hpq, le_rfl⟩⟩

/-- A preorder is atomless exactly when the pairs of incompatible conditions are dense in `P × P`.
A pair `(q, r)` of incompatible strengthenings of `p` lies below `(p, p)`; conversely, below any
pair, two incompatible strengthenings of a common strengthening of its coordinates form an
incompatible pair. In product forcing this dense set separates the two coordinates
(`Order.PFilter.not_isGeneric_prod_self`). -/
theorem isAtomless_iff_isCoinitial_setOf_not_compatible :
    IsAtomless P ↔ IsCoinitial {x : P × P | ¬∃ r, r ≤ x.1 ∧ r ≤ x.2} := by
  refine ⟨fun h x ↦ ?_, fun h p ↦ ?_⟩
  · by_cases hx : ∃ r, r ≤ x.1 ∧ r ≤ x.2
    · obtain ⟨r, hr₁, hr₂⟩ := hx
      obtain ⟨q, hqr, q', hq'r, hqq'⟩ := h r
      exact ⟨(q, q'), hqq', hqr.trans hr₁, hq'r.trans hr₂⟩
    · exact ⟨x, hx, le_rfl⟩
  · obtain ⟨x, hx, hx₁, hx₂⟩ := h (p, p)
    exact ⟨x.1, hx₁, x.2, hx₂, hx⟩

/-! ### Invariance -/

/-- **Atomlessness along a dense map.** For a monotone map `f : P → Q` with dense range which
reflects compatibility, `P` is atomless exactly when `Q` is. -/
theorem isAtomless_iff_of_isCoinitial_range {f : P → Q} (hf : Monotone f)
    (hc : ∀ p q, (∃ r, r ≤ f p ∧ r ≤ f q) → ∃ r, r ≤ p ∧ r ≤ q)
    (hd : IsCoinitial (range f)) : IsAtomless P ↔ IsAtomless Q := by
  refine ⟨fun h q ↦ ?_, fun h p ↦ ?_⟩
  · -- Two incompatible strengthenings of a condition `p` with `f p ≤ q` have incompatible images.
    obtain ⟨p, hp⟩ := exists_range_iff.1 (hd q)
    obtain ⟨p₁, hp₁, p₂, hp₂, h₁₂⟩ := h p
    exact ⟨f p₁, (hf hp₁).trans hp, f p₂, (hf hp₂).trans hp, fun hs ↦ h₁₂ (hc p₁ p₂ hs)⟩
  · -- Below each strengthening `q` of `f p` lies the image of a strengthening of `p`: some
    -- `f p'` lies below `q`, so `p'` is compatible with `p`.
    have hle (q : Q) (hq : q ≤ f p) : ∃ p' ≤ p, f p' ≤ q := by
      obtain ⟨p', hp'⟩ := exists_range_iff.1 (hd q)
      obtain ⟨r, hrp', hrp⟩ := hc p' p ⟨f p', le_rfl, hp'.trans hq⟩
      exact ⟨r, hrp, (hf hrp').trans hp'⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, h₁₂⟩ := h (f p)
    obtain ⟨p₁, hp₁, hfp₁⟩ := hle q₁ hq₁
    obtain ⟨p₂, hp₂, hfp₂⟩ := hle q₂ hq₂
    exact ⟨p₁, hp₁, p₂, hp₂, fun ⟨s, hs₁, hs₂⟩ ↦
      h₁₂ ⟨f s, (hf hs₁).trans hfp₁, (hf hs₂).trans hfp₂⟩⟩

/-- Atomlessness is invariant under order isomorphisms. -/
theorem _root_.OrderIso.isAtomless_iff (e : P ≃o Q) : IsAtomless P ↔ IsAtomless Q :=
  isAtomless_iff_of_isCoinitial_range e.monotone
    (reflect_compatible_of_map_le e.symm.monotone fun p ↦ (e.symm_apply_apply p).le)
    (e.range_eq ▸ .univ)

/-! ### Atomlessness below a condition -/

/-- The restriction of `P` below `p` is atomless exactly when every condition below `p` has two
incompatible strengthenings. -/
theorem isAtomless_Iic_iff {p : P} :
    IsAtomless (Iic p) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ s ≤ q, ¬∃ t, t ≤ r ∧ t ≤ s := by
  refine ⟨fun h q hq ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨r, hr, s, hs, hrs⟩ := h ⟨q, hq⟩
    exact ⟨r, Subtype.coe_le_coe.2 hr, s, Subtype.coe_le_coe.2 hs,
      fun hc ↦ hrs (Set.Iic.exists_le_le_iff.2 hc)⟩
  · obtain ⟨r, hr, s, hs, hrs⟩ := h q q.property
    exact ⟨⟨r, hr.trans q.property⟩, Subtype.coe_le_coe.1 hr, ⟨s, hs.trans q.property⟩,
      Subtype.coe_le_coe.1 hs, fun hc ↦ hrs (Set.Iic.exists_le_le_iff.1 hc)⟩

/-- The restriction of an atomless preorder below a condition is atomless. -/
theorem IsAtomless.Iic (h : IsAtomless P) (p : P) : IsAtomless (Iic p) :=
  isAtomless_Iic_iff.2 fun q _ ↦ h q

/-- A preorder is atomless exactly when its restriction below every condition is. -/
theorem isAtomless_iff_forall_isAtomless_Iic : IsAtomless P ↔ ∀ p : P, IsAtomless (Iic p) :=
  ⟨fun h p ↦ h.Iic p, fun h p ↦ isAtomless_Iic_iff.1 (h p) p le_rfl⟩

/-! ### Atomlessness and generic filters -/

/-- In an atomless preorder the conditions outside a filter are dense: of two incompatible
strengthenings of a condition, at most one lies in the filter. -/
theorem IsAtomless.isCoinitial_compl (h : IsAtomless P) (G : PFilter P) :
    IsCoinitial (G : Set P)ᶜ := by
  intro p
  obtain ⟨q, hqp, r, hrp, hqr⟩ := h p
  by_cases hq : q ∈ G
  · refine ⟨r, fun hr ↦ ?_, hrp⟩
    obtain ⟨s, -, hsq, hsr⟩ := G.directed q hq r hr
    exact hqr ⟨s, hsq, hsr⟩
  · exact ⟨q, hq, hqp⟩

/-- In an atomless preorder no filter meets every dense set. -/
theorem IsAtomless.not_isGeneric (h : IsAtomless P) (G : PFilter P) :
    ¬G.IsGeneric {D | IsCoinitial D} := fun hG ↦
  let ⟨_, hp, hpG⟩ := hG.exists_mem (h.isCoinitial_compl G)
  hpG hp

/-- **Atomlessness and generic filters.** A preorder is atomless exactly when no filter meets every
dense set. If a condition `p` has pairwise compatible strengthenings, the conditions `q` such that
every strengthening of `p` is compatible with `q` form a filter, and it contains every condition
below `p`, so it meets every dense set. -/
theorem isAtomless_iff_forall_not_isGeneric :
    IsAtomless P ↔ ∀ G : PFilter P, ¬G.IsGeneric {D | IsCoinitial D} := by
  refine ⟨fun h G ↦ h.not_isGeneric G, fun h ↦ by_contra fun hP ↦ ?_⟩
  rw [isAtomless_iff] at hP
  push Not at hP
  obtain ⟨p, hp⟩ := hP
  have hG : IsPFilter {q : P | ∀ r ≤ p, ∃ s, s ≤ r ∧ s ≤ q} := by
    refine isPFilter_iff.2 ⟨⟨p, fun r hr ↦ ⟨r, le_rfl, hr⟩⟩, fun a ha b hb ↦ ?_,
      fun a b hab ha r hr ↦ (ha r hr).imp fun s hs ↦ ⟨hs.1, hs.2.trans hab⟩⟩
    -- A common strengthening `t` of `a` and `b` below `p` is again in the set, since every
    -- strengthening of `p` is compatible with it.
    obtain ⟨s, hsp, hsa⟩ := ha p le_rfl
    obtain ⟨t, hts, htb⟩ := hb s hsp
    exact ⟨t, fun r hr ↦ hp r hr t (hts.trans hsp), hts.trans hsa, htb⟩
  refine h hG.toPFilter (PFilter.isGeneric_iff.2 fun D hD ↦ ?_)
  obtain ⟨d, hdD, hdp⟩ := hD p
  exact ⟨d, hG.mem_toPFilter.2 fun r hr ↦ hp r hr d hdp, hdD⟩

end TauCeti.Forcing
