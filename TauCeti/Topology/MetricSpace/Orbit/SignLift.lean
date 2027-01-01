/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Orbit.IntUnits
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Continuous local lifts of two-valued maps

For a normed real vector space, a map into vectors modulo sign is continuous exactly when
its magnitude is continuous and it admits continuous local lifts wherever it is nonzero.
Indeed the only vector fixed by negation is zero, and distance to its orbit is the norm
by `MulAction.orbitRel.Quotient.dist_mk_mk_eq_min_neg`.

We allow arbitrary isometric sign actions by testing distance to each fixed point.
At a two-element orbit the lift can start at either prescribed representative.
-/

public section

open Set Topology

namespace MulAction.orbitRel.Quotient

variable {M X : Type*} [TopologicalSpace M]

/-- A continuous map into a sign quotient lifts locally through any representative
that is moved by the involution. -/
theorem exists_continuousOn_lift_of_neg_one_smul_ne [TopologicalSpace X] [T2Space X]
    [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
    {v : M → orbitRel.Quotient ℤˣ X} (hv : Continuous v) {p : M} {x : X}
    (hp : v p = ⟦x⟧) (hx : (-1 : ℤˣ) • x ≠ x) :
    ∃ U ∈ 𝓝 p, ∃ f : M → X, f p = x ∧ ContinuousOn f U ∧ ∀ y ∈ U, v y = ⟦f y⟧ := by
  obtain ⟨A, B, hA, hB, hxA, hxB, hd⟩ := t2_separation hx.symm
  let S := A ∩ (fun y : X ↦ (-1 : ℤˣ) • y) ⁻¹' B
  have hs : IsOpen S := hA.inter (hB.preimage (continuous_const_smul _))
  have hxs : x ∈ S := ⟨hxA, hxB⟩
  let q := Quotient.mk (orbitRel ℤˣ X)
  have hi : InjOn q S := by
    intro a ha b hb hab
    obtain ⟨g, hg⟩ := Quotient.exact hab
    obtain rfl | rfl := Int.units_eq_one_or g
    · simpa using hg.symm
    · exact (disjoint_left.mp hd ha.1 (hg ▸ hb.2)).elim
  let : Nonempty X := ⟨x⟩
  let e := OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv q S)
    continuous_quot_mk.continuousOn isOpenMap_quotient_mk'_mul hs
  have ht : v p ∈ e.target := hp.symm ▸ e.map_source hxs
  refine ⟨v ⁻¹' e.target, (e.open_target.preimage hv).mem_nhds ht, e.invFun ∘ v,
    ?_, e.continuousOn_invFun.comp hv.continuousOn (mapsTo_preimage _ _), ?_⟩
  · rw [Function.comp_apply, hp]
    exact e.left_inv hxs
  · exact fun y hy ↦ (e.right_inv hy).symm

/-- Continuity of a two-valued map is detected by distances to fixed orbits and
continuous local lifts at the remaining orbits. -/
theorem continuous_iff_dist_and_local_lift [MetricSpace X] [MulAction ℤˣ X]
    [IsIsometricSMul ℤˣ X] {v : M → orbitRel.Quotient ℤˣ X} :
    Continuous v ↔
      (∀ x : X, (-1 : ℤˣ) • x = x → Continuous fun y ↦ dist (v y) ⟦x⟧) ∧
      ∀ p : M, ∀ x : X, v p = ⟦x⟧ → (-1 : ℤˣ) • x ≠ x →
        ∃ U ∈ 𝓝 p, ∃ f : M → X, f p = x ∧ ContinuousOn f U ∧ ∀ y ∈ U, v y = ⟦f y⟧ := by
  constructor
  · exact fun hv ↦ ⟨fun _ _ ↦ hv.dist continuous_const,
      fun _ _ ↦ exists_continuousOn_lift_of_neg_one_smul_ne hv⟩
  rintro ⟨hd, hl⟩
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨x, hx⟩ := Quotient.exists_rep (v p)
  by_cases h : (-1 : ℤˣ) • x = x
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hx, dist_self] using (hd x h).tendsto p
  · obtain ⟨U, hU, f, -, hf, he⟩ := hl p x hx.symm h
    have hc := (continuous_quot_mk (r := orbitRel ℤˣ X)).continuousAt.comp
      (hf.continuousAt hU)
    exact hc.congr (Filter.eventually_of_mem hU fun y hy ↦ (he y hy).symm)

end MulAction.orbitRel.Quotient
