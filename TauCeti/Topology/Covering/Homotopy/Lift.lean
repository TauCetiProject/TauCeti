/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Homotopy.OfApplyZero

/-!
# Homotopy lifting with a prescribed initial lift

The endpoint of a lifted homotopy is a lift of the terminal map that is homotopic to the
prescribed initial lift. On a preconnected domain, a homotopy between projected maps gives a
homotopy to a prescribed target lift from either the source lift or its deck translate. This
uses the hypothesis that for each point in the covering space, every point of its fiber is
either that point or its image under the prescribed deck transformation.

When two annulus rim maps have homotopic projections in an orientation double cover, one of
the two lifts of the source projection is homotopic to the chosen target lift.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107,
  Theorems 3.3 and 3.4.
-/

public section

namespace IsCoveringMap

universe u v w

variable {A : Type u} [TopologicalSpace A] {E : Type v} [TopologicalSpace E]
  {X : Type w} [TopologicalSpace X]

/-- Given a continuous lift of the initial map of a homotopy, there is a continuous lift of the
terminal map that is homotopic to the initial lift. -/
theorem exists_homotopic_lift {p : E → X} (hp : IsCoveringMap p)
    {f g : C(A, X)} (hfg : f.Homotopic g) (u : C(A, E)) (hu : p ∘ u = f) :
    ∃ v : C(A, E), p ∘ v = g ∧ u.Homotopic v := by
  obtain ⟨H⟩ := hfg
  have hzero (a : A) : H.toContinuousMap (0, a) = p (u a) :=
    (H.apply_zero a).trans (congr_fun hu a).symm
  let L := hp.liftHomotopy H.toContinuousMap u hzero
  refine ⟨L.curry 1, ?_,
    ⟨ContinuousMap.Homotopy.ofApplyZero L (hp.liftHomotopy_zero _ _ hzero)⟩⟩
  funext a
  rw [Function.comp_apply, ContinuousMap.curry_apply]
  exact (congr_fun (hp.liftHomotopy_lifts _ _ hzero) (1, a)).trans (H.apply_one a)

/-- Homotopic maps admit continuous lifts through a covering simultaneously. -/
theorem exists_lift_iff_of_homotopic {p : E → X} (hp : IsCoveringMap p)
    {f g : C(A, X)} (hfg : f.Homotopic g) :
    (∃ u : C(A, E), p ∘ u = f) ↔ ∃ v : C(A, E), p ∘ v = g := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv, _⟩ := hp.exists_homotopic_lift hfg u hu
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu, _⟩ := hp.exists_homotopic_lift hfg.symm v hv
    exact ⟨u, hu⟩

/-- If the domain is preconnected and any two points of a fiber agree or are related by `τ`,
a homotopy of the projections of `u` and `v` gives a homotopy to `v` from either `u` or its
deck translate. -/
theorem homotopic_or_deck_comp_of_homotopic_projection [PreconnectedSpace A]
    {p : C(E, X)} (hp : IsCoveringMap p) (τ : deck p)
    (hfib : ∀ x y, p x = p y → y = x ∨ y = (τ : E ≃ₜ E) x)
    (u v : C(A, E)) (H : (p.comp u).Homotopic (p.comp v)) :
    u.Homotopic v ∨ ((τ : E ≃ₜ E).toContinuousMap.comp u).Homotopic v := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have huv : u = v := Subsingleton.elim _ _
    exact .inl (huv ▸ ContinuousMap.Homotopic.refl u)
  obtain ⟨a⟩ := hA
  obtain ⟨w, hw, Hlift⟩ := hp.exists_homotopic_lift H u (ContinuousMap.coe_comp p u).symm
  rw [ContinuousMap.coe_comp] at hw
  rcases hfib (w a) (v a) (congr_fun hw a) with h | h
  · have hwv : w = v := ContinuousMap.coe_injective
      (hp.eq_of_comp_eq w.continuous v.continuous hw a h.symm)
    exact .inl (hwv ▸ Hlift)
  · let d := (τ : E ≃ₜ E).toContinuousMap
    have hd : p ∘ d.comp w = p ∘ v := by
      rw [ContinuousMap.coe_comp, ← Function.comp_assoc, Homeomorph.coe_toContinuousMap,
        deck.comp_eq τ, hw]
    have hdv : d.comp w = v := ContinuousMap.coe_injective
      (hp.eq_of_comp_eq (d.comp w).continuous v.continuous hd a h.symm)
    exact .inr (hdv ▸ (ContinuousMap.Homotopic.refl d).comp Hlift)

end IsCoveringMap
