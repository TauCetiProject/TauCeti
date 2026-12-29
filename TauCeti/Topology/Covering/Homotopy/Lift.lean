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
prescribed initial lift. On a nonempty preconnected domain, if a set of deck transformations
acts transitively on every fiber, a homotopy between projected maps gives a homotopy from
one of those deck translates of the source lift to the prescribed target lift. Choose the
deck transformation so that the translated endpoint agrees with the target lift at one point.
Uniqueness of lifts then identifies these two lifts on the whole domain.

The two-choice result uses the identity and a prescribed deck transformation `τ` when any
two points in a fiber agree or are related by `τ`. It applies to any preconnected domain,
including the empty space. When two annulus rim maps have homotopic projections in an
orientation double cover, one of the two source lifts is homotopic to the chosen target lift.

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

/-- For maps `u` and `v` from a nonempty preconnected domain into a covering space, if their
projections are homotopic and the deck transformations in `S` act transitively on each fiber,
some deck transformation in `S` sends `u` to a map homotopic to `v`. -/
theorem exists_deck_comp_homotopic_of_homotopic_projection [PreconnectedSpace A] [Nonempty A]
    {p : C(E, X)} (hp : IsCoveringMap p) (S : Set (deck p))
    (hfib : ∀ x y, p x = p y → ∃ σ ∈ S, y = (σ : E ≃ₜ E) x)
    (u v : C(A, E)) (H : (p.comp u).Homotopic (p.comp v)) :
    ∃ σ ∈ S, ((σ : E ≃ₜ E).toContinuousMap.comp u).Homotopic v := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨w, hw, Hlift⟩ := hp.exists_homotopic_lift H u (ContinuousMap.coe_comp p u).symm
  rw [ContinuousMap.coe_comp] at hw
  obtain ⟨σ, hσ, hσv⟩ := hfib (w a) (v a) (congr_fun hw a)
  let d := (σ : E ≃ₜ E).toContinuousMap
  have hd : p ∘ d.comp w = p ∘ v := by
    rw [ContinuousMap.coe_comp, ← Function.comp_assoc, Homeomorph.coe_toContinuousMap,
      deck.comp_eq σ, hw]
  have hdv : d.comp w = v := ContinuousMap.coe_injective
    (hp.eq_of_comp_eq (d.comp w).continuous v.continuous hd a hσv.symm)
  exact ⟨σ, hσ, hdv ▸ (ContinuousMap.Homotopic.refl d).comp Hlift⟩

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
  have hpair (x y : E) (hxy : p x = p y) :
      ∃ σ ∈ ({1, τ} : Set (deck p)), y = (σ : E ≃ₜ E) x := by
    rcases hfib x y hxy with h | h
    · exact ⟨1, Set.mem_insert _ _, by simpa only [Subgroup.coe_one, Homeomorph.one_apply] using h⟩
    · exact ⟨τ, Set.mem_insert_of_mem 1 (Set.mem_singleton τ), h⟩
  obtain ⟨σ, hσ, Hσ⟩ :=
    hp.exists_deck_comp_homotopic_of_homotopic_projection {1, τ} hpair u v H
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  · change ((Homeomorph.refl E).toContinuousMap.comp u).Homotopic v at Hσ
    exact .inl (by simpa only [Homeomorph.toContinuousMap_refl, ContinuousMap.id_comp] using Hσ)
  · exact .inr Hσ

end IsCoveringMap
