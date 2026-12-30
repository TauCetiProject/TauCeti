/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Basic
import TauCeti.Topology.Homeomorph.Congr
import TauCeti.Topology.Homotopy.Lifting.Basic

/-!
# Homotopy lifting with a choice of deck transformation

On a nonempty preconnected domain, if a set of deck transformations acts transitively on every
fiber, a homotopy between projected maps gives a homotopy from one of those deck translates of the
source lift to the prescribed target lift
(`IsCoveringMap.exists_deck_comp_homotopic_of_homotopic_projection`). The homotopy lifting property
gives a lift of the terminal map homotopic to the prescribed initial lift. Choose a deck
transformation so that the translated endpoint agrees with the target lift at one point.
Uniqueness of lifts then identifies these two lifts on the whole domain.

If any two points in a fiber agree or are related by a prescribed deck transformation `τ`,
either the source lift or its translate by `τ` is homotopic to the target lift
(`IsCoveringMap.homotopic_or_deck_comp_of_homotopic_projection`). This applies to any
preconnected domain, including an empty domain. In an orientation double cover, it gives the
two choices for the source rim of a lifted annulus homotopy.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107,
  Theorems 3.3 and 3.4.
-/

public section

namespace IsCoveringMap

universe u v w

variable {A : Type u} [TopologicalSpace A] {E : Type v} [TopologicalSpace E]
  {X : Type w} [TopologicalSpace X]

/-- For maps `u` and `v` from a nonempty preconnected domain into a covering space, if their
projections are homotopic and the deck transformations in `S` act transitively on each fiber,
some deck transformation in `S` sends `u` to a map homotopic to `v`. -/
theorem exists_deck_comp_homotopic_of_homotopic_projection [PreconnectedSpace A] [Nonempty A]
    {p : C(E, X)} (hp : IsCoveringMap p) (S : Set (deck p))
    (hfib : ∀ x y, p x = p y → ∃ σ ∈ S, y = (σ : E ≃ₜ E) x)
    (u v : C(A, E)) (H : (p.comp u).Homotopic (p.comp v)) :
    ∃ σ ∈ S, ((σ : E ≃ₜ E).toContinuousMap.comp u).Homotopic v := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨w, Hlift, hw⟩ := (hp.hasHomotopyLiftingProperty A).exists_homotopic_comp_eq u H
  have hw' : p ∘ w = p ∘ v := by
    simpa only [ContinuousMap.coe_comp] using congrArg DFunLike.coe hw
  obtain ⟨σ, hσ, hσv⟩ := hfib (w a) (v a) (congr_fun hw' a)
  let d := (σ : E ≃ₜ E).toContinuousMap
  have hd : p ∘ d.comp w = p ∘ v := by
    rw [ContinuousMap.coe_comp, ← Function.comp_assoc, Homeomorph.coe_toContinuousMap,
      deck.comp_eq σ, hw']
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
  · exact .inl (by
      simpa only [Subgroup.coe_one, Homeomorph.ofClass_one, ContinuousMap.id_comp] using Hσ)
  · exact .inr Hσ

end IsCoveringMap
