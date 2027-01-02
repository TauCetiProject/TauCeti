/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.Degree
public import TauCeti.Topology.Covering.Homeomorph
public import TauCeti.Topology.Covering.Prod
public import TauCeti.Topology.Covering.TwoSheeted

/-!
# One-sheeted coverings

A covering map over a preconnected base is a homeomorphism as soon as one fibre has exactly one
point. The proof transports the cardinal of that fibre with
`IsCoveringMap.isLocallyConstant_cardinalMk_fiber`; using cardinality rather than `Nat.card`
distinguishes singleton fibres from infinite ones throughout the transport argument.

This is the one-sheetedness step in Hatcher's proof of Proposition 3.10 in *Notes on Basic
3-Manifold Topology*, p. 52. The result itself is purely about covering spaces and uses no
manifold hypotheses.

## Main results

* `IsCoveringMap.isHomeomorph_of_cardinalMk_fiber_eq_one`: a covering with one singleton fibre
  over a preconnected base is a homeomorphism.
* `IsCoveringMap.isHomeomorph_of_subsingleton_fiber`: the same criterion stated using
  `Subsingleton` and `Nonempty`.
* `IsCoveringMap.degree_eq_one_iff_isHomeomorph`: degree one at any point is equivalent to being
  a homeomorphism.

## References

* A. Hatcher, *Notes on Basic 3-Manifold Topology*, §3.1, proof of Proposition 3.10, p. 52.
-/

public section

open Function Set

namespace IsCoveringMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

omit [TopologicalSpace E] [TopologicalSpace B] in
/-- A fibre has cardinal one exactly when it is nonempty and subsingleton. -/
theorem cardinalMk_fiber_eq_one_iff_unique (b : B) :
    Cardinal.mk (p ⁻¹' {b}) = 1 ↔ Subsingleton (p ⁻¹' {b}) ∧ Nonempty (p ⁻¹' {b}) := by
  constructor
  · intro h
    exact Nat.card_eq_one_iff_unique.mp (Cardinal.toNat_eq_one.mpr h)
  · rintro ⟨hsub, hne⟩
    let _ := hsub
    let _ := hne
    exact Cardinal.mk_eq_one _

omit [TopologicalSpace E] [TopologicalSpace B] in
/-- A fibre has `Nat.card` one exactly when it is nonempty and subsingleton. -/
theorem natCard_fiber_eq_one_iff_unique (b : B) :
    Nat.card (p ⁻¹' {b}) = 1 ↔ Subsingleton (p ⁻¹' {b}) ∧ Nonempty (p ⁻¹' {b}) :=
  Nat.card_eq_one_iff_unique

/-- A covering map over a preconnected base is a homeomorphism if one fibre has cardinal one. -/
theorem isHomeomorph_of_cardinalMk_fiber_eq_one [PreconnectedSpace B] (hp : IsCoveringMap p)
    (b₀ : B) (h₀ : Cardinal.mk (p ⁻¹' {b₀}) = 1) : IsHomeomorph p := by
  have hcard (b : B) : Cardinal.mk (p ⁻¹' {b}) = 1 :=
    (hp.isLocallyConstant_cardinalMk_fiber.apply_eq_of_preconnectedSpace b b₀).trans h₀
  have hunique (b : B) : Subsingleton (p ⁻¹' {b}) ∧ Nonempty (p ⁻¹' {b}) :=
    (cardinalMk_fiber_eq_one_iff_unique b).mp (hcard b)
  have hinj : Injective p := by
    intro x y hxy
    have hx : x ∈ p ⁻¹' {p x} := by simp
    have hy : y ∈ p ⁻¹' {p x} := by simp [hxy]
    exact congrArg Subtype.val (@Subsingleton.elim _ (hunique (p x)).1 ⟨x, hx⟩ ⟨y, hy⟩)
  have hsurj : Surjective p := by
    intro b
    obtain ⟨x, hx⟩ := (hunique b).2
    exact ⟨x, by simpa only [mem_preimage, mem_singleton_iff] using hx⟩
  exact ⟨hp.continuous, hp.isOpenMap, hinj, hsurj⟩

/-- A covering map over a preconnected base is a homeomorphism if one fibre is nonempty and
subsingleton. -/
theorem isHomeomorph_of_subsingleton_fiber [PreconnectedSpace B] (hp : IsCoveringMap p)
    (b₀ : B) (hsub : Subsingleton (p ⁻¹' {b₀})) (hne : Nonempty (p ⁻¹' {b₀})) :
    IsHomeomorph p := by
  apply hp.isHomeomorph_of_cardinalMk_fiber_eq_one b₀
  exact (cardinalMk_fiber_eq_one_iff_unique b₀).mpr ⟨hsub, hne⟩

/-- A covering map over a preconnected base is a homeomorphism if one fibre has `Nat.card` one. -/
theorem isHomeomorph_of_natCard_fiber_eq_one [PreconnectedSpace B] (hp : IsCoveringMap p)
    (b₀ : B) (h₀ : Nat.card (p ⁻¹' {b₀}) = 1) : IsHomeomorph p := by
  obtain ⟨hsub, hne⟩ := (natCard_fiber_eq_one_iff_unique b₀).mp h₀
  exact hp.isHomeomorph_of_subsingleton_fiber b₀ hsub hne

/-- Every fibre of a homeomorphism has `Nat.card` one. -/
theorem _root_.IsHomeomorph.natCard_fiber_eq_one (h : IsHomeomorph p) (b : B) :
    Nat.card (p ⁻¹' {b}) = 1 := by
  rw [natCard_fiber_eq_one_iff_unique]
  constructor
  · constructor
    intro x y
    apply Subtype.ext
    apply h.injective
    simpa only [mem_preimage, mem_singleton_iff] using x.property.trans y.property.symm
  · obtain ⟨x, hx⟩ := h.surjective b
    exact ⟨⟨x, by simpa only [mem_preimage, mem_singleton_iff] using hx⟩⟩

/-- For a covering over a preconnected base, degree one at a point is equivalent to the covering
map being a homeomorphism. -/
theorem degree_eq_one_iff_isHomeomorph [PreconnectedSpace B] (hp : IsCoveringMap p) (b : B) :
    hp.degree b = 1 ↔ IsHomeomorph p := by
  rw [degree_apply]
  exact ⟨hp.isHomeomorph_of_natCard_fiber_eq_one b,
    fun h ↦ h.natCard_fiber_eq_one b⟩

end IsCoveringMap
