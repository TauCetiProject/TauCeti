/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Logic.Small.Set
import Mathlib.Topology.Instances.Shrink
import TauCeti.Topology.Homotopy.Trans

/-!
# The homotopy extension property

A subset `A` of a topological space `X` has the *homotopy extension property* when a homotopy of
maps out of `A` can be extended over `X` as soon as its initial map extends: given `f : C(X, Y)`
and `H : C(I × A, Y)` with `H (0, a) = f a` for every `a ∈ A`, there is a homotopy
`G : C(I × X, Y)` with `G (0, x) = f x` and `G (t, a) = H (t, a)`.  In this situation the
inclusion of `A` into `X` is a cofibration, and it is a *closed* cofibration as soon as `X` is
Hausdorff, because the property then forces `A` to be closed.

For closed `A` the property is equivalent to a purely geometric statement: the subspace
`{0} × X ∪ I × A` of the cylinder `I × X` is a retract of the whole cylinder.  This is how the
property is verified in practice, and it is also what frees it from the universe the target
space `Y` is taken in: the definition below quantifies over targets in the universe of `X`, and
`TauCeti.HasHomotopyExtensionProperty.exists_extension_of_isClosed` upgrades a closed subset
with that property to one that extends homotopies with values in a space in any universe.

## Main declarations

* `TauCeti.cylinderExtensionDomain`: the subspace `{0} × X ∪ I × A` of the cylinder `I × X`, the
  domain of the initial data of a homotopy extension problem.
* `TauCeti.HasHomotopyExtensionProperty`: the homotopy extension property of a subset, together
  with `TauCeti.hasHomotopyExtensionProperty_iff` and
  `TauCeti.HasHomotopyExtensionProperty.exists_extension` restating it.
* `TauCeti.hasHomotopyExtensionProperty_iff_exists_retraction`: **a closed subset has the
  homotopy extension property exactly when `{0} × X ∪ I × A` is a retract of `I × X`.**
* `TauCeti.HasHomotopyExtensionProperty.exists_extension_of_isClosed` and
  `TauCeti.HasHomotopyExtensionProperty.exists_homotopy_of_restrict`: for a closed subset,
  extension of homotopies with values in a space in an arbitrary universe, in terms of raw maps
  and of Mathlib's bundled homotopies.
* `TauCeti.HasHomotopyExtensionProperty.exists_extension_of_nullhomotopic`: a null-homotopic map out
  of a subset with the homotopy extension property extends to the ambient space.
* `IsClopen.hasHomotopyExtensionProperty`: a clopen subset has the homotopy extension property.
* `TauCeti.HasHomotopyExtensionProperty.isClosed`: in a Hausdorff space the property forces the
  subset to be closed, so the inclusion is a closed cofibration.
* `TauCeti.HasHomotopyExtensionProperty.image` and
  `TauCeti.HasHomotopyExtensionProperty.image_of_isClosed`: transport of the property along a
  homeomorphism, inside one universe and, for a closed subset, across universes.
* `TauCeti.HasHomotopyExtensionProperty.image_of_isEmbedding`: cofibrations compose, the image of
  a subset with the property under an embedding whose image has the property has it too.
* `TauCeti.HasHomotopyExtensionProperty.sigma`: disjoint unions of cofibrations are cofibrations.
* `TauCeti.HasHomotopyExtensionProperty.homotopicRel_of_retracing`: a homotopy followed by a
  homotopy which retraces it at the points of a subset with the homotopy extension property can
  be replaced by a homotopy relative to that subset.
* `TauCeti.HasHomotopyExtensionProperty.exists_homotopy_apply_eq_of_trans_refl`: a homotopy which
  at the points of such a subset runs through a given homotopy and then stays put can be replaced
  by one which is exactly the given homotopy there.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, the section "The Homotopy Extension Property": the retraction criterion and the
  closedness of a subset with the property in a Hausdorff space are the unnumbered discussion
  opening that section.
* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter I.
-/

public section

namespace TauCeti

open Set unitInterval

universe u u' v

variable {X : Type u} {A : Set X}

/-- The subspace `{0} × X ∪ I × A` of the cylinder `I × X`: the bottom of the cylinder together
with the part of the cylinder lying over `A`.  For closed `A`, a homotopy extension problem for
`A ⊆ X` is exactly the problem of extending a map defined on this subspace over the whole
cylinder; the closedness is what lets the two pieces of initial data be glued into a single
continuous map on the union. -/
def cylinderExtensionDomain (A : Set X) : Set (I × X) := {p | p.1 = 0 ∨ p.2 ∈ A}

@[simp]
lemma mem_cylinderExtensionDomain_iff {p : I × X} :
    p ∈ cylinderExtensionDomain A ↔ p.1 = 0 ∨ p.2 ∈ A := Iff.rfl

lemma zero_mem_cylinderExtensionDomain (x : X) : ((0 : I), x) ∈ cylinderExtensionDomain A :=
  Or.inl rfl

lemma mem_cylinderExtensionDomain_of_mem {t : I} {x : X} (hx : x ∈ A) :
    (t, x) ∈ cylinderExtensionDomain A := Or.inr hx

variable [TopologicalSpace X]

lemma isClosed_cylinderExtensionDomain (hA : IsClosed A) :
    IsClosed (cylinderExtensionDomain A) :=
  ((isClosed_singleton (x := (0 : I))).preimage continuous_fst).union (hA.preimage continuous_snd)

/-- A subset `A` of `X` has the *homotopy extension property* when every homotopy of maps out of
`A` whose initial map extends to `X` is itself the restriction of a homotopy of maps out of `X`.

Only targets `Y` in the universe of `X` are quantified over here.  For a closed subset this is
no restriction: `TauCeti.HasHomotopyExtensionProperty.exists_extension_of_isClosed` then
extends homotopies with values in a space in an arbitrary universe. -/
def HasHomotopyExtensionProperty (A : Set X) : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y)),
    (∀ a : A, H (0, a) = f a) →
      ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a)

/-- Unfolding of `TauCeti.HasHomotopyExtensionProperty`, so that the property can be proved and
used in modules that only import this one. -/
theorem hasHomotopyExtensionProperty_iff :
    HasHomotopyExtensionProperty A ↔
      ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y)),
        (∀ a : A, H (0, a) = f a) →
          ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) :=
  Iff.rfl

/-- The empty subset has the homotopy extension property: a homotopy out of `∅` imposes nothing,
and the constant homotopy extends the initial map. -/
theorem hasHomotopyExtensionProperty_empty : HasHomotopyExtensionProperty (∅ : Set X) :=
  fun f _ _ ↦ ⟨f.comp ContinuousMap.snd, fun _ ↦ rfl, fun _ a ↦ a.property.elim⟩

/-- The defining consequence of the homotopy extension property: a homotopy out of `A` whose
initial map extends to `X` extends to a homotopy out of `X`. -/
theorem HasHomotopyExtensionProperty.exists_extension (h : HasHomotopyExtensionProperty A)
    {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y))
    (hH : ∀ a : A, H (0, a) = f a) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) :=
  h f H hH

/-- A retraction of the cylinder `I × X` onto `{0} × X ∪ I × A` solves every homotopy extension
problem for a closed subset `A ⊆ X`, with values in a space in any universe. -/
theorem exists_homotopy_extension_of_retraction {Y : Type v} [TopologicalSpace Y]
    (hA : IsClosed A) {r : C(I × X, I × X)} (hr : ∀ p, r p ∈ cylinderExtensionDomain A)
    (hr' : ∀ p ∈ cylinderExtensionDomain A, r p = p)
    (f : C(X, Y)) (H : C(I × A, Y)) (hH : ∀ a : A, H (0, a) = f a) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) := by
  classical
  -- Where `r` lands over `A`, read off the homotopy `H`; elsewhere `r` lands at time `0`, so read
  -- off `f`.
  let g : I × X → Y := fun p => if h : (r p).2 ∈ A then H ((r p).1, ⟨(r p).2, h⟩) else f (r p).2
  have hg : Continuous g := by
    -- The two closed sets where the two branches are used cover the cylinder, so it suffices to
    -- see that `g` is continuous on each of them.
    have hcover : {p : I × X | (r p).2 ∈ A} ∪ {p : I × X | (r p).1 = 0} = univ := by
      ext p
      simpa [or_comm] using hr p
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage (by fun_prop))
      ((isClosed_singleton (x := (0 : I))).preimage (by fun_prop))
    · refine continuousOn_iff_continuous_domRestrict.2 <| (H.continuous.comp
        (f := fun p : {p : I × X | (r p).2 ∈ A} => ((r p).1, (⟨(r p).2, p.property⟩ : A)))
        (by fun_prop)).congr fun p => ?_
      have hp : (r p).2 ∈ A := p.property
      simp [g, hp]
    · refine (f.continuous.comp r.continuous.snd).continuousOn.congr fun p hp => ?_
      have hp : (r p).1 = 0 := hp
      by_cases h : (r p).2 ∈ A
      · simpa [g, h, hp] using hH ⟨_, h⟩
      · exact dite_eq_right h
  refine ⟨⟨g, hg⟩, fun x => ?_, fun t a => ?_⟩
  · by_cases h : x ∈ A <;> simp [g, hr' _ (zero_mem_cylinderExtensionDomain x), h, hH]
  · simp [g, hr' _ (mem_cylinderExtensionDomain_of_mem a.property)]

/-- A closed subset onto whose cylinder extension domain the cylinder retracts has the homotopy
extension property. -/
theorem hasHomotopyExtensionProperty_of_retraction (hA : IsClosed A) {r : C(I × X, I × X)}
    (hr : ∀ p, r p ∈ cylinderExtensionDomain A)
    (hr' : ∀ p ∈ cylinderExtensionDomain A, r p = p) :
    HasHomotopyExtensionProperty A :=
  fun f H hH => exists_homotopy_extension_of_retraction hA hr hr' f H hH

/-- A clopen subset has the homotopy extension property: the cylinder retracts onto
`{0} × X ∪ I × A` by fixing the part over `A` and collapsing the part over the complement of `A`
to the bottom of the cylinder. -/
theorem _root_.IsClopen.hasHomotopyExtensionProperty (hA : IsClopen A) :
    HasHomotopyExtensionProperty A := by
  classical
  have hfr : frontier {p : I × X | p.2 ∈ A} = ∅ :=
    (hA.preimage (f := (Prod.snd : I × X → X)) continuous_snd).frontier_eq
  have hr : Continuous fun p : I × X => if p.2 ∈ A then p else ((0 : I), p.2) :=
    Continuous.if (by simp [hfr]) continuous_id (by fun_prop)
  apply hasHomotopyExtensionProperty_of_retraction hA.isClosed (r := ⟨_, hr⟩)
  · intro p
    by_cases h : p.2 ∈ A <;> simp [h, mem_cylinderExtensionDomain_iff]
  · rintro ⟨t, x⟩ hp
    obtain rfl | hx : t = 0 ∨ x ∈ A := hp
    · by_cases h : x ∈ A <;> simp [h]
    · simp [hx]

/-- Solving the universal homotopy extension problem, the one whose target is the subspace
`{0} × X ∪ I × A` itself, produces a retraction of the cylinder onto that subspace. -/
theorem HasHomotopyExtensionProperty.exists_retraction (h : HasHomotopyExtensionProperty A) :
    ∃ r : C(I × X, I × X), (∀ p, r p ∈ cylinderExtensionDomain A) ∧
      ∀ p ∈ cylinderExtensionDomain A, r p = p := by
  obtain ⟨G, hG₀, hG₁⟩ :=
    h (Y := cylinderExtensionDomain A)
      ⟨fun x => ⟨((0 : I), x), zero_mem_cylinderExtensionDomain x⟩, by fun_prop⟩
      ⟨fun q => ⟨(q.1, (q.2 : X)), mem_cylinderExtensionDomain_of_mem q.2.property⟩, by fun_prop⟩
      (fun _ => rfl)
  refine ⟨⟨fun p => (G p : I × X), continuous_subtypeVal.comp G.continuous⟩,
    fun p => (G p).property, ?_⟩
  rintro ⟨t, x⟩ (h0 | hx)
  · obtain rfl : t = 0 := h0
    exact congrArg Subtype.val (hG₀ x)
  · exact congrArg Subtype.val (hG₁ t ⟨x, hx⟩)

/-- **A closed subset has the homotopy extension property exactly when the subspace
`{0} × X ∪ I × A` is a retract of the cylinder `I × X`.** -/
theorem hasHomotopyExtensionProperty_iff_exists_retraction (hA : IsClosed A) :
    HasHomotopyExtensionProperty A ↔
      ∃ r : C(I × X, I × X), (∀ p, r p ∈ cylinderExtensionDomain A) ∧
        ∀ p ∈ cylinderExtensionDomain A, r p = p :=
  ⟨fun h => h.exists_retraction,
    fun ⟨_, hr, hr'⟩ => hasHomotopyExtensionProperty_of_retraction hA hr hr'⟩

/-- For a closed subset, the homotopy extension property extends homotopies with values in a
space in an arbitrary universe, not only in the universe of `X`.  The closedness hypothesis is
what routes the argument through the retraction characterisation, which is universe-free. -/
theorem HasHomotopyExtensionProperty.exists_extension_of_isClosed (hA : IsClosed A)
    (h : HasHomotopyExtensionProperty A) {Y : Type v} [TopologicalSpace Y] (f : C(X, Y))
    (H : C(I × A, Y)) (hH : ∀ a : A, H (0, a) = f a) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) :=
  let ⟨_, hr, hr'⟩ := h.exists_retraction
  exists_homotopy_extension_of_retraction hA hr hr' f H hH

/-- For a closed subset, the homotopy extension property in terms of bundled homotopies: a
homotopy starting at the restriction of `f : C(X, Y)` to `A` is the restriction of a homotopy
starting at `f`.  As in `TauCeti.HasHomotopyExtensionProperty.exists_extension_of_isClosed`,
closedness lets `Y` live in any universe. -/
theorem HasHomotopyExtensionProperty.exists_homotopy_of_restrict (hA : IsClosed A)
    (h : HasHomotopyExtensionProperty A) {Y : Type v} [TopologicalSpace Y] (f : C(X, Y))
    {g : C(A, Y)} (H : (f.restrict A).Homotopy g) :
    ∃ (f' : C(X, Y)) (G : f.Homotopy f'), ∀ (t : I) (a : A), G (t, (a : X)) = H (t, a) := by
  obtain ⟨G, hG₀, hG₁⟩ :=
    h.exists_extension_of_isClosed hA f H.toContinuousMap fun a => H.apply_zero a
  exact ⟨⟨fun x => G (1, x), by fun_prop⟩,
    { toContinuousMap := G, map_zero_left := hG₀, map_one_left := fun _ => rfl }, hG₁⟩

/-- **Null-homotopic maps extend.** If `A ⊆ X` has the homotopy extension property, then every
null-homotopic map `A → Y` is the restriction of a map `X → Y`. The target `Y` may live in any
universe. -/
theorem HasHomotopyExtensionProperty.exists_extension_of_nullhomotopic
    (h : HasHomotopyExtensionProperty A) {Y : Type v} [TopologicalSpace Y] {f : C(A, Y)}
    (hf : f.Nullhomotopic) :
    ∃ F : C(X, Y), F.restrict A = f := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  -- The values of the homotopy form a small subspace of `Y`, which has a copy in the universe of
  -- `X`.
  let K := H.symm
  let s := Set.range K
  let e : s ≃ₜ Shrink.{u} s := Shrink.homeomorph s
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨.const X y, ContinuousMap.ext fun a ↦ hA.elim a⟩
  obtain ⟨G, -, hG⟩ := hasHomotopyExtensionProperty_iff.1 h
    (.const X (e ⟨K (0, a₀), Set.mem_range_self _⟩))
    ⟨fun p ↦ e ⟨K p, Set.mem_range_self p⟩, by fun_prop⟩
    fun a ↦ congrArg e (Subtype.ext ((K.apply_zero a).trans (K.apply_zero a₀).symm))
  refine ⟨⟨fun x ↦ (e.symm (G (1, x))).val, by fun_prop⟩, ContinuousMap.ext fun a ↦ ?_⟩
  exact (congrArg (fun z ↦ (e.symm z).val) (hG 1 a)).trans
    ((congrArg Subtype.val (e.symm_apply_apply _)).trans (K.apply_one a))

/-- In a Hausdorff space, a subset with the homotopy extension property is closed, so the
inclusion of such a subset is a closed cofibration. -/
theorem HasHomotopyExtensionProperty.isClosed [T2Space X] (h : HasHomotopyExtensionProperty A) :
    IsClosed A := by
  -- `A` is the set of points `x` at which the retraction fixes `(1, x)`, which is closed because
  -- `X` is Hausdorff.
  obtain ⟨r, hr, hr'⟩ := h.exists_retraction
  have hA : A = {x : X | r (1, x) = (1, x)} := by
    ext x
    refine ⟨fun hx => hr' _ (mem_cylinderExtensionDomain_of_mem hx), fun hx => ?_⟩
    rw [mem_ofPred_eq] at hx
    simpa [hx] using hr (1, x)
  exact hA ▸ isClosed_eq (by fun_prop) (by fun_prop)

/-- The homotopy extension property transports along a homeomorphism onto a space in the same
universe, with no hypothesis on `A`: a homotopy extension problem for `e '' A` is carried back
along `e` to one for `A`, and its solution carried forward again. -/
theorem HasHomotopyExtensionProperty.image {X' : Type u} [TopologicalSpace X']
    (h : HasHomotopyExtensionProperty A) (e : X ≃ₜ X') :
    HasHomotopyExtensionProperty (e '' A) := by
  intro Y _ f H hH
  obtain ⟨G, hG₀, hG₁⟩ :=
    h (f.comp ⟨e, e.continuous⟩)
      (H.comp ⟨fun q => (q.1, ⟨e q.2, mem_image_of_mem e q.2.property⟩), by fun_prop⟩)
      fun a => hH ⟨e a, mem_image_of_mem e a.property⟩
  refine ⟨G.comp ⟨fun q => (q.1, e.symm q.2), by fun_prop⟩, fun x' => ?_, fun t b => ?_⟩
  · simpa using hG₀ (e.symm x')
  · obtain ⟨a, ha, hae⟩ := b.property
    have hsymm : e.symm (b : X') = a := by rw [← hae, e.symm_apply_apply]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hsymm]
    rw [hG₁ t ⟨a, ha⟩]
    exact congrArg (fun c => H (t, c)) (Subtype.ext hae)

/-- For a closed subset, the homotopy extension property transports along a homeomorphism onto a
space in an arbitrary universe.  Closedness enters because the cross-universe transport goes
through the retraction characterisation; for a homeomorphism inside one universe,
`TauCeti.HasHomotopyExtensionProperty.image` needs no hypothesis on `A`. -/
theorem HasHomotopyExtensionProperty.image_of_isClosed {X' : Type u'} [TopologicalSpace X']
    (h : HasHomotopyExtensionProperty A) (e : X ≃ₜ X') (hA : IsClosed A) :
    HasHomotopyExtensionProperty (e '' A) := by
  obtain ⟨r, hr, hr'⟩ := h.exists_retraction
  refine hasHomotopyExtensionProperty_of_retraction (e.isClosedMap A hA)
    (r := ⟨fun q => ((r (q.1, e.symm q.2)).1, e (r (q.1, e.symm q.2)).2), by fun_prop⟩)
    (fun q => ?_) (fun q hq => ?_)
  · obtain h0 | hmem := hr (q.1, e.symm q.2)
    · exact Or.inl h0
    · exact Or.inr (mem_image_of_mem e hmem)
  · have hq' : (q.1, e.symm q.2) ∈ cylinderExtensionDomain A := by
      obtain h0 | ⟨a, ha, hae⟩ := hq
      · exact Or.inl h0
      · exact Or.inr (by rw [← hae, e.symm_apply_apply]; exact ha)
    simp [hr' _ hq']

/-- **Cofibrations compose.** If `j : X → X'` is an embedding whose image has the homotopy
extension property in `X'`, and `A` has the homotopy extension property in `X`, then the image
`j '' A` has the homotopy extension property in `X'`: a homotopy on `j '' A` is extended first over
`X`, then from the image of `j` over `X'`. -/
theorem HasHomotopyExtensionProperty.image_of_isEmbedding {X' : Type u} [TopologicalSpace X']
    (h : HasHomotopyExtensionProperty A) {j : X → X'} (hj : Topology.IsEmbedding j)
    (hj' : HasHomotopyExtensionProperty (range j)) :
    HasHomotopyExtensionProperty (j '' A) := by
  intro Y _ f H hH
  obtain ⟨G, hG₀, hG⟩ := h (f.comp ⟨j, hj.continuous⟩)
    (H.comp ⟨fun q ↦ (q.1, ⟨j q.2, mem_image_of_mem j q.2.property⟩), by fun_prop⟩)
    fun a ↦ hH ⟨j a, mem_image_of_mem j a.property⟩
  obtain ⟨G', hG'₀, hG'⟩ := hj' f
    (G.comp ⟨fun q ↦ (q.1, hj.toHomeomorph.symm q.2), by fun_prop⟩) fun y ↦ by
      obtain ⟨_, x, rfl⟩ := y
      simp [hG₀]
  refine ⟨G', hG'₀, fun t b ↦ ?_⟩
  obtain ⟨_, a, ha, rfl⟩ := b
  rw [hG' t ⟨j a, mem_range_self a⟩]
  simp [hG t ⟨a, ha⟩]

/-- **Disjoint unions of cofibrations are cofibrations.** If `A i` has the homotopy extension
property in `X i` for every `i`, then `Set.univ.sigma A`, the union of the copies of the `A i`, has
the homotopy extension property in the disjoint union `Σ i, X i`: a homotopy extension problem
splits into one on each summand, and the solutions glue because the summands are open. -/
theorem HasHomotopyExtensionProperty.sigma {ι : Type u} {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] {A : ∀ i, Set (X i)}
    (h : ∀ i, HasHomotopyExtensionProperty (A i)) :
    HasHomotopyExtensionProperty (univ.sigma A) := by
  intro Y _ f H hH
  choose G hG₀ hG using fun i ↦ h i (f.comp (ContinuousMap.sigmaMk i))
    (H.comp ⟨fun q ↦ (q.1, ⟨⟨i, q.2⟩, mem_univ i, q.2.property⟩), by fun_prop⟩)
    fun a ↦ hH ⟨⟨i, a⟩, mem_univ i, a.property⟩
  -- Glue the extensions over the summands of `I × Σ i, X i ≃ₜ Σ i, X i × I`.
  refine ⟨(ContinuousMap.sigma fun i ↦ (G i).comp ⟨Prod.swap, continuous_swap⟩).comp
    ⟨fun q ↦ Homeomorph.sigmaProdDistrib (q.2, q.1), by fun_prop⟩, fun ⟨i, x⟩ ↦ hG₀ i x,
    fun t ⟨⟨i, x⟩, hx⟩ ↦ hG i t ⟨x, hx.2⟩⟩

section Retracing

variable {Y : Type u} [TopologicalSpace Y] {f₀ f₁ f₂ : C(X, Y)}

/-- **A homotopy which retraces itself on `A` can be made stationary on `A`.** Let `F` be a
homotopy from `f₀` to `f₁`, and `G` a homotopy from `f₁` to `f₂` which, at every point of a subset
`A` with the homotopy extension property, runs backwards along `F`. Then `f₀` and `f₂` are
homotopic relative to `A`. -/
theorem HasHomotopyExtensionProperty.homotopicRel_of_retracing
    (hA : HasHomotopyExtensionProperty A) (F : f₀.Homotopy f₁) (G : f₁.Homotopy f₂)
    (hG : ∀ t, ∀ x ∈ A, G (t, x) = F (σ t, x)) :
    f₀.HomotopicRel f₂ A := by
  -- On `A` the paths `t ↦ F.trans G (t, x)` follow `F` up to the time `tent t`. Contract them
  -- onto the constant paths, cutting `F` off at time `tent t - u`, and extend this contraction
  -- from `A` to `X` as a homotopy of maps into the path space `C(I, Y)`.
  obtain ⟨E, hE₀, hE₁⟩ := hA.exists_extension
    (ContinuousMap.curry ⟨fun p : X × I => F.trans G (p.2, p.1), by fun_prop⟩)
    (ContinuousMap.curry ⟨fun p : (I × A) × I =>
      F (projIcc 0 1 zero_le_one ((iccTent p.2 : ℝ) - p.1.1), p.1.2), by fun_prop⟩)
    fun a => ContinuousMap.ext fun t => by
      simp only [ContinuousMap.curry_apply, ContinuousMap.coe_mk, Icc.coe_zero, sub_zero,
        projIcc_val, F.trans_apply_of_retracing G (hG · a a.property)]
  -- Read the extended contraction off along the path `s ↦ (tent s, s)` in the square.
  refine ⟨{ toFun := fun p => E (iccTent p.1, p.2) p.1
            continuous_toFun := by fun_prop
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun s x hx => ?_ }⟩
  · simp [hE₀]
  · simp [hE₀]
  · simp [hE₁ _ ⟨x, hx⟩]

end Retracing

section StationaryTail

variable {Y : Type u} [TopologicalSpace Y] {f₀ f₁ : C(X, Y)}

/-- **Removing a stationary tail on `A`.** Let `F` be a homotopy from `f₀` to `f₁`, and `G` a
homotopy between the restrictions of `f₀` and `f₁` to a subset `A` with the homotopy extension
property. If at every point of `A` the homotopy `F` runs through `G` at double speed and then
stays put, that is, `F` is `G.trans (Homotopy.refl _)` on `A`, then some homotopy from `f₀` to `f₁`
is exactly `G` on `A`. -/
theorem HasHomotopyExtensionProperty.exists_homotopy_apply_eq_of_trans_refl
    (hA : HasHomotopyExtensionProperty A) (F : f₀.Homotopy f₁)
    (G : (f₀.comp (ContinuousMap.subtypeVal A)).Homotopy (f₁.comp (ContinuousMap.subtypeVal A)))
    (hF : ∀ t (a : A), F (t, a) = (G.trans (ContinuousMap.Homotopy.refl _)) (t, a)) :
    ∃ F' : f₀.Homotopy f₁, ∀ t (a : A), F' (t, a) = G (t, a) := by
  -- On `A`, `F` runs through `G` at double speed: `F (t, a) = G (min (2 t) 1, a)`.
  have hF' (t : I) (a : A) :
      F (t, a) = G (projIcc 0 1 zero_le_one (min (2 * (t : ℝ)) 1), a) := by
    rw [hF, ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · congr 2
      rw [min_eq_left (by linarith), projIcc_of_mem]
    · rw [ContinuousMap.Homotopy.refl_apply, min_eq_right (by linarith), projIcc_right]
      exact (G.apply_one a).symm
  -- Extend, as maps into the path space, the deformation of these paths which slows `G` down to
  -- unit speed, from `A` to `X`: at time `u` the path is `t ↦ G (max t (min (2 t) 1 - u))`.
  obtain ⟨E, hE₀, hE₁⟩ := hA.exists_extension
    (ContinuousMap.curry ⟨fun p : X × I => F (p.2, p.1), by fun_prop⟩)
    (ContinuousMap.curry ⟨fun p : (I × A) × I =>
      G (projIcc 0 1 zero_le_one (max (p.2 : ℝ) (min (2 * (p.2 : ℝ)) 1 - p.1.1)), p.1.2), by
        fun_prop⟩)
    fun a => ContinuousMap.ext fun t => by
      have : max (t : ℝ) (min (2 * (t : ℝ)) 1 - 0) = min (2 * (t : ℝ)) 1 := by
        rw [sub_zero]
        exact max_eq_right (le_min (by linarith [t.property.1]) t.property.2)
      simp only [ContinuousMap.curry_apply, ContinuousMap.coe_mk, Icc.coe_zero, this, hF']
  -- Read the extension off along the path `s ↦ (min s (1 - s), s)` in the square, which starts
  -- and ends on the undeformed paths.
  let F' : f₀.Homotopy f₁ :=
    { toFun := fun p => E (projIcc 0 1 zero_le_one (min (p.1 : ℝ) (1 - p.1)), p.2) p.1
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp [hE₀]
      map_one_left := fun x => by simp [hE₀] }
  have hF'_apply (p : I × X) :
      F' p = E (projIcc 0 1 zero_le_one (min (p.1 : ℝ) (1 - p.1)), p.2) p.1 := rfl
  refine ⟨F', fun t a => ?_⟩
  -- Along that path the deformation has slowed `G` down exactly to unit speed:
  -- `max t (min (2 t) 1 - min t (1 - t)) = t`.
  have key : projIcc 0 1 zero_le_one (max (t : ℝ) (min (2 * (t : ℝ)) 1 -
      (projIcc 0 1 zero_le_one (min (t : ℝ) (1 - t)) : ℝ))) = t := by
    have ht := t.property.1
    have ht' := t.property.2
    ext
    simp only [coe_projIcc, min_def, max_def]
    split_ifs <;> linarith
  rw [hF'_apply, hE₁, ContinuousMap.curry_apply, ContinuousMap.coe_mk, key]

end StationaryTail

end TauCeti
