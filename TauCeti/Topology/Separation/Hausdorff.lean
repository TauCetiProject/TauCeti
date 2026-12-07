/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Closed equalizers, limits of coincidences and relatively compact images in Hausdorff spaces

Mathlib's `isClosed_eq` shows that the locus `{ x : X | f x = g x }` where two continuous maps into
a Hausdorff space agree is closed. Intersecting over one or two arbitrary index types (possibly
propositions, for bounded quantifiers) shows that the simultaneous agreement locus of a singly or
doubly indexed family of pairs of continuous maps into Hausdorff spaces is closed. In the same
vein, if the values of a map `g` near `b` keep meeting the image under a map `f` of every
neighbourhood of `a`, then `g b = f a` when both maps are continuous there and the target is
Hausdorff. The points where a continuous map avoids finitely many continuously varying values
form an open set; so if a continuous map `f` avoids at `x` the limits of finitely many converging
values, it avoids the values themselves, eventually, on a whole neighbourhood of `x`, since the
pairs `(c, y)` with `f y` off every `c i` form an open set. For the same reason a continuous map
whose values lie on finitely many continuous branches through distinct points follows, near a
point, the branch through its value there.

Mathlib's `image_closure_of_isCompact` identifies the image of a compact closure with the closure
of the image; consequently a map into a Hausdorff space that is continuous on the closure of a
relatively compact set sends it to a relatively compact set (`IsCompact.closure_image`).

Mathlib's `ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE` upgrades agreement on a punctured
neighbourhood of a non-isolated point to agreement on a neighbourhood; evaluating at the point gives
`ContinuousAt.eq_of_eventuallyEq_nhdsNE`.

## Main results

* `TauCeti.isClosed_forall_eq`: `{ x : X | ∀ i, f i x = g i x }` is closed for continuous maps
  into Hausdorff spaces.
* `TauCeti.isClosed_forall₂_eq`: `{ x : X | ∀ i j, f i j x = g i j x }` is closed for doubly
  indexed continuous maps into Hausdorff spaces.
* `TauCeti.eq_of_frequently_mem_image`: if `g y` keeps meeting `f` of every neighbourhood of `a`
  as `y → b`, then `g b = f a` for maps into a Hausdorff space continuous at `a` and `b`.
* `TauCeti.isOpen_forall_ne_fun`: `{ x : X | ∀ i, f x ≠ g x i }` is open for continuous maps into
  a Hausdorff space and finitely many indices.
* `TauCeti.exists_mem_nhds_eventually_subset_setOf_forall_ne`: if `f x` avoids the limits `c₀ i`
  of finitely many converging values `cₙ i`, a neighbourhood of `x` eventually avoids the `cₙ i`.
* `TauCeti.eventually_injOn_of_continuousAt`: continuous maps through distinct points stay
  pairwise distinct nearby.
* `TauCeti.eventually_apply_eq_of_eventually_exists_mem`: a continuous map taking its values among
  finitely many continuous branches through distinct points is, near `x`, the branch through its
  value at `x`.
* `IsCompact.closure_image`: a map into a Hausdorff space, continuous on the closure of `s`, sends
  a set `s` with compact closure to a set with compact closure.
* `ContinuousAt.eventually_ne_fun`: two maps into a Hausdorff space continuous at `x` and different
  there differ near `x`.
* `ContinuousAt.eq_of_eventuallyEq_nhdsNE`: two maps into a Hausdorff space continuous at a
  non-isolated point `x` that agree on a punctured neighbourhood of `x` agree at `x`.
-/

public section

open Filter Topology

/-- Two maps into a Hausdorff space, continuous at `x` and different at `x`, differ near `x`. -/
theorem ContinuousAt.eventually_ne_fun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f g : X → Y} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hne : f x ≠ g x) : ∀ᶠ z in 𝓝 x, f z ≠ g z :=
  (hf.prodMk_nhds hg).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)

namespace TauCeti

/-- The locus where an indexed family of pairs of continuous maps into Hausdorff spaces agree is
closed. -/
theorem isClosed_forall_eq {X : Type*} [TopologicalSpace X] {ι : Sort*} {α : ι → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)] {f g : ∀ i, X → α i}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsClosed { x : X | ∀ i, f i x = g i x } := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (hf i) (hg i)

/-- The locus where a doubly indexed family of pairs of continuous maps into Hausdorff spaces agree
is closed. -/
theorem isClosed_forall₂_eq {X : Type*} [TopologicalSpace X] {ι : Sort*} {κ : ι → Sort*}
    {α : ∀ i, κ i → Type*} [∀ i j, TopologicalSpace (α i j)] [∀ i j, T2Space (α i j)]
    {f g : ∀ i j, X → α i j} (hf : ∀ i j, Continuous (f i j))
    (hg : ∀ i j, Continuous (g i j)) :
    IsClosed { x : X | ∀ i j, f i j x = g i j x } := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_forall_eq (hf i) (hg i)

/-- If, for every neighbourhood `s` of `a`, there are points `y` arbitrarily close to `b` with
`g y ∈ f '' s`, then `g b = f a`, for maps `f` and `g` into a Hausdorff space continuous at `a` and
`b`. -/
theorem eq_of_frequently_mem_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : X → Z} {g : Y → Z} {a : X} {b : Y}
    (hf : ContinuousAt f a) (hg : ContinuousAt g b)
    (hacc : ∀ s ∈ 𝓝 a, ∃ᶠ y in 𝓝 b, g y ∈ f '' s) : g b = f a := by
  by_contra hne
  obtain ⟨V, W, hV, hW, hbV, haW, hVW⟩ := t2_separation hne
  obtain ⟨y, ⟨x, hx, hxy⟩, hyV⟩ := ((hacc _ (hf.preimage_mem_nhds (hW.mem_nhds haW))).and_eventually
    (hg.preimage_mem_nhds (hV.mem_nhds hbV))).exists
  exact Set.disjoint_left.1 hVW hyV (hxy ▸ hx)

/-- The points where a continuous map into a Hausdorff space avoids finitely many continuously
varying values `g x i` form an open set. -/
theorem isOpen_forall_ne_fun {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Finite ι] {f : X → Y} {g : X → ι → Y} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x : X | ∀ i, f x ≠ g x i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun hf ((continuous_apply i).comp hg)

/-- **Staying off converging values.** Let `f` be a continuous map into a Hausdorff space, and let
finitely many values `cₙ i` converge to `c₀ i` along `l`. If `f x ≠ c₀ i` for every `i`, then some
neighbourhood `N` of `x` satisfies: eventually, `f` avoids every `cₙ i` on `N`. For instance, a
point of the plane off the limits of finitely many moving punctures has one neighbourhood which
eventually avoids the punctures. -/
theorem exists_mem_nhds_eventually_subset_setOf_forall_ne {X Y ι α : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Finite ι] {f : X → Y} (hf : Continuous f) {l : Filter α}
    {c : α → ι → Y} {c₀ : ι → Y} (hc : Tendsto c l (𝓝 c₀)) {x : X} (hx : ∀ i, f x ≠ c₀ i) :
    ∃ N ∈ 𝓝 x, ∀ᶠ n in l, N ⊆ {y | ∀ i, f y ≠ c n i} := by
  -- The pairs `(c, y)` with `f y` off every value of `c` form an open set containing `(c₀, x)`.
  have hO : IsOpen {q : (ι → Y) × X | ∀ i, f q.2 ≠ q.1 i} :=
    isOpen_forall_ne_fun (hf.comp continuous_snd) continuous_fst
  have hmem : (c₀, x) ∈ {q : (ι → Y) × X | ∀ i, f q.2 ≠ q.1 i} := hx
  obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hmem)
  exact ⟨N, hN, (hc.eventually hU).mono fun n hn y hy ↦ hUN (Set.mk_mem_prod hn hy)⟩

/-- **Branches through distinct points stay apart.** Maps `f w`, for `w` in a finite set `s`, into
a Hausdorff space, continuous at `x` with `f w x = w`, are pairwise distinct near `x`. -/
theorem eventually_injOn_of_continuousAt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Finset Y} {f : Y → X → Y} {x : X}
    (hf : ∀ w ∈ s, f w x = w ∧ ContinuousAt (f w) x) :
    ∀ᶠ z in 𝓝 x, Set.InjOn (fun w ↦ f w z) s := by
  have h : ∀ᶠ z in 𝓝 x, ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → f w z ≠ f w' z :=
    s.eventually_all.2 fun w hw ↦ s.eventually_all.2 fun w' hw' ↦ by
      by_cases hww : w = w'
      · exact Eventually.of_forall fun _ h ↦ absurd hww h
      · exact ((hf w hw).2.eventually_ne_fun (hf w' hw').2
          (by rwa [(hf w hw).1, (hf w' hw').1])).mono fun _ h _ ↦ h
  exact h.mono fun z hz w hw w' hw' he ↦ by_contra fun hne ↦ hz w hw w' hw' hne he

/-- **A continuous selection among finitely many branches follows one branch.** Let `f w`, for `w`
in a finite set `s`, be maps into a Hausdorff space, continuous at `x` with `f w x = w`, and let
`u` be continuous at `x` with `u z` equal to one of the values `f w z` for every `z` near `x`.
Then near `x` the map `u` is the branch through `u x`: `f (u x) z = u z`. For instance, a
continuous root of a family of polynomials follows the branch of roots through its value. -/
theorem eventually_apply_eq_of_eventually_exists_mem {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Finset Y} {f : Y → X → Y} {u : X → Y} {x : X}
    (hf : ∀ w ∈ s, f w x = w ∧ ContinuousAt (f w) x) (hu : ContinuousAt u x)
    (hmem : ∀ᶠ z in 𝓝 x, ∃ w ∈ s, f w z = u z) : ∀ᶠ z in 𝓝 x, f (u x) z = u z := by
  -- near `x`, the branches through the other points of `s` avoid `u`
  have hne : ∀ᶠ z in 𝓝 x, ∀ w ∈ s, w ≠ u x → f w z ≠ u z :=
    s.eventually_all.2 fun w hw ↦ by
      by_cases h : w = u x
      · exact Eventually.of_forall fun _ h' ↦ absurd h h'
      · exact ((hf w hw).2.eventually_ne_fun hu (by rwa [(hf w hw).1])).mono fun _ h' _ ↦ h'
  filter_upwards [hmem, hne] with z ⟨w, hws, hwz⟩ hz
  obtain rfl : w = u x := by_contra fun h ↦ hz w hws h hwz
  exact hwz

end TauCeti

/-- A map into a Hausdorff space that is continuous on the closure of `s` sends a set `s` with
compact closure to a set with compact closure. -/
theorem IsCompact.closure_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} (hs : IsCompact (closure s)) {f : X → Y}
    (hf : ContinuousOn f (closure s)) : IsCompact (closure (f '' s)) := by
  rw [← image_closure_of_isCompact hs hf]
  exact hs.image_of_continuousOn hf

/-- Two maps into a Hausdorff space continuous at a non-isolated point `x` that agree on a punctured
neighbourhood of `x` agree at `x`. -/
theorem ContinuousAt.eq_of_eventuallyEq_nhdsNE {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f g : X → Y} {x : X} [(𝓝[≠] x).NeBot]
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg).1 h).self_of_nhds
