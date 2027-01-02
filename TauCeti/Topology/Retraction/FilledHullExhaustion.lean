/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledHullExhaustion
public import TauCeti.Topology.Homotopy.SimplyConnectedExhaustion
import Mathlib.Topology.LocallyFinite

/-!
# From a filled-hull retraction exhaustion to the open exhaustion

The Anghel–Stan construction produces compact filled hulls `L n` and retractions of the ambient
space onto `L n`. This file packages the filled hulls as a `CompactExhaustion`
(`filledHullCompactExhaustion`), assembles a `RetractionExhaustion`, and applies
`CompactExhaustion.toSimplyConnectedExhaustion` to obtain the open `SimplyConnectedExhaustion`
with stages `interior (L n)`.

One hypothesis about the interiors of the filled hulls is not supplied by the topological
hole-filling step and is kept explicit:

* `hIntSimplyConnected : ∀ n, IsSimplyConnected (L n) → IsSimplyConnected (interior (L n))`.

All other fields — openness, compactness of closures, nonemptiness of frontiers, strict nesting,
coverage and the base point — are derived from the existing exhaustion interfaces.

## Main results

* `TauCeti.filledHullCompactExhaustion`: the filled hulls of a compact exhaustion as a
  `CompactExhaustion` (in `TauCeti.Topology.FilledHullExhaustion`).
* `TauCeti.exists_a3RetractionExhaustion_of_filledHull`: the closed-stage
  `RetractionExhaustion` of the filled hulls, from retractions onto the filled hulls fixing them,
  with `E.basepoint = p` and `E.stage n = relCompactFilledHull X (K n)`.
* `TauCeti.nonempty_a3Exhaustion_of_filledHull`: the corresponding open
  `SimplyConnectedExhaustion`, with stages `interior (relCompactFilledHull X (K n))`.
* `TauCeti.exists_a3RetractionExhaustion_of_finite_closed_covers`: the L5 assembly from
  `RetractionExhaustion.ofLocallyFiniteClosedCover` (finite covers are locally finite).
* `TauCeti.nonempty_a3Exhaustion_of_finite_closed_covers`: the combined L5-to-open assembly.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The open `SimplyConnectedExhaustion` of a retraction exhaustion whose stage interiors are
simply connected, through `CompactExhaustion.toSimplyConnectedExhaustion`. The base point and
stages are those of `E` and of its interiors. -/
private theorem exists_openExhaustion_of_retractionExhaustion [SimplyConnectedSpace X]
    [NoncompactSpace X] (E : RetractionExhaustion X)
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (E.stage n) →
      IsSimplyConnected (interior (E.stage n))) :
    ∃ E' : SimplyConnectedExhaustion X, E'.basepoint = E.basepoint ∧
      ∀ n, E'.stage n = interior (E.stage n) := by
  let hInt : ∀ n, IsSimplyConnected (interior (E.exhaustion n)) :=
    fun n => hIntSimplyConnected n (E.isSimplyConnected_stage n)
  refine ⟨E.exhaustion.toSimplyConnectedExhaustion E.isClosed E.basepoint_mem hInt, ?_, ?_⟩
  · exact CompactExhaustion.toSimplyConnectedExhaustion_basepoint E.exhaustion E.isClosed
      E.basepoint_mem hInt
  · intro n
    exact CompactExhaustion.toSimplyConnectedExhaustion_stage E.exhaustion E.isClosed
      E.basepoint_mem hInt n

/-- **Filled-hull closed retraction exhaustion.** Let `X` be a noncompact, preconnected, locally
connected, weakly locally compact Hausdorff space, `K` a compact exhaustion, `p` a point in the
interior of every stage, and `r n` a continuous retraction of `X` onto the filled hull
`relCompactFilledHull X (K n)` fixing it pointwise. Then the filled hulls form the compact
exhaustion of a `RetractionExhaustion X` with base point `p`; the witness exposes
`E.basepoint = p` and `E.stage n = relCompactFilledHull X (K n)`. -/
theorem exists_a3RetractionExhaustion_of_filledHull [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    (K : CompactExhaustion X) (p : X) (hp : ∀ n, p ∈ interior (K n))
    (r : ∀ n, C(X, relCompactFilledHull X (K n)))
    (hr : ∀ n (x : relCompactFilledHull X (K n)), r n x = x) :
    ∃ E : RetractionExhaustion X, E.basepoint = p ∧
      ∀ n, E.stage n = relCompactFilledHull X (K n) := by
  let L : CompactExhaustion X := filledHullCompactExhaustion K
  have hbase : p ∈ interior (L 0) :=
    interior_mono (subset_relCompactFilledHull (K 0)) (hp 0)
  refine ⟨
    { exhaustion := L
      isClosed := fun n => (L.isCompact n).isClosed
      exists_retraction := fun n => ⟨r n, hr n⟩
      basepoint := p
      basepoint_mem := hbase }, rfl, fun _ => rfl⟩

/-- **Filled-hull retraction exhaustion to `SimplyConnectedExhaustion`.** Under the explicit
interior bridge hypothesis, the filled-hull `RetractionExhaustion` gives an open
`SimplyConnectedExhaustion` with stages `interior (relCompactFilledHull X (K n))` and base point
`p`, through `CompactExhaustion.toSimplyConnectedExhaustion`. -/
theorem nonempty_a3Exhaustion_of_filledHull [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    [SimplyConnectedSpace X] (K : CompactExhaustion X) (p : X) (hp : ∀ n, p ∈ interior (K n))
    (r : ∀ n, C(X, relCompactFilledHull X (K n)))
    (hr : ∀ n (x : relCompactFilledHull X (K n)), r n x = x)
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (relCompactFilledHull X (K n)) →
      IsSimplyConnected (interior (relCompactFilledHull X (K n)))) :
    ∃ E : SimplyConnectedExhaustion X, E.basepoint = p ∧
      ∀ n, E.stage n = interior (relCompactFilledHull X (K n)) := by
  obtain ⟨E, hbp, hE⟩ := exists_a3RetractionExhaustion_of_filledHull K p hp r hr
  obtain ⟨E', hbp', hE'⟩ := exists_openExhaustion_of_retractionExhaustion E
    (fun n hSC => by
      rw [hE n] at hSC ⊢
      exact hIntSimplyConnected n hSC)
  refine ⟨E', ?_, ?_⟩
  · rw [hbp', hbp]
  · intro n
    rw [hE' n, hE n]

/-- **L5 assembly of the filled-hull retraction exhaustion from finite closed covers.** Let
`Z n i` (`i : ι n`, with `ι n` finite, possibly depending on the stage `n`) be finitely many closed
sets which, together with the filled hull `relCompactFilledHull X (K n)`, cover `X`, meet pairwise
inside the filled hull, and each retract onto the filled hull fixing the part inside the filled
hull pointwise. The stage retractions are assembled by
`RetractionExhaustion.ofLocallyFiniteClosedCover` (finite covers are locally finite), giving a
`RetractionExhaustion X` with base point `p` and stages the filled hulls. -/
theorem exists_a3RetractionExhaustion_of_finite_closed_covers [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    (K : CompactExhaustion X) (p : X) (hp : ∀ n, p ∈ interior (K n))
    (ι : ℕ → Type*) [hfin : ∀ n, Finite (ι n)] (Z : ∀ n, ι n → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (r : ∀ n i, C(Z n i, relCompactFilledHull X (K n)))
    (hr : ∀ n i (x : Z n i), (x : X) ∈ relCompactFilledHull X (K n) →
      (r n i x : X) = x) :
    ∃ E : RetractionExhaustion X, E.basepoint = p ∧
      ∀ n, E.stage n = relCompactFilledHull X (K n) := by
  let L : CompactExhaustion X := filledHullCompactExhaustion K
  have hfinZ : ∀ n, LocallyFinite (Z n) := fun n => locallyFinite_of_finite (Z n)
  have hcompat : ∀ n i j (x : X) (hxi : x ∈ Z n i) (hxj : x ∈ Z n j),
      r n i ⟨x, hxi⟩ = r n j ⟨x, hxj⟩ := by
    intro n i j x hxi hxj
    by_cases hij : i = j
    · subst hij
      rfl
    · have hxL : x ∈ relCompactFilledHull X (K n) := hinter n i j hij ⟨hxi, hxj⟩
      apply Subtype.ext
      rw [hr n i ⟨x, hxi⟩ hxL, hr n j ⟨x, hxj⟩ hxL]
  have hbase : p ∈ interior (L 0) :=
    interior_mono (subset_relCompactFilledHull (K 0)) (hp 0)
  let E₀ : RetractionExhaustion X :=
    RetractionExhaustion.ofLocallyFiniteClosedCover L (fun n => (L.isCompact n).isClosed)
      Z hZclosed hfinZ (fun n x => hcover n x) r hcompat hr (x₀ := p) hbase
  refine ⟨E₀, ?_, ?_⟩
  · exact RetractionExhaustion.ofLocallyFiniteClosedCover_basepoint L
      (fun n => (L.isCompact n).isClosed) Z hZclosed hfinZ (fun n x => hcover n x) r hcompat hr
      (x₀ := p) hbase
  · intro n
    rw [show E₀.stage n = L n from
      RetractionExhaustion.ofLocallyFiniteClosedCover_stage L (fun n => (L.isCompact n).isClosed)
        Z hZclosed hfinZ (fun n x => hcover n x) r hcompat hr (x₀ := p) hbase n]
    rfl

/-- **Combined L5-to-open assembly.** From finite closed covers and the explicit interior bridge
hypothesis, produces a `SimplyConnectedExhaustion X` with stages
`interior (relCompactFilledHull X (K n))` and base point `p`. -/
theorem nonempty_a3Exhaustion_of_finite_closed_covers [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    [SimplyConnectedSpace X] (K : CompactExhaustion X) (p : X) (hp : ∀ n, p ∈ interior (K n))
    (ι : ℕ → Type*) [hfin : ∀ n, Finite (ι n)] (Z : ∀ n, ι n → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (r : ∀ n i, C(Z n i, relCompactFilledHull X (K n)))
    (hr : ∀ n i (x : Z n i), (x : X) ∈ relCompactFilledHull X (K n) →
      (r n i x : X) = x)
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (relCompactFilledHull X (K n)) →
      IsSimplyConnected (interior (relCompactFilledHull X (K n)))) :
    ∃ E : SimplyConnectedExhaustion X, E.basepoint = p ∧
      ∀ n, E.stage n = interior (relCompactFilledHull X (K n)) := by
  obtain ⟨E, hbp, hE⟩ :=
    exists_a3RetractionExhaustion_of_finite_closed_covers K p hp ι Z hZclosed hcover hinter r hr
  obtain ⟨E', hbp', hE'⟩ := exists_openExhaustion_of_retractionExhaustion E
    (fun n hSC => by
      rw [hE n] at hSC ⊢
      exact hIntSimplyConnected n hSC)
  refine ⟨E', ?_, ?_⟩
  · rw [hbp', hbp]
  · intro n
    rw [hE' n, hE n]

end TauCeti
