/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.Incompressible
public import TauCeti.Topology.Connected.Basic
public import TauCeti.Topology.Connected.CompactExhaustion
public import TauCeti.Topology.Retraction.ClosedCover

/-!
# Exhaustions by retractions and by simply connected open sets

This file records two topological exhaustion interfaces used in the surface exhaustion theorem of
Anghel–Stan (Theorem 12; see the references below).

* `TauCeti.SimplyConnectedExhaustion`: an increasing sequence of open, simply connected (hence
  preconnected) relatively compact sets with nonempty frontier, whose closures are nested strictly
  inside the next stage, covering the ambient space, together with a base point in the first stage.
* `TauCeti.RetractionExhaustion`: a compact exhaustion by closed stages such that each stage is a
  retract of the ambient space (a continuous retraction onto the stage fixing it pointwise
  exists), and a base point in the interior of the first stage.

Every compact subset of a `SimplyConnectedExhaustion` lies in a stage
(`SimplyConnectedExhaustion.exists_superset_of_isCompact`), the base point lies in every stage
(`SimplyConnectedExhaustion.basepoint_mem_stage`), and the ambient space is preconnected
(`SimplyConnectedExhaustion.preconnectedSpace`) and connected
(`SimplyConnectedExhaustion.connectedSpace`). Every stage of a `RetractionExhaustion` is
preconnected when the ambient space is preconnected (`RetractionExhaustion.isPreconnected_stage`)
and simply connected when the ambient space is simply connected
(`RetractionExhaustion.isSimplyConnected_stage`). A `RetractionExhaustion` is assembled from a
compact exhaustion with closed stages and, for each stage, a locally finite closed cover with
compatible piece retractions (`RetractionExhaustion.ofLocallyFiniteClosedCover`; the returned
exhaustion has stages `K n` and base point `x₀`, recorded by its `_exhaustion`, `_stage` and
`_basepoint` simp lemmas). In a noncompact space, the open interiors of the closed stages of a
compact exhaustion with closed stages are the stages of a `SimplyConnectedExhaustion` once each
interior is simply connected (`CompactExhaustion.toSimplyConnectedExhaustion`). In a simply
connected noncompact space, homotopy data on the closed stages of a retraction exhaustion supply
that hypothesis (`RetractionExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract`); the homotopy
need not stay in the stage at intermediate times. More generally, homotopy data on closed simply
connected stages of a compact exhaustion supply the simple connectivity of their interiors
(`CompactExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract`).

In a Hausdorff space, a retraction of the space onto a proper open subset with nonempty frontier is
impossible: by continuity such a retraction would fix every frontier point, which lies outside the
open set. For this reason retractions are stated for the closed compact stages `stage n`, while
the open exhaustion is formed by their interiors `interior (stage n)`.

## Main declarations

* `TauCeti.SimplyConnectedExhaustion`: an exhaustion by open, simply connected (hence preconnected)
  stages with a base point in the first stage.
* `TauCeti.SimplyConnectedExhaustion.isPreconnected_stage`: every stage of an exhaustion is
  preconnected.
* `TauCeti.SimplyConnectedExhaustion.exists_superset_of_isCompact`: every compact subset of the
  ambient space is contained in some stage.
* `TauCeti.SimplyConnectedExhaustion.basepoint_mem_stage`: the base point lies in every stage.
* `TauCeti.SimplyConnectedExhaustion.preconnectedSpace` and
  `TauCeti.SimplyConnectedExhaustion.connectedSpace`: the ambient space is preconnected and
  connected.
* `TauCeti.RetractionExhaustion`: a compact exhaustion by closed stages such that each stage admits
  a continuous retraction of the ambient space onto it.
* `TauCeti.RetractionExhaustion.isPreconnected_stage`: in a preconnected space, every stage of a
  retraction exhaustion is preconnected.
* `TauCeti.RetractionExhaustion.isSimplyConnected_stage`: in a simply connected space, every stage
  of a retraction exhaustion is simply connected.
* `TauCeti.RetractionExhaustion.ofLocallyFiniteClosedCover`: a retraction exhaustion assembled
  from a compact exhaustion with closed stages and locally finite closed covers with compatible
  piece retractions.
* `CompactExhaustion.toSimplyConnectedExhaustion`: in a noncompact space, a compact exhaustion
  with closed stages and simply connected stage interiors gives a `SimplyConnectedExhaustion`.
* `CompactExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract`: in a noncompact space, a compact
  exhaustion with closed, simply connected stages and homotopy data on the stages gives a
  `SimplyConnectedExhaustion` by their interiors.
* `TauCeti.RetractionExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract`: in a simply
  connected noncompact space, a homotopy on each closed stage of a retraction exhaustion which
  starts at the identity, ends in the stage interior and preserves that interior gives the simply
  connected exhaustion by the interiors.

## Relation to the surface exhaustion theorem

In the proof of Theorem 12 of Anghel–Stan (see the references), the analytic construction produces
compact filled hulls `L n` of bordered subsurfaces and retractions of the ambient surface onto the
`L n`. The declarations above record the topological interface for the subsequent steps.
`RetractionExhaustion` packages the closed stages `L n`, the existence of their retractions and a
base point in the interior of the first stage. `CompactExhaustion.toSimplyConnectedExhaustion`
forms the open exhaustion by the interiors `interior (L n)` once these are simply connected, and
`RetractionExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract` derives the simple connectivity
of those interiors from homotopy data on the closed stages in a simply connected noncompact ambient
space; the homotopy need not stay in the stage at intermediate times. More generally,
`CompactExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract` derives the simple connectivity of
the interiors from homotopy data on closed simply connected stages of a compact exhaustion, using
`TauCeti.simplyConnectedSpace_of_homotopyRetract` to transfer simple connectivity to the
interiors. The retractions themselves are to be assembled from compatible maps on the pieces of a
locally finite closed cover by `IsClosed.exists_retraction_of_locallyFinite_closed_cover` in
`TauCeti.Topology.Retraction.ClosedCover`; `RetractionExhaustion.ofLocallyFiniteClosedCover`
performs this assembly for each stage. The construction of the bordered subsurfaces, the
retractions onto their filled hulls and the homotopy data is not part of this file.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6, Theorem 12 (pp. 8–10). Their surface exhaustion theorem exhausts a
  noncompact simply connected Riemann surface by compact simply connected bordered subsurfaces
  with nested interiors. `TauCeti.RetractionExhaustion` records the compact closed stages `L n`,
  the existence of continuous retractions of the ambient space onto them, and a base point in the
  interior of the first stage; `TauCeti.SimplyConnectedExhaustion` records open simply connected
  stages, such as the interiors of the `L n`. The analytic construction of the bordered
  subsurfaces is not part of this file.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti

/-- An exhaustion of a space by open simply connected subsets: an increasing sequence of open and
simply connected (hence preconnected) relatively compact sets with nonempty frontier, whose
closures are nested strictly inside the next stage and which cover the ambient space, together
with a base point in the first stage.

For instance, the stages can be the interiors of compact simply connected bordered subsurfaces with
nested interiors. -/
@[ext]
structure SimplyConnectedExhaustion (X : Type*) [TopologicalSpace X] where
  /-- The exhausting domains. -/
  stage : ℕ → Set X
  /-- Every stage is open. -/
  isOpen : ∀ n, IsOpen (stage n)
  /-- Every stage is simply connected. -/
  isSimplyConnected : ∀ n, IsSimplyConnected (stage n)
  /-- The closure of every stage is compact. -/
  isCompact_closure : ∀ n, IsCompact (closure (stage n))
  /-- Every stage has nonempty frontier. -/
  frontier_nonempty : ∀ n, (frontier (stage n)).Nonempty
  /-- The closures are nested strictly inside the next stage. -/
  nested : ∀ n, closure (stage n) ⊆ stage (n + 1)
  /-- The stages cover the ambient space. -/
  covering : ∀ x : X, ∃ n, x ∈ stage n
  /-- A distinguished point of the first stage. -/
  basepoint : X
  /-- The base point lies in the first stage. -/
  basepoint_mem : basepoint ∈ stage 0

namespace SimplyConnectedExhaustion

variable {X : Type*} [TopologicalSpace X] (E : SimplyConnectedExhaustion X)

/-- Every stage of an exhaustion is preconnected, since it is simply connected. -/
theorem isPreconnected_stage (n : ℕ) : IsPreconnected (E.stage n) :=
  (E.isSimplyConnected n).isPathConnected.isConnected.isPreconnected

/-- The stages of an exhaustion are monotone. -/
theorem stage_mono : Monotone E.stage :=
  monotone_nat_of_le_succ fun n => subset_closure.trans (E.nested n)

/-- The base point lies in every stage. -/
theorem basepoint_mem_stage (n : ℕ) : E.basepoint ∈ E.stage n :=
  E.stage_mono (Nat.zero_le n) E.basepoint_mem

/-- Every compact subset of the ambient space is contained in some stage of an exhaustion. -/
theorem exists_superset_of_isCompact (K : Set X) (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ E.stage n := by
  have hcover : K ⊆ ⋃ n : ℕ, E.stage n := fun x _ => Set.mem_iUnion.mpr (E.covering x)
  exact hK.elim_directed_cover E.stage E.isOpen hcover E.stage_mono.directed_le

/-- The ambient space of a simply connected exhaustion is preconnected: the preconnected stages
form a directed cover. -/
theorem preconnectedSpace (E : SimplyConnectedExhaustion X) : PreconnectedSpace X :=
  TauCeti.preconnectedSpace_of_directed_iUnion E.stage_mono.directed_le
    (fun n => E.isPreconnected_stage n)
    (Set.iUnion_eq_univ_iff.mpr E.covering)

/-- The ambient space of a simply connected exhaustion is connected. -/
theorem connectedSpace (E : SimplyConnectedExhaustion X) : ConnectedSpace X where
  toPreconnectedSpace := E.preconnectedSpace
  toNonempty := ⟨E.basepoint⟩

end SimplyConnectedExhaustion

end TauCeti

namespace CompactExhaustion

variable {X : Type*} [TopologicalSpace X]

/-- The `SimplyConnectedExhaustion` of a noncompact space whose stages are the interiors
`interior (K n)` of a compact exhaustion `K` with closed stages, with base point `x₀ ∈ interior
(K 0)`. The hypothesis `hInt` says that every `interior (K n)` is simply connected. When `K` is
`E.exhaustion` for a `RetractionExhaustion E` in a simply connected ambient space, homotopy data
on the closed stages supply `hInt` through
`CompactExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract`; for a retraction exhaustion this
is `RetractionExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract`. -/
def toSimplyConnectedExhaustion [NoncompactSpace X] (K : CompactExhaustion X)
    (hK : ∀ n, IsClosed (K n)) {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    (hInt : ∀ n, IsSimplyConnected (interior (K n))) :
    TauCeti.SimplyConnectedExhaustion X where
  stage := fun n => interior (K n)
  isOpen := fun _ => isOpen_interior
  isSimplyConnected := hInt
  isCompact_closure := fun n => by
    have hsub : closure (interior (K n)) ⊆ K n := (hK n).closure_interior_subset
    exact (K.isCompact n).of_isClosed_subset isClosed_closure hsub
  frontier_nonempty := fun n => by
    -- In a preconnected space, an open set with compact closure cannot be the whole space.
    have hpre : PreconnectedSpace X :=
      K.preconnectedSpace_of_isPreconnected_interior fun m =>
        (hInt m).isPathConnected.isConnected.isPreconnected
    refine (@nonempty_frontier_iff X _ hpre (interior (K n))).mpr
      ⟨⟨x₀, interior_mono (K.subset (Nat.zero_le n)) hx₀⟩, ?_⟩
    intro hUniv
    exact (K.isCompact n).ne_univ (interior_eq_univ.mp hUniv)
  nested := fun n => by
    have hsub : closure (interior (K n)) ⊆ K n := (hK n).closure_interior_subset
    exact hsub.trans (K.subset_interior_succ n)
  covering := fun x =>
    (K.exists_mem_nhds x).imp fun _ h => mem_interior_iff_mem_nhds.mpr h
  basepoint := x₀
  basepoint_mem := hx₀

@[simp]
theorem toSimplyConnectedExhaustion_stage [NoncompactSpace X] (K : CompactExhaustion X)
    (hK : ∀ n, IsClosed (K n)) {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    (hInt : ∀ n, IsSimplyConnected (interior (K n))) (n : ℕ) :
    (K.toSimplyConnectedExhaustion hK hx₀ hInt).stage n = interior (K n) :=
  (rfl)

@[simp]
theorem toSimplyConnectedExhaustion_basepoint [NoncompactSpace X] (K : CompactExhaustion X)
    (hK : ∀ n, IsClosed (K n)) {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    (hInt : ∀ n, IsSimplyConnected (interior (K n))) :
    (K.toSimplyConnectedExhaustion hK hx₀ hInt).basepoint = x₀ :=
  (rfl)

/-- The `SimplyConnectedExhaustion` of a noncompact space by the open stages `interior (K n)` of a
compact exhaustion `K`, given closed, simply connected stages and homotopy data on them. The data
are a homotopy `H n : I × ↥(K n) → X` from the identity on `K n` into `interior (K n)` which
preserves `interior (K n)` at all times; it is not required to stay in `K n` at intermediate
times. The restriction of `H n` to `I × interior (K n)` exhibits `interior (K n)` as a homotopy
retract of the simply connected stage `K n`, which transfers simple connectivity to the interior
by `TauCeti.simplyConnectedSpace_of_homotopyRetract`. The base point is `x₀`. -/
def toSimplyConnectedExhaustionOfHomotopyRetract [NoncompactSpace X] (K : CompactExhaustion X)
    (hK : ∀ n, IsClosed (K n)) (hsc : ∀ n, IsSimplyConnected (K n))
    {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    {H : ∀ n, I × ↥(K n) → X} (hH : ∀ n, Continuous (H n))
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (K n))
    (hHA : ∀ n t (x : ↥(K n)), (x : X) ∈ interior (K n) → H n (t, x) ∈ interior (K n)) :
    TauCeti.SimplyConnectedExhaustion X :=
  K.toSimplyConnectedExhaustion hK hx₀ fun n => by
    let i : C(interior (K n), K n) := ContinuousMap.inclusion interior_subset
    let r : C(K n, interior (K n)) := ⟨fun x => ⟨H n (1, x), h₁ n x⟩, by fun_prop⟩
    have H' : (ContinuousMap.id (interior (K n))).Homotopy (r.comp i) :=
      { toFun := fun p => ⟨H n (p.1, i p.2), hHA n p.1 (i p.2) p.2.property⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun a => Subtype.ext (h₀ n (i a))
        map_one_left := fun a => Subtype.ext rfl }
    exact @TauCeti.simplyConnectedSpace_of_homotopyRetract (interior (K n)) (K n) _ _ (hsc n) i r H'

@[simp]
theorem toSimplyConnectedExhaustionOfHomotopyRetract_stage [NoncompactSpace X]
    (K : CompactExhaustion X) (hK : ∀ n, IsClosed (K n))
    (hsc : ∀ n, IsSimplyConnected (K n)) {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    {H : ∀ n, I × ↥(K n) → X} (hH : ∀ n, Continuous (H n))
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (K n))
    (hHA : ∀ n t (x : ↥(K n)), (x : X) ∈ interior (K n) → H n (t, x) ∈ interior (K n))
    (n : ℕ) :
    (K.toSimplyConnectedExhaustionOfHomotopyRetract hK hsc hx₀ hH h₀ h₁ hHA).stage n =
      interior (K n) :=
  (rfl)

@[simp]
theorem toSimplyConnectedExhaustionOfHomotopyRetract_basepoint [NoncompactSpace X]
    (K : CompactExhaustion X) (hK : ∀ n, IsClosed (K n))
    (hsc : ∀ n, IsSimplyConnected (K n)) {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    {H : ∀ n, I × ↥(K n) → X} (hH : ∀ n, Continuous (H n))
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (K n))
    (hHA : ∀ n t (x : ↥(K n)), (x : X) ∈ interior (K n) → H n (t, x) ∈ interior (K n)) :
    (K.toSimplyConnectedExhaustionOfHomotopyRetract hK hsc hx₀ hH h₀ h₁ hHA).basepoint = x₀ :=
  (rfl)

end CompactExhaustion

namespace TauCeti

/-- A retraction exhaustion: a compact exhaustion by compact **closed** stages `stage n` such that
each stage admits a continuous retraction of the ambient space onto it fixing the stage pointwise,
and a base point in the interior of the first stage.

In the surface exhaustion theorem of Anghel–Stan (Theorem 12; see the module references), the
stages are the compact closed hulls `L n`; the open stages obtained from them are their interiors
`interior (stage n)` (see `CompactExhaustion.toSimplyConnectedExhaustion`). The base point lies in
the interior of the first stage, hence in the interior of every stage. -/
@[ext]
structure RetractionExhaustion (X : Type*) [TopologicalSpace X] where
  /-- The underlying compact exhaustion of the ambient space. -/
  exhaustion : CompactExhaustion X
  /-- Every stage is closed. -/
  isClosed : ∀ n, IsClosed (exhaustion n)
  /-- Each stage admits a continuous retraction of the ambient space onto it fixing the stage
  pointwise. -/
  exists_retraction : ∀ n, ∃ r : C(X, exhaustion n), ∀ x : exhaustion n, r x = x
  /-- A distinguished point of the interior of the first stage. -/
  basepoint : X
  /-- The base point lies in the interior of the first stage. -/
  basepoint_mem : basepoint ∈ interior (exhaustion 0)

namespace RetractionExhaustion

variable {X : Type*} [TopologicalSpace X]

/-- The stages of a retraction exhaustion. -/
abbrev stage (E : RetractionExhaustion X) (n : ℕ) : Set X := E.exhaustion n

/-- In a preconnected space, every stage of a retraction exhaustion is preconnected, being a
retract of the ambient space. -/
theorem isPreconnected_stage [PreconnectedSpace X] (E : RetractionExhaustion X) (n : ℕ) :
    IsPreconnected (E.stage n) := by
  obtain ⟨r, hr⟩ := E.exists_retraction n
  have hsurj : Function.Surjective r := fun x => ⟨x, hr x⟩
  exact isPreconnected_iff_preconnectedSpace.mpr
    (hsurj.denseRange.preconnectedSpace r.continuous)

/-- In a simply connected space, every stage of a retraction exhaustion is simply connected. -/
theorem isSimplyConnected_stage [SimplyConnectedSpace X] (E : RetractionExhaustion X) (n : ℕ) :
    IsSimplyConnected (E.stage n) := by
  obtain ⟨r, hr⟩ := E.exists_retraction n
  let i : C(E.stage n, X) := ContinuousMap.subtypeVal (E.stage n)
  have h : r.comp i = ContinuousMap.id (E.stage n) := by
    ext x
    simpa only [ContinuousMap.comp_apply, ContinuousMap.id_apply, i,
      ContinuousMap.subtypeVal_apply] using congrArg Subtype.val (hr x)
  exact simplyConnectedSpace_of_leftInverse (i := i) (r := r) h

/-- The base point lies in the interior of every stage. -/
theorem basepoint_mem_interior (E : RetractionExhaustion X) (n : ℕ) :
    E.basepoint ∈ interior (E.stage n) :=
  interior_mono (E.exhaustion.subset (Nat.zero_le n)) E.basepoint_mem

/-- **A retraction exhaustion from locally finite closed covers.** Let `K` be a compact exhaustion
of `X` with closed stages, and for each stage `n` let `Z n i` be a locally finite family of closed
subsets of `X` which, together with `K n`, covers `X`. Let `r n i : C(Z n i, K n)` be maps into
`K n` which agree on overlaps and fix `Z n i ∩ K n` pointwise. The returned `RetractionExhaustion`
has underlying exhaustion `K` (so its stages are `K n`, see `_exhaustion` and `_stage`) and base
point `x₀ ∈ interior (K 0)`; its retraction fields are
obtained by applying `IsClosed.exists_retraction_of_locallyFinite_closed_cover` to each stage, so
the existence of a retraction of `X` onto each `K n` fixing it pointwise is guaranteed by the cover
and piece maps. Agreement of these retractions with the piece maps `r n i` is not recorded in the
returned structure and cannot be recovered from it; for that agreement, see
`IsClosed.exists_retraction_of_locallyFinite_closed_cover`. -/
noncomputable def ofLocallyFiniteClosedCover (K : CompactExhaustion X)
    (hKclosed : ∀ n, IsClosed (K n))
    {ι : ℕ → Type*} (Z : ∀ n, ι n → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i)) (hfin : ∀ n, LocallyFinite (Z n))
    (hcover : ∀ n x, x ∈ K n ∨ ∃ i, x ∈ Z n i)
    (r : ∀ n i, C(Z n i, K n))
    (hrcompat : ∀ n i j (x : X) (hxi : x ∈ Z n i) (hxj : x ∈ Z n j),
      r n i ⟨x, hxi⟩ = r n j ⟨x, hxj⟩)
    (hr : ∀ n i (x : Z n i), (x : X) ∈ K n → (r n i x : X) = x)
    {x₀ : X} (hx₀ : x₀ ∈ interior (K 0)) :
    RetractionExhaustion X := by
  have hspec : ∀ n, ∃ ρ : C(X, K n), (∀ x : K n, ρ x = x) ∧
      ∀ i (x : Z n i), ρ (x : X) = r n i x := fun n =>
    (hKclosed n).exists_retraction_of_locallyFinite_closed_cover (Z n) (hZclosed n) (hfin n)
      (hcover n) (r n) (hrcompat n) (hr n)
  exact ⟨K, hKclosed, fun n => ⟨Classical.choose (hspec n),
    (Classical.choose_spec (hspec n)).1⟩, x₀, hx₀⟩

@[simp]
theorem ofLocallyFiniteClosedCover_exhaustion (K : CompactExhaustion X)
    (hKclosed : ∀ n, IsClosed (K n))
    {ι : ℕ → Type*} (Z : ∀ n, ι n → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i)) (hfin : ∀ n, LocallyFinite (Z n))
    (hcover : ∀ n x, x ∈ K n ∨ ∃ i, x ∈ Z n i)
    (r : ∀ n i, C(Z n i, K n))
    (hrcompat : ∀ n i j (x : X) (hxi : x ∈ Z n i) (hxj : x ∈ Z n j),
      r n i ⟨x, hxi⟩ = r n j ⟨x, hxj⟩)
    (hr : ∀ n i (x : Z n i), (x : X) ∈ K n → (r n i x : X) = x)
    {x₀ : X} (hx₀ : x₀ ∈ interior (K 0)) :
    (ofLocallyFiniteClosedCover K hKclosed Z hZclosed hfin hcover r hrcompat hr hx₀).exhaustion =
      K :=
  (rfl)

@[simp]
theorem ofLocallyFiniteClosedCover_stage (K : CompactExhaustion X)
    (hKclosed : ∀ n, IsClosed (K n))
    {ι : ℕ → Type*} (Z : ∀ n, ι n → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i)) (hfin : ∀ n, LocallyFinite (Z n))
    (hcover : ∀ n x, x ∈ K n ∨ ∃ i, x ∈ Z n i)
    (r : ∀ n i, C(Z n i, K n))
    (hrcompat : ∀ n i j (x : X) (hxi : x ∈ Z n i) (hxj : x ∈ Z n j),
      r n i ⟨x, hxi⟩ = r n j ⟨x, hxj⟩)
    (hr : ∀ n i (x : Z n i), (x : X) ∈ K n → (r n i x : X) = x)
    {x₀ : X} (hx₀ : x₀ ∈ interior (K 0)) (n : ℕ) :
    (ofLocallyFiniteClosedCover K hKclosed Z hZclosed hfin hcover r hrcompat hr hx₀).stage n =
      K n :=
  (rfl)

@[simp]
theorem ofLocallyFiniteClosedCover_basepoint (K : CompactExhaustion X)
    (hKclosed : ∀ n, IsClosed (K n))
    {ι : ℕ → Type*} (Z : ∀ n, ι n → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i)) (hfin : ∀ n, LocallyFinite (Z n))
    (hcover : ∀ n x, x ∈ K n ∨ ∃ i, x ∈ Z n i)
    (r : ∀ n i, C(Z n i, K n))
    (hrcompat : ∀ n i j (x : X) (hxi : x ∈ Z n i) (hxj : x ∈ Z n j),
      r n i ⟨x, hxi⟩ = r n j ⟨x, hxj⟩)
    (hr : ∀ n i (x : Z n i), (x : X) ∈ K n → (r n i x : X) = x)
    {x₀ : X} (hx₀ : x₀ ∈ interior (K 0)) :
    (ofLocallyFiniteClosedCover K hKclosed Z hZclosed hfin hcover r hrcompat hr hx₀).basepoint =
      x₀ :=
  (rfl)

/-- The simply connected exhaustion of a simply connected noncompact space by the open stages
`interior (E.stage n)`, given homotopy data on the closed stages `E.stage n`. This is the
`RetractionExhaustion` case of `CompactExhaustion.toSimplyConnectedExhaustionOfHomotopyRetract`:
the stages are simply connected by `E.isSimplyConnected_stage`. The data are a homotopy
`H n : I × ↥(E.stage n) → X` from the identity on `E.stage n` into `interior (E.stage n)` which
preserves `interior (E.stage n)` at all times; it is not required to stay in `E.stage n` at
intermediate times. The base point is `E.basepoint`. -/
def toSimplyConnectedExhaustionOfHomotopyRetract [SimplyConnectedSpace X] [NoncompactSpace X]
    (E : RetractionExhaustion X) {H : ∀ n, I × ↥(E.stage n) → X}
    (hH : ∀ n, Continuous (H n))
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (E.stage n))
    (hHA : ∀ n t (x : ↥(E.stage n)), (x : X) ∈ interior (E.stage n) →
      H n (t, x) ∈ interior (E.stage n)) :
    SimplyConnectedExhaustion X :=
  E.exhaustion.toSimplyConnectedExhaustionOfHomotopyRetract E.isClosed
    (fun n => E.isSimplyConnected_stage n) E.basepoint_mem hH h₀ h₁ hHA

@[simp]
theorem toSimplyConnectedExhaustionOfHomotopyRetract_stage [SimplyConnectedSpace X]
    [NoncompactSpace X] (E : RetractionExhaustion X) {H : ∀ n, I × ↥(E.stage n) → X}
    (hH : ∀ n, Continuous (H n))
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (E.stage n))
    (hHA : ∀ n t (x : ↥(E.stage n)), (x : X) ∈ interior (E.stage n) →
      H n (t, x) ∈ interior (E.stage n)) (n : ℕ) :
    (E.toSimplyConnectedExhaustionOfHomotopyRetract hH h₀ h₁ hHA).stage n =
      interior (E.stage n) :=
  (rfl)

@[simp]
theorem toSimplyConnectedExhaustionOfHomotopyRetract_basepoint [SimplyConnectedSpace X]
    [NoncompactSpace X] (E : RetractionExhaustion X) {H : ∀ n, I × ↥(E.stage n) → X}
    (hH : ∀ n, Continuous (H n))
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (E.stage n))
    (hHA : ∀ n t (x : ↥(E.stage n)), (x : X) ∈ interior (E.stage n) →
      H n (t, x) ∈ interior (E.stage n)) :
    (E.toSimplyConnectedExhaustionOfHomotopyRetract hH h₀ h₁ hHA).basepoint = E.basepoint :=
  (rfl)

end RetractionExhaustion

end TauCeti

end
