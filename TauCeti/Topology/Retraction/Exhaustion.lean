/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Incompressible
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Exhaustions by retracts and the topological A3 exhaustion interface

The bordered-surface exhaustion A3 produces, for every stage `n`, a compact closed domain `L n`
in the ambient manifold together with a continuous retraction of the whole manifold onto `L n`.
This file records:

* `TauCeti.A3Exhaustion`: the open-stage topological exhaustion matching the analytic
  `IsBorderedDiscDomain` contract (open, preconnected and simply connected stages with compact
  closure, nonempty frontier, strict nesting, coverage and a base point);
* `TauCeti.A3RetractionExhaustion`: the Anghel–Stan output shape, with **closed compact** stages
  `L n` and retractions of the ambient space onto `L n` fixing `L n`;
* `TauCeti.A3RetractionExhaustion.isSimplyConnected_stage`: in a simply connected space, every
  closed stage of a retraction exhaustion is simply connected, using
  `TauCeti.simplyConnectedSpace_of_leftInverse`;
* `TauCeti.A3RetractionExhaustion.toA3Exhaustion`: passing to the open stages `interior (L n)`
  requires two explicit bridge hypotheses on the interiors: preconnectedness of the interior and
  simple connectivity of the interior from simple connectivity of the closed stage.

A retraction of a space onto a proper open subset with nonempty frontier is impossible: by
continuity such a retraction would fix every frontier point, which lies outside the open set. For
this reason retractions are stated for the closed compact filled hulls `L n`, while the open
analytic stages are their interiors `interior (L n)`.

## Main declarations

* `TauCeti.A3Exhaustion`: a compactly bounded exhaustion by open, preconnected, simply connected
  stages, with a base point in the first stage.
* `TauCeti.A3RetractionExhaustion`: a compact exhaustion by closed preconnected stages together
  with retractions of the ambient space onto the stages.
* `TauCeti.A3RetractionExhaustion.toA3Exhaustion` and `nonempty_a3Exhaustion`: a retraction
  exhaustion in a simply connected noncompact preconnected space, together with the two interior
  bridge hypotheses, gives an `A3Exhaustion`.
-/

public section

open Set Topology

namespace TauCeti

section Frontier

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty proper open subset of a preconnected space has nonempty frontier. -/
theorem isOpen_frontier_nonempty [PreconnectedSpace X] {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) (hproper : U ≠ univ) : (frontier U).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclosed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hxU
    have hxfr : x ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hx, hxU⟩
    rw [hempty] at hxfr
    exact hxfr
  exact hproper (IsClopen.eq_univ ⟨hclosed, hU⟩ hne)

end Frontier

/-- A topological A3 exhaustion: an increasing sequence of open, preconnected and simply connected
relatively compact domains, with nonempty frontier, whose closures are nested strictly inside the
next stage and which covers the ambient space, together with a base point in the first stage.

This is the topological core of the bordered-disc exhaustion `BorderedDiscExhaustion` used by the
Green-function construction; the analytic local-barrier condition is supplied separately by the
smooth regular-domain boundary. -/
structure A3Exhaustion (X : Type*) [TopologicalSpace X] where
  /-- The exhausting domains. -/
  stage : ℕ → Set X
  /-- Every stage is open. -/
  isOpen : ∀ n, IsOpen (stage n)
  /-- Every stage is preconnected. -/
  isPreconnected : ∀ n, IsPreconnected (stage n)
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
  /-- The base point where the Green embeddings are normalized. -/
  basepoint : X
  /-- The base point lies in the first stage. -/
  basepoint_mem : basepoint ∈ stage 0

/-- The Anghel–Stan retraction exhaustion: a sequence of compact **closed** domains `stage n`
with a continuous retraction of the ambient space onto each stage fixing the stage pointwise.

The stages are the compact filled hulls `L n`; the open stages used by the analytic
bordered-disc exhaustion are their interiors `interior (stage n)` (see `toA3Exhaustion`). The base
point lies in the interior of the first stage, hence in the interior of every stage. -/
structure A3RetractionExhaustion (X : Type*) [TopologicalSpace X] where
  /-- The exhausting compact domains. -/
  stage : ℕ → Set X
  /-- Every stage is closed. -/
  isClosed : ∀ n, IsClosed (stage n)
  /-- Every stage is compact. -/
  isCompact : ∀ n, IsCompact (stage n)
  /-- Every stage is preconnected. -/
  isPreconnected : ∀ n, IsPreconnected (stage n)
  /-- Each stage lies in the interior of the next stage. -/
  nested : ∀ n, stage n ⊆ interior (stage (n + 1))
  /-- The stages cover the ambient space. -/
  covering : ∀ x : X, ∃ n, x ∈ stage n
  /-- A continuous retraction of the ambient space onto the `n`-th stage. -/
  retract : ∀ n, C(X, stage n)
  /-- Each retraction fixes its stage pointwise. -/
  retract_apply : ∀ n (x : stage n), retract n x = x
  /-- The base point where the Green embeddings are normalized. -/
  basepoint : X
  /-- The base point lies in the interior of the first stage. -/
  basepoint_mem : basepoint ∈ interior (stage 0)

namespace A3RetractionExhaustion

variable {X : Type*} [TopologicalSpace X]

/-- In a simply connected space, every stage of a retraction exhaustion is simply connected. -/
theorem isSimplyConnected_stage [SimplyConnectedSpace X] (E : A3RetractionExhaustion X) (n : ℕ) :
    IsSimplyConnected (E.stage n) := by
  let i : C(E.stage n, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have h : (E.retract n).comp i = ContinuousMap.id (E.stage n) := by
    ext x
    change ((E.retract n) x : X) = (x : X)
    exact congrArg Subtype.val (E.retract_apply n x)
  exact simplyConnectedSpace_of_leftInverse (i := i) (r := E.retract n) h

/-- The base point lies in the interior of every stage. -/
theorem basepoint_mem_interior (E : A3RetractionExhaustion X) (n : ℕ) :
    E.basepoint ∈ interior (E.stage n) := by
  induction n with
  | zero => exact E.basepoint_mem
  | succ n ih => exact E.nested n (interior_subset ih)

/-- Passing from a closed-stage retraction exhaustion to the open-stage topological A3
exhaustion. The open stages are `interior (E.stage n)`; the two fields not supplied by the
closed-stage data are the preconnectedness of the interiors (`hIntPreconnected`) and the bridge
from simple connectivity of the closed stages to simple connectivity of their interiors
(`hIntSimplyConnected`). All other fields — openness, compactness of closures, nonemptiness of
frontiers, strict nestedness, coverage and the base point — are derived. -/
@[expose]
def toA3Exhaustion [SimplyConnectedSpace X] [PreconnectedSpace X] [NoncompactSpace X]
    (E : A3RetractionExhaustion X)
    (hIntPreconnected : ∀ n, IsPreconnected (interior (E.stage n)))
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (E.stage n) →
      IsSimplyConnected (interior (E.stage n))) : A3Exhaustion X where
  stage := fun n => interior (E.stage n)
  isOpen := fun _ => isOpen_interior
  isPreconnected := hIntPreconnected
  isSimplyConnected := fun n => hIntSimplyConnected n (E.isSimplyConnected_stage n)
  isCompact_closure := fun n => by
    have hsub : closure (interior (E.stage n)) ⊆ E.stage n := by
      calc closure (interior (E.stage n)) ⊆ closure (E.stage n) := closure_mono interior_subset
        _ = E.stage n := (E.isClosed n).closure_eq
    exact (E.isCompact n).of_isClosed_subset isClosed_closure hsub
  frontier_nonempty := fun n => by
    refine isOpen_frontier_nonempty isOpen_interior
      ⟨E.basepoint, E.basepoint_mem_interior n⟩ ?_
    intro hUniv
    exact (E.isCompact n).ne_univ (Set.eq_univ_of_univ_subset (hUniv ▸ interior_subset))
  nested := fun n => by
    have hsub : closure (interior (E.stage n)) ⊆ E.stage n := by
      calc closure (interior (E.stage n)) ⊆ closure (E.stage n) := closure_mono interior_subset
        _ = E.stage n := (E.isClosed n).closure_eq
    exact hsub.trans (E.nested n)
  covering := fun x => by
    obtain ⟨m, hm⟩ := E.covering x
    exact ⟨m + 1, E.nested m hm⟩
  basepoint := E.basepoint
  basepoint_mem := E.basepoint_mem

/-- A retraction exhaustion of a simply connected noncompact preconnected space, together with the
two interior bridge hypotheses, produces a topological A3 exhaustion. -/
theorem nonempty_a3Exhaustion [SimplyConnectedSpace X] [PreconnectedSpace X] [NoncompactSpace X]
    (E : A3RetractionExhaustion X)
    (hIntPreconnected : ∀ n, IsPreconnected (interior (E.stage n)))
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (E.stage n) →
      IsSimplyConnected (interior (E.stage n))) :
    Nonempty (A3Exhaustion X) :=
  ⟨E.toA3Exhaustion hIntPreconnected hIntSimplyConnected⟩

end A3RetractionExhaustion

section HomotopyInterior

variable {X : Type*} [TopologicalSpace X]

/-- Simple connectivity passes from a set `L` to its interior when the interior is homotopy
equivalent to `L`. This is the logical content of the second open-stage bridge of the A3
exhaustion: it isolates the geometric task of producing a homotopy equivalence
`interior L ≃ₕ L` (a collar/inward-flow statement for compact regular domains) from the
topological transfer of simple connectivity. -/
theorem isSimplyConnected_interior_of_homotopyEquiv {L : Set X}
    (h : Nonempty (ContinuousMap.HomotopyEquiv (↥(interior L)) (↥L)))
    (hL : IsSimplyConnected L) : IsSimplyConnected (interior L) := by
  obtain ⟨e⟩ := h
  let _ : SimplyConnectedSpace (↥L) := hL
  exact e.simplyConnectedSpace

end HomotopyInterior

section FiniteClosedCover

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map on a finite union of closed sets is continuous on the union. -/
private theorem continuousOn_biUnion_finset_of_isClosed {ι : Type*} (s : Finset ι) (F : ι → Set X)
    (hF : ∀ i ∈ s, IsClosed (F i)) {f : X → Y} (hf : ∀ i ∈ s, ContinuousOn f (F i)) :
    ContinuousOn f (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      have hFa : IsClosed (F a) := hF a (Finset.mem_insert_self a s)
      have hFs : IsClosed (⋃ i ∈ s, F i) :=
        s.finite_toSet.isClosed_biUnion fun i hi => hF i (Finset.mem_insert_of_mem hi)
      exact (hf a (Finset.mem_insert_self a s)).union_of_isClosed
        (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf i (Finset.mem_insert_of_mem hi))) hFa hFs

end FiniteClosedCover

section Assembly

variable {X : Type*} [TopologicalSpace X]

/-- **L5 assembly of retractions from finitely many closed pieces.** Let `L ⊆ X` be closed, and
let `Z i` be finitely many closed sets covering `X` together with `L`, whose pairwise intersections
lie in `L`. If each `Z i` retracts continuously onto `L` fixing `Z i ∩ L`, then `X` retracts
continuously onto `L` fixing `L` pointwise. -/
theorem exists_retraction_of_finite_closed_components {ι : Type*} [Finite ι] {L : Set X}
    (hL : IsClosed L) (Z : ι → Set X) (hZclosed : ∀ i, IsClosed (Z i))
    (hcover : ∀ x : X, x ∈ L ∨ ∃ i, x ∈ Z i)
    (r : ∀ i, C(Z i, L))
    (hrcompat : ∀ i j (x : X) (hxi : x ∈ Z i) (hxj : x ∈ Z j),
      r i ⟨x, hxi⟩ = r j ⟨x, hxj⟩)
    (hr : ∀ i (x : Z i), (x : X) ∈ L → (r i x : X) = x) :
    ∃ ρ : C(X, L), ∀ x : L, ρ x = x := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let idx : (x : X) → x ∉ L → ι := fun x hx =>
    Classical.choose ((hcover x).resolve_left hx)
  have hidx_mem : ∀ (x : X) (hx : x ∉ L), x ∈ Z (idx x hx) := fun x hx =>
    Classical.choose_spec ((hcover x).resolve_left hx)
  let ρ : X → L := fun x =>
    if hx : x ∈ L then ⟨x, hx⟩
    else r (idx x hx) ⟨x, hidx_mem x hx⟩
  have hρL : ContinuousOn ρ L := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : L => ρ (x : X))
    have hEq : (fun x : L => ρ (x : X)) = id := by
      funext x
      simp [ρ, x.property]
    rw [hEq]
    exact continuous_id
  have hρZ : ∀ i, ContinuousOn ρ (Z i) := by
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : Z i => ρ (x : X))
    have hEq : (fun x : Z i => ρ (x : X)) = (fun x : Z i => r i x) := by
      funext x
      by_cases hxL : (x : X) ∈ L
      · apply Subtype.ext
        rw [show ρ (x : X) = ⟨x, hxL⟩ from by simp [ρ, hxL]]
        exact (hr i x hxL).symm
      · have hxi : (x : X) ∈ Z i := x.property
        apply Subtype.ext
        simp only [ρ, dite_eq_right hxL]
        have hcompat := hrcompat (idx (x : X) hxL) i (x : X) (hidx_mem _ hxL) hxi
        exact congrArg Subtype.val hcompat
    rw [hEq]
    exact (r i).continuous
  have hcoverUnion : L ∪ ⋃ i ∈ (Finset.univ : Finset ι), Z i = univ := by
    apply Set.eq_univ_of_univ_subset
    intro x _
    rcases hcover x with hxL | ⟨i, hxi⟩
    · exact Or.inl hxL
    · exact Or.inr (Set.mem_biUnion (Finset.mem_univ i) hxi)
  have hρcont : Continuous ρ := by
    have hBigClosed : IsClosed (⋃ i ∈ (Finset.univ : Finset ι), Z i) :=
      (Finset.univ : Finset ι).finite_toSet.isClosed_biUnion fun i _ => hZclosed i
    have hcontUnion : ContinuousOn ρ (L ∪ ⋃ i ∈ (Finset.univ : Finset ι), Z i) :=
      hρL.union_of_isClosed
        (continuousOn_biUnion_finset_of_isClosed (Finset.univ : Finset ι) Z
          (fun i _ => hZclosed i) (fun i _ => hρZ i)) hL hBigClosed
    rw [hcoverUnion] at hcontUnion
    exact continuousOn_univ.mp hcontUnion
  refine ⟨⟨ρ, hρcont⟩, fun x => ?_⟩
  change ρ (x : X) = x
  simp [ρ, x.property]

/-- A variant of `exists_retraction_of_finite_closed_components` in which agreement of the piece
retractions on overlaps is derived from the closed pieces meeting inside `L`, each piece
retracting into `L`, and each piece retraction fixing `L` pointwise. -/
theorem exists_retraction_of_finite_closed_components_of_inter_eq {ι : Type*} [Finite ι]
    {L : Set X} (hL : IsClosed L) (Z : ι → Set X) (hZclosed : ∀ i, IsClosed (Z i))
    (hcover : ∀ x : X, x ∈ L ∨ ∃ i, x ∈ Z i)
    (hinter : ∀ i j, i ≠ j → Z i ∩ Z j ⊆ L)
    (r : ∀ i, C(Z i, L))
    (hr : ∀ i (x : Z i), (x : X) ∈ L → (r i x : X) = x) :
    ∃ ρ : C(X, L), ∀ x : L, ρ x = x := by
  refine exists_retraction_of_finite_closed_components hL Z hZclosed hcover r ?_ hr
  intro i j x hxi hxj
  by_cases hij : i = j
  · subst hij
    rfl
  · have hxL : x ∈ L := hinter i j hij ⟨hxi, hxj⟩
    apply Subtype.ext
    rw [hr i ⟨x, hxi⟩ hxL, hr j ⟨x, hxj⟩ hxL]

end Assembly

end TauCeti
