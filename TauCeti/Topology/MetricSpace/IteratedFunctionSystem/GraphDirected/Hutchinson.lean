/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Basic
public import Mathlib.Topology.MetricSpace.Closeds

import TauCeti.Topology.MetricSpace.Closeds
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Existence and uniqueness of the attractor of a graph-directed system

Let `G : TauCeti.GraphIFS V ι X` be a graph-directed system with finitely many edges in which every
vertex is the source of an edge. Its Hutchinson operator `G.hutchinson` sends a family `M` of
nonempty compact sets, one for each vertex, to the family of the unions
`⋃ {G e '' M (G.tgt e) | G.src e = v}`. For the largest of the Hausdorff distances between the sets
of the vertices it is a contraction with constant the largest ratio `G.maxRatio`
(`TauCeti.GraphIFS.contractingWith_hutchinson`), and its fixed points are the attractors
(`TauCeti.GraphIFS.isAttractor_iff_isFixedPt_hutchinson`).

Consequently two attractors of a system with finitely many edges are equal, with no completeness
assumption (`TauCeti.GraphIFS.IsAttractor.unique`), and on a nonempty complete metric space there
is exactly one attractor (`TauCeti.GraphIFS.existsUnique_isAttractor`), the family `G.attractor`.
The hypothesis on the sources is necessary, by `TauCeti.GraphIFS.IsAttractor.surjective_src`. For a
graph with one vertex this is Hutchinson's theorem `TauCeti.IFS.existsUnique_isAttractor`.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829, Theorem 1.
-/

public section

open Function Metric Set TopologicalSpace
open scoped NNReal ENNReal

namespace TauCeti.GraphIFS

variable {V ι X : Type*} [MetricSpace X] (G : GraphIFS V ι X)

/-! ### The Hutchinson operator -/

/-- The Hutchinson operator of a graph-directed system with finitely many edges in which every
vertex is the source of an edge: it sends a family `M` of nonempty compact sets to the family of the
unions of the images `G e '' M (G.tgt e)` over the edges `e` leaving each vertex. -/
def hutchinson [Finite ι] (hsrc : Surjective G.src) (M : V → NonemptyCompacts X) (v : V) :
    NonemptyCompacts X where
  carrier := ⋃ (e : ι) (_ : G.src e = v), G e '' M (G.tgt e)
  isCompact' := isCompact_iUnion fun e ↦ isCompact_iUnion fun _ ↦
    (M _).isCompact.image (G.continuous e)
  nonempty' :=
    have ⟨e, he⟩ := hsrc v
    ((M _).nonempty.image _).mono (subset_iUnion₂_of_subset e he Subset.rfl)

variable [Finite ι] {G} {hsrc : Surjective G.src} {M : V → NonemptyCompacts X} {v : V}

@[simp, norm_cast]
theorem coe_hutchinson :
    (G.hutchinson hsrc M v : Set X) = ⋃ (e : ι) (_ : G.src e = v), G e '' M (G.tgt e) :=
  (rfl)

@[simp]
theorem mem_hutchinson {x : X} :
    x ∈ G.hutchinson hsrc M v ↔ ∃ e, G.src e = v ∧ ∃ y ∈ M (G.tgt e), G e y = x := by
  simp [← SetLike.mem_coe]

/-- A family of nonempty compact sets is an attractor exactly when it is a fixed point of the
Hutchinson operator. -/
theorem isAttractor_iff_isFixedPt_hutchinson :
    (G.IsAttractor fun v ↦ M v) ↔ IsFixedPt (G.hutchinson hsrc) M := by
  refine ⟨fun h ↦ funext fun v ↦ NonemptyCompacts.ext (coe_hutchinson.trans (h.iUnion_image_eq v)),
    fun h ↦ ⟨fun v ↦ (M v).isCompact, fun v ↦ (M v).nonempty, fun v ↦ ?_⟩⟩
  rw [← coe_hutchinson (hsrc := hsrc), h]

variable (hsrc) in
/-- The Hutchinson operator is Lipschitz for the largest of the Hausdorff distances between the
sets of the vertices, with constant the largest ratio. -/
theorem lipschitzWith_hutchinson [Fintype V] : LipschitzWith G.maxRatio (G.hutchinson hsrc) := by
  refine fun M N ↦ edist_pi_le_iff.2 fun v ↦ ?_
  simp only [NonemptyCompacts.edist_eq, coe_hutchinson]
  refine hausdorffEDist_iUnion_le.trans (iSup_le fun e ↦
    hausdorffEDist_iUnion_le.trans (iSup_le fun _ ↦ ?_))
  refine ((G.lipschitz e).hausdorffEDist_image_le (G.ratio_ne_zero e) _ _).trans ?_
  rw [← NonemptyCompacts.edist_eq]
  exact mul_le_mul' (ENNReal.coe_le_coe.2 (G.ratio_le_maxRatio e)) (edist_le_pi_edist M N _)

variable (hsrc) in
/-- The Hutchinson operator is a contraction for the largest of the Hausdorff distances between the
sets of the vertices. -/
theorem contractingWith_hutchinson [Fintype V] :
    ContractingWith G.maxRatio (G.hutchinson hsrc) :=
  ⟨G.maxRatio_lt_one, lipschitzWith_hutchinson hsrc⟩

/-! ### Existence and uniqueness -/

namespace IsAttractor

variable {K K' : V → Set X}

omit [Finite ι] in
/-- An attractor, as a family of nonempty compact sets. -/
def toNonemptyCompacts (hK : G.IsAttractor K) (v : V) : NonemptyCompacts X :=
  ⟨⟨K v, hK.isCompact v⟩, hK.nonempty v⟩

omit [Finite ι] in
@[simp]
theorem coe_toNonemptyCompacts (hK : G.IsAttractor K) (v : V) :
    (hK.toNonemptyCompacts v : Set X) = K v :=
  (rfl)

theorem isFixedPt_hutchinson (hK : G.IsAttractor K) :
    IsFixedPt (G.hutchinson hK.surjective_src) hK.toNonemptyCompacts :=
  isAttractor_iff_isFixedPt_hutchinson.1 (by simpa using hK)

/-- Two attractors of a graph-directed system with finitely many edges are equal. No completeness is
needed: a contraction has at most one fixed point. -/
theorem unique (hK : G.IsAttractor K) (hK' : G.IsAttractor K') : K = K' := by
  have := Finite.of_surjective G.src hK.surjective_src
  have := Fintype.ofFinite V
  have h := (contractingWith_hutchinson hK.surjective_src).fixedPoint_unique'
    hK.isFixedPt_hutchinson hK'.isFixedPt_hutchinson
  funext v
  simpa using congrArg ((↑) : NonemptyCompacts X → Set X) (congrFun h v)

end IsAttractor

section Complete

variable [CompleteSpace X] [Nonempty X]

variable (G) in
/-- The attractor of a graph-directed system with finitely many edges, in which every vertex is the
source of an edge, on a nonempty complete metric space: the fixed point of the Hutchinson operator,
given by the contraction mapping theorem on the complete metric space of families of nonempty
compact sets. -/
noncomputable def attractor (hsrc : Surjective G.src) : V → NonemptyCompacts X :=
  have := Finite.of_surjective G.src hsrc
  letI := Fintype.ofFinite V
  ContractingWith.fixedPoint (G.hutchinson hsrc) (contractingWith_hutchinson hsrc)

theorem isAttractor_attractor (hsrc : Surjective G.src) :
    G.IsAttractor fun v ↦ G.attractor hsrc v := by
  have := Finite.of_surjective G.src hsrc
  let _ := Fintype.ofFinite V
  exact isAttractor_iff_isFixedPt_hutchinson.2
    (ContractingWith.fixedPoint_isFixedPt (contractingWith_hutchinson hsrc))

theorem IsAttractor.eq_attractor {K : V → Set X} (hK : G.IsAttractor K) :
    K = fun v ↦ (G.attractor hK.surjective_src v : Set X) :=
  hK.unique (isAttractor_attractor _)

theorem isAttractor_iff_eq_attractor (hsrc : Surjective G.src) {K : V → Set X} :
    G.IsAttractor K ↔ K = fun v ↦ (G.attractor hsrc v : Set X) :=
  ⟨IsAttractor.eq_attractor, fun h ↦ h ▸ isAttractor_attractor hsrc⟩

/-- **Existence and uniqueness of the attractor.** On a nonempty complete metric space, a
graph-directed system with finitely many edges in which every vertex is the source of an edge has
exactly one attractor (Mauldin and Williams 1988, Theorem 1, there for similarities of `ℝᵐ` and
cycles with product of ratios below `1`). -/
theorem existsUnique_isAttractor (hsrc : Surjective G.src) : ∃! K : V → Set X, G.IsAttractor K :=
  ⟨_, isAttractor_attractor hsrc, fun _ hK ↦ hK.eq_attractor⟩

end Complete

end TauCeti.GraphIFS
