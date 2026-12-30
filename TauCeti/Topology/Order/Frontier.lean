/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.WithBot
public import Mathlib.Topology.Order.Basic
import TauCeti.Data.Finset.Max
import TauCeti.MeasureTheory.SetAlgebra
import TauCeti.Topology.Frontier

/-!
# Subsets of a linear order with finite frontier

In a linear order `R` with closed order topology, a finite union of points and open intervals with
endpoints in `R ∪ {-∞}` and `R ∪ {+∞}` has finite topological frontier
(`Finset.finite_frontier_setOf_mem_or_exists_lt_lt`), because the frontier of an open interval lies
among its finite endpoints and the frontier of a point lies in the singleton itself.

Conversely, in a densely ordered conditionally complete linear order `R` equipped with the order
topology, every subset `s : Set R` with finite topological frontier is a finite union of points and
open intervals with endpoints in `R ∪ {-∞}` and `R ∪ {+∞}`
(`TauCeti.finite_frontier_iff_exists_finset_Ioo`): every gap between consecutive frontier points is
an open order-connected set avoiding `frontier s`, hence contained in `s` or disjoint from `s`.
The finite-endpoint partition argument is factored into
`Finset.exists_eq_setOf_mem_or_exists_lt_lt`, adapted from `TauCeti.isSemialgebraic_fin_one_iff` in
`TauCeti/Geometry/RealAlgebraic/Semialgebraic/OMinimal.lean`.

## Main results

* `Finset.finite_frontier_setOf_mem_or_exists_lt_lt`: a finite union of points and open intervals
  has finite frontier.
* `TauCeti.finite_frontier_iff_exists_finset_Ioo`: in a densely ordered conditionally complete
  linear order, a subset has finite frontier if and only if it is a finite union of points and open
  intervals.
-/

public section

open Set

namespace TauCeti

/-- A finite union of points and open intervals with endpoints in `R ∪ {-∞}` and `R ∪ {+∞}` has
finite topological frontier in any linear order with closed order topology. -/
theorem _root_.Finset.finite_frontier_setOf_mem_or_exists_lt_lt {R : Type*} [LinearOrder R]
    [TopologicalSpace R] [OrderClosedTopology R] (F : Finset R)
    (J : Finset (WithBot R × WithTop R)) :
    (frontier {x : R | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2}).Finite := by
  have hAlg : MeasureTheory.IsSetAlgebra {s : Set R | (frontier s).Finite} :=
    { empty_mem := by simp
      compl_mem := fun _ hs => by simpa [frontier_compl] using hs
      union_mem := fun s t hs ht => (hs.union ht).subset <|
        (frontier_union_subset s t).trans
          (union_subset_union inter_subset_left inter_subset_right) }
  exact hAlg.setOf_mem_or_exists_lt_lt_mem (f := id)
    (fun a => (finite_singleton a).subset isClosed_singleton.frontier_subset)
    (fun a => (finite_singleton a).subset <|
      (frontier_lt_subset_eq continuous_const continuous_id).trans fun x hx => hx.symm)
    (fun a => (finite_singleton a).subset (frontier_lt_subset_eq continuous_id continuous_const))
    F J

/-- In a densely ordered conditionally complete linear order with the order topology, a subset has
finite topological frontier if and only if it is a finite union of points and open intervals with
endpoints in `R ∪ {-∞}` and `R ∪ {+∞}`. The finite-endpoint partition is provided by
`Finset.exists_eq_setOf_mem_or_exists_lt_lt`, adapted from `TauCeti.isSemialgebraic_fin_one_iff`. -/
theorem finite_frontier_iff_exists_finset_Ioo {R : Type*} [ConditionallyCompleteLinearOrder R]
    [DenselyOrdered R] [TopologicalSpace R] [OrderTopology R] {s : Set R} :
    (frontier s).Finite ↔ ∃ (F : Finset R) (J : Finset (WithBot R × WithTop R)),
      s = {x : R | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2} := by
  refine ⟨fun hfin => ?_, fun ⟨F, J, hs⟩ => hs ▸ F.finite_frontier_setOf_mem_or_exists_lt_lt J⟩
  refine hfin.toFinset.exists_eq_setOf_mem_or_exists_lt_lt fun t u htu ht => ?_
  exact isPreconnected_uIcc.subset_of_disjoint_frontier
    (disjoint_left.2 fun z hzu hzf => htu z (hfin.mem_toFinset.2 hzf) hzu)
    ⟨t, left_mem_uIcc, ht⟩ right_mem_uIcc

end TauCeti
