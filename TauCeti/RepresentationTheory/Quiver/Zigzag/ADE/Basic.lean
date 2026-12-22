/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.FiniteType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Center
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Dimension

/-!
# Named ADE graphs and their zigzag algebras

This file constructs the `A₂`, `D₄`, `E₈`, and affine `E₈` graphs used as named zigzag examples
from Tau Ceti's standard Cartan-matrix and affine-diagram APIs. The finite graphs are the diagrams
of the standard Cartan matrices `TauCeti.DynkinType.cartanMatrix`, while affine `E₈` is the
already constructed tree `T_{2,3,6}`. Their tree structures determine their edge counts, and the
general dimension and centre theorems then give

```text
                     D₄    E₈    affine E₈
dim Z(G)             14    30        34
dim centre Z(G)       5     9        10.
```

The definitions retain the established node labels: finite nodes use the indices of
`TauCeti.DynkinType.cartanMatrix`. The affine graph uses Tau Ceti's arm-coordinate numbering:
node `0` is trivalent, and the three arms are `1`, `2, 3`, and `4, 5, 6, 7, 8`, numbered outwards.

## Main definitions

* `TauCeti.zigzagA2Graph`, `TauCeti.zigzagD4Graph`, `TauCeti.zigzagE8Graph`, and
  `TauCeti.zigzagAffineE8Graph`: the four named graphs.

## Main results

* `TauCeti.isTree_zigzagA2Graph`, `TauCeti.isTree_zigzagD4Graph`,
  `TauCeti.isTree_zigzagE8Graph`, and `TauCeti.isTree_zigzagAffineE8Graph`: the graphs are trees.
* `TauCeti.not_exists_dynkinType_iso_zigzagAffineE8Graph`: affine `E₈` is not a finite Dynkin
  diagram.
* `TauCeti.finrank_zigzagAlgebra_D4`, `TauCeti.finrank_zigzagAlgebra_E8`, and
  `TauCeti.finrank_zigzagAlgebra_affineE8`: the three zigzag dimensions.
* `TauCeti.finrank_center_zigzagAlgebra_D4`, `TauCeti.finrank_center_zigzagAlgebra_E8`, and
  `TauCeti.finrank_center_zigzagAlgebra_affineE8`: the three centre dimensions.

## References

The zigzag conventions and invariant formulas follow Huerfano--Khovanov, *A category for the
adjoint representation*, Section 3, and Ehrig--Tubbenhauer, *Algebraic properties of zigzag
algebras*, Section 2. The affine `E₈ = T_{2,3,6}` graph shape follows Kac, *Infinite dimensional
Lie algebras*, Chapter 4; its node numbering here is the arm-coordinate convention described above.
-/

public section

namespace TauCeti

/-- The `A₂` graph, read from its Bourbaki-numbered standard Cartan matrix. -/
def zigzagA2Graph : SimpleGraph (Fin 2) :=
  diagramGraph (DynkinType.A 2).cartanMatrix

/-- The `D₄` graph, read from its standard Cartan matrix `CartanMatrix.D 4`. -/
def zigzagD4Graph : SimpleGraph (Fin 4) :=
  diagramGraph (DynkinType.D 4).cartanMatrix

/-- The named `D₄` graph is the diagram of the standard Cartan matrix. -/
theorem zigzagD4Graph_eq_diagramGraph :
    zigzagD4Graph = diagramGraph (DynkinType.D 4).cartanMatrix := (rfl)

/-- The `E₈` graph, read from its Bourbaki-numbered standard Cartan matrix. -/
def zigzagE8Graph : SimpleGraph (Fin 8) :=
  diagramGraph DynkinType.E8.cartanMatrix

/-- The named `E₈` graph is the diagram of the standard Bourbaki-labelled Cartan matrix. -/
theorem zigzagE8Graph_eq_diagramGraph :
    zigzagE8Graph = diagramGraph DynkinType.E8.cartanMatrix := (rfl)

/-- The affine `E₈` graph `T_{2,3,6}`, with node `0` trivalent and each arm numbered outwards. -/
def zigzagAffineE8Graph : SimpleGraph (Fin 9) :=
  AffineDynkinType.E8.graph

/-- **Adjacency in the `A₂` graph**: its two nodes are joined. -/
@[simp]
theorem zigzagA2Graph_adj (i j : Fin 2) : zigzagA2Graph.Adj i j ↔ i ≠ j := by
  rw [zigzagA2Graph, DynkinType.cartanMatrix_A, diagramGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- **Adjacency in the `D₄` graph**, numbered as in `CartanMatrix.D`: node `2` is joined to each of
the other three nodes. -/
@[simp]
theorem zigzagD4Graph_adj (i j : Fin 4) : zigzagD4Graph.Adj i j ↔
    (min (i : ℕ) (j : ℕ), max (i : ℕ) (j : ℕ)) ∈
      [((0 : ℕ), (2 : ℕ)), (1, 2), (2, 3)] := by
  rw [zigzagD4Graph, DynkinType.cartanMatrix_D, diagramGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- **Adjacency in the Bourbaki-labelled `E₈` graph**: the seven edges, listed as the pairs of
node indices they join, smaller index first. -/
@[simp]
theorem zigzagE8Graph_adj (i j : Fin 8) : zigzagE8Graph.Adj i j ↔
    (min (i : ℕ) (j : ℕ), max (i : ℕ) (j : ℕ)) ∈
      [((0 : ℕ), (2 : ℕ)), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] := by
  rw [zigzagE8Graph, DynkinType.cartanMatrix_E8, diagramGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- **Adjacency in the arm-labelled affine `E₈ = T_{2,3,6}` graph**: the eight edges, listed
as the pairs of node indices they join, smaller index first. -/
@[simp]
theorem zigzagAffineE8Graph_adj (i j : Fin 9) : zigzagAffineE8Graph.Adj i j ↔
    (min (i : ℕ) (j : ℕ), max (i : ℕ) (j : ℕ)) ∈
      [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)] := by
  rw [zigzagAffineE8Graph]
  exact AffineDynkinType.graph_E8_adj i j

-- `SimpleGraph.Adj` is not an instance-reducible head, so instance synthesis does not see through
-- the graph definitions on its own: without these declarations every `edgeFinset` and
-- `finrank` statement below fails to elaborate.
/-- Decidable adjacency for `zigzagA2Graph`. -/
instance : DecidableRel zigzagA2Graph.Adj := fun i j ↦
  decidable_of_iff _ (zigzagA2Graph_adj i j).symm

/-- Decidable adjacency for `zigzagD4Graph`. -/
instance : DecidableRel zigzagD4Graph.Adj := fun i j ↦
  decidable_of_iff _ (zigzagD4Graph_adj i j).symm

/-- Decidable adjacency for `zigzagE8Graph`. -/
instance : DecidableRel zigzagE8Graph.Adj := fun i j ↦
  decidable_of_iff _ (zigzagE8Graph_adj i j).symm

/-- Decidable adjacency for `zigzagAffineE8Graph`. -/
instance : DecidableRel zigzagAffineE8Graph.Adj := fun i j ↦
  decidable_of_iff _ (zigzagAffineE8Graph_adj i j).symm

/-! ### Graph structure -/

/-- The `A₂` graph is connected. -/
theorem connected_zigzagA2Graph : zigzagA2Graph.Connected :=
  DynkinType.connected_diagramGraph_cartanMatrix (by simp)

/-- Every node of the `A₂` graph has a neighbour. -/
theorem exists_adj_zigzagA2Graph (i : Fin 2) : ∃ j, zigzagA2Graph.Adj i j :=
  connected_zigzagA2Graph.preconnected.exists_adj_of_nontrivial i

/-- The dart of `A₂` leaving the node `i`. -/
@[expose]
def zigzagA2Dart (i : Fin 2) : zigzagA2Graph.Dart :=
  ⟨(i, i + 1), by fin_cases i <;> simp⟩

@[simp]
theorem zigzagA2Dart_fst (i : Fin 2) : (zigzagA2Dart i).fst = i := (rfl)

@[simp]
theorem zigzagA2Dart_snd (i : Fin 2) : (zigzagA2Dart i).snd = i + 1 := (rfl)

/-- Both nodes of `A₂` have degree one. -/
@[simp]
theorem degree_zigzagA2Graph (i : Fin 2) : zigzagA2Graph.degree i = 1 := by
  fin_cases i <;> decide

/-- The `D₄` graph is connected. -/
theorem connected_zigzagD4Graph : zigzagD4Graph.Connected :=
  DynkinType.connected_diagramGraph_cartanMatrix (by simp)

/-- The `E₈` graph is connected. -/
theorem connected_zigzagE8Graph : zigzagE8Graph.Connected :=
  DynkinType.connected_diagramGraph_cartanMatrix (by simp)

/-- The affine `E₈` graph is connected. -/
theorem connected_zigzagAffineE8Graph : zigzagAffineE8Graph.Connected :=
  AffineDynkinType.graph_connected (by simp)

/-- The `A₂` graph is a tree. -/
theorem isTree_zigzagA2Graph : zigzagA2Graph.IsTree := by
  rw [zigzagA2Graph, DynkinType.cartanMatrix_A]
  have hconn : (diagramGraph (CartanMatrix.A 2)).Connected := by
    rw [← DynkinType.cartanMatrix_A]
    exact connected_zigzagA2Graph
  exact (isFiniteType_cartanMatrix_A 2).isTree_diagramGraph hconn

/-- The `D₄` graph is a tree. -/
theorem isTree_zigzagD4Graph : zigzagD4Graph.IsTree := by
  rw [zigzagD4Graph, DynkinType.cartanMatrix_D]
  have hconn : (diagramGraph (CartanMatrix.D 4)).Connected := by
    rw [← DynkinType.cartanMatrix_D]
    exact connected_zigzagD4Graph
  exact (isFiniteType_cartanMatrix_D 4).isTree_diagramGraph hconn

/-- The `E₈` graph is a tree. -/
theorem isTree_zigzagE8Graph : zigzagE8Graph.IsTree :=
  DynkinType.isFiniteType_cartanMatrix_E8.isTree_diagramGraph connected_zigzagE8Graph

/-- The affine `E₈` graph has eight edges. -/
@[simp]
theorem card_edgeFinset_zigzagAffineE8Graph : zigzagAffineE8Graph.edgeFinset.card = 8 := by
  have h := zigzagAffineE8Graph.two_mul_card_edgeFinset
  let edgePairs : List (ℕ × ℕ) :=
    [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  have hfilter :
      (Finset.univ.filter fun x : Fin 9 × Fin 9 ↦
        zigzagAffineE8Graph.Adj x.1 x.2) =
      Finset.univ.filter fun x : Fin 9 × Fin 9 ↦
        (min (x.1 : ℕ) (x.2 : ℕ), max (x.1 : ℕ) (x.2 : ℕ)) ∈ edgePairs := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [edgePairs] using zigzagAffineE8Graph_adj x.1 x.2
  have hcard :
      (Finset.univ.filter fun x : Fin 9 × Fin 9 ↦
        (min (x.1 : ℕ) (x.2 : ℕ), max (x.1 : ℕ) (x.2 : ℕ)) ∈ edgePairs).card = 16 := by
    decide
  have h' : 2 * zigzagAffineE8Graph.edgeFinset.card =
      (Finset.univ.filter fun x : Fin 9 × Fin 9 ↦
        zigzagAffineE8Graph.Adj x.1 x.2).card := by
    simpa only using h
  rw [hfilter, hcard] at h'
  omega

/-- The affine `E₈ = T_{2,3,6}` graph is a tree. -/
theorem isTree_zigzagAffineE8Graph : zigzagAffineE8Graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  exact ⟨connected_zigzagAffineE8Graph, by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      card_edgeFinset_zigzagAffineE8Graph, Nat.card_fin]⟩

/-- **Affine `E₈` is not a finite Dynkin diagram**: the arm-labelled `T_{2,3,6}` graph is not
isomorphic to the diagram of any valid Dynkin type. -/
theorem not_exists_dynkinType_iso_zigzagAffineE8Graph :
    ¬ ∃ t : DynkinType, t.Valid ∧ Nonempty (zigzagAffineE8Graph ≃g diagramGraph t.cartanMatrix) :=
  AffineDynkinType.not_exists_dynkinType_iso AffineDynkinType.valid_E8
    AffineDynkinType.isGraphical_E8

/-- The `A₂` graph has one edge. -/
@[simp]
theorem card_edgeFinset_zigzagA2Graph : zigzagA2Graph.edgeFinset.card = 1 := by
  have h := isTree_zigzagA2Graph.card_edgeFinset
  norm_num at h ⊢
  omega

/-- The `D₄` graph has three edges. -/
@[simp]
theorem card_edgeFinset_zigzagD4Graph : zigzagD4Graph.edgeFinset.card = 3 := by
  have h := isTree_zigzagD4Graph.card_edgeFinset
  norm_num at h ⊢
  omega

/-- The `E₈` graph has seven edges. -/
@[simp]
theorem card_edgeFinset_zigzagE8Graph : zigzagE8Graph.edgeFinset.card = 7 := by
  have h := isTree_zigzagE8Graph.card_edgeFinset
  norm_num at h ⊢
  omega

/-! ### Zigzag dimensions -/

/-- The zigzag algebra of `D₄` has dimension `14`. -/
theorem finrank_zigzagAlgebra_D4 (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (zigzagAlgebra k zigzagD4Graph) = 14 := by
  rw [finrank_zigzagAlgebra]
  norm_num

/-- The zigzag algebra of `E₈` has dimension `30`. -/
theorem finrank_zigzagAlgebra_E8 (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (zigzagAlgebra k zigzagE8Graph) = 30 := by
  rw [finrank_zigzagAlgebra]
  norm_num

/-- The zigzag algebra of affine `E₈` has dimension `34`. -/
theorem finrank_zigzagAlgebra_affineE8 (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (zigzagAlgebra k zigzagAffineE8Graph) = 34 := by
  rw [finrank_zigzagAlgebra]
  norm_num

/-! ### Centre dimensions -/

/-- The centre of the zigzag algebra of `D₄` has dimension `5`. -/
@[simp high]
theorem finrank_center_zigzagAlgebra_D4 (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (Subalgebra.center k (zigzagAlgebra k zigzagD4Graph)) = 5 := by
  rw [finrank_center_zigzagAlgebra_of_connected k zigzagD4Graph connected_zigzagD4Graph]
  norm_num

/-- The centre of the zigzag algebra of `E₈` has dimension `9`. -/
@[simp high]
theorem finrank_center_zigzagAlgebra_E8 (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (Subalgebra.center k (zigzagAlgebra k zigzagE8Graph)) = 9 := by
  rw [finrank_center_zigzagAlgebra_of_connected k zigzagE8Graph connected_zigzagE8Graph]
  norm_num

/-- The centre of the zigzag algebra of affine `E₈` has dimension `10`. -/
@[simp high]
theorem finrank_center_zigzagAlgebra_affineE8 (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (Subalgebra.center k (zigzagAlgebra k zigzagAffineE8Graph)) = 10 := by
  rw [finrank_center_zigzagAlgebra_of_connected k zigzagAffineE8Graph
    connected_zigzagAffineE8Graph]
  norm_num

end TauCeti
