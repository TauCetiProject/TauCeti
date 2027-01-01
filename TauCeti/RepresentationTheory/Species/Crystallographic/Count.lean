/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.FiniteType
public import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
public import TauCeti.RepresentationTheory.Species.Crystallographic.Basic
public import TauCeti.RepresentationTheory.Species.Orientation
import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
public import TauCeti.GroupTheory.Coxeter.Graph
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Graph
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
import TauCeti.LinearAlgebra.RootSystem.FiniteType.FiniteCartan
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.RepresentationTheory.Species.Crystallographic.PositiveRoots
import TauCeti.RepresentationTheory.Species.ShortSequences

/-!
# Counting crystallographic branches

A crystallographic branch system is finite when its Cartan matrix is of finite type. For a connected
loopless graph with `n` vertices it then has `n h / 2` elements, where the Coxeter number `h` is the
order of a product of all the simple reflections, each taken once.

Every dimension sequence with at most four terms has period two. An orientation of a Coxeter diagram
with exponents at most four is therefore crystallographic, and its Cartan matrix has the given
Coxeter matrix. This proves the theorem of Dowbor, Ringel and Simson on the finiteness and size of
the branch system for the diagrams `Aₙ`, `Bₙ = Cₙ`, `Dₙ`, `E₆`, `E₇`, `E₈` and `F₄`, for every
orientation and every choice of labels.

## Main results

In the namespace `TauCeti.DimensionSequence.LabeledGraph`:

* `IsCrystallographic.finite_branchSystem`: finite type implies finitely many branches.
* `IsCrystallographic.two_mul_ncard_branchSystem_eq_numRoots`: the number of branches for the
  Cartan matrix of a Dynkin type.
* `IsCrystallographic.two_mul_ncard_branchSystem`: the count `n h / 2` for a connected graph.
* `IsOrientation.finite_branchSystem_of_le_four` and
  `IsOrientation.two_mul_ncard_branchSystem_of_le_four`: finiteness and the count `n h / 2` for a
  finite Coxeter group with exponents at most four.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
  type*, LNM 832 (1980), §3, Theorem 1, p. 237.
-/

public section

open Matrix

namespace TauCeti.DimensionSequence.LabeledGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : LabeledGraph V}

namespace IsCrystallographic

/-- The root system realizing the transposed Cartan matrix has a base to which
`IsCrystallographic.mem_branchSystem_iff` applies. -/
private theorem cartanMatrix_eq_rootPairingBase (hA : G.cartanMatrixᵀ.IsFiniteCartan) (i j : V) :
    G.cartanMatrix i j = (hA.rootPairingBase ℚ).cartanMatrix (hA.rootPairingBaseEquiv ℚ j)
      (hA.rootPairingBaseEquiv ℚ i) :=
  (congrFun (congrFun (hA.rootPairingBase_cartanMatrix_eq ℚ) j) i).symm

/-- **A crystallographic graph with Cartan matrix of finite type has finitely many branches.** -/
theorem finite_branchSystem (h : G.IsCrystallographic) (hA : IsFiniteType G.cartanMatrix) :
    G.branchSystem.Finite :=
  h.finite_branchSystem_of_base
    (cartanMatrix_eq_rootPairingBase (isFiniteType_iff_isFiniteCartan.mp hA.transpose))

/-- **The number of branches in Dynkin type `t`.** If the Cartan matrix of a loopless
crystallographic graph is the transpose of that of `t`, then there are half as many branches as
roots of `t`: for instance `n²` branches in types `Bₙ` and `Cₙ`, `24` in type `F₄` and `6` in type
`G₂`. -/
theorem two_mul_ncard_branchSystem_eq_numRoots (h : G.IsCrystallographic)
    (hloop : ∀ i, G.label i i = [0, 0]) {t : DynkinType} (ht : t.Valid) (e : V ≃ Fin t.rank)
    (hA : ∀ i j, G.cartanMatrix i j = t.cartanMatrix (e j) (e i)) :
    2 * G.branchSystem.ncard = t.numRoots := by
  have hft := t.isFiniteType_of_eq_cartanMatrix_transpose_submatrix e.toEmbedding (Matrix.ext hA)
  have hA' := isFiniteType_iff_isFiniteCartan.mp hft.transpose
  have hAb := cartanMatrix_eq_rootPairingBase hA'
  rw [h.ncard_branchSystem hAb hloop]
  refine HasCartanType.two_mul_ncard_posRoots_eq_numRoots ?_ ht
  refine (hasCartanType_iff _ _).mpr ⟨(hA'.rootPairingBaseEquiv ℚ).symm.trans e, fun i j ↦ ?_⟩
  simp [← hA, hAb]

/-- In two Coxeter systems whose matrices correspond under `e`, corresponding words spell elements
of the same order. -/
private theorem orderOf_wordProd_map {B B' W W' : Type*} [Group W] [Group W']
    {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W') (e : B ≃ B') (he : M.reindex e = M') (l : List B) :
    orderOf (cs'.wordProd (l.map e)) = orderOf (cs.wordProd l) := by
  subst he
  let f : W ≃* W' :=
    (cs.mulEquiv.trans (M.reindexGroupEquiv e).symm).trans cs'.mulEquiv.symm
  have hf (i : B) : f (cs.simple i) = cs'.simple (e i) := by
    simp [f, CoxeterMatrix.reindexGroupEquiv_symm_apply_simple]
  have hw : f (cs.wordProd l) = cs'.wordProd (l.map e) := by
    simp [CoxeterSystem.wordProd, map_list_prod, Function.comp_def, hf]
  rw [← hw, MulEquiv.orderOf_eq]

/-- **The number of branches is `n h / 2`.** Let `G` be a connected loopless crystallographic graph
with `n` vertices, and suppose that the Coxeter group of its Cartan matrix is finite. Then twice the
number of branches is `n` times the order of the product of all the simple reflections, each taken
once and in any order. -/
theorem two_mul_ncard_branchSystem (h : G.IsCrystallographic)
    (hloop : ∀ i, G.label i i = [0, 0]) (hconn : (@Quiver.underlyingGraph V G.toQuiver).Connected)
    {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem (coxeterMatrixOfGeneralizedCartanMatrix G.cartanMatrix) W) {l : List V}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    2 * G.branchSystem.ncard = Fintype.card V * orderOf (cs.wordProd l) := by
  rw [← G.diagramGraph_cartanMatrix] at hconn
  have hft := (G.isGeneralizedCartan_cartanMatrix.isFiniteType_iff_finite cs).mpr ‹_›
  have hA' := isFiniteType_iff_isFiniteCartan.mp hft.transpose
  have hAb := cartanMatrix_eq_rootPairingBase hA'
  let P := hA'.toRootPairing ℚ
  let b : P.Base := hA'.rootPairingBase ℚ
  let e : V ≃ b.support := hA'.rootPairingBaseEquiv ℚ
  have hM : (coxeterMatrixOfGeneralizedCartanMatrix G.cartanMatrix).reindex e =
      coxeterMatrixOfBase P b := by
    ext i j
    have hA (i j : b.support) : G.cartanMatrix (e.symm i) (e.symm j) = b.cartanMatrix j i := by
      rw [hAb (e.symm i) (e.symm j), e.apply_symm_apply, e.apply_symm_apply]
    rw [coxeterMatrixOfBase_apply, CoxeterMatrix.reindex_apply,
      coxeterMatrixOfGeneralizedCartanMatrix_apply_eq_coxeterOrder _ _ _ (cartanMatrix_apply_self _)
        fun hij ↦ (mem_zero_one_two_three_iff.mp (hft.apply_mul_apply_mem_of_ne hij)).2,
      hA, hA, mul_comm]
  have hirr : P.IsIrreducible := by
    refine RootPairing.isIrreducible_of_connected_diagramGraph_cartanMatrix b ?_
    rw [← (SimpleGraph.Iso.comap e _).connected_iff, ← diagramGraph_transpose,
      ← diagramGraph_submatrix e.injective]
    rwa [show b.cartanMatrixᵀ.submatrix e e = G.cartanMatrix from
      Matrix.ext fun i j ↦ (hAb i j).symm]
  have hcard := b.two_mul_ncard_posRoots_eq_card_support_mul_orderOf_wordProd
    (hnd.map e.injective) (l := l.map e) fun i ↦
      List.mem_map.mpr ⟨e.symm i, hall _, e.apply_symm_apply i⟩
  rw [h.ncard_branchSystem hAb hloop, hcard, ← weylCoxeterSystem_wordProd,
    orderOf_wordProd_map cs _ e hM, Fintype.card_congr e, Fintype.card_coe]

end IsCrystallographic

namespace IsOrientation

variable {C : CoxeterMatrix V}

/-- A label of at most four terms is determined by the product of its first two entries, the
Cartan product of the edge. -/
private theorem coxeterOrder_headD_mul_headD {w : List ℕ} (hw : IsDimensionSequence w)
    (hl : w.length ≤ 4) : ((w.headD 0 : ℤ) * ((w.rotate 1).headD 0 : ℤ) < 4) ∧
      coxeterOrder ((w.headD 0 : ℤ) * ((w.rotate 1).headD 0 : ℤ)) = w.length := by
  have h₂ : 2 ≤ w.length := hw.two_le_length
  obtain h₂ | h₃ | h₄ : w.length = 2 ∨ w.length = 3 ∨ w.length = 4 := by omega
  · rw [hw.eq_of_length_eq_two h₂]; simp
  · rw [hw.eq_of_length_eq_three h₃]; simp
  · obtain rfl | rfl := hw.eq_or_eq_of_length_eq_four h₄ <;> simp

omit [Fintype V] [DecidableEq V] in
/-- **An orientation of a Coxeter diagram with exponents at most four is crystallographic.** The
bound is needed: no label of length `5` has period two, and among the labels of length `6` only
`[1, 3, 1, 3, 1, 3]` and its rotation do. -/
theorem isCrystallographic (h : G.IsOrientation C) (hC : ∀ i j, C i j ≤ 4) :
    G.IsCrystallographic := by
  refine isCrystallographic_iff.mpr fun i j ↦ ?_
  have hzero : ([0, 0] : List ℕ).rotate 2 = [0, 0] := by decide
  rcases eq_or_ne i j with rfl | hij
  · rw [h.loopless, hzero]
  rcases h.edge i j hij with ⟨hl, -⟩ | ⟨hl, -⟩
  · exact (G.isDimensionSequence i j).rotate_two_of_length_le_four (hl.trans_le (hC i j))
  · rw [hl, hzero]

omit [Fintype V] in
/-- For exponents at most four, the Coxeter matrix of the Cartan matrix of an orientation is the
given Coxeter matrix. -/
theorem coxeterMatrix_cartanMatrix (h : G.IsOrientation C) (hC : ∀ i j, C i j ≤ 4) :
    coxeterMatrixOfGeneralizedCartanMatrix G.cartanMatrix = C := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  have key {i j : V} (hij : i ≠ j) (hl : (G.label i j).length = C i j) (h₀ : G.label j i = [0, 0]) :
      G.cartanMatrix i j * G.cartanMatrix j i < 4 ∧
        coxeterOrder (G.cartanMatrix i j * G.cartanMatrix j i) = C i j := by
    have hw := coxeterOrder_headD_mul_headD (G.isDimensionSequence i j) (hl.trans_le (hC i j))
    rw [cartanMatrix_apply_of_ne hij, cartanMatrix_apply_of_label_eq hij.symm h₀, h₀]
    simpa [hl, mul_comm] using hw
  have hkey : G.cartanMatrix i j * G.cartanMatrix j i < 4 ∧
      coxeterOrder (G.cartanMatrix i j * G.cartanMatrix j i) = C i j := by
    rcases h.edge i j hij with ⟨hl, h₀⟩ | ⟨h₀, hl⟩
    · exact key hij hl h₀
    · rw [mul_comm, C.symmetric i j]
      exact key hij.symm (by rw [hl, C.symmetric i j]) h₀
  rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_of_lt_four _ hij hkey.1, hkey.2]

omit [Fintype V] in
/-- For exponents at most four, the Cartan matrix of an orientation is of finite type exactly when
the Coxeter group is finite. -/
theorem isFiniteType_cartanMatrix_iff_finite (h : G.IsOrientation C) (hC : ∀ i j, C i j ≤ 4)
    {W : Type*} [Group W] (cs : CoxeterSystem C W) :
    IsFiniteType G.cartanMatrix ↔ Finite W := by
  obtain rfl := h.coxeterMatrix_cartanMatrix hC
  exact G.isGeneralizedCartan_cartanMatrix.isFiniteType_iff_finite cs

/-- **Finitely many branches for a finite Coxeter group with exponents at most four**, for every
orientation of its diagram and every choice of dimension sequences on the edges. -/
theorem finite_branchSystem_of_le_four (h : G.IsOrientation C) (hC : ∀ i j, C i j ≤ 4)
    {W : Type*} [Group W] [Finite W] (cs : CoxeterSystem C W) : G.branchSystem.Finite :=
  (h.isCrystallographic hC).finite_branchSystem
    ((h.isFiniteType_cartanMatrix_iff_finite hC cs).mpr ‹_›)

/-- **The number of branches is `n h / 2` for a connected finite Coxeter diagram with exponents at
most four**, for every orientation and every choice of labels. Here `n` is the number of vertices,
and the Coxeter number `h` is the order of a product of all the simple reflections, each taken
once. -/
theorem two_mul_ncard_branchSystem_of_le_four (h : G.IsOrientation C) (hC : ∀ i j, C i j ≤ 4)
    (hconn : C.graph.Connected) {W : Type*} [Group W] [Finite W] (cs : CoxeterSystem C W)
    {l : List V} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    2 * G.branchSystem.ncard = Fintype.card V * orderOf (cs.wordProd l) := by
  obtain rfl := h.coxeterMatrix_cartanMatrix hC
  rw [Matrix.graph_coxeterMatrixOfGeneralizedCartanMatrix, G.diagramGraph_cartanMatrix] at hconn
  exact (h.isCrystallographic hC).two_mul_ncard_branchSystem h.loopless hconn cs hnd hall

end IsOrientation

end TauCeti.DimensionSequence.LabeledGraph
