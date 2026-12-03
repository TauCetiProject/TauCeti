/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.CyclicQuotient
public import TauCeti.RepresentationTheory.Quiver.Zigzag.AInfinity.NonFormal
import TauCeti.Combinatorics.SimpleGraph.Copy
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible

/-!
# Non-formal quartic deformations of zigzag algebras in characteristic two

Let `Z` be the zigzag algebra of a finite simple graph `G` with no isolated vertex, graded by path
length and regarded as an `A∞` algebra whose only operation is the product
(`TauCeti.zigzagStrictAInfinityAlgebra`), over a nontrivial commutative ring `k` in which
`2 = 0`. This file shows that if some vertex `v` of `G` has three distinct neighbours, then a
quartic loop deformation of `Z` is not formal, so `Z` is not intrinsically formal.

Over every nontrivial commutative ring, a vertex with four neighbours, or two vertices with three
neighbours each joined by a walk, already give non-formal quartic deformations
(`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_four_le_degree`,
`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_three_le_degree`). A single
trivalent vertex is what the Dynkin diagrams `Dₙ`, `E₆`, `E₇` and `E₈` have, and for them `2` is a
bad prime. By Liu and Wang's theorem, the zigzag algebra of a finite tree is intrinsically formal
exactly when the tree is a Dynkin diagram and the characteristic is not a bad prime of its type.
This file proves the failure of intrinsic formality at the bad prime `2`
(`TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_isBadPrime_two`).

## The detecting functional

Number `D₄` as in `CartanMatrix.D 4`, with branch node `2` and leaves `0`, `1`, `3`. Three distinct
neighbours `a`, `b`, `c` of `v` give a copy of `D₄` in `G`, sending `2` to `v` and the leaves to
`a`, `b`, `c`. Send each dart of `G` to the class in the signless preprojective algebra `Π⁺(D₄)`
of the corresponding arrow of `D₄` if the dart is the image of one, and to zero otherwise. These
classes satisfy the signless relations of `G`, which are the local relations of the quadratic dual
of `Z`, because the copy carries the relations of `D₄` and the classes vanish off the copy.

When `2 = 0`, the Frobenius functional `φ` of `Π⁺(D₄)`
(`TauCeti.signlessPreprojectiveD4FrobeniusFunctional`) is symmetric
(`TauCeti.isSymmetricFrobeniusFunctional_signlessPreprojectiveD4FrobeniusFunctional`). Since
`-x = x`, it is then anticyclic on the arrow classes, which is what the quartic obstruction theory
of `TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_of_anticyclic_four` asks for. On the closed
walk `3 → 2 → 1 → 2 → 3` through two distinct leaves it takes the value `1`, so the loop deformation
of the image of this walk in `G` is not formal. Since `φ` is symmetric, the same value shows that
the class of the walk in the cyclic quotient of `Π⁺(D₄)` is nonzero: this is the degree-four
phenomenon behind the bad prime `2` of type `D` (compare
`TauCeti.signlessWord_D4_cyclicWord_not_mem_commutatorSubmodule`).

## Main results

* `TauCeti.not_isFormal_zigzagLoopAInfinityAlgebra_single_of_two_eq_zero`: when `2 = 0`, for three
  distinct darts `δ 0`, `δ 1`, `δ 2` with a common head, the loop deformation of the single closed
  walk `(δ 2).symm, δ 0, (δ 0).symm, δ 2` (in product order) is not formal.
* `TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_two_eq_zero`,
  `TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_two_eq_zero_of_three_le_degree`
  and `TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_two_eq_zero_of_three_le_degree`: when
  `2 = 0`, the strict and public zigzag algebras of a graph with a vertex of degree at least three
  are not intrinsically formal (connected in the public case).
* `TauCeti.not_isZigzagAlgebraIntrinsicallyFormal_of_isBadPrime_two`: when `2 = 0` and `2` is a
  bad prime of a valid Dynkin type `t`, that is for `t` of type `D` or `E`, the zigzag algebra of a
  graph isomorphic to the diagram of `t` is not intrinsically formal.

## References

* Junyang Liu and Zhengfang Wang, *A-infinity deformations of zigzag algebras via Ginzburg dg
  algebras*, https://arxiv.org/abs/2301.06757, Theorem 1.1 and Section 4.
* T. Kadeishvili, *The structure of the `A(∞)`-algebra, and the Hochschild and Harrison
  cohomologies*, Trudy Tbiliss. Mat. Inst. 91 (1988), 19--27, for the obstruction method.
-/

public section

namespace TauCeti

open DoubledQuiver

universe u w

variable {k : Type w} [CommRing k] {V : Type u} {G : SimpleGraph V}

/-! ### A copy of `D₄` at a trivalent vertex -/

section Copy

/-- The copy of `D₄` in `G` sending the branch node `2` to `v` and the leaves `0`, `1`, `3` to
`a`, `b`, `c`. -/
private def d4Copy {v a b c : V} (ha : G.Adj a v) (hb : G.Adj b v) (hc : G.Adj c v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : zigzagD4Graph.Copy G where
  toHom := ⟨![a, b, v, c], fun {i j} h ↦ by
    -- Two vertices of `D₄` are adjacent exactly when one of them is the branch node `2`.
    have hD : ∀ i j : Fin 4, zigzagD4Graph.Adj i j ↔ i = 2 ∧ j ≠ 2 ∨ j = 2 ∧ i ≠ 2 := by decide
    rw [hD] at h
    fin_cases i <;> fin_cases j <;> simp_all [G.adj_comm]⟩
  injective' i j h := by
    have hav := G.ne_of_adj ha
    have hbv := G.ne_of_adj hb
    have hcv := G.ne_of_adj hc
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end Copy

/-! ### The non-formal deformation -/

section NonFormal

attribute [local instance] SimpleGraph.neighborSetFintypeOfFinite

variable [Finite V] {hns : ∀ i : V, ∃ j, G.Adj i j}

/-- **A non-formal quartic deformation of a zigzag algebra in characteristic two.** Let `2 = 0`
in the nontrivial commutative ring `k`, and let `δ 0`, `δ 1`, `δ 2` be three distinct darts with a
common head `v`, for instance the darts into `v` from three distinct neighbours. The loop
deformation whose quartic operation is the loop operation of the single closed walk
`(δ 2).symm, δ 0, (δ 0).symm, δ 2` (in product order) is a minimal, strictly unital `A∞`
structure on the zigzag algebra, with its grading and product, which is not formal: it is not
`A∞` isomorphic to the strict zigzag algebra. -/
theorem not_isFormal_zigzagLoopAInfinityAlgebra_single_of_two_eq_zero [Nontrivial k]
    (h2 : (2 : k) = 0) {δ : Fin 3 → G.Dart} (hδ : Function.Injective δ) {v : V}
    (hv : ∀ i, (δ i).snd = v) :
    ¬(zigzagLoopAInfinityAlgebra hns _
      (fst_eq_snd_of_mem_support_single_rotate_zigzagBacktrackWalk
        ((hv 2).trans (hv 0).symm) (1 : k))).IsFormal := by
  classical
  have := Fintype.ofFinite V
  -- The tails of the three darts are distinct neighbours of `v`.
  have hfst {i j : Fin 3} (h : (δ i).fst = (δ j).fst) : i = j :=
    hδ ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h ((hv i).trans (hv j).symm)))
  have hadj (i : Fin 3) : G.Adj (δ i).fst v := hv i ▸ (δ i).adj
  let F := d4Copy (hadj 1) (hadj 0) (hadj 2) (fun h ↦ absurd (hfst h) (by decide))
    (fun h ↦ absurd (hfst h) (by decide)) (fun h ↦ absurd (hfst h) (by decide))
  let A : Fin 4 → Fin 4 → signlessPreprojectiveAlgebra k (DoubledQuiver zigzagD4Graph) :=
    fun i j ↦ signlessArrow k zigzagD4Graph i j
  let β : G.Dart → signlessPreprojectiveAlgebra k (DoubledQuiver zigzagD4Graph) :=
    fun d ↦ F.extendByZero A d.fst d.snd
  -- The classes `β` satisfy the signless relations of `G`.
  have hβ (u : V) : ∑ d : G.Dart with d.snd = u, β d * β d.symm = 0 := by
    rw [G.sum_dart_snd_eq_sum_neighborSet, ← F.sum_extendByZero_mul_extendByZero A (mul_zero 0)
      (sum_neighborFinset_signlessArrow_mul_signlessArrow k zigzagD4Graph) u]
    exact (Finset.sum_subtype _ (fun w ↦ G.mem_neighborFinset u w)
      fun w ↦ F.extendByZero A w u * F.extendByZero A u w).symm
  -- When `2 = 0`, the symmetric Frobenius functional of `D₄` is anticyclic.
  have hsymm := isSymmetricFrobeniusFunctional_signlessPreprojectiveD4FrobeniusFunctional k h2
  have hneg (x : k) : -x = x := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  have hφ (e : G.Dart) (y : signlessPreprojectiveAlgebra k (DoubledQuiver zigzagD4Graph)) :
      signlessPreprojectiveD4FrobeniusFunctional k (y * β e) =
        -signlessPreprojectiveD4FrobeniusFunctional k (β e * y) := by
    rw [hneg, hsymm.apply_mul_comm]
  -- On the walk, the classes are those of the arrows of the walk `3 → 2 → 1 → 2 → 3` in `D₄`.
  have hβF {d : G.Dart} {i j : Fin 4} (h : zigzagD4Graph.Adj i j) (hi : d.fst = F i)
      (hj : d.snd = F j) : β d = A i j := by
    simp only [β, hi, hj]
    exact F.extendByZero_apply_apply_of_adj A h
  refine not_isFormal_zigzagLoopAInfinityAlgebra_of_anticyclic_four β hβ
    (signlessPreprojectiveD4FrobeniusFunctional k) hφ _ _ ?_
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun w _ hw ↦ by
    rw [Finsupp.single_eq_of_ne hw, mul_zero], Finsupp.single_eq_same, mul_one]
  have hword : (List.ofFn fun t ↦ β (zigzagBacktrackWalk G (δ 2).symm (δ 0) (t + 1))).prod =
      signlessWord k zigzagD4Graph [3, 2, 1, 2, 3] := by
    simp [List.ofFn_succ, zigzagBacktrackWalk_def, A, -signlessArrow_of_adj,
      hβF (d := δ 0) (i := 1) (j := 2) (by decide) rfl (hv 0),
      hβF (d := (δ 0).symm) (i := 2) (j := 1) (by decide) (hv 0) rfl,
      hβF (d := δ 2) (i := 3) (j := 2) (by decide) rfl (hv 2),
      hβF (d := (δ 2).symm) (i := 2) (j := 3) (by decide) (hv 2) rfl]
  -- The closed walk from the leaf `3` through the leaf `1` has socle sign `1`.
  rw [hword, signlessPreprojectiveD4FrobeniusFunctional_signlessWord]
  simp

end NonFormal

/-! ### Intrinsic formality -/

section IntrinsicFormality

variable [Finite V] {hns : ∀ i : V, ∃ j, G.Adj i j}

local notation "𝒵" => zigzagStrictAInfinityAlgebra k hns

/-- **The zigzag algebra of a graph with a trivalent vertex is not intrinsically formal in
characteristic two**: when `2 = 0` in the nontrivial commutative ring `k` and three distinct darts
of `G` have a common head, some `A∞` algebra whose cohomology algebra is the path-graded zigzag
algebra is not formal. -/
theorem not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_two_eq_zero [Nontrivial k]
    (h2 : (2 : k) = 0) {δ : Fin 3 → G.Dart} (hδ : Function.Injective δ) {v : V}
    (hv : ∀ i, (δ i).snd = v) : ¬(𝒵).IsIntrinsicallyFormal :=
  not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_not_isFormal
    (not_isFormal_zigzagLoopAInfinityAlgebra_single_of_two_eq_zero h2 hδ hv)

/-- **In characteristic two, a graph with a vertex of degree at least three admits a non-formal
quartic loop deformation**, over every nontrivial commutative ring in which `2 = 0`. -/
theorem exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_two_eq_zero_of_three_le_degree
    [Nontrivial k] (h2 : (2 : k) = 0) {v : V} [Fintype (G.neighborSet v)] (hv : 3 ≤ G.degree v) :
    ∃ (c : (Fin 4 → G.Dart) →₀ k) (hc : ∀ w ∈ c.support, ∀ i, (w i).fst = (w (i + 1)).snd),
      ¬(zigzagLoopAInfinityAlgebra hns c hc).IsFormal := by
  obtain ⟨ι⟩ : Nonempty (Fin 3 ↪ G.neighborSet v) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree])
  exact ⟨_, _, not_isFormal_zigzagLoopAInfinityAlgebra_single_of_two_eq_zero h2
    (δ := fun i ↦ ⟨((ι i : V), v), (ι i).property.symm⟩)
    (fun i j h ↦ ι.injective (Subtype.ext (congrArg (·.fst) h))) (v := v) fun _ ↦ rfl⟩

/-- **In characteristic two, the zigzag algebra of a graph with a vertex of degree at least three
is not intrinsically formal**, over every nontrivial commutative ring in which `2 = 0`. This is
`TauCeti.not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_two_eq_zero` for the darts into
`v` from three distinct neighbours. -/
theorem not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_two_eq_zero_of_three_le_degree
    [Nontrivial k] (h2 : (2 : k) = 0) {v : V} [Fintype (G.neighborSet v)] (hv : 3 ≤ G.degree v) :
    ¬(𝒵).IsIntrinsicallyFormal := by
  obtain ⟨_, _, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_two_eq_zero_of_three_le_degree
      (k := k) (hns := hns) h2 hv
  exact not_isIntrinsicallyFormal_zigzagStrictAInfinityAlgebra_of_not_isFormal hnf

/-- **In characteristic two, connected graphs with a vertex of degree at least three are not
intrinsically formal**: the public path-graded zigzag algebra `TauCeti.zigzagAlgebra k G` has a
non-formal minimal strictly unital `A∞` deformation whenever `2 = 0` in the nontrivial commutative
ring `k`. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_of_two_eq_zero_of_three_le_degree [Nontrivial k]
    (h2 : (2 : k) = 0) (hconn : G.Connected) {v : V} [Fintype (G.neighborSet v)]
    (hv : 3 ≤ G.degree v) : ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  have : Nontrivial V := G.nontrivial_of_degree_ne_zero (by omega : G.degree v ≠ 0)
  obtain ⟨_, _, hnf⟩ :=
    exists_not_isFormal_zigzagLoopAInfinityAlgebra_of_two_eq_zero_of_three_le_degree
      (k := k) (hns := hconn.preconnected.exists_adj_of_nontrivial) h2 hv
  exact not_isZigzagAlgebraIntrinsicallyFormal_of_not_isFormal_zigzagLoopAInfinityAlgebra hconn hnf

/-- Transport of the characteristic-two non-formality along an isomorphism `e : G ≃g H` onto a
connected graph `H` with three distinct neighbours `x 0`, `x 1`, `x 2` of a vertex `b`. -/
private theorem not_isZigzagAlgebraIntrinsicallyFormal_of_iso_of_two_eq_zero [Nontrivial k]
    (h2 : (2 : k) = 0) {W : Type*} {H : SimpleGraph W} (hH : H.Connected) (e : G ≃g H) {b : W}
    {x : Fin 3 → W} (hx : Function.Injective x) (hadj : ∀ i, H.Adj (x i) b) :
    ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  let δ : Fin 3 → G.Dart := fun i ↦ ⟨(e.symm (x i), e.symm b), e.symm.map_adj_iff.mpr (hadj i)⟩
  have : Nontrivial V := ⟨⟨_, _, (δ 0).adj.ne⟩⟩
  exact not_isZigzagAlgebraIntrinsicallyFormal_of_not_isFormal_zigzagLoopAInfinityAlgebra
    (e.connected_iff.mpr hH) (not_isFormal_zigzagLoopAInfinityAlgebra_single_of_two_eq_zero h2
      (δ := δ) (fun i j h ↦ hx (e.symm.injective (congrArg (·.fst) h))) (v := e.symm b)
      fun _ ↦ rfl)

/-- **Liu and Wang's theorem at the bad prime two: the zigzag algebras of `Dₙ`, `E₆`, `E₇` and
`E₈` are not intrinsically formal in characteristic two.** Let `t` be a valid Dynkin type for which
`2` is a bad prime (`TauCeti.IsBadPrime`), that is a type `D` or `E`, and let `2 = 0` in the
nontrivial commutative ring `k`. Then the public path-graded zigzag algebra
`TauCeti.zigzagAlgebra k G` of any graph `G` isomorphic to the diagram of `t` has a non-formal
minimal strictly unital `A∞` deformation. The trivalent node of the diagram supplies it. -/
theorem not_isZigzagAlgebraIntrinsicallyFormal_of_isBadPrime_two [Nontrivial k]
    (h2 : (2 : k) = 0) {t : DynkinType} (ht : t.Valid) (hp : IsBadPrime t 2)
    (e : G ≃g diagramGraph t.cartanMatrix) : ¬IsZigzagAlgebraIntrinsicallyFormal k G := by
  have hconn := DynkinType.connected_diagramGraph_cartanMatrix ht
  cases t with
  | A _ | B _ | C _ | F4 | G2 => simp at hp
  | D n =>
    -- The branch node `2` of `Dₙ` has the neighbours `0`, `1` and `3`.
    have hn : 4 ≤ n := DynkinType.valid_D.mp ht
    let H : SimpleGraph (Fin n) := diagramGraph (DynkinType.D n).cartanMatrix
    refine not_isZigzagAlgebraIntrinsicallyFormal_of_iso_of_two_eq_zero (H := H) h2 hconn e
      (b := ⟨2, by omega⟩) (x := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩]) ?_ fun i ↦ ?_
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]
    · rw [diagramGraph_D_adj (by omega)]
      fin_cases i <;> simp
  | E6 =>
    -- The branch node `3` of `Eₙ` has the neighbours `1`, `2` and `4`.
    have e : G ≃g diagramGraph (CartanMatrix.E 6) := by rwa [DynkinType.cartanMatrix_E6] at e
    have hconn : (diagramGraph (CartanMatrix.E 6)).Connected := by
      rwa [DynkinType.cartanMatrix_E6] at hconn
    exact not_isZigzagAlgebraIntrinsicallyFormal_of_iso_of_two_eq_zero h2 hconn e
      (b := 3) (x := ![1, 2, 4]) (by decide) (by decide)
  | E7 =>
    have e : G ≃g diagramGraph (CartanMatrix.E 7) := by rwa [DynkinType.cartanMatrix_E7] at e
    have hconn : (diagramGraph (CartanMatrix.E 7)).Connected := by
      rwa [DynkinType.cartanMatrix_E7] at hconn
    exact not_isZigzagAlgebraIntrinsicallyFormal_of_iso_of_two_eq_zero h2 hconn e
      (b := 3) (x := ![1, 2, 4]) (by decide) (by decide)
  | E8 =>
    have e : G ≃g diagramGraph (CartanMatrix.E 8) := by rwa [DynkinType.cartanMatrix_E8] at e
    have hconn : (diagramGraph (CartanMatrix.E 8)).Connected := by
      rwa [DynkinType.cartanMatrix_E8] at hconn
    exact not_isZigzagAlgebraIntrinsicallyFormal_of_iso_of_two_eq_zero h2 hconn e
      (b := 3) (x := ![1, 2, 4]) (by decide) (by decide)

end IntrinsicFormality

end TauCeti
