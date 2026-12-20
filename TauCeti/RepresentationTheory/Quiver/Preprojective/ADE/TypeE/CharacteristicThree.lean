/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.TypeE.Basic
public import TauCeti.RepresentationTheory.Quiver.Preprojective.CyclicQuotient
public import TauCeti.RepresentationTheory.Quiver.Preprojective.InducedSubgraph
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Isomorphism
import TauCeti.RepresentationTheory.Quiver.Preprojective.Signless.GraphGrading
import TauCeti.RepresentationTheory.Quiver.Preprojective.Signless.Necklace
import all TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.TypeE.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.ZMod.Basic

/-!
# Degree-six cyclic classes from `E₆` in characteristic three

Let `x` be the backtrack `3 → 1 → 3` and `y` the backtrack `3 → 2 → 3`.
The branch-node word `y²x`, represented by the latest-vertex-first list
`[3, 2, 3, 2, 3, 1, 3]`, survives modulo additive commutators in characteristic three.
A linear functional supported on ten necklaces of length six detects it.
The necklace weights annihilate the local preprojective relations and are invariant under
rotation, so the functional descends to the cyclic quotient.

Passing to an induced `E₆` subdiagram via `TauCeti.signlessPreprojectiveEmbeddingHom` lifts this
obstruction to any finite simple graph containing an induced copy of `E₆` (paralleling the induced
`D₄` lift in `TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.D4.InducedSubgraph`), and in
particular to `CartanMatrix.E n` for every `n ≥ 6` (covering `E₆`, `E₇`, and `E₈`) and to the
additive preprojective algebra of every orientation thereof.

The functional is the signless necklace functional `TauCeti.signlessNecklaceFunctional` of this
weight, which descends to the cyclic quotient once the weight satisfies the signless necklace
relations (`TauCeti.IsSignlessNecklaceWeight`).

## References

* P. Etingof and C.-H. Eu, *Hochschild and cyclic homology of preprojective algebras of ADE
  quivers*, https://arxiv.org/abs/math/0609006.
* Y. Liu and Z. Wang, *A-infinity deformations of zigzag algebras via Ginzburg dg algebras*,
  Theorem 1.1 and Proposition 3.2, https://arxiv.org/abs/2301.06757.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra DoubledQuiver

local notation "G" => diagramGraph (CartanMatrix.E 6)

/-- Signed necklaces supporting the degree-six trace; a missing necklace has weight zero. -/
private def e6Necklaces : List (List (Fin 6) × ZMod 3) :=
  [([0, 2, 3, 1, 3, 2], -1), ([0, 2, 3, 4, 3, 2], 1),
   ([1, 3, 2, 3, 2, 3], 1), ([1, 3, 2, 3, 4, 3], -1),
   ([1, 3, 4, 3, 2, 3], -1), ([1, 3, 4, 3, 4, 3], 1),
   ([1, 3, 4, 5, 4, 3], -1), ([2, 3, 2, 3, 4, 3], -1),
   ([2, 3, 4, 3, 4, 3], -1), ([2, 3, 4, 5, 4, 3], 1)]

private def e6Weight (l : List (Fin 6)) : ZMod 3 :=
  (e6Necklaces.map fun t => if l.IsRotated t.1 then t.2 else 0).sum

private theorem e6Weight_rotated {l m : List (Fin 6)} (h : l.IsRotated m) :
    e6Weight l = e6Weight m := by
  unfold e6Weight
  congr 1
  apply List.map_congr_left
  intro t _
  have ht : l.IsRotated t.1 ↔ m.IsRotated t.1 :=
    ⟨fun ht => h.symm.trans ht, fun ht => h.trans ht⟩
  simp only [ht]

private theorem e6Weight_eq_zero_of_length {l : List (Fin 6)} (h : l.length ≠ 6) :
    e6Weight l = 0 := by
  have hall : ∀ t ∈ e6Necklaces, t.1.length = 6 := by simp [e6Necklaces]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  apply ite_eq_right
  intro hr
  exact h (hr.perm.length_eq.trans (hall t ht))

-- The finite verification is partitioned by the initial vertex to respect the default limits.
private theorem e6Weight_backtrack_0 (a b c : Fin 6)
    (ha : (G).Adj 0 a) (hb : (G).Adj a b)
    (hc : (G).Adj b c) (hd : (G).Adj c 0) :
    ∑ w : Fin 6, (if (G).Adj 0 w then e6Weight [0, w, 0, a, b, c] else 0) = 0 := by
  fin_cases a <;> norm_num [diagramGraph_E_adj, EAdj] at ha
  all_goals fin_cases b <;> norm_num [diagramGraph_E_adj, EAdj] at hb
  all_goals fin_cases c <;> norm_num [diagramGraph_E_adj, EAdj] at hc <;>
    norm_num [diagramGraph_E_adj, EAdj] at hd
  all_goals decide

private theorem e6Weight_backtrack_1 (a b c : Fin 6)
    (ha : (G).Adj 1 a) (hb : (G).Adj a b)
    (hc : (G).Adj b c) (hd : (G).Adj c 1) :
    ∑ w : Fin 6, (if (G).Adj 1 w then e6Weight [1, w, 1, a, b, c] else 0) = 0 := by
  fin_cases a <;> norm_num [diagramGraph_E_adj, EAdj] at ha
  all_goals fin_cases b <;> norm_num [diagramGraph_E_adj, EAdj] at hb
  all_goals fin_cases c <;> norm_num [diagramGraph_E_adj, EAdj] at hc <;>
    norm_num [diagramGraph_E_adj, EAdj] at hd
  all_goals decide

private theorem e6Weight_backtrack_2 (a b c : Fin 6)
    (ha : (G).Adj 2 a) (hb : (G).Adj a b)
    (hc : (G).Adj b c) (hd : (G).Adj c 2) :
    ∑ w : Fin 6, (if (G).Adj 2 w then e6Weight [2, w, 2, a, b, c] else 0) = 0 := by
  fin_cases a <;> norm_num [diagramGraph_E_adj, EAdj] at ha
  all_goals fin_cases b <;> norm_num [diagramGraph_E_adj, EAdj] at hb
  all_goals fin_cases c <;> norm_num [diagramGraph_E_adj, EAdj] at hc <;>
    norm_num [diagramGraph_E_adj, EAdj] at hd
  all_goals decide

private theorem e6Weight_backtrack_3 (a b c : Fin 6)
    (ha : (G).Adj 3 a) (hb : (G).Adj a b)
    (hc : (G).Adj b c) (hd : (G).Adj c 3) :
    ∑ w : Fin 6, (if (G).Adj 3 w then e6Weight [3, w, 3, a, b, c] else 0) = 0 := by
  fin_cases a <;> norm_num [diagramGraph_E_adj, EAdj] at ha
  all_goals fin_cases b <;> norm_num [diagramGraph_E_adj, EAdj] at hb
  all_goals fin_cases c <;> norm_num [diagramGraph_E_adj, EAdj] at hc <;>
    norm_num [diagramGraph_E_adj, EAdj] at hd
  all_goals decide

private theorem e6Weight_backtrack_4 (a b c : Fin 6)
    (ha : (G).Adj 4 a) (hb : (G).Adj a b)
    (hc : (G).Adj b c) (hd : (G).Adj c 4) :
    ∑ w : Fin 6, (if (G).Adj 4 w then e6Weight [4, w, 4, a, b, c] else 0) = 0 := by
  fin_cases a <;> norm_num [diagramGraph_E_adj, EAdj] at ha
  all_goals fin_cases b <;> norm_num [diagramGraph_E_adj, EAdj] at hb
  all_goals fin_cases c <;> norm_num [diagramGraph_E_adj, EAdj] at hc <;>
    norm_num [diagramGraph_E_adj, EAdj] at hd
  all_goals decide

private theorem e6Weight_backtrack_5 (a b c : Fin 6)
    (ha : (G).Adj 5 a) (hb : (G).Adj a b)
    (hc : (G).Adj b c) (hd : (G).Adj c 5) :
    ∑ w : Fin 6, (if (G).Adj 5 w then e6Weight [5, w, 5, a, b, c] else 0) = 0 := by
  fin_cases a <;> norm_num [diagramGraph_E_adj, EAdj] at ha
  all_goals fin_cases b <;> norm_num [diagramGraph_E_adj, EAdj] at hb
  all_goals fin_cases c <;> norm_num [diagramGraph_E_adj, EAdj] at hc <;>
    norm_num [diagramGraph_E_adj, EAdj] at hd
  all_goals decide

private theorem e6Weight_backtrack (v a b c : Fin 6)
    (ha : (G).Adj v a) (hb : (G).Adj a b)
    (hc : (G).Adj b c) (hd : (G).Adj c v) :
    ∑ w : Fin 6, (if (G).Adj v w then e6Weight [v, w, v, a, b, c] else 0) = 0 := by
  fin_cases v
  · exact e6Weight_backtrack_0 a b c ha hb hc hd
  · exact e6Weight_backtrack_1 a b c ha hb hc hd
  · exact e6Weight_backtrack_2 a b c ha hb hc hd
  · exact e6Weight_backtrack_3 a b c ha hb hc hd
  · exact e6Weight_backtrack_4 a b c ha hb hc hd
  · exact e6Weight_backtrack_5 a b c ha hb hc hd

/-- The necklace weights of the closed walks `v, a, b, c, v, w` over the neighbours `w` of `v`
sum to zero. -/
private theorem e6Weight_sum_neighborSet (v a b c : Fin 6) [Fintype ((G).neighborSet v)]
    (ha : (G).Adj v a) (hb : (G).Adj a b) (hc : (G).Adj b c) (hd : (G).Adj c v) :
    ∑ w : (G).neighborSet v, e6Weight [v, a, b, c, v, (w : Fin 6)] = 0 := by
  have hrot (w : Fin 6) : e6Weight [v, a, b, c, v, w] = e6Weight [v, w, v, a, b, c] :=
    e6Weight_rotated (List.isRotated_append (l := [v, a, b, c]) (l' := [v, w]))
  simp_rw [hrot]
  have h := e6Weight_backtrack v a b c ha hb hc hd
  rw [← Finset.sum_filter, Finset.sum_subtype _
    (p := (· ∈ (G).neighborSet v)) (fun w => by simp)] at h
  exact h

section E6

variable (k : Type*) [CommRing k] [CharP k 3]

local notation "Q" => DoubledQuiver G
local notation "Π" => signlessPreprojectiveAlgebra k Q
local notation "π" => signlessPreprojectiveMk k Q

/-- The degree-six necklace weight of `E₆`, with values in `k`. -/
private def e6W : Cycle (Fin 6) → k :=
  Quotient.lift (fun l => ZMod.castHom (dvd_refl 3) k (e6Weight l)) fun _ _ h =>
    congrArg _ (e6Weight_rotated h)

private theorem e6W_coe (l : List (Fin 6)) :
    e6W k (l : Cycle (Fin 6)) = ZMod.castHom (dvd_refl 3) k (e6Weight l) :=
  -- by definition: a list coerces to the cycle `Quotient.mk _ l`, where `Quotient.lift` computes
  rfl

variable (neighborFintype : ∀ v : Fin 6, Fintype ((G).neighborSet v))

/-- In characteristic three the degree-six weight satisfies the signless necklace relations. -/
private theorem isSignlessNecklaceWeight_e6W :
    letI := neighborFintype; IsSignlessNecklaceWeight G (e6W k) := by
  let := neighborFintype
  refine (isSignlessNecklaceWeight_iff _ _).mpr fun v L hL hv => ?_
  by_cases hlen : L.length = 4
  · match L, hlen, hL, hv with
    | [v', a, b, c], _, hL, hv =>
      obtain rfl : v' = v := hv v' rfl
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true] at hL
      obtain ⟨ha, hb, hc, hd⟩ := hL
      have hrot (w : Fin 6) : e6Weight [v', w, v', a, b, c] = e6Weight [v', a, b, c, v', w] :=
        e6Weight_rotated (List.isRotated_append (l := [v', w]) (l' := [v', a, b, c]))
      simp only [e6W_coe, ← map_sum, hrot, e6Weight_sum_neighborSet v' a b c ha hb hc hd,
        map_zero]
  · have hzero (w : Fin 6) : e6Weight (v :: w :: L) = 0 :=
      e6Weight_eq_zero_of_length (by simp only [List.length_cons]; omega)
    simp [e6W_coe, hzero]

/-- In characteristic three the degree-six branch-node word `y²x` is not a sum of
commutators. The neighbourhood enumeration is retained as data in the quotient carrier. -/
theorem signlessWord_E6_cyclicWord_not_mem_commutatorSubmodule :
    let := neighborFintype;
    signlessWord k G [3, 2, 3, 2, 3, 1, 3] ∉ commutatorSubmodule k Π := by
  let := neighborFintype
  let : Nontrivial k := CharP.nontrivial_of_char_ne_one (R := k) (by decide : 3 ≠ 1)
  dsimp only
  intro hw
  have hz := LinearMap.mem_ker.mp (commutatorSubmodule_le_ker_signlessNecklaceFunctional
    (isSignlessNecklaceWeight_e6W k neighborFintype) hw)
  have hw' : e6Weight [3, 1, 3, 2, 3, 2] = 1 := by decide
  rw [signlessNecklaceFunctional_signlessWord _ _ _ (by decide) (by decide)] at hz
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, e6W_coe,
    hw', map_one] at hz
  exact one_ne_zero hz

/-- The explicit degree-six closed walk gives a nonzero cyclic class in characteristic three. -/
theorem mkQ_signlessWord_E6_cyclicWord_ne_zero :
    let := neighborFintype;
    (commutatorSubmodule k Π).mkQ (signlessWord k G [3, 2, 3, 2, 3, 1, 3]) ≠ 0 := by
  let := neighborFintype
  dsimp only
  intro h
  exact signlessWord_E6_cyclicWord_not_mem_commutatorSubmodule k neighborFintype
    ((Submodule.Quotient.mk_eq_zero _).mp h)

private theorem exists_preprojective_E6_cyclicClass (o : Orientation G)
    [instV : Fintype (OrientedQuiver G o)]
    [instHom : ∀ i j : OrientedQuiver G o, Fintype (i ⟶ j)] :
    ∃ x : preprojectiveAlgebra k (OrientedQuiver G o),
      x ∈ preprojectiveGrade k (OrientedQuiver G o) 6 ∧
        x ∉ commutatorSubmodule k (preprojectiveAlgebra k (OrientedQuiver G o)) := by
  have hv : instV = OrientedQuiver.instFintypeOfFinite G o := Subsingleton.elim _ _
  cases hv
  have hh : instHom = OrientedQuiver.instFintypeHom G o := Subsingleton.elim _ _
  cases hh
  let neighborFintype (v : Fin 6) := Fintype.ofFinite ((G).neighborSet v)
  let := neighborFintype
  exact (eColoring G diagramGraph_E_adj).exists_mem_preprojectiveGrade_notMem_commutatorSubmodule
    k o ⟨_, signlessWord_mem_grade k G [3, 2, 3, 2, 3, 1, 3],
      signlessWord_E6_cyclicWord_not_mem_commutatorSubmodule k neighborFintype⟩

/-- Every orientation of `E₆` has a degree-six class outside the commutator submodule in
characteristic three, with the caller's vertex and arrow enumerations retained. -/
theorem exists_mem_preprojectiveGrade_E6_six_notMem_commutatorSubmodule
    (o : Orientation (diagramGraph DynkinType.E6.cartanMatrix))
    [instV : Fintype (OrientedQuiver (diagramGraph DynkinType.E6.cartanMatrix) o)]
    [instHom : ∀ i j : OrientedQuiver (diagramGraph DynkinType.E6.cartanMatrix) o,
      Fintype (i ⟶ j)] :
    ∃ x : preprojectiveAlgebra k (OrientedQuiver (diagramGraph DynkinType.E6.cartanMatrix) o),
      x ∈ preprojectiveGrade k (OrientedQuiver (diagramGraph DynkinType.E6.cartanMatrix) o) 6 ∧
        x ∉ commutatorSubmodule k
          (preprojectiveAlgebra k
            (OrientedQuiver (diagramGraph DynkinType.E6.cartanMatrix) o)) := by
  have key : ∀ C : Matrix (Fin 6) (Fin 6) ℤ, C = CartanMatrix.E 6 →
      ∀ (o : Orientation (diagramGraph C))
        [Fintype (OrientedQuiver (diagramGraph C) o)]
        [∀ i j : OrientedQuiver (diagramGraph C) o, Fintype (i ⟶ j)],
      ∃ x : preprojectiveAlgebra k (OrientedQuiver (diagramGraph C) o),
        x ∈ preprojectiveGrade k (OrientedQuiver (diagramGraph C) o) 6 ∧
          x ∉ commutatorSubmodule k
            (preprojectiveAlgebra k (OrientedQuiver (diagramGraph C) o)) := by
    rintro C rfl
    exact exists_preprojective_E6_cyclicClass k
  exact @key _ DynkinType.cartanMatrix_E6 o instV instHom

end E6

section InducedSubgraph

attribute [local instance] SimpleGraph.neighborSetFintypeOfFinite

private def e6PrefixEmbedding {n : ℕ} (hn : 6 ≤ n) :
    G ↪g diagramGraph (CartanMatrix.E n) where
  toFun := Fin.castLE hn
  inj' := Fin.castLE_injective hn
  map_rel_iff' {i j} := by
    simp only [Function.Embedding.coeFn_mk, diagramGraph_E_adj, Fin.val_castLE]

variable (k : Type*) [CommRing k]

/-- An induced `E₆` subdiagram detects a nonzero degree-six cyclic class over every nontrivial
commutative ring of characteristic three. -/
theorem exists_mem_signlessPreprojectiveGrade_six_notMem_commutatorSubmodule_of_e6_embedding
    [Nontrivial k] {V : Type*} [Finite V] {H : SimpleGraph V} (f : G ↪g H) (h3 : (3 : k) = 0) :
    ∃ z : signlessPreprojectiveAlgebra k (DoubledQuiver H),
      z ∈ signlessPreprojectiveGrade k (DoubledQuiver H) 6 ∧
        z ∉ commutatorSubmodule k (signlessPreprojectiveAlgebra k (DoubledQuiver H)) := by
  have : CharP k 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr h3
  obtain ⟨z, hz, hfz⟩ :=
    exists_mem_signlessPreprojectiveGrade_signlessPreprojectiveEmbeddingHom_eq k f
      (signlessWord_mem_grade k G [3, 2, 3, 2, 3, 1, 3])
  refine ⟨z, hz, fun hcomm => ?_⟩
  apply signlessWord_E6_cyclicWord_not_mem_commutatorSubmodule k (G).neighborSetFintypeOfFinite
  rw [← hfz]
  exact map_mem_commutatorSubmodule (signlessPreprojectiveEmbeddingHom k f) hcomm

/-- In characteristic three, the signless preprojective algebra of the Bourbaki-labelled `Eₙ`
graph, `n ≥ 6`, has a homogeneous degree-six element which is not a sum of commutators. In
particular this applies to `E₆`, `E₇`, and `E₈`. -/
theorem exists_mem_signlessPreprojectiveGrade_E_six_notMem_commutatorSubmodule
    [Nontrivial k] {n : ℕ} (hn : 6 ≤ n) (h3 : (3 : k) = 0) :
    ∃ z : signlessPreprojectiveAlgebra k (DoubledQuiver (diagramGraph (CartanMatrix.E n))),
      z ∈ signlessPreprojectiveGrade k (DoubledQuiver (diagramGraph (CartanMatrix.E n))) 6 ∧
        z ∉ commutatorSubmodule k
          (signlessPreprojectiveAlgebra k (DoubledQuiver (diagramGraph (CartanMatrix.E n)))) :=
  exists_mem_signlessPreprojectiveGrade_six_notMem_commutatorSubmodule_of_e6_embedding
    k (e6PrefixEmbedding hn) h3

/-- In characteristic three, the additive preprojective algebra of every orientation of the
Bourbaki-labelled `Eₙ` graph, `n ≥ 6`, has a degree-six element which is not a sum of
commutators. -/
theorem exists_mem_preprojectiveGrade_E_six_notMem_commutatorSubmodule
    [Nontrivial k] {n : ℕ} (hn : 6 ≤ n) (h3 : (3 : k) = 0)
    (o : Orientation (diagramGraph (CartanMatrix.E n))) :
    ∃ z : preprojectiveAlgebra k (OrientedQuiver (diagramGraph (CartanMatrix.E n)) o),
      z ∈ preprojectiveGrade k (OrientedQuiver (diagramGraph (CartanMatrix.E n)) o) 6 ∧
        z ∉ commutatorSubmodule k
          (preprojectiveAlgebra k (OrientedQuiver (diagramGraph (CartanMatrix.E n)) o)) :=
  SimpleGraph.Coloring.exists_mem_preprojectiveGrade_notMem_commutatorSubmodule k
    (eColoring _ (diagramGraph_E_adj (n := n))) o
    (exists_mem_signlessPreprojectiveGrade_E_six_notMem_commutatorSubmodule k hn h3)

end InducedSubgraph

end TauCeti
