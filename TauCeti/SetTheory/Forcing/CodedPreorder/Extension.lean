/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Name

/-!
# Minimality of the generic extension

Let `P` be a preorder of forcing conditions coded in a set `M`, and let `G` be a set of
conditions. The generic extension `M[G]` consists of the valuations at `G` of the ground names
(`TauCeti.Forcing.CodedPreorder.groundNames`). This file proves that it is contained in every
transitive model `N` of ZF that contains the ground model and the set of codes of `G`
(`TauCeti.Forcing.CodedPreorder.mk_val_mem_of_subset`): the extension is the least such model, as
soon as it is known to be one. Neither genericity of `G` nor any property of `M` beyond its
inclusion in `N` is used, and the model `N` need not satisfy Choice.

The theorem rests on the computation of valuations inside `N`. Let `X ∈ N` be a set of codes of
conditions, decoding to the set `P.decode X` of conditions. A set belongs to the valuation at
`P.decode X` of the name coded by `y` exactly when it is the valuation of the name coded by `σ`
for some pair `⟨σ, q⟩ ∈ y` with `q ∈ X`. This is a recursion along the codes, but not an
`∈`-recursion: `σ` lies three membership steps below `y`. It is turned into one by recursing on
the graph of the valuation over the codes hereditarily below `y`: the set of pairs `⟨z, val z⟩`
for `z = y` and for `z` reached from `y` by a chain of memberships. This graph at `y` is obtained
from the graphs at the elements of `y` by a step definable over `N`, under which `N` is closed, so
the recursion theorem `ZFSet.IsTransitive.apply_mem_of_recursion` puts it in `N`. Hence

* `N` contains the valuation at `P.decode X` of the name coded by each element of `N`
  (`TauCeti.Forcing.CodedPreorder.mk_val_decodeName_mem`), and
* the graph of this valuation is definable over `N`
  (`TauCeti.Forcing.CodedPreorder.definable_eq_mk_val_decodeName`).

## Main declarations

* `TauCeti.Forcing.CodedPreorder.mk_val_decodeName_mem`: a transitive model of ZF containing a
  set `X` of codes of conditions contains the valuations at `P.decode X` of the names coded by its
  elements.
* `TauCeti.Forcing.CodedPreorder.definable_eq_mk_val_decodeName`: the graph of that valuation is
  definable over the model.
* `TauCeti.Forcing.CodedPreorder.mk_val_mem_of_subset`: **minimality of the generic extension**,
  every transitive model of ZF containing the ground model and the set `X` contains the valuations
  of all ground names at `P.decode X`.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (`M[G]` is the least transitive model of ZF containing `M` and `G`, proved by
  computing valuations inside the larger model).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Theorem 14.5 (iv), the
  minimality clause of the Generic Model Theorem.
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open ZFSet FirstOrder Language

variable {M : ZFSet.{u}} {P : CodedPreorder M} {N X : ZFSet.{u}}

/-! ### The graph of the valuation -/

variable (P) in
/-- The graph of the valuation at `P.decode X` over the codes hereditarily below `y`: the pair
`⟨y, val y⟩` together with the graphs at the elements of `y`. -/
private noncomputable def valGraph (X y : ZFSet.{u}) : ZFSet.{u} :=
  insert (pair y (ZFSet.mk ((P.decodeName y).val (P.decode X))))
    (⋃₀ range fun z : y ↦ valGraph X z.val)
termination_by y
decreasing_by exact z.property

/-- The valuation step: the set of `b` with `⟨σ, b⟩ ∈ D` for some pair `⟨σ, q⟩ ∈ y` with
`q ∈ X`. When `D` contains the graph of the valuation on the first entries of `y`, this is the
valuation of the name coded by `y`. -/
private noncomputable def valStep (X D y : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ ⋃₀ D).sep fun b ↦ ∃ σ, ∃ q ∈ X, pair σ q ∈ y ∧ pair σ b ∈ D

/-- The recursion step computing the graph of the valuation at `y` from the set `C` of its graphs
at the elements of `y`. -/
private noncomputable def valGraphStep (X y C : ZFSet.{u}) : ZFSet.{u} :=
  insert (pair y (valStep X (⋃₀ C) y)) (⋃₀ C)

/-- The elements of the valuation step are the `b` with `⟨σ, b⟩ ∈ D` for some pair `⟨σ, q⟩ ∈ y`
with `q ∈ X`. -/
private theorem mem_valStep {D y b : ZFSet.{u}} :
    b ∈ valStep X D y ↔ ∃ σ, ∃ q ∈ X, pair σ q ∈ y ∧ pair σ b ∈ D := by
  rw [valStep, mem_sep, and_iff_right_iff_imp]
  rintro ⟨σ, -, -, -, hb⟩
  exact mem_sUnion_of_mem (mem_pair.2 (.inr rfl)) (mem_sUnion_of_mem (pair_mem_pair σ b) hb)

/-- The graph of the valuation at `y` contains the pair `⟨y, val y⟩`. -/
private theorem pair_mem_valGraph (y : ZFSet.{u}) :
    pair y (ZFSet.mk ((P.decodeName y).val (P.decode X))) ∈ valGraph P X y := by
  rw [valGraph]
  exact mem_insert _ _

/-- The graph of the valuation at `y` contains the graphs at the elements of `y`. -/
private theorem valGraph_subset_valGraph {y z : ZFSet.{u}} (hz : z ∈ y) :
    valGraph P X z ⊆ valGraph P X y := fun w hw ↦ by
  rw [valGraph]
  exact mem_insert_of_mem _ (mem_sUnion_of_mem hw (mem_range_self (⟨z, hz⟩ : y)))

/-- The graph of the valuation consists of pairs `⟨z, val z⟩`. -/
private theorem eq_of_pair_mem_valGraph {y z b : ZFSet.{u}} (h : pair z b ∈ valGraph P X y) :
    b = ZFSet.mk ((P.decodeName z).val (P.decode X)) := by
  induction y using ZFSet.inductionOn with
  | h y ih =>
    rw [valGraph, mem_insert_iff] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := pair_inj.1 h
      rfl
    · obtain ⟨_, hr, hw⟩ := mem_sUnion.1 h
      obtain ⟨⟨x, hx⟩, rfl⟩ := mem_range.1 hr
      exact ih x hx hw

/-- For a pair `⟨σ, q⟩ ∈ y`, the graphs of the valuation at the elements of `y` contain
`⟨σ, val σ⟩`. -/
private theorem pair_mem_sUnion_range_valGraph {y σ q : ZFSet.{u}} (h : pair σ q ∈ y) :
    pair σ (ZFSet.mk ((P.decodeName σ).val (P.decode X))) ∈
      ⋃₀ range fun z : y ↦ valGraph P X z.val :=
  mem_sUnion_of_mem (valGraph_subset_valGraph (singleton_mem_pair σ q)
      (valGraph_subset_valGraph (mem_singleton.2 rfl) (pair_mem_valGraph σ)))
    (mem_range_self (⟨_, h⟩ : y))

/-- **The recursion equation of the graph of the valuation.** For a set `X` of codes of
conditions, the graph of the valuation at `y` is computed by the step function from the graphs at
the elements of `y`. -/
private theorem valGraph_eq_valGraphStep (hX : X ⊆ P.carrier) (y : ZFSet.{u}) :
    valGraph P X y = valGraphStep X y (range fun z : y ↦ valGraph P X z.val) := by
  rw [valGraphStep, valGraph]
  congr 2
  ext b
  rw [mem_valStep, mem_mk_val_decodeName_iff]
  constructor
  · rintro ⟨σ, q, hq, hσ, rfl⟩
    exact ⟨σ, q.val, mem_decode.1 hq, hσ, pair_mem_sUnion_range_valGraph hσ⟩
  · rintro ⟨σ, q, hq, hσ, hb⟩
    obtain ⟨w, hr, hw⟩ := mem_sUnion.1 hb
    obtain ⟨z, rfl⟩ := mem_range.1 hr
    exact ⟨σ, ⟨q, hX hq⟩, mem_decode.2 hq, hσ, eq_of_pair_mem_valGraph hw⟩

/-! ### Valuations inside a transitive model of ZF -/

section Model

variable (hN : N.IsTransitive) (hXN : X ∈ N)
include hN hXN

/-- The condition defining the valuation step is definable over `N`, with the set `X` as a
parameter. -/
private theorem definable_exists_pair_mem_and_pair_mem {α : Type*} (i j k : α) :
    (Set.univ : Set N).Definable Language.set {v : α → N | ∃ σ q : N,
      (q : ZFSet.{u}) ∈ X ∧ pair (σ : ZFSet.{u}) q ∈ (v i : ZFSet.{u}) ∧
        pair (σ : ZFSet.{u}) (v j) ∈ (v k : ZFSet.{u})} := by
  refine Set.Definable.ofPred_const (L := Language.set) (p := fun (v : α → N) (Y : N) ↦
    ∃ σ q : N, (q : ZFSet.{u}) ∈ (Y : ZFSet.{u}) ∧ pair (σ : ZFSet.{u}) q ∈ (v i : ZFSet.{u}) ∧
      pair (σ : ZFSet.{u}) (v j) ∈ (v k : ZFSet.{u})) ?_ (Set.mem_univ ⟨X, hXN⟩)
  refine Set.Definable.ofPred_exists (L := Language.set) (Set.Definable.ofPred_exists ?_)
  exact (definable_mem Set.univ _ _).inter ((hN.definable_pair_mem Set.univ _ _ _).inter
    (hN.definable_pair_mem Set.univ _ _ _))

/-- The pairs `⟨σ, q⟩` and `⟨σ, b⟩` quantified over in the valuation step have entries in `N`. -/
private theorem exists_pair_mem_and_pair_mem_iff {D y b : ZFSet.{u}} (hD : D ∈ N) :
    (∃ σ, ∃ q ∈ X, pair σ q ∈ y ∧ pair σ b ∈ D) ↔
      ∃ σ q : N, (q : ZFSet.{u}) ∈ X ∧ pair (σ : ZFSet.{u}) q ∈ y ∧ pair (σ : ZFSet.{u}) b ∈ D :=
  ⟨fun ⟨σ, q, hq, hσ, hb⟩ ↦ ⟨⟨σ, hN.mem_of_pair_mem_left (hN.mem_trans hb hD)⟩,
    ⟨q, hN.mem_trans hq hXN⟩, hq, hσ, hb⟩, fun ⟨σ, q, hq, hσ, hb⟩ ↦ ⟨σ, q, hq, hσ, hb⟩⟩

variable [N ⊨ Theory.zf]

/-- `N` is closed under the valuation step. -/
private theorem valStep_mem {D y : ZFSet.{u}} (hD : D ∈ N) (hy : y ∈ N) : valStep X D y ∈ N := by
  refine hN.sep_mem_of_definable ?_ (hN.sUnion_mem (hN.sUnion_mem hD))
  have h := Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → N) (Y : N) ↦
      ∃ σ q : N, (q : ZFSet.{u}) ∈ X ∧ pair (σ : ZFSet.{u}) q ∈ (Y : ZFSet.{u}) ∧
        pair (σ : ZFSet.{u}) (v 0) ∈ D)
    (Set.Definable.ofPred_const (L := Language.set) (p := fun (w : Fin 1 ⊕ Unit → N) (Z : N) ↦
        ∃ σ q : N, (q : ZFSet.{u}) ∈ X ∧ pair (σ : ZFSet.{u}) q ∈ (w (Sum.inr ()) : ZFSet.{u}) ∧
          pair (σ : ZFSet.{u}) (w (Sum.inl 0)) ∈ (Z : ZFSet.{u}))
      (definable_exists_pair_mem_and_pair_mem hN hXN _ _ _) (Set.mem_univ ⟨D, hD⟩))
    (Set.mem_univ ⟨y, hy⟩)
  convert h using 1
  ext v
  exact exists_pair_mem_and_pair_mem_iff hN hXN hD

/-- `N` is closed under the recursion step of the graph of the valuation. -/
private theorem valGraphStep_mem {y C : ZFSet.{u}} (hy : y ∈ N) (hC : C ∈ N) :
    valGraphStep X y C ∈ N :=
  hN.insert_mem (hN.pair_mem hy (valStep_mem hN hXN (hN.sUnion_mem hC) hy)) (hN.sUnion_mem hC)

/-- The graph of the recursion step of the graph of the valuation is definable over `N`: the value
`w` at `y` and `C` is described through the union `U` of `C` and the valuation step `V` on `U`. -/
private theorem definable_eq_valGraphStep :
    (Set.univ : Set N).Definable Language.set
      {v : Fin 3 → N | (v 2 : ZFSet.{u}) = valGraphStep X (v 0) (v 1)} := by
  have hdef : (Set.univ : Set N).Definable Language.set {v : Fin 3 → N | ∃ U : N,
      (∀ t : N, (t : ZFSet.{u}) ∈ (U : ZFSet.{u}) ↔
        ∃ c : N, (c : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧ (t : ZFSet.{u}) ∈ (c : ZFSet.{u})) ∧
      ∃ V : N, (∀ b : N, (b : ZFSet.{u}) ∈ (V : ZFSet.{u}) ↔ ∃ σ q : N, (q : ZFSet.{u}) ∈ X ∧
          pair (σ : ZFSet.{u}) q ∈ (v 0 : ZFSet.{u}) ∧ pair (σ : ZFSet.{u}) b ∈ (U : ZFSet.{u})) ∧
        ∀ t : N, (t : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔
          (t : ZFSet.{u}) = pair (v 0 : ZFSet.{u}) V ∨ (t : ZFSet.{u}) ∈ (U : ZFSet.{u})} := by
    refine Set.Definable.ofPred_exists (L := Language.set) ?_
    rw [Set.ofPred_and]
    refine Set.Definable.inter ?_ (Set.Definable.ofPred_exists ?_)
    · exact Set.Definable.ofPred_forall ((definable_mem Set.univ _ _).ofPred_iff
        (Set.Definable.ofPred_exists ((definable_mem Set.univ _ _).inter
          (definable_mem Set.univ _ _))))
    · rw [Set.ofPred_and]
      refine Set.Definable.inter ?_ ?_
      · exact Set.Definable.ofPred_forall ((definable_mem Set.univ _ _).ofPred_iff
          (definable_exists_pair_mem_and_pair_mem hN hXN _ _ _))
      · exact Set.Definable.ofPred_forall ((definable_mem Set.univ _ _).ofPred_iff
          ((hN.definable_eq_pair Set.univ _ _ _).union (definable_mem Set.univ _ _)))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have hU := hN.sUnion_mem (v 1).prop
  have hV := valStep_mem hN hXN hU (v 0).prop
  constructor
  · intro h
    refine ⟨⟨_, hU⟩, fun t ↦ ?_, ⟨_, hV⟩, fun b ↦ ?_, fun t ↦ ?_⟩
    · simp only [mem_sUnion, Subtype.exists, exists_prop,
        hN.exists_mem_and_iff_exists_mem (v 1).prop]
    · rw [mem_valStep, exists_pair_mem_and_pair_mem_iff hN hXN hU]
    · rw [h, valGraphStep, mem_insert_iff]
  · rintro ⟨U, hUeq, V, hVeq, hw⟩
    have hU' : (U : ZFSet.{u}) = ⋃₀ (v 1 : ZFSet.{u}) := by
      rw [hN.coe_eq_iff_forall_mem U (hN.subset_of_mem hU)]
      intro t
      simp only [hUeq, mem_sUnion, Subtype.exists, exists_prop,
        hN.exists_mem_and_iff_exists_mem (v 1).prop]
    have hV' : (V : ZFSet.{u}) = valStep X (⋃₀ (v 1 : ZFSet.{u})) (v 0) := by
      rw [hN.coe_eq_iff_forall_mem V (hN.subset_of_mem hV)]
      intro b
      rw [hVeq, mem_valStep, exists_pair_mem_and_pair_mem_iff hN hXN hU, hU']
    rw [hN.coe_eq_iff_forall_mem _ (hN.subset_of_mem (valGraphStep_mem hN hXN (v 0).prop
      (v 1).prop))]
    intro t
    rw [hw, valGraphStep, mem_insert_iff, hU', hV']

variable (hX : X ⊆ P.carrier)
include hX

/-- `N` contains the graph of the valuation at each of its elements. -/
private theorem valGraph_mem {y : ZFSet.{u}} (hy : y ∈ N) : valGraph P X y ∈ N :=
  hN.apply_mem_of_recursion (valGraph_eq_valGraphStep hX) (definable_eq_valGraphStep hN hXN)
    (fun _ hy _ hC ↦ valGraphStep_mem hN hXN hy hC) hy

/-- **Valuations inside a transitive model of ZF.** Let `X` be a set of codes of conditions that
belongs to a transitive model `N` of ZF. For every element `x` of `N`, the valuation at
`P.decode X` of the name coded by `x` is an element of `N`. -/
theorem mk_val_decodeName_mem {x : ZFSet.{u}} (hx : x ∈ N) :
    ZFSet.mk ((P.decodeName x).val (P.decode X)) ∈ N :=
  hN.mem_of_pair_mem_right (hN.mem_trans (pair_mem_valGraph x) (valGraph_mem hN hXN hX hx))

/-- **Definability of valuations.** Let `X` be a set of codes of conditions that belongs to a
transitive model `N` of ZF. The graph of the map sending an element `x` of `N` to the valuation at
`P.decode X` of the name coded by `x` is definable over `N`. -/
theorem definable_eq_mk_val_decodeName :
    (Set.univ : Set N).Definable Language.set {v : Fin 2 → N |
      (v 1 : ZFSet.{u}) = ZFSet.mk ((P.decodeName (v 0)).val (P.decode X))} := by
  -- `w` is the valuation of the name coded by `x` exactly when `⟨x, w⟩` lies in the graph of the
  -- valuation at `x`, an element of `N` whose graph in turn is definable by the recursion theorem.
  have hgraph : (Set.univ : Set N).Definable Language.set {w : Fin 2 ⊕ Unit → N |
      (w (Sum.inr ()) : ZFSet.{u}) = valGraph P X (w (Sum.inl 0))} := by
    simpa using (hN.definable_eq_apply_of_recursion (valGraph_eq_valGraphStep hX)
      (definable_eq_valGraphStep hN hXN) (fun _ hy _ hC ↦ valGraphStep_mem hN hXN hy hC)
      ).preimage_comp ![Sum.inl 0, Sum.inr ()]
  have hdef : (Set.univ : Set N).Definable Language.set {v : Fin 2 → N | ∃ R : N,
      (R : ZFSet.{u}) = valGraph P X (v 0) ∧ pair (v 0 : ZFSet.{u}) (v 1) ∈ (R : ZFSet.{u})} :=
    Set.Definable.ofPred_exists (L := Language.set)
      (hgraph.inter (hN.definable_pair_mem Set.univ _ _ _))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨⟨_, valGraph_mem hN hXN hX (v 0).prop⟩, rfl, h ▸ pair_mem_valGraph _⟩
  · rintro ⟨R, hR, h⟩
    exact eq_of_pair_mem_valGraph (hR ▸ h)

end Model

/-! ### Minimality of the generic extension -/

/-- **Minimality of the generic extension.** Let `N` be a transitive model of ZF that includes the
ground model `M` and contains a set `X`, for instance the set of codes of the members of a filter
of conditions. Then `N` contains the valuation at `P.decode X` of every ground name: the generic
extension by `P.decode X` is included in `N`. -/
theorem mk_val_mem_of_subset (hN : N.IsTransitive) [N ⊨ Theory.zf] (hMN : M ⊆ N) (hXN : X ∈ N)
    {τ : PName.{u + 1, u} P.Cond} (hτ : τ ∈ P.groundNames) :
    ZFSet.mk (τ.val (P.decode X)) ∈ N := by
  obtain ⟨x, hxM, -, rfl⟩ := mem_groundNames_iff.1 hτ
  -- Only the codes of conditions in `X` matter; they form an element of `N`.
  have hdecode : P.decode (X ∩ P.carrier) = P.decode X :=
    Set.ext fun p ↦ by simp [p.mem_carrier]
  rw [← hdecode]
  exact mk_val_decodeName_mem hN (hN.inter_mem hXN (hMN P.carrier.prop))
    (fun _ h ↦ (mem_inter.1 h).2) (hMN hxM)

end TauCeti.Forcing.CodedPreorder
