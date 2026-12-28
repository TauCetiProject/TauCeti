/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Cardinality and increasing finite tuples

An increasing `n`-tuple of a linear order `I` is an order embedding `Fin n ↪o I`. This file relates
the cardinality of an order, or of a set in it, to the increasing tuples it contains.

## Main results

* `Cardinal.exists_orderEmbedding_fin_of_le_mk`: a set with at least `n` points contains an
  increasing `n`-tuple.
* `Cardinal.exists_orderEmbedding_fin_forall_lt`: an infinite set with more points than `Set.Iic m`
  contains increasing tuples of every length above `m`.
* `Cardinal.mk_sigma_orderEmbedding_fin_le_max`: a preorder `I` has at most `max ℵ₀ #I` increasing
  finite tuples.
-/

public section

open Set

namespace Cardinal

/-- A set with at least `n` points in a linear order contains an increasing `n`-tuple. -/
theorem exists_orderEmbedding_fin_of_le_mk {I : Type*} [LinearOrder I] {n : ℕ} {S : Set I}
    (hS : n ≤ #S) : ∃ s : Fin n ↪o I, ∀ k, s k ∈ S := by
  obtain ⟨T, hTS, hT⟩ := le_mk_iff_exists_subset.1 hS
  obtain ⟨t, rfl, ht⟩ := mk_set_eq_nat_iff_finset.1 hT
  exact ⟨t.orderEmbOfFin ht, fun k ↦ hTS (t.orderEmbOfFin_mem ht k)⟩

/-- Let `H` be an infinite set in a linear order, and `m` a point with fewer than `#H` points at or
below it. Then `H` contains increasing tuples of every length above `m`. For instance, `H` can be
any set of `κ` points of the well-order of type `κ.ord`, with `κ` infinite, and `m` any point. -/
theorem exists_orderEmbedding_fin_forall_lt {I : Type*} [LinearOrder I] {H : Set I} {m : I}
    (hH : ℵ₀ ≤ #H) (hm : #(Iic m) < #H) (n : ℕ) :
    ∃ s : Fin n ↪o I, (∀ k, s k ∈ H) ∧ ∀ k, m < s k := by
  have hinf : ℵ₀ ≤ #(H \ Iic m : Set I) := by
    by_contra! hlt
    exact (le_mk_sdiff_add_mk H (Iic m)).not_gt (add_lt_of_lt hH (hlt.trans_le hH) hm)
  obtain ⟨s, hs⟩ := exists_orderEmbedding_fin_of_le_mk (natCast_le_aleph0.trans hinf)
  exact ⟨s, fun k ↦ (hs k).1, fun k ↦ not_le.1 (hs k).2⟩

/-- A preorder `I` has at most `max ℵ₀ #I` increasing finite tuples. In particular, for `κ`
uncountable, fewer than `κ` increasing finite tuples lie below a given point of the well-order of
type `κ.ord`. -/
theorem mk_sigma_orderEmbedding_fin_le_max (I : Type*) [Preorder I] :
    #(Σ n : ℕ, Fin n ↪o I) ≤ max ℵ₀ #I := by
  refine (mk_le_of_injective (f := fun s : Σ n : ℕ, Fin n ↪o I ↦
    List.equivSigmaTuple.symm ⟨s.1, s.2⟩) ?_).trans (mk_list_le_max I)
  rintro ⟨n, s⟩ ⟨m, t⟩ hst
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (List.equivSigmaTuple.symm.injective hst)
  exact congrArg (Sigma.mk n) (DFunLike.coe_injective (eq_of_heq h))

end Cardinal
