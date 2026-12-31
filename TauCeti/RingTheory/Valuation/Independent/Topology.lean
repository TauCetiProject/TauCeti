/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Topology.Algebra.Valued.WithVal
public import TauCeti.RingTheory.Valuation.Composite.Basic
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Independent.Approximation
import TauCeti.RingTheory.Valuation.Independent.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Valued.WithVal

/-!
# Topologies of dependent and independent valuations

A valuation `v` on a field `K` makes `K` a topological ring, with the sets
`{x | v x < v b}`, `b ≠ 0`, as a basis of neighbourhoods of zero. This is the topology
`v.subgroups_basis.topology` underlying `Valued.mk' v` and `WithVal v`.

This file compares the topologies of two valuations. A nontrivial coarsening of `v` induces the
topology of `v`, and two valuations, one of them nontrivial, induce the same topology exactly when
they are dependent, that is, when some valuation subring other than `K` contains both valuation
subrings. Independence is Mathlib's `Codisjoint` for the order on `ValuationSubring K`, as in
`TauCeti.RingTheory.Valuation.Independent.Basic`. For any family of pairwise independent
nontrivial valuations, `K` is dense in the product of its copies carrying the different topologies.

## Main results

* `Valuation.subgroups_basis_topology_eq_of_le`: a nontrivial coarsening induces the same topology.
* `Valuation.subgroups_basis_topology_comapResidue`: the composite of a nontrivial valuation with a
  valuation of its residue field induces the same topology.
* `Valuation.subgroups_basis_topology_eq_iff`: two valuations, the first nontrivial, induce the
  same topology if and only if they are dependent.
* `Valuation.denseRange_toVal_pi_of_pairwise_codisjoint`: the topological form of the approximation
  theorem.

## References

* A. J. Engler, A. Prestel, *Valued Fields*, Springer, 2005, Section 2.3 and Theorem 2.4.1.
-/

public section

open Topology

namespace Valuation

variable {K Γ₀ Γ₁ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁] {v : Valuation K Γ₀} {w : Valuation K Γ₁}

/-- A nontrivial coarsening `w` of a valuation `v` induces the same topology as `v`. -/
theorem subgroups_basis_topology_eq_of_le (h : v.valuationSubring ≤ w.valuationSubring)
    (hw : w.IsNontrivial) : v.subgroups_basis.topology = w.subgroups_basis.topology := by
  refine IsTopologicalAddGroup.ext
    (@IsTopologicalRing.isTopologicalAddGroup K _ v.subgroups_basis.topology
      v.subgroups_basis.toRingFilterBasis.isTopologicalRing)
    (@IsTopologicalRing.isTopologicalAddGroup K _ w.subgroups_basis.topology
      w.subgroups_basis.toRingFilterBasis.isTopologicalRing) ?_
  refine v.hasBasis_nhds_zero_subgroups_basis.ext w.hasBasis_nhds_zero_subgroups_basis
    (fun b hb ↦ ⟨b, hb, fun x hx ↦ ?_⟩) fun b hb ↦ ?_
  · -- As `w` is monotone in `v`, `w x < w b` implies `v x < v b`.
    exact lt_of_not_ge fun hbx ↦ (map_le_map_of_valuationSubring_le h hbx).not_gt hx
  · obtain ⟨d, hd0, hdb, -⟩ := hw.exists_ne_zero_map_lt hb
    exact ⟨d, hd0, fun x hx ↦ (map_le_map_of_valuationSubring_le h hx.le).trans_lt hdb⟩

/-- The composite of a nontrivial valuation `v` with a valuation of its residue field, given by its
valuation subring `U`, induces the same topology as `v`. -/
theorem subgroups_basis_topology_comapResidue (hv : v.IsNontrivial)
    (U : ValuationSubring (IsLocalRing.ResidueField v.valuationSubring)) :
    (v.valuationSubring.comapResidue U).valuation.subgroups_basis.topology =
      v.subgroups_basis.topology := by
  refine subgroups_basis_topology_eq_of_le ?_ hv
  rw [ValuationSubring.valuationSubring_valuation]
  exact ValuationSubring.comapResidue_le

/-- Two valuations on a field, the first of which is nontrivial, induce the same topology if and
only if they are dependent: some valuation subring other than the whole field contains both
valuation subrings. -/
theorem subgroups_basis_topology_eq_iff (hv : v.IsNontrivial) :
    v.subgroups_basis.topology = w.subgroups_basis.topology ↔
      ¬Codisjoint v.valuationSubring w.valuationSubring := by
  constructor
  · intro htop hind
    -- The unit ball of `w` contains a ball of `v`, but independence produces an element that is
    -- small for `v` and not for `w`.
    have hball : {x | w x < w 1} ∈ @nhds K v.subgroups_basis.topology 0 := by
      rw [htop]
      exact w.hasBasis_nhds_zero_subgroups_basis.mem_of_mem one_ne_zero
    obtain ⟨b, hb, hsub⟩ := v.hasBasis_nhds_zero_subgroups_basis.mem_iff.mp hball
    obtain ⟨d, hd0, hdb, -⟩ := hv.exists_ne_zero_map_lt hb
    obtain ⟨y, hyv, hyw⟩ := exists_map_le_and_le_map_of_codisjoint hind hd0 1
    exact hyw.not_gt (hsub (hyv.trans_lt hdb))
  · intro hdep
    set C := v.valuationSubring ⊔ w.valuationSubring
    have hCtop : C ≠ ⊤ := fun h ↦ hdep (codisjoint_iff.mpr h)
    have hCv : C.valuation.IsNontrivial := not_not.mp (C.eq_top_iff.not.mp hCtop)
    have hvC : v.valuationSubring ≤ C.valuation.valuationSubring := by
      rw [C.valuationSubring_valuation]
      exact le_sup_left
    have hwC : w.valuationSubring ≤ C.valuation.valuationSubring := by
      rw [C.valuationSubring_valuation]
      exact le_sup_right
    exact (subgroups_basis_topology_eq_of_le hvC hCv).trans
      (subgroups_basis_topology_eq_of_le hwC hCv).symm

/-- For a family of pairwise independent nontrivial valuations `v i` on a field `K`, the diagonal
image of `K` is dense in the product of the copies `WithVal (v i)` of `K`, each with the topology
of its valuation. -/
theorem denseRange_toVal_pi_of_pairwise_codisjoint {ι : Type*} {Γ₀ : ι → Type*}
    [∀ i, LinearOrderedCommGroupWithZero (Γ₀ i)] (v : ∀ i, Valuation K (Γ₀ i))
    (hv : ∀ i, (v i).IsNontrivial)
    (hind : Pairwise fun i j ↦ Codisjoint (v i).valuationSubring (v j).valuationSubring) :
    DenseRange fun (x : K) (i : ι) ↦ WithVal.toVal (v i) x := by
  intro a
  rw [mem_closure_iff_nhds_basis (nhds_pi (a := a) ▸ Filter.hasBasis_pi fun i ↦
    ((v i).hasBasis_nhds_zero_withVal.nhds_of_zero (a i)))]
  rintro ⟨I, b⟩ ⟨hI, hb⟩
  have : Finite I := hI.to_subtype
  obtain ⟨x, hx⟩ := exists_forall_sub_lt_of_pairwise_codisjoint
    (fun i : I ↦ v i) (fun i ↦ hv i) (hind.comp_of_injective Subtype.val_injective)
    (fun i ↦ (a i).ofVal) (fun i ↦ (b i).ofVal) fun i ↦
      (WithVal.ofVal_eq_zero (v i) (b i)).not.mpr (hb i i.property)
  refine ⟨_, Set.mem_range_self x, fun i hi ↦ ?_⟩
  simpa using hx ⟨i, hi⟩

end Valuation
