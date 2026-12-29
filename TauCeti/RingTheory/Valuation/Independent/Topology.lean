/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Topology.Algebra.Valued.WithVal
import TauCeti.RingTheory.Valuation.Independent.Approximation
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
`TauCeti.RingTheory.Valuation.Independent.Approximation`. For pairwise independent valuations the
approximation theorem says that `K` is dense in the product of its copies carrying the different
topologies.

## Main results

* `Valuation.hasBasis_nhds_zero_subgroups_basis`: the neighbourhoods of zero for the topology of a
  valuation on a division ring.
* `Valuation.subgroups_basis_topology_eq_of_le`: a nontrivial coarsening induces the same topology.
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

section Basis

variable {K Γ₀ : Type*} [DivisionRing K] [LinearOrderedCommGroupWithZero Γ₀]

/-- For the topology of a valuation `v` on a division ring, the sets `{x | v x < v b}` with `b ≠ 0`
form a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero_subgroups_basis (v : Valuation K Γ₀) :
    (@nhds K v.subgroups_basis.topology 0).HasBasis (fun b : K ↦ b ≠ 0)
      fun b ↦ {x | v x < v b} := by
  let := Valued.mk' v
  let e : K ≃ₜ WithVal v :=
    (WithVal.uniformEquiv (R := K) (v := v) rfl IsEquiv.refl).toHomeomorph.symm
  -- `e` is the identity on underlying elements.
  have he (x : K) : e x = WithVal.toVal v x := rfl
  have h : 𝓝 (0 : K) = (𝓝 (0 : WithVal v)).comap e := e.isInducing.nhds_eq_comap 0
  have hb := (v.hasBasis_nhds_zero_withVal.comap e).comp_surjective (WithVal.toVal_surjective v)
  rw [← h] at hb
  simpa [Function.comp_def, he] using hb

end Basis

variable {K Γ₀ Γ₁ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁] {v : Valuation K Γ₀} {w : Valuation K Γ₁}

/-- A nontrivial coarsening `w` of a valuation `v` induces the same topology as `v`. -/
theorem subgroups_basis_topology_eq_of_le (h : v.valuationSubring ≤ w.valuationSubring)
    (hw : w.IsNontrivial) : v.subgroups_basis.topology = w.subgroups_basis.topology := by
  have hle {x : K} (hx : v x ≤ 1) : w x ≤ 1 := h hx
  refine IsTopologicalAddGroup.ext
    (@IsTopologicalRing.isTopologicalAddGroup K _ v.subgroups_basis.topology
      v.subgroups_basis.toRingFilterBasis.isTopologicalRing)
    (@IsTopologicalRing.isTopologicalAddGroup K _ w.subgroups_basis.topology
      w.subgroups_basis.toRingFilterBasis.isTopologicalRing) ?_
  refine v.hasBasis_nhds_zero_subgroups_basis.ext w.hasBasis_nhds_zero_subgroups_basis
    (fun b hb ↦ ⟨b, hb, fun x hx ↦ ?_⟩) fun b hb ↦ ?_
  · -- An element of `w`-value less than `1` has `v`-value less than `1`.
    rw [Set.mem_ofPred_eq] at hx ⊢
    by_contra! hbx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hb (by simpa using hbx)
    have hdiv : v (b / x) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ hbx zero_le
    have := hle hdiv
    rw [map_div₀, div_le_one₀ (w.pos_iff.mpr hx0)] at this
    exact this.not_gt hx
  · obtain ⟨d, hd0, hd⟩ := w.isNontrivial_iff_exists_lt_one.mp hw
    refine ⟨b * d, mul_ne_zero hb hd0, fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hbd : 0 < v (b * d) := v.pos_iff.mpr (mul_ne_zero hb hd0)
    have hdiv : v (x / (b * d)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ hbd).mpr hx.le
    have := hle hdiv
    rw [map_div₀, div_le_one₀ (w.pos_iff.mpr (mul_ne_zero hb hd0)), map_mul] at this
    exact this.trans_lt (mul_lt_of_lt_one_right (w.pos_iff.mpr hb) hd)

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
    obtain ⟨d, hd0, hd⟩ := v.isNontrivial_iff_exists_lt_one.mp hv
    obtain ⟨y, hyv, hyw⟩ := exists_map_le_and_le_map_of_codisjoint hind (mul_ne_zero hb hd0) 1
    refine hyw.not_gt (hsub (hyv.trans_lt ?_))
    rw [map_mul]
    exact mul_lt_of_lt_one_right (v.pos_iff.mpr hb) hd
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

/-- The approximation theorem in topological form: for finitely many pairwise independent
nontrivial valuations `v i` on a field `K`, the diagonal image of `K` is dense in the product of
the copies `WithVal (v i)` of `K`, each with the topology of its valuation. -/
theorem denseRange_toVal_pi_of_pairwise_codisjoint {ι : Type*} [Finite ι] {Γ₀ : ι → Type*}
    [∀ i, LinearOrderedCommGroupWithZero (Γ₀ i)] (v : ∀ i, Valuation K (Γ₀ i))
    (hv : ∀ i, (v i).IsNontrivial)
    (hind : Pairwise fun i j ↦ Codisjoint (v i).valuationSubring (v j).valuationSubring) :
    DenseRange fun (x : K) (i : ι) ↦ WithVal.toVal (v i) x := by
  intro a
  rw [mem_closure_iff_nhds_basis (nhds_pi (a := a) ▸ Filter.hasBasis_pi fun i ↦
    ((v i).hasBasis_nhds_zero_withVal.nhds_of_zero (a i)))]
  rintro ⟨I, b⟩ ⟨-, hb⟩
  classical
  obtain ⟨x, hx⟩ := exists_forall_sub_lt_of_pairwise_codisjoint v hv hind (fun i ↦ (a i).ofVal)
    (fun i ↦ if i ∈ I then (b i).ofVal else 1) fun i ↦ by
      split_ifs with hi
      · exact (WithVal.ofVal_eq_zero (v i) (b i)).not.mpr (hb i hi)
      · exact one_ne_zero
  refine ⟨_, Set.mem_range_self x, fun i hi ↦ ?_⟩
  simpa [hi] using hx i

end Valuation
