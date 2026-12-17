/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.GroupTheory.DoubleCoset.Fiber
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Sums over the orbits of a subgroup of finite index

Let a group `G` act on `X` with trivial stabilizers (`IsCancelSMul G X`), and let `H ≤ K` be
subgroups of `G`. Every `K`-orbit is then the disjoint union of exactly `[K : H]` orbits of `H`
(`TauCeti.natCard_preimage_map_of_le_orbitRel`).
So if `f : X → E` is invariant under `K`, its sum over representatives of the `H`-orbits is
`[K : H]` times its sum over representatives of the `K`-orbits. This is how a lattice sum over the
orbits of a group of units changes when the group is replaced by a subgroup of finite index.

## Main results

* `TauCeti.MulAction.hasSum_orbitRelQuotient_of_le`: if `f` is `K`-invariant and absolutely
  summable over the `K`-orbits, then over the `H`-orbits it sums to `[K : H]` times its sum over the
  `K`-orbits.
-/

public section

open _root_.MulAction

namespace TauCeti.MulAction

variable {G X : Type*} [Group G] [MulAction G X] [IsCancelSMul G X] {H K : Subgroup G}

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- **Sums over the orbits of a subgroup of finite index.** Let `G` act with trivial stabilizers,
`H ≤ K` with `[K : H]` finite, and `f` a `K`-invariant function that is absolutely summable over
representatives of the `K`-orbits. Then over representatives of the `H`-orbits `f` sums to
`[K : H]` times its sum over the `K`-orbits. -/
theorem hasSum_orbitRelQuotient_of_le (hHK : H ≤ K) [H.IsFiniteRelIndex K] {f : X → E}
    (hf : ∀ k ∈ K, ∀ x, f (k • x) = f x)
    (hs : Summable fun ω : orbitRel.Quotient K X ↦ ‖f ω.out‖) :
    HasSum (fun q : orbitRel.Quotient H X ↦ f q.out)
      (H.relIndex K • ∑' ω : orbitRel.Quotient K X, f ω.out) := by
  set π := Setoid.map_of_le (orbitRel_le_of_subgroup_le (X := X) hHK)
  set F : orbitRel.Quotient K X → E := fun ω ↦ f ω.out
  -- The representative of an `H`-orbit is a `K`-translate of the representative of its image.
  have hfπ (q : orbitRel.Quotient H X) : f q.out = F (π q) := by
    obtain ⟨k, hk⟩ := exists_smul_out_eq (G := K) (ω := π q)
      (by rw [← TauCeti.Setoid.map_of_le_mk (orbitRel_le_of_subgroup_le hHK), Quotient.out_eq'])
    rw [← hk, Subgroup.smul_def, hf _ k.property]
  have hcard (ω : orbitRel.Quotient K X) : Nat.card (π ⁻¹' {ω}) = H.relIndex K :=
    TauCeti.natCard_preimage_map_of_le_orbitRel hHK ω
  have hfin (ω : orbitRel.Quotient K X) : (π ⁻¹' {ω}).Finite :=
    Set.finite_coe_iff.mp <| Nat.finite_of_card_ne_zero <| (hcard ω).trans_ne
      Subgroup.relIndex_ne_zero
  -- `F ∘ π` is absolutely summable: each fibre of `π` contributes `[K : H] ‖F ω‖`.
  have hsum : Summable (F ∘ π) := by
    refine Summable.of_norm ((Equiv.sigmaFiberEquiv π).summable_iff.mp ?_)
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun ω ↦ have : Finite {q // π q = ω} := (hfin ω).to_subtype; Summable.of_finite, ?_⟩
    refine (hs.mul_left (H.relIndex K : ℝ)).congr fun ω ↦ ?_
    have : Finite {q // π q = ω} := (hfin ω).to_subtype
    have hcard' : Nat.card {q // π q = ω} = H.relIndex K :=
      (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
        Set.mem_preimage.trans Set.mem_singleton_iff)).symm.trans (hcard ω)
    simp only [F, Function.comp_apply, Equiv.sigmaFiberEquiv_apply]
    rw [tsum_congr fun c : {q // π q = ω} ↦ by rw [c.property], tsum_const, hcard',
      nsmul_eq_mul]
  have hF : HasSum (fun ω ↦ H.relIndex K • F ω) (∑' q, (F ∘ π) q) := by
    simpa only [hcard] using hsum.hasSum.nsmul_natCard_fiber hfin
  have hfF : (fun q ↦ f q.out) = F ∘ π := funext hfπ
  rw [hfF]
  convert hsum.hasSum using 1
  exact (hF.unique (HasSum.const_smul (H.relIndex K) (Summable.of_norm hs).hasSum)).symm

end TauCeti.MulAction
