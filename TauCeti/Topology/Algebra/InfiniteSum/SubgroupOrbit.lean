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
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Sums over the orbits of a subgroup of finite index

Let a group `G` act on `X` with trivial stabilizers (`IsCancelSMul G X`), and let `H ≤ K` be
subgroups of `G`. Every `K`-orbit is then the disjoint union of exactly `[K : H]` orbits of `H`.
So if `f : X → E` is invariant under `K`, its sum over representatives of the `H`-orbits is
`[K : H]` times its sum over representatives of the `K`-orbits. This is how a lattice sum over the
orbits of a group of units changes when the group is replaced by a subgroup of finite index.

## Main results

* `TauCeti.MulAction.natCard_preimage_map_of_le_orbitRel`: the fibres of the map from `H`-orbits
  to `K`-orbits have `[K : H]` elements.
* `TauCeti.MulAction.hasSum_orbitRelQuotient_of_le`: if `f` is `K`-invariant and absolutely
  summable over the `K`-orbits, then over the `H`-orbits it sums to `[K : H]` times its sum over the
  `K`-orbits.
-/

public section

open _root_.MulAction

namespace TauCeti.MulAction

variable {G X : Type*} [Group G] [MulAction G X] [IsCancelSMul G X] {H K : Subgroup G}

/-- **Each `K`-orbit consists of `[K : H]` orbits of `H`.** For an action with trivial stabilizers
and `H ≤ K`, the fibres of the map from `H`-orbits to `K`-orbits have `[K : H]` elements: the
`H`-orbits inside the `K`-orbit of `x` are the classes of the translates `k • x`, and two of them
agree exactly when the translating elements lie in the same right coset of `H`. -/
theorem natCard_preimage_map_of_le_orbitRel (hHK : H ≤ K) (ω : orbitRel.Quotient K X) :
    Nat.card (Setoid.map_of_le (orbitRel_le_of_subgroup_le (X := X) hHK) ⁻¹' {ω}) =
      H.relIndex K := by
  set π := Setoid.map_of_le (orbitRel_le_of_subgroup_le (X := X) hHK) with hπdef
  have hπ (k : K) : π (Quotient.mk'' ((k : G) • ω.out)) = ω := by
    rw [hπdef, TauCeti.Setoid.map_of_le_mk]
    exact (Quotient.eq''.mpr (orbitRel_apply.mpr ⟨k, rfl⟩)).trans (Quotient.out_eq' ω)
  let ψ : K → π ⁻¹' {ω} := fun k ↦ ⟨Quotient.mk'' ((k : G) • ω.out), hπ k⟩
  have hψ (k k' : K) :
      QuotientGroup.rightRel (H.subgroupOf K) k k' ↔ ψ k = ψ k' := by
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, Subtype.ext_iff,
      eq_comm (a := (ψ k).val)]
    simp [ψ, orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem]
  have hsurj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    -- `q.out` lies in the `K`-orbit `ω`, so it is a translate of `ω.out`.
    obtain ⟨k, hk⟩ := exists_smul_out_eq (G := K) (ω := ω)
      (by rw [← hq, ← TauCeti.Setoid.map_of_le_mk (orbitRel_le_of_subgroup_le hHK),
        Quotient.out_eq'])
    refine ⟨k, Subtype.ext ?_⟩
    change Quotient.mk'' ((k : G) • ω.out) = q
    rw [← Subgroup.smul_def, hk, Quotient.out_eq']
  let e : Quotient (QuotientGroup.rightRel (H.subgroupOf K)) ≃ π ⁻¹' {ω} :=
    Equiv.ofBijective (Quotient.lift ψ fun k k' h ↦ (hψ k k').mp h)
      ⟨fun a b hab ↦ by
        induction a using Quotient.inductionOn with | _ k => ?_
        induction b using Quotient.inductionOn with | _ k' => ?_
        exact Quotient.sound ((hψ k k').mpr hab),
      fun y ↦ let ⟨k, hk⟩ := hsurj y; ⟨Quotient.mk _ k, hk⟩⟩
  rw [← Nat.card_congr e, Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _),
    ← Subgroup.index_eq_card, Subgroup.relIndex]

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
    natCard_preimage_map_of_le_orbitRel hHK ω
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
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]
    rw [tsum_congr fun c : {q // π q = ω} ↦ by rw [c.property], tsum_const,
      ← hcard ω, nsmul_eq_mul]
    rfl
  have hF : HasSum (fun ω ↦ H.relIndex K • F ω) (∑' q, (F ∘ π) q) := by
    simpa only [hcard] using hsum.hasSum.nsmul_natCard_fiber hfin
  rw [show (fun q ↦ f q.out) = F ∘ π from funext hfπ]
  convert hsum.hasSum using 1
  exact (hF.unique (HasSum.const_smul (H.relIndex K) (Summable.of_norm hs).hasSum)).symm

end TauCeti.MulAction
