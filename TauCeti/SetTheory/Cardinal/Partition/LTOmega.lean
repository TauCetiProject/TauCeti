/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Partition.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Interval.Finset.Nat

/-!
# The partition relation for finite tuples of every length

The relation `κ → (lam)^{<ω}_μ` strengthens the relations `κ → (lam)ⁿ_μ` for `n : ℕ`: given one
colouring of the increasing `n`-tuples for every `n`, it asks for a single set of cardinality at
least `lam` that is homogeneous for all of them. The infinite cardinals `κ` with
`κ → (κ)^{<ω}_2` are the Ramsey cardinals.

As for the partition relation with a fixed exponent, the relation does not depend on the linear
order chosen on a set of cardinality `κ`.

## Main definitions

* `Cardinal.PartitionRelLTOmega κ lam μ`: the relation `κ → (lam)^{<ω}_μ`.

## Main results

* `Cardinal.PartitionRelLTOmega.mono`: monotonicity in the three cardinals.
* `Cardinal.PartitionRelLTOmega.exists_subset_isHomogeneousOn`: the relation applied inside a set
  of a linear order, with a colour type in any universe.
* `Cardinal.partitionRelLTOmega_iff_of_mk_eq`: independence of the linear order.
* `Cardinal.partitionRelLTOmega_two_iff_of_mk_set_eq`: for two colours, colourings into `Bool`
  suffice, and the relation can be tested inside a single set of cardinality `κ`.
* `Cardinal.PartitionRelLTOmega.partitionRel`: `κ → (lam)^{<ω}_μ` implies `κ → (lam)ⁿ_μ`.
* `Cardinal.partitionRelLTOmega_self_two_iff_of_le_aleph0`: among the cardinals `κ ≤ ℵ₀`, only `0`
  and `1` satisfy `κ → (κ)^{<ω}_2`.

## References

* A. Kanamori and M. Magidor, *The evolution of large cardinal axioms in set theory*, §6.
* A. Kanamori, *The Higher Infinite*, §7.
-/

public section

universe u v

open Cardinal Set TauCeti

namespace Cardinal

/-- The *partition relation* `κ → (lam)^{<ω}_μ`: for every linear order `J` of cardinality `κ` and
every sequence of colourings, the `n`-th one colouring the increasing `n`-tuples of `J`, by a type
of cardinality at most `μ`, some set of cardinality at least `lam` is homogeneous for all of
them. -/
def PartitionRelLTOmega (κ lam μ : Cardinal.{u}) : Prop :=
  ∀ (J : Type u) [LinearOrder J] (D : Type u), #J = κ → #D ≤ μ →
    ∀ c : ∀ n : ℕ, (Fin n ↪o J) → D, ∃ H : Set J, lam ≤ #H ∧ ∀ n, IsHomogeneousOn (c n) H

variable {κ κ' lam lam' μ μ' : Cardinal.{u}}

theorem partitionRelLTOmega_def :
    PartitionRelLTOmega κ lam μ ↔
      ∀ (J : Type u) [LinearOrder J] (D : Type u), #J = κ → #D ≤ μ →
        ∀ c : ∀ n : ℕ, (Fin n ↪o J) → D,
          ∃ H : Set J, lam ≤ #H ∧ ∀ n, IsHomogeneousOn (c n) H :=
  Iff.rfl

/-- **The partition relation inside a set.** If `κ → (lam)^{<ω}_μ`, then for every sequence of
colourings of the increasing finite tuples of a linear order `I` by a type `D` of cardinality at
most `μ`, every set of cardinality at least `κ` contains a set of cardinality at least `lam`
homogeneous for all of them. The colour type may live in any universe. -/
theorem PartitionRelLTOmega.exists_subset_isHomogeneousOn {I : Type u} [LinearOrder I]
    {D : Type v} (h : PartitionRelLTOmega κ lam μ) {H : Set I} (hH : κ ≤ #H)
    (hD : lift.{u} #D ≤ lift.{v} μ) (c : ∀ n : ℕ, (Fin n ↪o I) → D) :
    ∃ H' ⊆ H, lam ≤ #H' ∧ ∀ n, IsHomogeneousOn (c n) H' := by
  obtain ⟨S, hSH, hS⟩ := le_mk_iff_exists_subset.1 hH
  -- Colour the increasing tuples of `S` by the fibres of `c`, a colour type in `Type u`.
  let c' : (Σ n : ℕ, Fin n ↪o S) → D := fun s ↦ c s.1 (s.2.trans (OrderEmbedding.subtype _))
  have hQ : #(Quotient (Setoid.ker c')) ≤ μ :=
    lift_le.1 <| (lift_mk_le_lift_mk_of_injective (Setoid.kerLift_injective c')).trans hD
  obtain ⟨G, hG, hc⟩ := h S _ hS hQ fun n s ↦ Quotient.mk (Setoid.ker c') ⟨n, s⟩
  have hG' (n : ℕ) : IsHomogeneousOn (fun s ↦ c n (s.trans (OrderEmbedding.subtype (· ∈ S)))) G :=
    isHomogeneousOn_def.2 fun s t hs ht ↦ by
      simpa [c'] using congrArg (Setoid.kerLift c') (isHomogeneousOn_def.1 (hc n) s t hs ht)
  exact ⟨(↑) '' G, (Subtype.coe_image_subset S G).trans hSH,
    by rwa [mk_image_eq Subtype.val_injective],
    fun n ↦ (isHomogeneousOn_comp_trans_iff _).1 (hG' n)⟩

/-- The partition relation `κ → (lam)^{<ω}_μ` persists when the source `κ` grows and the target
`lam` and the number of colours `μ` shrink. -/
theorem PartitionRelLTOmega.mono (h : PartitionRelLTOmega κ lam μ) (hκ : κ ≤ κ')
    (hlam : lam' ≤ lam) (hμ : μ' ≤ μ) : PartitionRelLTOmega κ' lam' μ' := by
  intro J _ D hJ hD c
  obtain ⟨H, -, hH, hc⟩ := h.exists_subset_isHomogeneousOn (H := univ)
    (by rwa [mk_univ, hJ]) (lift_le.2 (hD.trans hμ)) c
  exact ⟨H, hlam.trans hH, hc⟩

/-- **The partition relation for finite tuples does not depend on the linear order.** To verify
`κ → (lam)^{<ω}_μ` it suffices to do so on a single linear order `J` of cardinality `κ`, for
instance a well-order. -/
theorem partitionRelLTOmega_iff_of_mk_eq (J : Type u) [LinearOrder J] (hJ : #J = κ) :
    PartitionRelLTOmega κ lam μ ↔
      ∀ (D : Type u), #D ≤ μ → ∀ c : ∀ n : ℕ, (Fin n ↪o J) → D,
        ∃ H : Set J, lam ≤ #H ∧ ∀ n, IsHomogeneousOn (c n) H := by
  refine ⟨fun h D hD c ↦ h J D hJ hD c, fun h X _ D hX hD c ↦ ?_⟩
  obtain ⟨g⟩ := Cardinal.eq.1 (hJ.trans hX.symm)
  obtain ⟨H, hH, hc⟩ := h D hD _
  exact ⟨g '' H, by rwa [mk_image_eq g.injective],
    fun n ↦ (isHomogeneousOn_comp_map_equiv_iff g).1 (hc n)⟩

/-- For two colours it suffices to consider colourings by `Bool` of the increasing tuples of a
linear order, and to find homogeneous subsets of a given set of cardinality `κ` in it. -/
theorem partitionRelLTOmega_two_iff_of_mk_set_eq {I : Type u} [LinearOrder I] (S : Set I)
    (hS : #S = κ) :
    PartitionRelLTOmega κ lam 2 ↔ ∀ c : ∀ n : ℕ, (Fin n ↪o I) → Bool,
      ∃ H ⊆ S, lam ≤ #H ∧ ∀ n, IsHomogeneousOn (c n) H := by
  refine ⟨fun h c ↦ h.exists_subset_isHomogeneousOn hS.ge (by simp) c, fun h ↦
    (partitionRelLTOmega_iff_of_mk_eq S hS).2 fun D hD c ↦ ?_⟩
  obtain ⟨e⟩ : Nonempty (D ↪ Bool) := lift_mk_le'.1 (by simpa using hD)
  -- Extend the colouring of the tuples from `S` to all tuples.
  let i : S ↪o I := OrderEmbedding.subtype _
  have hi (n : ℕ) : Function.Injective fun s : Fin n ↪o S ↦ s.trans i := fun s t hst ↦
    RelEmbedding.ext fun k ↦ i.injective (DFunLike.congr_fun hst k)
  obtain ⟨H, hHS, hH, hc⟩ :=
    h fun n ↦ Function.extend (·.trans i) (fun s ↦ e (c n s)) fun _ ↦ false
  have himage : i '' (i ⁻¹' H) = H := by simpa [i, image_preimage_eq_inter_range] using hHS
  refine ⟨i ⁻¹' H, hH.trans ?_, fun n ↦ ?_⟩
  · rw [← mk_image_eq i.injective, himage]
  · have hn := hc n
    rw [← himage, ← isHomogeneousOn_comp_trans_iff] at hn
    simp only [(hi n).extend_apply] at hn
    exact isHomogeneousOn_def.2 fun s t hs ht ↦
      e.injective (isHomogeneousOn_def.1 hn s t hs ht)

/-- The relation `κ → (lam)^{<ω}_μ` implies `κ → (lam)ⁿ_μ` for every `n`. For `μ = 0` this fails:
`κ → (lam)^{<ω}_0` always holds, as there is no colouring of the empty tuple by the empty type,
whereas `1 → (2)²_0` does not. -/
theorem PartitionRelLTOmega.partitionRel (h : PartitionRelLTOmega κ lam μ) (hμ : μ ≠ 0) (n : ℕ) :
    PartitionRel κ lam n μ := by
  suffices ∀ D : Type u, Nonempty D → #D ≤ μ → ∀ (J : Type u) [LinearOrder J], #J = κ →
      ∀ c : (Fin n ↪o J) → D, ∃ H : Set J, lam ≤ #H ∧ IsHomogeneousOn c H by
    refine partitionRel_def.2 fun J _ D hJ hD c ↦ ?_
    rcases isEmpty_or_nonempty D with hD' | hD'
    · -- With no colours there are no `n`-tuples, so another colour type serves as well.
      have hJ' := Function.isEmpty c
      obtain ⟨H, hH, -⟩ := this PUnit ⟨⟨⟩⟩ (by simpa using Cardinal.one_le_iff_ne_zero.2 hμ) J hJ
        fun _ ↦ ⟨⟩
      exact ⟨H, hH, isHomogeneousOn_def.2 fun s ↦ isEmptyElim s⟩
    · exact this D hD' hD J hJ c
  intro D ⟨d⟩ hD J _ hJ c
  obtain ⟨H, hH, hc⟩ := h J D hJ hD (Function.update (fun _ _ ↦ d) n c)
  exact ⟨H, hH, by simpa using hc n⟩

/-- The relation `κ → (lam)^{<ω}_μ` holds for trivial reasons when `lam ≤ 1` and `lam ≤ κ`: a set
with at most one point is homogeneous for every colouring. In particular `0 → (0)^{<ω}_μ` and
`1 → (1)^{<ω}_μ`. -/
theorem partitionRelLTOmega_of_le_one (h₁ : lam ≤ 1) (h : lam ≤ κ) :
    PartitionRelLTOmega κ lam μ := by
  intro J _ D hJ _ c
  obtain ⟨H, hH⟩ := le_mk_iff_exists_set.1 (h.trans hJ.ge)
  exact ⟨H, hH.ge, fun n ↦
    (mk_le_one_iff_set_subsingleton.1 (hH.trans_le h₁)).isHomogeneousOn (c n)⟩

/-- For `2 ≤ κ < ℵ₀` the relation `κ → (κ)^{<ω}_2` fails: only the whole of a finite order has `κ`
points, and it is not homogeneous for the colouring that singles out one point. -/
private theorem not_partitionRelLTOmega_self_of_lt_aleph0 (h₂ : 2 ≤ κ) (h : κ < ℵ₀) :
    ¬ PartitionRelLTOmega κ κ 2 := by
  intro hrel
  have hone := hrel.partitionRel two_ne_zero 1
  obtain ⟨J, rfl⟩ : ∃ J : Type u, #J = κ := ⟨κ.out, mk_out κ⟩
  have : Finite J := mk_lt_aleph0_iff.1 h
  obtain ⟨m, y, hmy⟩ := two_le_iff.1 h₂
  classical
  obtain ⟨H, hH, hc⟩ := partitionRel_one_iff.1 hone J (ULift Bool) rfl (by simp)
    fun x ↦ ⟨decide (x = m)⟩
  have hHuniv : H = univ := by
    by_contra hne
    exact (ncard_lt_card hne).not_ge (by simpa using toNat_le_toNat hH (mk_lt_aleph0 _))
  simpa [hmy.symm] using hc m (hHuniv ▸ mem_univ m) y (hHuniv ▸ mem_univ y)

/-- The relation `ℵ₀ → (ℵ₀)^{<ω}_2` fails: no infinite set of natural numbers is homogeneous for all
the colourings that ask of an increasing `n`-tuple whether its least entry is at least `n`. -/
private theorem not_partitionRelLTOmega_aleph0 :
    ¬ PartitionRelLTOmega (ℵ₀ : Cardinal.{u}) ℵ₀ 2 := by
  intro h
  obtain ⟨H, -, hH, hc⟩ := h.exists_subset_isHomogeneousOn (I := ULift.{u} ℕ) (D := Bool)
    (H := univ) (by simp) (by simp) fun n s ↦ decide (∀ k : Fin n, n ≤ (s k).down)
  have hinf : H.Infinite := infinite_coe_iff.1 (aleph0_le_mk_iff.1 hH)
  obtain ⟨m, hm⟩ := hinf.nonempty
  -- Compare an increasing `(m + 1)`-tuple from `H` that starts at `m` with one lying above `m`.
  have hlt (n : ℕ) : ∃ s : Fin n ↪o ULift.{u} ℕ, ∀ k, s k ∈ H \ Iic m := by
    have : (H \ Iic m).Infinite :=
      hinf.sdiff ((Set.finite_Iic m.down).preimage ULift.down_injective.injOn)
    exact exists_orderEmbedding_fin_of_le_mk
      (natCast_le_aleph0.trans (aleph0_le_mk_iff.2 this.to_subtype))
  obtain ⟨s, hs⟩ := hlt m.down
  obtain ⟨t, ht⟩ := hlt (m.down + 1)
  have hcons : StrictMono (Fin.cons m s : Fin (m.down + 1) → ULift.{u} ℕ) :=
    Fin.strictMono_cons.2 ⟨fun k ↦ not_le.1 (hs k).2, s.strictMono⟩
  have := isHomogeneousOn_def.1 (hc _) (.ofStrictMono _ hcons) t
    (Fin.cases (by simpa using hm) fun k ↦ by simpa using (hs k).1) fun k ↦ (ht k).1
  have htm : ∀ k, m.down + 1 ≤ (t k).down := fun k ↦
    Nat.succ_le_of_lt (ULift.down_lt.2 (not_le.1 (ht k).2))
  simp only [htm, implies_true, decide_true, decide_eq_true_eq] at this
  simpa using this 0

/-- Among the cardinals `κ ≤ ℵ₀`, only `0` and `1` satisfy `κ → (κ)^{<ω}_2`. -/
theorem partitionRelLTOmega_self_two_iff_of_le_aleph0 (h : κ ≤ ℵ₀) :
    PartitionRelLTOmega κ κ 2 ↔ κ ≤ 1 := by
  refine ⟨fun hrel ↦ ?_, fun h₁ ↦ partitionRelLTOmega_of_le_one h₁ le_rfl⟩
  by_contra! h₁
  obtain rfl | hlt := h.eq_or_lt
  · exact not_partitionRelLTOmega_aleph0 hrel
  · refine not_partitionRelLTOmega_self_of_lt_aleph0 ?_ hlt hrel
    simpa [one_add_one_eq_two] using add_one_le_of_lt h₁

end Cardinal
