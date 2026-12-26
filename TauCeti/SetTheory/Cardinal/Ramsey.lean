/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.SetTheory.Cardinal.Partition.LTOmega
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Order.Fin.Tuple
import TauCeti.SetTheory.Cardinal.Partition.Inaccessible
import TauCeti.SetTheory.Cardinal.Partition.Pigeonhole

/-!
# Ramsey cardinals

An infinite cardinal `κ` is a Ramsey cardinal when `κ → (κ)^{<ω}_2`: for every sequence of
colourings by two colours, the `n`-th one colouring the increasing `n`-tuples of a linear order of
cardinality `κ`, some set of cardinality `κ` is homogeneous for all of them. The requirement that
`κ` is infinite excludes the cardinals `0` and `1`, for which the partition relation holds for
trivial reasons.

The definition mentions two colours only, but a Ramsey cardinal `κ` satisfies the same relation for
any number `μ < κ` of colours. The proof replaces a colouring of `n`-tuples by the colouring of
`2n`-tuples that records whether the two halves have the same colour. With `μ` colours for every
`μ < κ` available, a Ramsey cardinal is seen to be inaccessible.

## Main definitions

* `Cardinal.IsRamsey`: Ramsey cardinals.

## Main results

* `Cardinal.isRamsey_iff_forall_bool`: the definition with colourings into `Bool` and homogeneous
  sets of cardinality exactly `κ`.
* `Cardinal.IsRamsey.aleph0_lt`: a Ramsey cardinal is uncountable.
* `Cardinal.IsRamsey.partitionRelLTOmega`: a Ramsey cardinal satisfies `κ → (κ)^{<ω}_μ` for every
  `μ < κ`.
* `Cardinal.IsRamsey.partitionRel`: a Ramsey cardinal satisfies `κ → (κ)ⁿ_μ` for every `n` and every
  `μ < κ`.
* `Cardinal.IsRamsey.isInaccessible`: a Ramsey cardinal is inaccessible.

## References

* A. Kanamori and M. Magidor, *The evolution of large cardinal axioms in set theory*, §6,
  pp. 125–127. The passage from two colours to fewer than `κ` colours is attributed there to
  J. Silver.
* T. Jech, *Set Theory*, Chapters 9 and 17.
* A. Kanamori, *The Higher Infinite*, §7.
-/

public section

universe u

open Cardinal Set TauCeti

namespace Cardinal

variable {κ μ : Cardinal.{u}}

/-- A *Ramsey cardinal* is an infinite cardinal `κ` with `κ → (κ)^{<ω}_2`. -/
@[mk_iff]
structure IsRamsey (κ : Cardinal.{u}) : Prop where
  /-- A Ramsey cardinal is infinite. By `Cardinal.IsRamsey.aleph0_lt` it is uncountable. -/
  aleph0_le : ℵ₀ ≤ κ
  /-- A Ramsey cardinal satisfies the partition relation `κ → (κ)^{<ω}_2`. -/
  partitionRelLTOmega_two : PartitionRelLTOmega κ κ 2

/-- An infinite cardinal `κ` is Ramsey exactly when for every linear order of cardinality `κ` and
every sequence of colourings of its increasing finite tuples by `Bool`, some set of cardinality `κ`
is homogeneous for all of them. -/
theorem isRamsey_iff_forall_bool :
    κ.IsRamsey ↔ ℵ₀ ≤ κ ∧ ∀ (J : Type u) [LinearOrder J], #J = κ →
      ∀ c : ∀ n : ℕ, (Fin n ↪o J) → Bool, ∃ H : Set J, #H = κ ∧ ∀ n, IsHomogeneousOn (c n) H := by
  rw [isRamsey_iff]
  refine and_congr_right fun _ ↦ ⟨fun h J _ hJ c ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨H, -, hH, hc⟩ :=
      (partitionRelLTOmega_two_iff_of_mk_set_eq (Set.univ : Set J) (by simpa using hJ)).1 h c
    exact ⟨H, ((mk_set_le H).trans_eq hJ).antisymm hH, hc⟩
  · refine (partitionRelLTOmega_two_iff_of_mk_set_eq (Set.univ : Set κ.ord.ToType) (by simp)).2
      fun c ↦ ?_
    obtain ⟨H, hH, hc⟩ := h κ.ord.ToType (by simp) c
    exact ⟨H, subset_univ H, hH.ge, hc⟩

/-- A Ramsey cardinal is uncountable. -/
theorem IsRamsey.aleph0_lt (h : κ.IsRamsey) : ℵ₀ < κ := by
  by_contra! hle
  exact (one_lt_aleph0.trans_le h.aleph0_le).not_ge
    ((partitionRelLTOmega_self_two_iff_of_le_aleph0 hle).1 h.partitionRelLTOmega_two)

/-- `ℵ₀` is not a Ramsey cardinal. -/
@[simp]
theorem not_isRamsey_aleph0 : ¬ (ℵ₀ : Cardinal.{u}).IsRamsey :=
  fun h ↦ h.aleph0_lt.false

/-- A Ramsey cardinal is regular. -/
theorem IsRamsey.isRegular (h : κ.IsRamsey) : κ.IsRegular :=
  (h.partitionRelLTOmega_two.partitionRel two_ne_zero 2).isRegular h.aleph0_le

/-- A set of `κ` points of the well-order of type `κ.ord`, with `κ` infinite, contains increasing
tuples of every length above any given point. -/
private theorem exists_orderEmbedding_fin_forall_lt (hκ : ℵ₀ ≤ κ) {H : Set κ.ord.ToType}
    (hH : κ ≤ #H) (n : ℕ) (m : κ.ord.ToType) :
    ∃ s : Fin n ↪o κ.ord.ToType, (∀ k, s k ∈ H) ∧ ∀ k, m < s k := by
  have hinf : ℵ₀ ≤ #(H \ Iic m : Set κ.ord.ToType) := by
    by_contra! hlt
    have hm : #(Iic m) < κ := by simpa using mk_Iic_lt m (by simp) (by simpa using hκ)
    exact (hH.trans (le_mk_sdiff_add_mk H (Iic m))).not_gt (add_lt_of_lt hκ (hlt.trans_le hκ) hm)
  obtain ⟨s, hs⟩ := exists_orderEmbedding_fin_of_le_mk (natCast_le_aleph0.trans hinf)
  exact ⟨s, fun k ↦ (hs k).1, fun k ↦ not_le.1 (hs k).2⟩

/-- Let `κ` be regular, `c` a colouring of the increasing `n`-tuples of `κ` by fewer than `κ`
colours, and `H` a set of cardinality `κ`. Then some two tuples from `H`, one lying entirely below
the other, have the same colour. -/
private theorem exists_forall_lt_and_apply_eq (hκ : κ.IsRegular) {D : Type u} (hD : #D < κ) {n : ℕ}
    (c : (Fin n ↪o κ.ord.ToType) → D) {H : Set κ.ord.ToType} (hH : κ ≤ #H) :
    ∃ a b : Fin n ↪o κ.ord.ToType, (∀ k, a k ∈ H) ∧ (∀ k, b k ∈ H) ∧ (∀ i j, a i < b j) ∧
      c a = c b := by
  choose s hsH hs using exists_orderEmbedding_fin_forall_lt hκ.aleph0_le hH n
  -- Some colour is taken by the tuples `s x` for cofinally many `x`.
  obtain ⟨d, hd⟩ := exists_isCofinal_fiber (fun x ↦ c (s x)) (by simpa [hκ.cof_ord] using hD)
  have : Nonempty κ.ord.ToType := by simpa using hκ.ord_pos.ne'
  obtain ⟨x, hx, -⟩ := hd (Classical.arbitrary _)
  obtain ⟨m, hm⟩ := (Set.finite_range (s x)).bddAbove
  obtain ⟨y, hy, hmy⟩ := hd m
  exact ⟨s x, s y, hsH x, hsH y,
    fun i j ↦ (hm (mem_range_self i)).trans_lt (hmy.trans_lt (hs y j)), hx.trans hy.symm⟩

/-- **A Ramsey cardinal satisfies its partition relation for any smaller number of colours**: if
`κ` is Ramsey then `κ → (κ)^{<ω}_μ` for every `μ < κ`. -/
theorem IsRamsey.partitionRelLTOmega (h : κ.IsRamsey) (hμ : μ < κ) :
    PartitionRelLTOmega κ κ μ := by
  classical
  refine (partitionRelLTOmega_iff_of_mk_eq κ.ord.ToType (by simp)).2 fun D hD c ↦ ?_
  -- Colour a `2n`-tuple by whether its two halves have the same colour.
  obtain ⟨H, -, hH, hc⟩ := (partitionRelLTOmega_two_iff_of_mk_set_eq
    (Set.univ : Set κ.ord.ToType) (by simp)).1 h.partitionRelLTOmega_two fun m s ↦
      decide (∀ n, ∀ hn : n + n = m,
        c n ((Fin.castAddOrderEmb n).trans ((Fin.castOrderIso hn).toOrderEmbedding.trans s)) =
          c n ((Fin.natAddOrderEmb n).trans ((Fin.castOrderIso hn).toOrderEmbedding.trans s)))
  refine ⟨H, hH, fun n ↦ ?_⟩
  have hdouble (s : Fin (n + n) ↪o κ.ord.ToType) :
      (∀ n', ∀ hn : n' + n' = n + n,
        c n' ((Fin.castAddOrderEmb n').trans ((Fin.castOrderIso hn).toOrderEmbedding.trans s)) =
          c n' ((Fin.natAddOrderEmb n').trans ((Fin.castOrderIso hn).toOrderEmbedding.trans s))) ↔
        c n ((Fin.castAddOrderEmb n).trans s) = c n ((Fin.natAddOrderEmb n).trans s) := by
    refine ⟨fun hs ↦ hs n rfl, fun hs n' hn ↦ ?_⟩
    obtain rfl : n = n' := by omega
    exact hs
  -- Whether two tuples from `H`, one below the other, have the same colour does not depend on the
  -- tuples; by the pigeonhole principle they do.
  have key {a b : Fin n ↪o κ.ord.ToType} (ha : ∀ k, a k ∈ H) (hb : ∀ k, b k ∈ H)
      (hab : ∀ i j, a i < b j) : c n a = c n b := by
    obtain ⟨a', b', ha', hb', hab', heq⟩ :=
      exists_forall_lt_and_apply_eq h.isRegular (hD.trans_lt hμ) (c n) hH
    have hmem {x y : Fin n ↪o κ.ord.ToType} (hxy : ∀ i j, x i < y j) (hx : ∀ k, x k ∈ H)
        (hy : ∀ k, y k ∈ H) (k : Fin (n + n)) : x.append y hxy k ∈ H := by
      cases k using Fin.addCases <;> simp [hx, hy, -Fin.natAdd_eq_addNat]
    have hiff := decide_eq_decide.1 (isHomogeneousOn_def.1 (hc (n + n))
      (a'.append b' hab') (a.append b hab) (hmem hab' ha' hb') (hmem hab ha hb))
    simpa [hdouble, heq] using hiff
  -- Two arbitrary tuples from `H` are compared with a third one above both of them.
  refine isHomogeneousOn_def.2 fun s t hs ht ↦ ?_
  have : Nonempty κ.ord.ToType := by simpa using h.isRegular.ord_pos.ne'
  obtain ⟨m, hm⟩ := ((Set.finite_range s).union (Set.finite_range t)).bddAbove
  obtain ⟨w, hwH, hw⟩ := exists_orderEmbedding_fin_forall_lt h.aleph0_le hH n m
  exact (key hs hwH fun i j ↦ (hm (.inl (mem_range_self i))).trans_lt (hw j)).trans
    (key ht hwH fun i j ↦ (hm (.inr (mem_range_self i))).trans_lt (hw j)).symm

/-- A Ramsey cardinal `κ` satisfies the partition relation `κ → (κ)ⁿ_μ` for every `n` and every
`μ < κ`. -/
theorem IsRamsey.partitionRel (h : κ.IsRamsey) (n : ℕ) (hμ : μ < κ) : PartitionRel κ κ n μ :=
  ((h.partitionRelLTOmega (max_lt hμ (one_lt_aleph0.trans h.aleph0_lt))).partitionRel
    (zero_lt_one.trans_le (le_max_right μ 1)).ne' n).mono le_rfl le_rfl (le_max_left μ 1)

/-- **A Ramsey cardinal is inaccessible.** -/
theorem IsRamsey.isInaccessible (h : κ.IsRamsey) : κ.IsInaccessible := by
  refine isInaccessible_def.2 ⟨h.aleph0_lt, h.isRegular, h.isRegular.ne_zero, fun μ hμ ↦ ?_⟩
  exact ((h.partitionRel 2 hμ).mono le_rfl
    ((natCast_le_aleph0 (n := 3)).trans h.aleph0_le) le_rfl).two_power_lt

end Cardinal
