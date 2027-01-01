/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal
public import TauCeti.SetTheory.ZFC.Basic

/-!
# Von Neumann ordinals and `ω`

The members of the von Neumann ordinal of `o`, ordered by inclusion, are order-isomorphic to
the ordinals strictly below `o`.

Mathlib defines the set `ZFSet.omega` of the finite von Neumann ordinals directly, as the set of
the pre-sets `PSet.ofNat n`, and independently reads every ordinal `o` as the von Neumann ordinal
`Ordinal.toZFSet o`. This file identifies the two readings of `ω`: the set `ZFSet.omega` is the
von Neumann ordinal of `ω`, its members are the von Neumann ordinals of the natural numbers, and
its rank is `ω`. This is what lets statements about `ZFSet.omega`, such as the axiom of Infinity,
be compared with statements about the ordinal `ω`, such as its position in the cumulative
hierarchy `V_ α`.

## Main declarations

* `Ordinal.toZFSet_natCast`: the von Neumann ordinal of a natural number `n` is the set
  represented by `PSet.ofNat n`.
* `Ordinal.toZFSet_omega0`: the von Neumann ordinal of `ω` is `ZFSet.omega`.
* `Ordinal.toZFSet_union_toZFSet`: the union of two von Neumann ordinals is the von Neumann
  ordinal of their maximum.
* `Ordinal.finite_toZFSet_natCast`: the von Neumann ordinal of a natural number is finite.
* `ZFSet.mem_omega_iff`: the members of `ZFSet.omega` are the von Neumann ordinals of the
  natural numbers.
* `ZFSet.mem_prod_toZFSet_omega0_iff`: the members of `ω × ω` are the ordered pairs of von
  Neumann ordinals of natural numbers.
* `ZFSet.rank_omega`: the rank of `ZFSet.omega` is `ω`.
* `Ordinal.iioToZFSetOrderIso`: the elements of a von Neumann ordinal, ordered by inclusion, are
  order-isomorphic to the ordinals below it.
* `Ordinal.toZFSetEquivSdiffAdd`, `Ordinal.card_sdiff_toZFSet_add`: the elements of
  `(a + b).toZFSet \ a.toZFSet` are in bijection with `b.toZFSet`, so they have cardinality
  `b.card`.
* `ZFSet.IsOrdinal.forall_mem_iff`, `ZFSet.IsOrdinal.exists_mem_iff`: quantification over the
  members of a von Neumann ordinal rewritten as quantification over ordinals below its rank.
* `ZFSet.not_isOrdinal_pair`: no Kuratowski ordered pair is a von Neumann ordinal.
* `ZFSet.IsOrdinal.toZFSet_mem_iff_lt_rank`: a von Neumann ordinal belongs to a von Neumann
  ordinal exactly when its ordinal is strictly below the rank.
* `ZFSet.exists_injective_of_small`: a `u`-small type injects into the universe `ZFSet.{u}`.
* `ZFSet.isOrdinal_sUnion`: the union of a set of von Neumann ordinals is a von Neumann ordinal.
* `ZFSet.existsUnique_least_isOrdinal`: every nonempty collection of von Neumann ordinals has a
  unique least element for membership.
-/

public section

universe u v

open Ordinal

namespace Ordinal

/-- The ordinals below `o` correspond, in order, to the members of its von Neumann ordinal. -/
noncomputable def iioToZFSetOrderIso (o : Ordinal.{u}) : Set.Iio o ≃o o.toZFSet where
  toFun a := ⟨a.val.toZFSet, toZFSet_mem_toZFSet_iff.2 a.prop⟩
  invFun x := ⟨ZFSet.rank x.val, by
    simpa only [Set.mem_Iio, rank_toZFSet] using ZFSet.rank_lt_of_mem x.prop⟩
  left_inv a := Subtype.ext (rank_toZFSet a.val)
  right_inv x := Subtype.ext ((ZFSet.isOrdinal_toZFSet o).mem x.prop).toZFSet_rank_eq
  map_rel_iff' := toZFSet_subset_toZFSet_iff

/-- The forward map sends a smaller ordinal to its von Neumann ordinal. -/
@[simp]
theorem iioToZFSetOrderIso_apply_val (o : Ordinal.{u}) (a : Set.Iio o) :
    (o.iioToZFSetOrderIso a).val = a.val.toZFSet := (rfl)

/-- The inverse map recovers an ordinal as the rank of the corresponding set. -/
@[simp]
theorem iioToZFSetOrderIso_symm_apply_val (o : Ordinal.{u}) (x : o.toZFSet) :
    (o.iioToZFSetOrderIso.symm x).val = ZFSet.rank x.val := (rfl)

/-- Every member of an ordinal difference `c.toZFSet \ a.toZFSet` has rank at least `a`. -/
theorem le_rank_of_mem_sdiff_toZFSet {a c : Ordinal.{u}} {z : ZFSet.{u}}
    (hz : z ∈ c.toZFSet \ a.toZFSet) : a ≤ ZFSet.rank z := by
  have hz' := ZFSet.mem_sdiff.1 hz
  rw [← not_lt, ← rank_toZFSet a,
    ((ZFSet.isOrdinal_toZFSet c).mem hz'.1).rank_lt_iff_mem (ZFSet.isOrdinal_toZFSet a)]
  exact hz'.2

/-- Translation by `a` gives a bijection between `b.toZFSet` and `(a + b).toZFSet \ a.toZFSet`. -/
noncomputable def toZFSetEquivSdiffAdd (a b : Ordinal.{u}) :
    b.toZFSet ≃ ((a + b).toZFSet \ a.toZFSet : ZFSet.{u}) :=
  (iioToZFSetOrderIso b).symm.toEquiv.trans
    { toFun := fun c ↦ ⟨(a + c.val).toZFSet, ZFSet.mem_sdiff.2
        ⟨toZFSet_mem_toZFSet_iff.2 (add_lt_add_right c.prop a),
          fun h ↦ (not_lt_of_ge le_self_add) (toZFSet_mem_toZFSet_iff.1 h)⟩⟩
      invFun := fun z ↦
        let β := (iioToZFSetOrderIso (a + b)).symm ⟨z.val, (ZFSet.mem_sdiff.1 z.prop).1⟩
        ⟨β.val - a, (Ordinal.sub_lt_of_le (le_rank_of_mem_sdiff_toZFSet z.prop)).2 β.prop⟩
      left_inv := fun c ↦ by
        apply Subtype.ext
        simp only [iioToZFSetOrderIso_symm_apply_val, rank_toZFSet, Ordinal.add_sub_cancel]
      right_inv := fun z ↦ by
        apply Subtype.ext
        dsimp only
        rw [Ordinal.add_sub_cancel_of_le (by
          rw [iioToZFSetOrderIso_symm_apply_val]
          exact le_rank_of_mem_sdiff_toZFSet z.prop)]
        exact congrArg Subtype.val ((iioToZFSetOrderIso (a + b)).apply_symm_apply
          ⟨z.val, (ZFSet.mem_sdiff.1 z.prop).1⟩) }

/-- The forward map of `Ordinal.toZFSetEquivSdiffAdd` adds `a` to the rank. -/
@[simp]
theorem toZFSetEquivSdiffAdd_apply_val (a b : Ordinal.{u}) (x : b.toZFSet) :
    (toZFSetEquivSdiffAdd a b x).val = (a + ZFSet.rank x.val).toZFSet := (rfl)

/-- The inverse map of `Ordinal.toZFSetEquivSdiffAdd` subtracts `a` from the rank. -/
@[simp]
theorem toZFSetEquivSdiffAdd_symm_apply_val (a b : Ordinal.{u})
    (z : ((a + b).toZFSet \ a.toZFSet : ZFSet.{u})) :
    ((toZFSetEquivSdiffAdd a b).symm z).val = (ZFSet.rank z.val - a).toZFSet := (rfl)

/-- The set `(a + b).toZFSet \ a.toZFSet` has cardinality `b.card`. -/
@[simp]
theorem card_sdiff_toZFSet_add (a b : Ordinal.{u}) :
    ZFSet.card ((a + b).toZFSet \ a.toZFSet) = b.card := by
  have hmk := Cardinal.mk_congr (toZFSetEquivSdiffAdd.{u} a b)
  simp only [ZFSet.cardinalMk_coe_sort, Cardinal.lift_inj] at hmk
  simpa [card_toZFSet] using hmk.symm

/-- The von Neumann ordinal of a natural number `n` is the set represented by the pre-set
`PSet.ofNat n`, the `n`-th von Neumann ordinal in Mathlib's construction of `ZFSet.omega`. -/
theorem toZFSet_natCast (n : ℕ) : toZFSet.{u} n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  -- `∅` and `insert` on `ZFSet` are, by definition, the images under `ZFSet.mk` of the
  -- corresponding pre-set operations, from which `PSet.ofNat` is built; Mathlib states no lemma
  -- commuting `ZFSet.mk` with them, and its own `ZFSet.omega_succ` closes the same goal by `rfl`.
  | zero => rw [Nat.cast_zero, toZFSet_zero]; rfl
  | succ n ih => rw [Nat.cast_succ, toZFSet_add_one, ih]; rfl

/-- The von Neumann ordinal of `ω` is Mathlib's set `ZFSet.omega` of the finite von Neumann
ordinals. -/
theorem toZFSet_omega0 : toZFSet.{u} ω = ZFSet.omega := by
  ext x
  rw [← ZFSet.mk_out x, mem_toZFSet_iff, ZFSet.omega, ZFSet.mk_mem_iff, PSet.mem_def]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨n, rfl⟩ := lt_omega0.1 ha
    rw [toZFSet_natCast] at h
    exact ⟨⟨n⟩, ZFSet.exact h.symm⟩
  · rintro ⟨⟨n⟩, h⟩
    exact ⟨n, natCast_lt_omega0 n, (toZFSet_natCast n).trans (ZFSet.sound h.symm)⟩

/-- The union of the von Neumann ordinals of `a` and `b` is the von Neumann ordinal of their
maximum. -/
@[simp]
theorem toZFSet_union_toZFSet (a b : Ordinal.{u}) : a.toZFSet ∪ b.toZFSet = (max a b).toZFSet := by
  ext z
  rw [ZFSet.mem_union]
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact ⟨fun h' ↦ h'.elim (fun hz ↦ toZFSet_subset_toZFSet_iff.2 h hz) id, Or.inr⟩
  · rw [max_eq_left h]
    exact ⟨fun h' ↦ h'.elim id (fun hz ↦ toZFSet_subset_toZFSet_iff.2 h hz), Or.inl⟩

/-- The von Neumann ordinal of a natural number is a finite set. -/
theorem finite_toZFSet_natCast (n : ℕ) : (toZFSet.{u} n : Set ZFSet.{u}).Finite := by
  rw [ZFSet.finite_coe_iff_card_lt_aleph0, card_toZFSet, card_nat]
  exact Cardinal.natCast_lt_aleph0

end Ordinal

namespace ZFSet

/-- The members of `ZFSet.omega` are exactly the von Neumann ordinals of the natural numbers. -/
theorem mem_omega_iff {x : ZFSet.{u}} : x ∈ omega ↔ ∃ n : ℕ, (n : Ordinal).toZFSet = x := by
  rw [← toZFSet_omega0, mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, natCast_lt_omega0 n, rfl⟩

@[simp]
theorem omega_ne_empty : omega.{u} ≠ ∅ :=
  fun h ↦ notMem_empty _ (h ▸ omega_zero)

/-- The members of the product `ω × ω` of the von Neumann ordinal `ω` with itself are exactly the
ordered pairs of von Neumann ordinals of natural numbers. -/
theorem mem_prod_toZFSet_omega0_iff {p : ZFSet.{u}} :
    p ∈ prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet ↔
      ∃ a b : ℕ, pair (a : Ordinal.{u}).toZFSet (b : Ordinal.{u}).toZFSet = p := by
  rw [toZFSet_omega0, mem_prod]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := mem_omega_iff.1 hx
    obtain ⟨b, rfl⟩ := mem_omega_iff.1 hy
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, mem_omega_iff.2 ⟨a, rfl⟩, _, mem_omega_iff.2 ⟨b, rfl⟩, rfl⟩

/-- The rank of `ZFSet.omega` is `ω`. -/
@[simp]
theorem rank_omega : rank omega.{u} = ω := by
  rw [← toZFSet_omega0, rank_toZFSet]

/-- Universal quantification over the members of a von Neumann ordinal `x` is equivalent to
universal quantification over ordinals strictly below `x.rank`. -/
theorem IsOrdinal.forall_mem_iff {x : ZFSet.{u}} (hx : x.IsOrdinal) {P : ZFSet.{u} → Prop} :
    (∀ y ∈ x, P y) ↔ ∀ b < x.rank, P b.toZFSet := by
  conv_lhs => rw [← hx.toZFSet_rank_eq]
  simp only [← SetLike.mem_coe, Ordinal.coe_toZFSet, Set.forall_mem_image, Set.mem_Iio]

/-- Existential quantification over the members of a von Neumann ordinal `x` is equivalent to
existential quantification over ordinals strictly below `x.rank`. -/
theorem IsOrdinal.exists_mem_iff {x : ZFSet.{u}} (hx : x.IsOrdinal) {P : ZFSet.{u} → Prop} :
    (∃ y ∈ x, P y) ↔ ∃ b < x.rank, P b.toZFSet := by
  conv_lhs => rw [← hx.toZFSet_rank_eq]
  simp only [← SetLike.mem_coe, Ordinal.coe_toZFSet, Set.exists_mem_image, Set.mem_Iio]

/-- No Kuratowski ordered pair is a von Neumann ordinal. -/
@[simp]
theorem not_isOrdinal_pair (a b : ZFSet.{u}) : ¬(pair a b).IsOrdinal := by
  intro h
  have h0 : ∅ ∈ pair a b :=
    ((isOrdinal_empty.subset_iff_eq_or_mem h).1 (empty_subset _)).resolve_left
      (pair_ne_empty a b).symm
  rcases mem_pair.1 h0 with h1 | h1
  · exact singleton_ne_empty a h1.symm
  · exact notMem_empty a (h1 ▸ mem_pair.2 (.inl rfl))

/-- A von Neumann ordinal `γ.toZFSet` belongs to a von Neumann ordinal `x` exactly when
`γ < x.rank`. -/
theorem IsOrdinal.toZFSet_mem_iff_lt_rank {x : ZFSet.{u}} (hx : x.IsOrdinal)
    {γ : Ordinal.{u}} : γ.toZFSet ∈ x ↔ γ < x.rank := by
  conv_lhs => rw [← hx.toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff

/-- A `u`-small type injects into the universe of sets `ZFSet.{u}`: its elements can be indexed by
distinct von Neumann ordinals. -/
theorem exists_injective_of_small (I : Type v) [Small.{u} I] :
    ∃ e : I → ZFSet.{u}, Function.Injective e :=
  ⟨fun i ↦ (embeddingToCardinal (equivShrink.{u} I i)).ord.toZFSet,
    Ordinal.toZFSet_injective.comp <| Cardinal.ord_injective.comp <|
      embeddingToCardinal.injective.comp (equivShrink I).injective⟩

/-- The union of a set of von Neumann ordinals is a von Neumann ordinal. -/
theorem isOrdinal_sUnion {x : ZFSet.{u}} (hx : ∀ y ∈ x, y.IsOrdinal) : (⋃₀ x).IsOrdinal :=
  isOrdinal_iff_forall_mem_isOrdinal.2
    ⟨IsTransitive.sUnion' fun y hy ↦ (hx y hy).isTransitive,
      fun _ hz ↦ let ⟨y, hy, hzy⟩ := mem_sUnion.1 hz; (hx y hy).mem hzy⟩

/-- Every nonempty collection of von Neumann ordinals has a unique least element with respect to
membership. -/
theorem existsUnique_least_isOrdinal {P : ZFSet.{u} → Prop}
    (h : ∃ a : ZFSet.{u}, a.IsOrdinal ∧ P a) :
    ∃! a : ZFSet.{u}, a.IsOrdinal ∧ P a ∧ ∀ b ∈ a, ¬ P b := by
  obtain ⟨a, ⟨haO, haP⟩, hmin⟩ := mem_wf.has_min {a : ZFSet.{u} | a.IsOrdinal ∧ P a} h
  refine ⟨a, ⟨haO, haP, fun b hba hbP ↦ hmin b ⟨haO.mem hba, hbP⟩ hba⟩,
    fun a' ⟨ha'O, ha'P, hmin'⟩ ↦ ?_⟩
  rcases ha'O.mem_trichotomous haO with hlt | rfl | hgt
  · exact (hmin a' ⟨ha'O, ha'P⟩ hlt).elim
  · rfl
  · exact (hmin' a hgt haP).elim

end ZFSet
