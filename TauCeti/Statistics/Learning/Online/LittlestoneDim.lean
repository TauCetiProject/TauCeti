/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import TauCeti.Statistics.Learning.Online.Littlestone

/-!
# Shattered mistake trees and the Littlestone dimension

A mistake tree on the instance type `X` is a function `t : List Bool → X`: the node reached after
the answers `b₀, …, b_{i-1}` is labelled by the instance `t [b₀, …, b_{i-1}]`, and the root by
`t []`. A class `H : Set (X → Bool)` of classifiers shatters the tree at depth `d` when every
path of `d` answers from the root is followed by some member of `H`: the member gives each node
on the path the answer that leads on from it. The Littlestone dimension of `H` is the supremum
in `ℕ∞` of the depths of the trees that `H` shatters. Shattering itself, `Set.IsShatteredTree`,
is defined in `TauCeti.Statistics.Learning.Online.Littlestone`.

The empty class shatters no tree, not even one of depth `0`, since depth `0` already asks for a
member; its Littlestone dimension is the supremum of the empty family, `0`. A class with one
member shatters only trees of depth `0`, and also has dimension `0`.

The Littlestone dimension measures how many mistakes an online learner must make on the
sequences that a class labels correctly. The split characterization,
`exists_isShatteredTree_succ_iff`, says that `H` shatters a tree of depth `d + 1` exactly when
some instance `x` splits `H` into the members false at `x` and those true at `x`, both of which
shatter trees of depth `d`. It drives the comparison of the dimension with the size of a finite
class, and the analysis of the learner that predicts, at each instance, the label whose part of
the class shatters the deeper trees.

## Main definitions

* `Set.littlestoneDim H`: the supremum in `ℕ∞` of the depths of the trees shattered by `H`.

## Main results

* `Set.isShatteredTree_succ`: `H` shatters `t` at depth `d + 1` exactly when, for each answer
  `b`, the members of `H` that give the root the label `b` shatter the subtree reached by `b` at
  depth `d`.
* `Set.exists_isShatteredTree_succ_iff`: the split characterization.
* `Set.natCast_le_littlestoneDim_of_forall_exists`: if `H` realizes every labelling of `d`
  instances, then its Littlestone dimension is at least `d`.
* `Set.natCast_lt_littlestoneDim_iff`: `n < littlestoneDim H` exactly when `H` shatters a tree
  of depth `n + 1`.
* `Set.exists_isShatteredTree_of_le_littlestoneDim`: for a nonempty class on a nonempty type, a
  tree of every depth at most the dimension is shattered; in particular, when the dimension is
  finite, a tree of depth equal to it is.
* `Set.littlestoneDim_eq_zero_iff`: the dimension is `0` exactly when no two members of `H`
  differ.
* `Set.min_littlestoneDim_add_one_le`: if both parts of the split of `H` at `x` are nonempty,
  the smaller of their dimensions plus one is at most the dimension of `H`; in particular, when
  that minimum is finite, it is strictly less than the dimension of `H`.
* `Set.littlestoneDim_sep_add_one_le`: if the members with label `b` at `x` are nonempty and the
  members with the other label shatter trees of every depth they do, the dimension of the members
  with label `b`, plus one, is at most the dimension of `H`.
* `Set.littlestoneDim_le_log_ncard`: a finite class has dimension at most `⌊log₂ |H|⌋`.
* `Set.natCast_le_littlestoneDim_of_strictMono`: a class containing a strictly increasing family
  of `2 ^ d` classifiers has dimension at least `d`.
* `Set.littlestoneDim_eq_log_ncard_of_isChain`, `Set.littlestoneDim_eq_top_of_isChain`: a class
  whose members form a chain for the pointwise order has dimension `⌊log₂ |H|⌋` when it is
  finite, attaining the previous bound, and `⊤` when it is infinite.
* `Set.littlestoneDim_pair_not`: on a nonempty type, a classifier and its negation form a class
  of dimension `1`.
* `Set.littlestoneDim_univ`: the class of all classifiers on `X` has dimension the number of
  elements of `X`; on a finite type, where `⌊log₂ |H|⌋` is also the number of elements of `X`
  (`Set.natCast_log_ncard_univ`), it attains the bound by `⌊log₂ |H|⌋`
  (`Set.littlestoneDim_univ_eq_log_ncard`).
* `Set.littlestoneDim_le_one_of_forall_exists_subsingleton`: if at every instance one of the two
  labels is given by at most one member, the dimension is at most `1`.
* `Set.littlestoneDim_range_decide_eq_one`: on a type with at least two elements, the indicators
  of the singletons form a class of dimension `1`.

## References

* N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*, Machine Learning 2 (1988), 285–318.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Definitions 21.4 and 21.5, Examples 21.2
  and 21.3.
-/

public section

namespace Set

variable {X : Type*} {H H' : Set (X → Bool)} {d : ℕ} {t : List Bool → X}

/-- The class `H` shatters `t` at depth `d + 1` exactly when, for each answer `b`, the members
of `H` that give the root `t []` the label `b` shatter at depth `d` the subtree reached by `b`. -/
theorem isShatteredTree_succ :
    H.IsShatteredTree (d + 1) t ↔
      ∀ b : Bool, {h ∈ H | h (t []) = b}.IsShatteredTree d fun l ↦ t (b :: l) := by
  simp only [IsShatteredTree.iff_forall, Fin.forall_fin_succ_pi, List.ofFn_cons,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, List.take_zero,
    List.take_succ_cons, mem_sep_iff, and_assoc]

/-- The empty class shatters no tree. -/
@[simp]
theorem not_isShatteredTree_empty : ¬(∅ : Set (X → Bool)).IsShatteredTree d t := by
  simp [IsShatteredTree.iff_forall]

/-- The split characterization: `H` shatters a tree of depth `d + 1` exactly when there is an
instance `x` such that, for each label `b`, the members of `H` with label `b` at `x` shatter a
tree of depth `d`. -/
theorem exists_isShatteredTree_succ_iff :
    (∃ t, H.IsShatteredTree (d + 1) t) ↔
      ∃ x : X, ∀ b : Bool, ∃ t, {h ∈ H | h x = b}.IsShatteredTree d t := by
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t [], fun b ↦ ⟨_, isShatteredTree_succ.1 ht b⟩⟩, ?_⟩
  rintro ⟨x, hx⟩
  choose s hs using hx
  -- Put `x` at the root, and below the answer `b` the tree `s b`.
  refine ⟨fun | [] => x | b :: l => s b l, isShatteredTree_succ.2 fun b ↦ hs b⟩

/-- The Littlestone dimension of the class `H`: the supremum in `ℕ∞` of the depths of the mistake
trees that `H` shatters. It is `0` for the empty class, which shatters no tree. -/
noncomputable def littlestoneDim (H : Set (X → Bool)) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ t, H.IsShatteredTree d t), (d : ℕ∞)

/-- The depth of a shattered tree is at most the Littlestone dimension. -/
theorem IsShatteredTree.le_littlestoneDim (ht : H.IsShatteredTree d t) :
    (d : ℕ∞) ≤ H.littlestoneDim :=
  le_iSup₂ (f := fun (d : ℕ) (_ : ∃ t, H.IsShatteredTree d t) ↦ (d : ℕ∞)) d ⟨t, ht⟩

/-- A bound on the Littlestone dimension is a bound on the depth of every shattered tree. -/
theorem littlestoneDim_le_iff {n : ℕ∞} :
    H.littlestoneDim ≤ n ↔ ∀ d t, H.IsShatteredTree d t → (d : ℕ∞) ≤ n := by
  simp only [littlestoneDim, iSup₂_le_iff, forall_exists_index]

/-- If every labelling `y` of the instances `x 0, ..., x (d - 1)` is realized by a member of `H`,
then the Littlestone dimension of `H` is at least `d`. For `0 < d`, `H` shatters the tree whose
nodes at depth `i` all carry `x i`. -/
theorem natCast_le_littlestoneDim_of_forall_exists (H : Set (X → Bool)) (x : Fin d → X)
    (hx : ∀ y : Fin d → Bool, ∃ h ∈ H, ∀ i, h (x i) = y i) : (d : ℕ∞) ≤ H.littlestoneDim := by
  cases d with
  | zero => simp
  | succ n =>
    obtain ⟨t, ht, -⟩ := exists_isShatteredTree_constant_on_levels_iff.2 ⟨⟨x 0⟩, x, hx⟩
    exact ht.le_littlestoneDim

/-- The Littlestone dimension exceeds `n` exactly when a tree of depth `n + 1` is shattered. -/
theorem natCast_lt_littlestoneDim_iff {n : ℕ} :
    (n : ℕ∞) < H.littlestoneDim ↔ ∃ t, H.IsShatteredTree (n + 1) t := by
  refine ⟨fun hn ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · by_contra hne
    refine (littlestoneDim_le_iff.2 fun d t ht ↦ ?_).not_gt hn
    by_contra hd
    exact hne ⟨t, ht.of_le (by exact_mod_cast not_le.1 hd)⟩
  · exact (Nat.cast_lt.2 n.lt_succ_self).trans_le ht.le_littlestoneDim

/-- The Littlestone dimension is monotone in the class. -/
@[gcongr]
theorem littlestoneDim_mono (hH : H ⊆ H') : H.littlestoneDim ≤ H'.littlestoneDim :=
  littlestoneDim_le_iff.2 fun _ _ ht ↦ (ht.mono hH).le_littlestoneDim

/-- The empty class has Littlestone dimension `0`. -/
@[simp]
theorem littlestoneDim_empty : (∅ : Set (X → Bool)).littlestoneDim = 0 :=
  nonpos_iff_eq_zero.1 <| littlestoneDim_le_iff.2 fun _ _ ht ↦
    absurd ht not_isShatteredTree_empty

/-- The Littlestone dimension is infinite exactly when trees of every depth are shattered. -/
theorem littlestoneDim_eq_top_iff : H.littlestoneDim = ⊤ ↔ ∀ d, ∃ t, H.IsShatteredTree d t := by
  refine ⟨fun h d ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨t, ht⟩ := natCast_lt_littlestoneDim_iff.1 (h ▸ ENat.natCast_lt_top d)
    exact ⟨t, ht.of_le d.le_succ⟩
  · refine ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_
    obtain ⟨t, ht⟩ := h n
    exact ht.le_littlestoneDim

/-- For a nonempty class on a nonempty type, a tree of every depth at most the Littlestone
dimension is shattered. In particular, when the dimension is finite, a tree of depth equal to it
is shattered. -/
theorem exists_isShatteredTree_of_le_littlestoneDim [Nonempty X] (hH : H.Nonempty)
    (hd : (d : ℕ∞) ≤ H.littlestoneDim) : ∃ t, H.IsShatteredTree d t := by
  cases d with
  | zero => exact ⟨fun _ ↦ Classical.arbitrary X, isShatteredTree_zero_iff.2 hH⟩
  | succ d =>
    exact natCast_lt_littlestoneDim_iff.1 ((Nat.cast_lt.2 d.lt_succ_self).trans_le hd)

/-- The Littlestone dimension is `0` exactly when no two members of the class differ. -/
theorem littlestoneDim_eq_zero_iff : H.littlestoneDim = 0 ↔ H.Subsingleton := by
  -- The case `n = 0` of `natCast_lt_littlestoneDim_iff`, read through the split.
  have key := natCast_lt_littlestoneDim_iff (H := H) (n := 0)
  simp only [Nat.cast_zero, zero_add, exists_isShatteredTree_succ_iff, pos_iff_ne_zero] at key
  refine not_iff_not.1 (key.trans ?_)
  rw [not_subsingleton_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨_, ht₀⟩ := hx false
    obtain ⟨_, ht₁⟩ := hx true
    obtain ⟨h, hh, hfalse⟩ := isShatteredTree_zero_iff.1 ht₀
    obtain ⟨h', hh', htrue⟩ := isShatteredTree_zero_iff.1 ht₁
    exact ⟨h, hh, h', hh', fun e ↦ by simp [e, htrue] at hfalse⟩
  · rintro ⟨h, hh, h', hh', hne⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
    refine ⟨x, fun b ↦ ⟨fun _ ↦ x, isShatteredTree_zero_iff.2 ?_⟩⟩
    by_cases hb : h x = b
    · exact ⟨h, hh, hb⟩
    · exact ⟨h', hh', by cases b <;> simp_all⟩

/-- If at the instance `x` both parts of the class, the members false at `x` and those true at
`x`, are nonempty, then the smaller of their Littlestone dimensions, plus one, is at most that of
the class. In particular, when that minimum is finite, it is strictly less than the Littlestone
dimension of the class. -/
theorem min_littlestoneDim_add_one_le (x : X) (hH : ∀ b : Bool, {h ∈ H | h x = b}.Nonempty) :
    min {h ∈ H | h x = false}.littlestoneDim {h ∈ H | h x = true}.littlestoneDim + 1 ≤
      H.littlestoneDim := by
  have : Nonempty X := ⟨x⟩
  induction hm : min {h ∈ H | h x = false}.littlestoneDim
      {h ∈ H | h x = true}.littlestoneDim using ENat.recTopCoe with
  | top =>
    rw [top_add]
    exact (min_eq_top.1 hm).1.symm.trans_le (littlestoneDim_mono (sep_subset _ _))
  | coe m =>
    have hle : ∀ b, (m : ℕ∞) ≤ {h ∈ H | h x = b}.littlestoneDim := by
      simp only [Bool.forall_bool, ← le_min_iff, hm, le_rfl]
    obtain ⟨t, ht⟩ := exists_isShatteredTree_succ_iff.2
      ⟨x, fun b ↦ exists_isShatteredTree_of_le_littlestoneDim (hH b) (hle b)⟩
    exact_mod_cast ht.le_littlestoneDim

/-- If the members of `H` with label `b` at the instance `x` form a nonempty class, and the
members with the other label shatter a tree of every depth at which they shatter one, then the
Littlestone dimension of the members with label `b`, plus one, is at most that of `H`. -/
theorem littlestoneDim_sep_add_one_le {x : X} {b : Bool} (hne : {h ∈ H | h x = b}.Nonempty)
    (hle : ∀ d, (∃ t, {h ∈ H | h x = b}.IsShatteredTree d t) →
      ∃ t, {h ∈ H | h x = !b}.IsShatteredTree d t) :
    {h ∈ H | h x = b}.littlestoneDim + 1 ≤ H.littlestoneDim := by
  have hne' : {h ∈ H | h x = !b}.Nonempty := by
    obtain ⟨_, ht⟩ := hle 0 ⟨fun _ ↦ x, isShatteredTree_zero_iff.2 hne⟩
    exact isShatteredTree_zero_iff.1 ht
  have hdim : {h ∈ H | h x = b}.littlestoneDim ≤ {h ∈ H | h x = !b}.littlestoneDim :=
    littlestoneDim_le_iff.2 fun d t ht ↦
      let ⟨_, ht'⟩ := hle d ⟨t, ht⟩
      ht'.le_littlestoneDim
  cases b <;> simp only [Bool.not_false, Bool.not_true] at hne' hdim
  · simpa only [min_eq_left hdim] using
      min_littlestoneDim_add_one_le x (Bool.forall_bool.2 ⟨hne, hne'⟩)
  · simpa only [min_eq_right hdim] using
      min_littlestoneDim_add_one_le x (Bool.forall_bool.2 ⟨hne', hne⟩)

/-- A finite class that shatters a tree of depth `d` has at least `2 ^ d` members. -/
theorem IsShatteredTree.two_pow_le_ncard (hH : H.Finite) (ht : H.IsShatteredTree d t) :
    2 ^ d ≤ H.ncard := by
  induction d generalizing H t with
  | zero => exact (ncard_pos hH).2 (isShatteredTree_zero_iff.1 ht)
  | succ d ih =>
    have hb := fun b ↦ ih (hH.subset (sep_subset _ _)) (isShatteredTree_succ.1 ht b)
    have hdisj : Disjoint {h ∈ H | h (t []) = false} {h ∈ H | h (t []) = true} :=
      disjoint_left.2 fun h h₀ h₁ ↦ by simp_all
    calc 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
      _ ≤ {h ∈ H | h (t []) = false}.ncard + {h ∈ H | h (t []) = true}.ncard :=
        add_le_add (hb false) (hb true)
      _ = ({h ∈ H | h (t []) = false} ∪ {h ∈ H | h (t []) = true}).ncard :=
        (ncard_union_eq hdisj (hH.subset (sep_subset _ _)) (hH.subset (sep_subset _ _))).symm
      _ ≤ H.ncard := ncard_le_ncard (union_subset (sep_subset _ _) (sep_subset _ _)) hH

/-- A finite class has Littlestone dimension at most `⌊log₂ |H|⌋`. -/
theorem littlestoneDim_le_log_ncard (hH : H.Finite) :
    H.littlestoneDim ≤ (Nat.log 2 H.ncard : ℕ∞) :=
  littlestoneDim_le_iff.2 fun _ _ ht ↦
    by exact_mod_cast Nat.le_log_of_pow_le one_lt_two (ht.two_pow_le_ncard hH)

/-- A class containing a strictly increasing family of `2 ^ d` classifiers has Littlestone
dimension at least `d`. The instance at the root separates the lower half of the family from the
upper half, and each half covers the remaining depth. -/
theorem natCast_le_littlestoneDim_of_strictMono (H : Set (X → Bool)) {f : Fin (2 ^ d) → X → Bool}
    (hf : StrictMono f) (hfH : ∀ i, f i ∈ H) : (d : ℕ∞) ≤ H.littlestoneDim := by
  induction d generalizing H with
  | zero => simp
  | succ d ih =>
    -- At some instance `x`, the largest member of the lower half is `false` and the smallest
    -- member of the upper half is `true`.
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    obtain ⟨-, x, hx⟩ := Pi.lt_def.1 (hf (Fin.mk_lt_mk.2 (by omega) :
      (⟨2 ^ d - 1, by omega⟩ : Fin (2 ^ (d + 1))) < ⟨2 ^ d, by omega⟩))
    obtain ⟨hx₀, hx₁⟩ := Bool.lt_iff.1 hx
    have h₀ : (d : ℕ∞) ≤ {h ∈ H | h x = false}.littlestoneDim :=
      ih _ (f := fun i ↦ f ⟨i, by omega⟩) (fun i j hij ↦ hf (Fin.mk_lt_mk.2 hij)) fun i ↦
        ⟨hfH _, Bool.eq_false_of_le_false
          ((hf.monotone (Fin.mk_le_mk.2 (by omega)) x).trans_eq hx₀)⟩
    have h₁ : (d : ℕ∞) ≤ {h ∈ H | h x = true}.littlestoneDim :=
      ih _ (f := fun i ↦ f ⟨2 ^ d + i, by omega⟩)
        (fun i j hij ↦ hf (Fin.mk_lt_mk.2 (Nat.add_lt_add_left hij _))) fun i ↦
        ⟨hfH _, Bool.eq_true_of_true_le
          (hx₁.symm.trans_le (hf.monotone (Fin.mk_le_mk.2 (by omega)) x))⟩
    calc ((d + 1 : ℕ) : ℕ∞) ≤ min {h ∈ H | h x = false}.littlestoneDim
          {h ∈ H | h x = true}.littlestoneDim + 1 := by
          push_cast
          gcongr
          exact le_min h₀ h₁
      _ ≤ H.littlestoneDim := min_littlestoneDim_add_one_le x
          (Bool.forall_bool.2 ⟨⟨_, hfH _, hx₀⟩, ⟨_, hfH _, hx₁⟩⟩)

/-- A finite class whose members form a chain for the pointwise order attains the bound
`Set.littlestoneDim_le_log_ncard`: its Littlestone dimension is `⌊log₂ |H|⌋`. -/
theorem littlestoneDim_eq_log_ncard_of_isChain (hc : IsChain (· ≤ ·) H) (hH : H.Finite) :
    H.littlestoneDim = Nat.log 2 H.ncard := by
  refine le_antisymm (littlestoneDim_le_log_ncard hH) ?_
  rcases Nat.eq_zero_or_pos H.ncard with h0 | hpos
  · simp [h0]
  -- Listing the members of `H` in increasing order gives a strictly increasing family.
  classical
  let := hc.lt_of_le.linearOrder
  have := hH.fintype
  have hcard : (Finset.univ : Finset H).card = H.ncard := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e : Fin (2 ^ Nat.log 2 H.ncard) ↪o H :=
    (Fin.castLEOrderEmb (Nat.pow_log_le_self 2 hpos.ne')).trans (Finset.univ.orderEmbOfFin hcard)
  -- `IsChain.linearOrder` extends the subtype order, so the coercion to `X → Bool` is
  -- strictly monotone.
  exact natCast_le_littlestoneDim_of_strictMono H (f := fun i ↦ (e i : X → Bool))
    ((Subtype.val_strictMono _).comp e.strictMono) fun i ↦ (e i).property

/-- An infinite class whose members form a chain for the pointwise order has Littlestone
dimension `⊤`. -/
theorem littlestoneDim_eq_top_of_isChain (hc : IsChain (· ≤ ·) H) (hH : H.Infinite) :
    H.littlestoneDim = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.2 fun d ↦ ?_
  -- A subclass of `2 ^ d` members is a finite chain, of dimension `d`.
  obtain ⟨s, hsH, hs⟩ := hH.exists_subset_card_eq (2 ^ d)
  have hd := littlestoneDim_eq_log_ncard_of_isChain (hc.mono hsH) s.finite_toSet
  rw [ncard_coe_finset, hs, Nat.log_pow one_lt_two] at hd
  exact hd.symm.le.trans (littlestoneDim_mono hsH)

/-- On a nonempty type, a classifier and its negation form a class of Littlestone dimension `1`:
it shatters the tree of depth `1` at any instance, and a tree of depth `2` would need four
members. -/
theorem littlestoneDim_pair_not [Nonempty X] (h : X → Bool) :
    ({h, fun x ↦ !h x} : Set (X → Bool)).littlestoneDim = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hne : h ≠ fun x ↦ !h x := fun e ↦ by simpa using congrFun e x
  refine le_antisymm ?_ ?_
  · refine (littlestoneDim_le_log_ncard (toFinite _)).trans ?_
    rw [ncard_pair hne]
    exact_mod_cast (Nat.log_pow one_lt_two 1).le
  · rw [Order.one_le_iff_ne_zero, ne_eq, littlestoneDim_eq_zero_iff]
    exact fun hs ↦ hne (hs (mem_insert _ _) (mem_insert_of_mem _ rfl))

/-- On a finite type, `⌊log₂ |H|⌋` for the class `H` of all classifiers is the size of the type:
there are `2 ^ |X|` classifiers. -/
theorem natCast_log_ncard_univ [Finite X] :
    (Nat.log 2 (univ : Set (X → Bool)).ncard : ℕ∞) = ENat.card X := by
  simpa [Nat.card_fun, Nat.log_pow] using ENat.natCast_toNat (ENat.card_lt_top.2 ‹_›).ne

/-- The class of all classifiers on `X` has Littlestone dimension the number of elements of `X`,
`⊤` when `X` is infinite. -/
@[simp]
theorem littlestoneDim_univ : (univ : Set (X → Bool)).littlestoneDim = ENat.card X := by
  refine le_antisymm ?_ (ENat.forall_natCast_le_iff_le.1 fun d hd ↦ ?_)
  · cases finite_or_infinite X
    · exact (littlestoneDim_le_log_ncard (toFinite _)).trans_eq natCast_log_ncard_univ
    · simp [ENat.card_eq_top_of_infinite]
  · cases d with
    | zero => simp
    | succ d =>
      rw [← Cardinal.toENat_mk, Cardinal.natCast_le_toENat] at hd
      obtain ⟨e⟩ : Nonempty (Fin (d + 1) ↪ X) := Cardinal.lift_mk_le'.1 (by simpa using hd)
      -- The node at depth `i` carries `e i`, so the nodes on each path are distinct, and every
      -- path is followed by a classifier that takes the value `y i` at `e i`.
      refine IsShatteredTree.le_littlestoneDim (t := fun l ↦ e (Fin.ofNat (d + 1) l.length))
        (IsShatteredTree.iff_forall.2 fun y ↦
          ⟨Function.extend e y fun _ ↦ false, mem_univ _, fun i ↦ ?_⟩)
      simp [e.injective.extend_apply]

/-- On a finite type, the class of all classifiers attains the bound
`Set.littlestoneDim_le_log_ncard`. -/
theorem littlestoneDim_univ_eq_log_ncard [Finite X] :
    (univ : Set (X → Bool)).littlestoneDim = Nat.log 2 (univ : Set (X → Bool)).ncard :=
  littlestoneDim_univ.trans natCast_log_ncard_univ.symm

/-- If at every instance one of the two labels is given by at most one member of `H`, then `H`
has Littlestone dimension at most `1`. -/
theorem littlestoneDim_le_one_of_forall_exists_subsingleton
    (hH : ∀ x, ∃ b, {h ∈ H | h x = b}.Subsingleton) : H.littlestoneDim ≤ 1 := by
  rw [← not_lt, ← Nat.cast_one, natCast_lt_littlestoneDim_iff]
  rintro ⟨t, ht⟩
  obtain ⟨b, hb⟩ := hH (t [])
  have h1 := (isShatteredTree_succ.1 ht b).le_littlestoneDim
  simp [littlestoneDim_eq_zero_iff.2 hb] at h1

/-- On a type with at least two elements, the indicators of the singletons form a class of
Littlestone dimension `1`. -/
theorem littlestoneDim_range_decide_eq_one [DecidableEq X] [Nontrivial X] :
    (range fun a x : X ↦ decide (x = a)).littlestoneDim = 1 := by
  refine le_antisymm (littlestoneDim_le_one_of_forall_exists_subsingleton fun x ↦ ⟨true, ?_⟩) ?_
  · rintro _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨b, rfl⟩, hb⟩
    simp_all
  · obtain ⟨a, b, hab⟩ := exists_pair_ne X
    rw [Order.one_le_iff_ne_zero, ne_eq, littlestoneDim_eq_zero_iff]
    intro hs
    simpa [hab] using congrFun (hs ⟨a, rfl⟩ ⟨b, rfl⟩) a

/-- On a type with at most one element, the indicators of the singletons form a class of
Littlestone dimension `0`. -/
theorem littlestoneDim_range_decide_eq_zero [DecidableEq X] [Subsingleton X] :
    (range fun a x : X ↦ decide (x = a)).littlestoneDim = 0 :=
  littlestoneDim_eq_zero_iff.2 (subsingleton_range _)

end Set
