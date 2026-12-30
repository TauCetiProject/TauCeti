/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.BorelCode
public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.ModelTheory.SetTheory.Rank

/-!
# Borel codes in transitive models

A Borel set used in random forcing has to be described in the ground and interpreted again
in the extension, where it may contain new reals. We represent a Cantor real by a subset of
the finite ordinals and a description by an element of the range of
`TauCeti.BorelCode.toZFSet`. This encodes the syntax of `TauCeti.BorelCode`, retaining the
whole sequence at a union node, including its order and repetitions.

Recognition and evaluation use recursion on the ranks of material sets. The tags of the two
recursive constructors have rank at least ω. Thus pairing a code with a real still gives
strictly decreasing ranks when passing to a child with the same real. This allows a single
definability argument for all reals in a transitive model of ZF.

The main results are `ZFSet.IsTransitive.definable_mem_range_toZFSet` for recognition,
`ZFSet.IsTransitive.definable_mem_eval` for joint definability of membership, and
`ZFSet.IsTransitive.evalIn_mem` for existence of the interpreted set in the model.
The theorem `mem_evalIn_iff_of_mem` compares interpretations on shared reals.

## References

* D. H. Fremlin, *Measure Theory*, Volume 5, §§562A–C (descriptions by well-founded trees)
  and §551 (reinterpretation of Baire sets).
-/

public section

universe u

open ZFSet FirstOrder Language
open scoped Ordinal

namespace TauCeti.BorelCode

/-! ### Material descriptions -/

/-- A material code for a Borel description over the coordinate cylinders. The empty set
represents the empty description. The remaining nodes are ordered pairs with the tag on
the right and the index, subcode or graph of a sequence on the left. -/
noncomputable def toZFSet : BorelCode ℕ → ZFSet.{u}
  | basic n => pair (n : Ordinal).toZFSet ∅
  | empty => ∅
  | compl c => pair c.toZFSet omega
  | iUnion f => pair (range fun n : ℕ ↦ pair (n : Ordinal).toZFSet (f n).toZFSet) {omega}

/-- The graph on ω of a sequence of material Borel codes. -/
noncomputable def sequenceCode (f : ℕ → BorelCode ℕ) : ZFSet.{u} :=
  range fun n : ℕ ↦ pair (n : Ordinal).toZFSet (f n).toZFSet

theorem sequenceCode_def (f : ℕ → BorelCode ℕ) :
    sequenceCode f = range fun n : ℕ ↦ pair (n : Ordinal).toZFSet (f n).toZFSet.{u} := (rfl)

@[simp]
theorem toZFSet_basic (n : ℕ) :
    (basic n).toZFSet = pair (n : Ordinal).toZFSet (∅ : ZFSet.{u}) := by
  rw [toZFSet]

@[simp]
theorem toZFSet_empty : (empty : BorelCode ℕ).toZFSet = (∅ : ZFSet.{u}) := by
  rw [toZFSet]

@[simp]
theorem toZFSet_compl (c : BorelCode ℕ) :
    c.compl.toZFSet = pair c.toZFSet omega.{u} := by
  rw [toZFSet]

@[simp]
theorem toZFSet_iUnion (f : ℕ → BorelCode ℕ) :
    (iUnion f).toZFSet = pair (sequenceCode f) {omega.{u}} := by
  rw [toZFSet, sequenceCode]

variable {f : ℕ → BorelCode ℕ} {s z M : ZFSet.{u}}

@[simp low]
theorem mem_sequenceCode :
    z ∈ sequenceCode f ↔ ∃ n : ℕ, pair (n : Ordinal).toZFSet (f n).toZFSet = z := by
  rw [sequenceCode, mem_range]

@[simp]
theorem pair_mem_sequenceCode {n : ℕ} :
    pair (n : Ordinal).toZFSet z ∈ sequenceCode f ↔ z = (f n).toZFSet := by
  rw [mem_sequenceCode]
  simp [pair_inj, Ordinal.toZFSet_injective.eq_iff, eq_comm (a := z)]

/-- A material sequence has values in a set exactly when every entry belongs to that set. -/
theorem isFunc_sequenceCode_iff :
    IsFunc omega s (sequenceCode f) ↔ ∀ n, (f n).toZFSet ∈ s := by
  constructor
  · exact fun h n ↦ (pair_mem_prod.1 (h.1 (pair_mem_sequenceCode.2 (rfl : _ = (f n).toZFSet)))).2
  · intro h
    constructor
    · intro w hw
      obtain ⟨n, rfl⟩ := mem_sequenceCode.1 hw
      exact pair_mem_prod.2 ⟨mem_omega_iff.2 ⟨n, rfl⟩, h n⟩
    · intro a ha
      obtain ⟨n, rfl⟩ := mem_omega_iff.1 ha
      exact ⟨_, pair_mem_sequenceCode.2 rfl, fun _ hb ↦ pair_mem_sequenceCode.1 hb⟩

/-- A graph on ω with values among the material codes decodes to a sequence of descriptions. -/
theorem _root_.ZFSet.IsFunc.exists_sequenceCode_eq (h : IsFunc omega s z)
    (hs : ∀ y ∈ s, y ∈ Set.range toZFSet) :
    ∃ f : ℕ → BorelCode ℕ, sequenceCode f = z := by
  have hex (n : ℕ) : ∃ c : BorelCode ℕ, pair (n : Ordinal).toZFSet c.toZFSet ∈ z := by
    obtain ⟨y, hy, hpair⟩ := h.exists_mem (mem_omega_iff.2 ⟨n, rfl⟩)
    obtain ⟨c, rfl⟩ := hs y hy
    exact ⟨c, hpair⟩
  choose f hf using hex
  refine ⟨f, ?_⟩
  ext w
  rw [mem_sequenceCode]
  constructor
  · rintro ⟨n, rfl⟩
    exact hf n
  · intro hw
    obtain ⟨a, ha, b, -, rfl⟩ := mem_prod.1 (h.1 hw)
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 ha
    exact ⟨n, congrArg _ (h.eq_of_pair_mem (hf n) hw)⟩

/-- Material coding distinguishes different descriptions even if their evaluations coincide. -/
theorem toZFSet_injective : Function.Injective toZFSet.{u} := by
  intro c d
  induction c generalizing d <;> cases d <;>
    simp only [toZFSet_basic, toZFSet_empty, toZFSet_compl, toZFSet_iUnion, pair_inj,
      pair_ne_empty, Ne.symm (pair_ne_empty _ _), omega_ne_empty, omega_ne_empty.symm,
      ne_singleton_self, (ne_singleton_self _).symm, singleton_ne_empty,
      (singleton_ne_empty _).symm,
      Ordinal.toZFSet_injective.eq_iff, Nat.cast_inj, and_false, and_true,
      false_implies, implies_true]
  · exact fun h ↦ congrArg basic h
  · rename_i c ih d
    exact fun h ↦ congrArg compl (ih h)
  · rename_i f ih g
    intro h
    refine congrArg iUnion (funext fun n ↦ ih n ?_)
    exact pair_mem_sequenceCode.1 (h ▸ (pair_mem_sequenceCode.2 (rfl : _ = (f n).toZFSet)))

@[simp]
theorem toZFSet_inj {c d : BorelCode ℕ} :
    c.toZFSet.{u} = d.toZFSet ↔ c = d :=
  toZFSet_injective.eq_iff

@[simp]
theorem sequenceCode_inj {g : ℕ → BorelCode ℕ} :
    sequenceCode.{u} f = sequenceCode g ↔ f = g := by
  refine ⟨fun h ↦ iUnion.inj (toZFSet_injective.{u} ?_), congrArg _⟩
  rw [toZFSet_iUnion, toZFSet_iUnion, h]

/-- The rank in the material universe decreases at a complement node. -/
theorem rank_toZFSet_lt_compl (c : BorelCode ℕ) :
    rank c.toZFSet.{u} < rank c.compl.toZFSet := by
  rw [toZFSet_compl]
  exact rank_lt_rank_pair_left _ _

/-- Each entry of a coded sequence has smaller rank than its union node. -/
theorem rank_toZFSet_lt_iUnion (f : ℕ → BorelCode ℕ) (n : ℕ) :
    rank (f n).toZFSet.{u} < rank (iUnion f).toZFSet := by
  rw [toZFSet_iUnion]
  exact (rank_lt_rank_pair_right (n : Ordinal).toZFSet _).trans <|
    (rank_lt_of_mem (pair_mem_sequenceCode.2 rfl)).trans (rank_lt_rank_pair_left _ _)

/-! ### Recognition in a ground -/

section Recognition

variable (hM : M.IsTransitive)
include hM

/-- A transitive set containing the graph of a sequence contains each entry. -/
theorem _root_.ZFSet.IsTransitive.toZFSet_mem_of_sequenceCode_mem
    (hf : sequenceCode f ∈ M) (n : ℕ) :
    (f n).toZFSet ∈ M :=
  hM.mem_of_pair_mem_right (hM.mem_trans (pair_mem_sequenceCode.2 rfl) hf)

variable [M ⊨ Theory.zf]

/-- Each coordinate cylinder has its basic code in the ground. -/
theorem _root_.ZFSet.IsTransitive.toZFSet_basic_mem (n : ℕ) : (basic n).toZFSet ∈ M := by
  rw [toZFSet_basic]
  exact hM.pair_mem (hM.mem_trans (mem_omega_iff.2 ⟨n, rfl⟩) hM.omega_mem) hM.empty_mem

/-- Ground codes are closed under complements, in both directions. -/
theorem _root_.ZFSet.IsTransitive.toZFSet_compl_mem_iff {c : BorelCode ℕ} :
    c.compl.toZFSet ∈ M ↔ c.toZFSet ∈ M := by
  rw [toZFSet_compl]
  exact ⟨hM.mem_of_pair_mem_left, fun h ↦ hM.pair_mem h hM.omega_mem⟩

/-- The union code belongs to the ground exactly when the whole sequence is coded there.
Having all the individual codes in the ground would not suffice. -/
theorem _root_.ZFSet.IsTransitive.toZFSet_iUnion_mem_iff :
    (iUnion f).toZFSet ∈ M ↔ sequenceCode f ∈ M := by
  rw [toZFSet_iUnion]
  exact ⟨hM.mem_of_pair_mem_left, fun h ↦ hM.pair_mem h (hM.singleton_mem hM.omega_mem)⟩

/-- The code for the whole space belongs to every transitive model of ZF. -/
theorem _root_.ZFSet.IsTransitive.toZFSet_univ_mem : (univ : BorelCode ℕ).toZFSet ∈ M := by
  rw [univ_def, hM.toZFSet_compl_mem_iff, toZFSet_empty]
  exact hM.empty_mem

/-- The ground contains the code of a binary union of ground codes. -/
theorem _root_.ZFSet.IsTransitive.toZFSet_union_mem {c d : BorelCode ℕ}
    (hc : c.toZFSet ∈ M) (hd : d.toZFSet ∈ M) :
    (c.union d).toZFSet ∈ M := by
  rw [union_def, hM.toZFSet_iUnion_mem_iff]
  -- The sequence has the value c at zero and the constant value d on the remaining indices.
  have ht : omega.sep (· ∉ ({∅} : ZFSet.{u})) ∈ M :=
    hM.sep_mem_of_definable (definable_mem_const (hM.singleton_mem hM.empty_mem) 0).compl
      hM.omega_mem
  convert hM.insert_mem (hM.pair_mem hM.empty_mem hc) (hM.range_pair_const_mem hd ht) using 1
  ext z
  rw [mem_sequenceCode, mem_insert_iff, mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · refine .inr ⟨⟨(n : Ordinal).toZFSet, mem_sep.2 ⟨mem_omega_iff.2 ⟨n, rfl⟩, ?_⟩⟩, ?_⟩
      · rw [notMem_singleton, ← Ordinal.toZFSet_zero, ne_eq, Ordinal.toZFSet_injective.eq_iff]
        simpa using hn
      · simp [hn]
  · rintro (rfl | ⟨a, rfl⟩)
    · exact ⟨0, by simp⟩
    · obtain ⟨ha, hne⟩ := mem_sep.1 a.prop
      obtain ⟨n, hn⟩ := mem_omega_iff.1 ha
      have hn' : n ≠ 0 := by
        rintro rfl
        exact hne (mem_singleton.2 (by simp [← hn]))
      exact ⟨n, by simp [hn', hn]⟩

/-- The ground contains the code of a binary intersection of ground codes. -/
theorem _root_.ZFSet.IsTransitive.toZFSet_inter_mem {c d : BorelCode ℕ}
    (hc : c.toZFSet ∈ M) (hd : d.toZFSet ∈ M) :
    (c.inter d).toZFSet ∈ M := by
  rw [inter_def, hM.toZFSet_compl_mem_iff]
  exact hM.toZFSet_union_mem (hM.toZFSet_compl_mem_iff.2 hc) (hM.toZFSet_compl_mem_iff.2 hd)

/-- A ground-coded sequence remains ground-coded when each entry is complemented, and
the original graph can be recovered by removing the complement tags. -/
theorem _root_.ZFSet.IsTransitive.sequenceCode_compl_mem_iff :
    sequenceCode (fun n ↦ (f n).compl) ∈ M ↔ sequenceCode f ∈ M := by
  -- In either direction, separate the new graph from a product using the tag relation.
  have transport {a b : ℕ → BorelCode ℕ} (ha : sequenceCode a ∈ M)
      {S : ZFSet.{u}} (hS : S ∈ M) (hb : ∀ n, (b n).toZFSet ∈ S)
      (R : ZFSet.{u} → ZFSet.{u} → Prop)
      (hd : ∀ {α : Type} (i j : α), (Set.univ : Set M).Definable Language.set
        {v : α → M | R (v i) (v j)})
      (hr : ∀ n y, R (a n).toZFSet y ↔ y = (b n).toZFSet) : sequenceCode b ∈ M := by
    convert hM.sep_mem_of_definable (p := fun w ↦ ∃ i x y : M,
      w = pair (i : ZFSet.{u}) y ∧ pair (i : ZFSet.{u}) x ∈ sequenceCode a ∧ R x y)
      (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
        (hM.definable_eq_pair _ _ _ _).inter <|
          (hM.definable_pair_mem_const ha _ _).inter (hd _ _))
      (hM.prod_mem hM.omega_mem hS) using 1
    ext w
    rw [mem_sequenceCode, mem_sep]
    constructor
    · rintro ⟨n, rfl⟩
      have hn := mem_omega_iff.{u}.2 ⟨n, rfl⟩
      exact ⟨pair_mem_prod.2 ⟨hn, hb n⟩, ⟨_, hM.mem_trans hn hM.omega_mem⟩,
        ⟨_, hM.toZFSet_mem_of_sequenceCode_mem ha n⟩, ⟨_, hM.mem_trans (hb n) hS⟩,
        rfl, pair_mem_sequenceCode.2 rfl, (hr n _).2 rfl⟩
    · rintro ⟨-, i, x, y, rfl, hx, hy⟩
      obtain ⟨n, hn⟩ := mem_sequenceCode.1 hx
      obtain ⟨hi, he⟩ := pair_inj.1 hn
      exact ⟨n, pair_inj.2 ⟨hi, ((hr n _).1 (he.symm ▸ hy)).symm⟩⟩
  constructor
  · intro hf
    refine transport hf (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem hf))))
      (fun n ↦ ?_) (fun x y ↦ x = pair y omega) ?_ (by simp [pair_inj, eq_comm])
    · apply mem_sUnion_sUnion_of_pair_mem_left (y := omega)
      rw [← toZFSet_compl]
      exact mem_sUnion_sUnion_of_pair_mem_right (pair_mem_sequenceCode.2 rfl)
    · intro α i j
      simpa using (hM.definable_eq_pair_const hM.omega_mem).preimage_comp ![j, i]
  · intro hf
    refine transport hf (hM.range_pair_const_mem hM.omega_mem (hM.sUnion_mem (hM.sUnion_mem hf)))
      (fun n ↦ ?_) (fun x y ↦ y = pair x omega) ?_ (by simp)
    · exact mem_range.2 ⟨⟨_, mem_sUnion_sUnion_of_pair_mem_right (pair_mem_sequenceCode.2
        (rfl : _ = (f n).toZFSet))⟩, (toZFSet_compl _).symm⟩
    · intro α i j
      simpa using (hM.definable_eq_pair_const hM.omega_mem).preimage_comp ![i, j]

/-- The intersection code belongs to the ground exactly when the whole sequence is coded there. -/
theorem _root_.ZFSet.IsTransitive.toZFSet_iInter_mem_iff :
    (iInter f).toZFSet ∈ M ↔ sequenceCode f ∈ M := by
  rw [iInter_def, hM.toZFSet_compl_mem_iff, hM.toZFSet_iUnion_mem_iff,
    hM.sequenceCode_compl_mem_iff]

private theorem mem_range_iff (hz : z ∈ M) :
    z ∈ Set.range toZFSet ↔ z = ∅ ∨ ∃ y : M,
      (z = pair (y : ZFSet.{u}) ∅ ∧ (y : ZFSet.{u}) ∈ omega) ∨
      (z = pair (y : ZFSet.{u}) omega ∧
        (y : ZFSet.{u}) ∈ (M ∩ V_ (rank z)).sep (· ∈ Set.range toZFSet)) ∨
      (z = pair (y : ZFSet.{u}) {omega} ∧
        IsFunc omega ((M ∩ V_ (rank z)).sep (· ∈ Set.range toZFSet)) y) := by
  constructor
  · rintro ⟨c, rfl⟩
    cases c with
    | empty => exact .inl toZFSet_empty
    | basic n =>
      rw [toZFSet_basic] at hz ⊢
      exact .inr ⟨⟨_, hM.mem_of_pair_mem_left hz⟩, .inl ⟨rfl, mem_omega_iff.2 ⟨n, rfl⟩⟩⟩
    | compl c =>
      have hc := hM.toZFSet_compl_mem_iff.1 hz
      exact .inr ⟨⟨_, hc⟩, .inr (.inl ⟨toZFSet_compl c, mem_sep.2
        ⟨mem_inter.2 ⟨hc, mem_vonNeumann.2 (rank_toZFSet_lt_compl c)⟩, c, rfl⟩⟩)⟩
    | iUnion f =>
      have hf := hM.toZFSet_iUnion_mem_iff.1 hz
      refine .inr ⟨⟨_, hf⟩, .inr (.inr ⟨toZFSet_iUnion f, isFunc_sequenceCode_iff.2 fun n ↦ ?_⟩)⟩
      exact mem_sep.2 ⟨mem_inter.2 ⟨hM.toZFSet_mem_of_sequenceCode_mem hf n,
        mem_vonNeumann.2 (rank_toZFSet_lt_iUnion f n)⟩, f n, rfl⟩
  · rintro (rfl | ⟨y, ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩⟩)
    · exact ⟨empty, toZFSet_empty⟩
    · obtain ⟨n, hn⟩ := mem_omega_iff.1 hy
      exact ⟨basic n, by rw [toZFSet_basic, hn]⟩
    · obtain ⟨c, hc⟩ := (mem_sep.1 hy).2
      exact ⟨compl c, by rw [toZFSet_compl, hc]⟩
    · obtain ⟨f, hf⟩ := hy.exists_sequenceCode_eq fun _ h ↦ (mem_sep.1 h).2
      exact ⟨iUnion f, by rw [toZFSet_iUnion, hf]⟩

-- Recognition and evaluation read the same three tags, with different tests on the payload.
private theorem definable_node {α : Type*} (i j : α) {P Q R : (α → M) → Prop}
    (hP : (Set.univ : Set M).Definable Language.set {v | P v})
    (hQ : (Set.univ : Set M).Definable Language.set {v | Q v})
    (hR : (Set.univ : Set M).Definable Language.set {v | R v}) :
    (Set.univ : Set M).Definable Language.set {v : α → M |
      ((v i : ZFSet.{u}) = pair (v j) ∅ ∧ P v) ∨
      ((v i : ZFSet.{u}) = pair (v j) omega ∧ Q v) ∨
      ((v i : ZFSet.{u}) = pair (v j) {omega} ∧ R v)} := by
  have tag {t : ZFSet.{u}} (ht : t ∈ M) : (Set.univ : Set M).Definable Language.set
      {v : α → M | (v i : ZFSet.{u}) = pair (v j) t} := by
    simpa using (hM.definable_eq_pair_const ht).preimage_comp ![j, i]
  exact ((tag hM.empty_mem).inter hP).union <| ((tag hM.omega_mem).inter hQ).union
    ((tag (hM.singleton_mem hM.omega_mem)).inter hR)

/-- **Recognition of material Borel codes.** A transitive model of ZF can define exactly
the elements of its universe that encode well-founded descriptions. -/
theorem _root_.ZFSet.IsTransitive.definable_mem_range_toZFSet {α : Type*} (i : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M |
      (v i : ZFSet.{u}) ∈ Set.range toZFSet} := by
  suffices h : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M |
      (v 0 : ZFSet.{u}) ∈ Set.range toZFSet} by
    simpa using h.preimage_comp ![i]
  have hseq {β : Type} (j k : β) :
      (Set.univ : Set M).Definable Language.set {v : β → M |
        IsFunc omega (v j : ZFSet.{u}) (v k)} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (v : β → M) (x : M) ↦
      IsFunc x (v j) (v k)) (hM.definable_isFunc _ _ _ _) (Set.mem_univ ⟨_, hM.omega_mem⟩)
  have he : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      (v 0 : ZFSet.{u}) = ∅} := by
    simpa only [Subtype.ext_iff] using
      (Set.DefinableFun.proj Language.set (α := Fin 2) (i := 0)).ofPred_eq_const
        (Set.mem_univ (⟨_, hM.empty_mem⟩ : M))
  refine hM.definable_of_rank_recursion (R := fun z S ↦ z = ∅ ∨ ∃ y : M,
    (z = pair (y : ZFSet.{u}) ∅ ∧ (y : ZFSet.{u}) ∈ omega) ∨
    (z = pair (y : ZFSet.{u}) omega ∧ (y : ZFSet.{u}) ∈ S) ∨
    (z = pair (y : ZFSet.{u}) {omega} ∧ IsFunc omega S y)) (fun _ ↦ mem_range_iff hM) ?_
  exact he.union <| Set.Definable.ofPred_exists (L := Language.set) <|
    definable_node hM _ _ (definable_mem_const hM.omega_mem _) (definable_mem _ _ _) (hseq _ _)

end Recognition

/-! ### Evaluation by recursion on pairs of codes and reals -/

private def evalPair (p : ZFSet.{u}) : Prop :=
  ∃ (c : BorelCode ℕ) (x : ZFSet.{u}), p = pair c.toZFSet x ∧ x ⊆ omega ∧
    x ∈ c.eval (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r})

private theorem evalPair_iff {z x : ZFSet.{u}} :
    evalPair (pair z x) ↔ x ⊆ omega ∧ ∃ c : BorelCode ℕ, c.toZFSet = z ∧
      x ∈ c.eval (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r}) := by
  constructor
  · rintro ⟨c, y, he, hy, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    exact ⟨hy, c, rfl, h⟩
  · rintro ⟨hx, c, rfl, h⟩
    exact ⟨c, x, rfl, hx, h⟩

private def evalStep (M z x S : ZFSet.{u}) : Prop :=
  ∃ y : M, (z = pair (y : ZFSet.{u}) ∅ ∧ (y : ZFSet.{u}) ∈ x) ∨
    (z = pair (y : ZFSet.{u}) omega ∧ pair (y : ZFSet.{u}) x ∉ S) ∨
    (z = pair (y : ZFSet.{u}) {omega} ∧ ∃ i t : M,
      pair (i : ZFSet.{u}) t ∈ (y : ZFSet.{u}) ∧ pair (t : ZFSet.{u}) x ∈ S)

variable {x : ZFSet.{u}} {c : BorelCode ℕ}

private theorem pair_mem_evalSlice (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (hxM : x ∈ M) (hx : x ⊆ omega) (hc : c.toZFSet ∈ M)
    (hc' : rank c.toZFSet < rank z) (hz : rank omega < rank z) :
    pair c.toZFSet x ∈ (M ∩ V_ (rank (pair z x))).sep evalPair ↔
      x ∈ c.eval (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r}) := by
  have hr : rank (pair c.toZFSet x) < rank (pair z x) := by
    rw [rank_pair_eq_succ_succ_max, rank_pair_eq_succ_succ_max, Order.succ_lt_succ_iff,
      Order.succ_lt_succ_iff, max_eq_left ((rank_mono hx).trans hz.le)]
    exact max_lt hc' ((rank_mono hx).trans_lt hz)
  rw [mem_sep, mem_inter, mem_vonNeumann, evalPair_iff]
  simp only [hM.pair_mem hc hxM, hr, hx, true_and, toZFSet_inj, exists_eq_left]

section Definability

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

private theorem evalStep_iff (hc : c.toZFSet ∈ M) (hxM : x ∈ M) (hx : x ⊆ omega) :
    evalStep M c.toZFSet x ((M ∩ V_ (rank (pair c.toZFSet x))).sep evalPair) ↔
      x ∈ c.eval (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r}) := by
  cases c with
  | empty =>
    simp [evalStep, Ne.symm (pair_ne_empty _ _)]
  | basic n =>
    rw [toZFSet_basic] at hc ⊢
    simp only [evalStep, pair_inj, omega_ne_empty.symm, (singleton_ne_empty _).symm,
      and_true, and_false, false_and, or_false, eval_basic, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, he, hy⟩ ↦ he.symm ▸ hy, fun h ↦ ⟨⟨_, hM.mem_of_pair_mem_left hc⟩, rfl, h⟩⟩
  | compl c =>
    have hc' := hM.toZFSet_compl_mem_iff.1 hc
    have h := pair_mem_evalSlice hM hxM hx hc' (rank_toZFSet_lt_compl c)
      (by rw [toZFSet_compl]; exact rank_lt_rank_pair_right _ _)
    rw [toZFSet_compl] at h ⊢
    simp only [evalStep, pair_inj, omega_ne_empty, ne_singleton_self, and_true, and_false,
      false_and, false_or, or_false, eval_compl, Set.mem_compl_iff]
    rw [← h]
    exact ⟨fun ⟨y, he, hy⟩ ↦ by rwa [← he] at hy, fun hy ↦ ⟨⟨_, hc'⟩, rfl, hy⟩⟩
  | iUnion f =>
    have hf := hM.toZFSet_iUnion_mem_iff.1 hc
    have h (n : ℕ) := pair_mem_evalSlice hM hxM hx (hM.toZFSet_mem_of_sequenceCode_mem hf n)
      (rank_toZFSet_lt_iUnion f n) (by
        rw [toZFSet_iUnion]
        exact (rank_lt_of_mem (mem_singleton.2 rfl)).trans (rank_lt_rank_pair_right _ _))
    rw [toZFSet_iUnion]
    simp only [evalStep, pair_inj, singleton_ne_empty, (ne_singleton_self _).symm, and_true,
      and_false, false_and, false_or, eval_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, i, t, hit, ht⟩
      rw [← hy] at hit
      obtain ⟨n, hn⟩ := mem_sequenceCode.1 hit
      rw [← (pair_inj.1 hn).2] at ht
      exact ⟨n, (h n).1 (by rwa [toZFSet_iUnion])⟩
    · rintro ⟨n, hn⟩
      have ht := (h n).2 hn
      rw [toZFSet_iUnion] at ht
      exact ⟨⟨_, hf⟩, rfl, ⟨_, hM.mem_trans (mem_omega_iff.2 ⟨n, rfl⟩) hM.omega_mem⟩,
        ⟨_, hM.toZFSet_mem_of_sequenceCode_mem hf n⟩, pair_mem_sequenceCode.2 rfl, ht⟩

private theorem definable_evalStep {α : Type*} (i j k : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M | evalStep M (v i) (v j) (v k)} := by
  unfold evalStep
  exact Set.Definable.ofPred_exists (L := Language.set) <|
    definable_node hM _ _ (definable_mem _ _ _) (hM.definable_pair_mem _ _ _ _).compl <|
    Set.Definable.ofPred_exists (L := Language.set) <|
    Set.Definable.ofPred_exists (L := Language.set) <|
    (hM.definable_pair_mem _ _ _ _).inter (hM.definable_pair_mem _ _ _ _)

private theorem definable_evalPair :
    (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | evalPair (v 0)} := by
  have hreal {α : Type} (i : α) : (Set.univ : Set M).Definable Language.set
      {v : α → M | (v i : ZFSet.{u}) ⊆ omega} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (v : α → M) (o : M) ↦
      (v i : ZFSet.{u}) ⊆ (o : ZFSet.{u})) (hM.definable_subset _ _ _)
      (Set.mem_univ ⟨_, hM.omega_mem⟩)
  refine hM.definable_of_rank_recursion (R := fun p S ↦ ∃ z x : M,
    p = pair (z : ZFSet.{u}) x ∧ (z : ZFSet.{u}) ∈ Set.range toZFSet ∧
    (x : ZFSet.{u}) ⊆ omega ∧ evalStep M z x S) ?_ ?_
  · intro p hp
    constructor
    · rintro ⟨c, x, rfl, hx, h⟩
      have hc := hM.mem_of_pair_mem_left hp
      have hxM := hM.mem_of_pair_mem_right hp
      exact ⟨⟨_, hc⟩, ⟨_, hxM⟩, rfl, ⟨c, rfl⟩, hx, (evalStep_iff hM hc hxM hx).2 h⟩
    · rintro ⟨z, x, rfl, ⟨c, hc⟩, hx, h⟩
      rw [← hc] at h ⊢
      exact ⟨c, x, rfl, hx, (evalStep_iff hM (hc.symm ▸ z.prop) x.prop hx).1 h⟩
  · exact Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      (hM.definable_eq_pair _ _ _ _).inter <| (hM.definable_mem_range_toZFSet _).inter <|
      (hreal _).inter (definable_evalStep hM _ _ _)

/-- **Joint definability of Borel membership.** Over a transitive ZF model the relation
between a material description and a real is definable, with the same interpretation as
external evaluation on subsets of ω. Noncodes and nonreals are excluded. -/
theorem _root_.ZFSet.IsTransitive.definable_mem_eval {α : Type*} (i j : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M |
      (v j : ZFSet.{u}) ⊆ omega ∧ ∃ c : BorelCode ℕ, c.toZFSet = (v i : ZFSet.{u}) ∧
        (v j : ZFSet.{u}) ∈ c.eval (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r})} := by
  have h : (Set.univ : Set M).Definable Language.set {v : α ⊕ Unit → M |
      evalPair (v (Sum.inr ()))} := by
    simpa using (definable_evalPair hM).preimage_comp ![Sum.inr ()]
  convert Set.Definable.ofPred_exists (L := Language.set) (p := fun (v : α → M) (p : M) ↦
    (p : ZFSet.{u}) = pair (v i : ZFSet.{u}) (v j) ∧ evalPair p)
    ((hM.definable_eq_pair _ _ _ _).inter h) using 1
  ext v
  simp only [Set.mem_ofPred_eq, ← evalPair_iff]
  exact ⟨fun hp ↦ ⟨⟨_, hM.pair_mem (v i).prop (v j).prop⟩, rfl, hp⟩,
    fun ⟨_, he, hp⟩ ↦ he ▸ hp⟩

end Definability

/-! ### Reinterpretation -/

/-- The set of reals in `M` satisfying `c`, with a real represented by the set of coordinates
on which it is true. This can grow when `M` grows. -/
noncomputable def evalIn (c : BorelCode ℕ) (M : ZFSet.{u}) : ZFSet.{u} :=
  (M ∩ powerset omega).sep (fun x ↦ x ∈ c.eval
    (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r}))

theorem evalIn_def (c : BorelCode ℕ) (M : ZFSet.{u}) :
    c.evalIn M = (M ∩ powerset omega).sep (fun x ↦ x ∈ c.eval
      (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r})) := (rfl)

@[simp]
theorem mem_evalIn :
    x ∈ c.evalIn M ↔ x ∈ M ∧ x ⊆ omega ∧
      x ∈ c.eval (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r}) := by
  simp only [evalIn, mem_sep, mem_inter, mem_powerset, and_assoc]

/-- **Ground interpretation.** The set of ground reals satisfying a ground code belongs to
the ground. No external countability assumption on the ground is needed. -/
theorem _root_.ZFSet.IsTransitive.evalIn_mem
    (hM : M.IsTransitive) [M ⊨ Theory.zf] (hc : c.toZFSet ∈ M) : c.evalIn M ∈ M := by
  have hd := Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → M) (z : M) ↦
    (v 0 : ZFSet.{u}) ⊆ omega ∧ ∃ d : BorelCode ℕ, d.toZFSet = (z : ZFSet.{u}) ∧
      (v 0 : ZFSet.{u}) ∈ d.eval (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r}))
    (hM.definable_mem_eval _ _) (Set.mem_univ ⟨_, hc⟩)
  convert hM.sep_mem_of_definable (p := fun x ↦ x ⊆ omega ∧ ∃ d : BorelCode ℕ,
    d.toZFSet = c.toZFSet ∧ x ∈ d.eval (fun n : ℕ ↦ {r : ZFSet.{u} | (n : Ordinal).toZFSet ∈ r}))
    hd (hM.inter_powerset_mem hM.omega_mem) using 1
  ext x
  simp [mem_evalIn, and_assoc]

/-- **Absoluteness on common reals.** Interpreting the same code in two sets gives the same
answer at every real belonging to both. The comparison itself requires no model axioms. -/
theorem mem_evalIn_iff_of_mem {N : ZFSet.{u}} (hxM : x ∈ M) (hxN : x ∈ N) :
    x ∈ c.evalIn M ↔ x ∈ c.evalIn N := by
  simp only [mem_evalIn, hxM, hxN]

/-- The interpretation agrees with Cantor-space evaluation at the binary sequence represented
by a subset of ω. -/
theorem mem_evalIn_iff_mem_eval (hxM : x ∈ M) (hx : x ⊆ omega)
    {r : ℕ → Bool} (hr : ∀ n : ℕ, (n : Ordinal).toZFSet ∈ x ↔ r n = true) :
    x ∈ c.evalIn M ↔ r ∈ c.eval (fun n ↦ {a : ℕ → Bool | a n = true}) := by
  classical
  let bits (y : ZFSet.{u}) (n : ℕ) := decide ((n : Ordinal).toZFSet ∈ y)
  have hb : bits x = r := by
    funext n
    simp [bits, hr]
  rw [mem_evalIn, and_iff_right hxM, and_iff_right hx, ← hb, ← Set.mem_preimage,
    ← eval_preimage]
  simp [Set.preimage, bits]

@[simp]
theorem evalIn_empty (M : ZFSet.{u}) : (empty : BorelCode ℕ).evalIn M = ∅ := by
  ext x
  simp [mem_evalIn]

@[simp]
theorem evalIn_basic (n : ℕ) (M : ZFSet.{u}) :
    (basic n).evalIn M = (M ∩ powerset omega).sep (fun x ↦ (n : Ordinal).toZFSet ∈ x) := by
  ext x
  simp [mem_evalIn, and_assoc]

/-- Complementation is relative to the reals of the interpreting set. -/
@[simp]
theorem evalIn_compl (c : BorelCode ℕ) (M : ZFSet.{u}) :
    c.compl.evalIn M = (M ∩ powerset omega) \ c.evalIn M := by
  ext x
  simp only [mem_sdiff, mem_inter, mem_powerset, mem_evalIn, eval_compl, Set.mem_compl_iff]
  tauto

/-- Interpreting a union code takes the union of the interpretations of its entries. -/
@[simp]
theorem evalIn_iUnion (f : ℕ → BorelCode ℕ) (M : ZFSet.{u}) :
    (iUnion f).evalIn M = ⋃ n, (f n).evalIn M := by
  ext x
  simp only [mem_evalIn, eval_iUnion, Set.mem_iUnion, mem_iUnion, exists_and_left]

@[simp]
theorem evalIn_univ (M : ZFSet.{u}) :
    (univ : BorelCode ℕ).evalIn M = M ∩ powerset omega := by
  ext x
  simp

/-- The interpretation of a countable intersection is the intersection of the range of
the sequence of interpretations. -/
@[simp]
theorem evalIn_iInter (f : ℕ → BorelCode ℕ) (M : ZFSet.{u}) :
    (iInter f).evalIn M = ⋂₀ (range fun n ↦ (f n).evalIn M) := by
  ext x
  rw [mem_sInter (nonempty_of_mem (mem_range.2 ⟨0, rfl⟩))]
  simp [mem_range, forall_and]

@[simp]
theorem evalIn_union (c d : BorelCode ℕ) (M : ZFSet.{u}) :
    (c.union d).evalIn M = c.evalIn M ∪ d.evalIn M := by
  ext x
  simp [and_or_left]

@[simp]
theorem evalIn_inter (c d : BorelCode ℕ) (M : ZFSet.{u}) :
    (c.inter d).evalIn M = c.evalIn M ∩ d.evalIn M := by
  ext x
  simp
  tauto

end TauCeti.BorelCode
