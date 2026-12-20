/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Rank
public import TauCeti.SetTheory.Forcing.CodedPreorder.Definable
public import TauCeti.SetTheory.Forcing.CodedPreorder.Name
public import TauCeti.SetTheory.Forcing.CodedPreorder.RegularCompletion
public import TauCeti.SetTheory.Forcing.PName.Atomic

/-!
# Atomic forcing is definable over the ground

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF. The atomic
forcing relations of poset names, forced equality `TauCeti.Forcing.PName.ForcesEq` and forced
membership `TauCeti.Forcing.PName.ForcesMem`, are defined by well-founded recursion on pairs of
names, outside `M`. This file shows that, between the names decoded from elements of `M`, they
are definable over `M`: the relation between elements `p`, `x` and `y` of `M` saying that `p` is a
condition forcing the names coded by `x` and `y` equal is definable over `M`
(`TauCeti.Forcing.CodedPreorder.definable_forcesEq`), and so is the corresponding relation for
membership (`TauCeti.Forcing.CodedPreorder.definable_forcesMem`). Hence, for two ground names, the
sets of conditions forcing them equal, or forcing the first to belong to the second, are coded in
the ground (`TauCeti.Forcing.CodedPreorder.isCoded_setOf_forcesEq`,
`TauCeti.Forcing.CodedPreorder.isCoded_setOf_forcesMem`). This is the atomic case of the
definability of forcing over the ground. It is what lets genericity over the ground, which only
tests the dense sets coded in the ground, act on forcing: for instance the conditions deciding
an atomic statement about ground names form a coded dense set.

The proof has three steps.

* **Atomic forcing on codes.** The children of the name coded by `x` are the names coded by the
  first entries of the pairs `⟨σ, a⟩ ∈ x` with `a` a condition, carrying `a`. So the recursion
  clauses of forced equality and membership are statements about the codes
  (`TauCeti.Forcing.CodedPreorder.forcesEq_decodeName_iff`,
  `TauCeti.Forcing.CodedPreorder.forcesMem_decodeName_iff`), which over a transitive `M` quantify
  over elements of `M` only.
* **The recursion in the ground.** Forced equality is a recursion on pairs of names, while the
  internal recursion theorem `ZFSet.IsTransitive.apply_mem_of_recursion` is an `∈`-recursion on a
  single set. The two are matched through ranks. For an element `z` of `M`, consider the set of
  triples `⟨p, ⟨σ, τ⟩⟩` of a condition `p` and two elements `σ` and `τ` of `M` of rank smaller
  than that of `z` such that `p` forces the names coded by `σ` and `τ` equal. The entries of the
  pairs of `σ` and `τ` have smaller rank still, hence rank smaller than that of some single
  element of `z` (`ZFSet.exists_mem_rank_lt_and_rank_lt`), so this set is computed by the
  recursion clause from the corresponding sets for the elements of `z`. The step of this recursion
  is definable over `M`, and `M` is closed under it, since `M` contains its rank slices `M ∩ V_α`
  (`ZFSet.IsTransitive.inter_vonNeumann_rank_mem`) and their products
  (`ZFSet.IsTransitive.prod_mem`). So `M` contains the set for each `z ∈ M`, and the graph of the
  map sending `z` to its set is definable over `M`. Given `x` and `y` in `M`, the condition `p`
  forces the names coded by `x` and `y` equal exactly when `⟨p, ⟨x, y⟩⟩` belongs to the set for
  `z = ⟨x, y⟩`, an element of `M` of larger rank than `x` and `y`.
* **Forced membership** is definable from forced equality by its density clause.

The computation on codes also describes atomic forcing about the canonical names of ground sets,
built from a condition `o` (`TauCeti.Forcing.checkCode`). A condition forces a name into the
canonical name of `x` exactly when, densely below it, conditions below `o` force the name equal to
the canonical name of an element of `x`. A condition compatible with `o` forces the canonical
names of `x` and `y` equal only when `x = y`. These are the counterparts, for a preorder without a
weakest condition, of `TauCeti.Forcing.PName.forcesMem_toPName_iff` and
`TauCeti.Forcing.PName.forcesEq_toPName_toPName_iff`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.forcesEq_decodeName_iff`,
  `TauCeti.Forcing.CodedPreorder.forcesMem_decodeName_iff`: atomic forcing computed on codes.
* `TauCeti.Forcing.CodedPreorder.forcesMem_decodeName_checkCode_iff`,
  `TauCeti.Forcing.CodedPreorder.forcesEq_decodeName_checkCode_decodeName_checkCode_iff`: forced
  membership in a canonical name, and rigidity of canonical names under forced equality.
* `TauCeti.Forcing.CodedPreorder.definable_forcesEq`,
  `TauCeti.Forcing.CodedPreorder.definable_forcesMem`: over a transitive model of ZF, atomic
  forcing between names coded in the model is definable over the model.
* `TauCeti.Forcing.CodedPreorder.definable_forcesMem_decodeName_checkCode`: forced membership of
  the canonical name of a set of the model in a ground name is definable over the model.
* `TauCeti.Forcing.CodedPreorder.isCoded_setOf_forcesEq`,
  `TauCeti.Forcing.CodedPreorder.isCoded_setOf_forcesMem`: the sets of conditions forcing an
  atomic formula between two ground names are coded in the ground.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3 (the forcing relation for atomic formulas, defined by recursion on names, and
  its definability in the ground model).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the
  definability of forcing).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet

variable {M : ZFSet.{u}} {P : CodedPreorder M} {x y : ZFSet.{u}} {p : P.Cond}

/-! ### Atomic forcing computed on codes -/

/-- **Forced equality computed on codes.** The condition `p` forces the names coded by `x` and `y`
equal exactly when, for each pair `⟨σ, a⟩ ∈ x` with `a` a condition, below each common
strengthening `r` of `p` and `a` lies a condition `q` below the condition `b` of some pair
`⟨τ, b⟩ ∈ y` that forces the names coded by `σ` and `τ` equal, and symmetrically for the pairs of
`y`. -/
theorem forcesEq_decodeName_iff :
    (P.decodeName x).ForcesEq (P.decodeName y) p ↔
      (∀ σ (a : P.Cond), pair σ a.val ∈ x → ∀ r ≤ p, r ≤ a → ∃ q ≤ r, ∃ τ, ∃ b : P.Cond,
        pair τ b.val ∈ y ∧ q ≤ b ∧ (P.decodeName σ).ForcesEq (P.decodeName τ) q) ∧
      (∀ τ (b : P.Cond), pair τ b.val ∈ y → ∀ r ≤ p, r ≤ b → ∃ q ≤ r, ∃ σ, ∃ a : P.Cond,
        pair σ a.val ∈ x ∧ q ≤ a ∧ (P.decodeName σ).ForcesEq (P.decodeName τ) q) := by
  rw [PName.forcesEq_iff]
  refine and_congr ?_ ?_
  · refine (forall_index_decodeName_iff (φ := fun a σ' ↦ ∀ r ≤ p, r ≤ a → ∃ q ≤ r, ∃ j,
      q ≤ (P.decodeName y).cond j ∧ σ'.ForcesEq ((P.decodeName y).child j) q)).trans ?_
    refine forall₃_congr fun σ a _ ↦ forall₂_congr fun r _ ↦ imp_congr_right fun _ ↦
      exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
    exact exists_index_decodeName_iff (φ := fun b τ' ↦ q ≤ b ∧ (P.decodeName σ).ForcesEq τ' q)
  · refine (forall_index_decodeName_iff (φ := fun b τ' ↦ ∀ r ≤ p, r ≤ b → ∃ q ≤ r, ∃ i,
      q ≤ (P.decodeName x).cond i ∧ ((P.decodeName x).child i).ForcesEq τ' q)).trans ?_
    refine forall₃_congr fun τ b _ ↦ forall₂_congr fun r _ ↦ imp_congr_right fun _ ↦
      exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
    exact exists_index_decodeName_iff (φ := fun a σ' ↦ q ≤ a ∧ σ'.ForcesEq (P.decodeName τ) q)

/-- **Forced membership computed on codes.** The condition `p` forces the name coded by `x` to
belong to the name coded by `y` exactly when below each strengthening `r` of `p` lies a condition
`q` below the condition `b` of some pair `⟨τ, b⟩ ∈ y` that forces the names coded by `x` and `τ`
equal. -/
theorem forcesMem_decodeName_iff :
    (P.decodeName x).ForcesMem (P.decodeName y) p ↔
      ∀ r ≤ p, ∃ q ≤ r, ∃ τ, ∃ b : P.Cond,
        pair τ b.val ∈ y ∧ q ≤ b ∧ (P.decodeName x).ForcesEq (P.decodeName τ) q := by
  rw [PName.forcesMem_iff]
  exact forall₂_congr fun r _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦
    exists_index_decodeName_iff (φ := fun b τ' ↦ q ≤ b ∧ (P.decodeName x).ForcesEq τ' q)

/-! ### Canonical names -/

/-- **Membership in a canonical name.** A condition `p` forces a name `σ` to belong to the canonical
name of `x` built from a condition `o` exactly when, densely below `p`, conditions below `o` force
`σ` equal to the canonical name of an element of `x`. -/
theorem forcesMem_decodeName_checkCode_iff {o : P.Cond} {σ : PName.{u + 1, u} P.Cond} :
    σ.ForcesMem (P.decodeName (checkCode o.val x)) p ↔
      ∀ r ≤ p, ∃ q ≤ r, q ≤ o ∧ ∃ z ∈ x, σ.ForcesEq (P.decodeName (checkCode o.val z)) q := by
  rw [PName.forcesMem_iff]
  refine forall₂_congr fun r _ ↦ exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  rw [exists_index_decodeName_iff (φ := fun b τ' ↦ q ≤ b ∧ σ.ForcesEq τ' q)]
  constructor
  · rintro ⟨τ, a, hτ, hqa, hq⟩
    obtain ⟨z, hz, he⟩ := mem_checkCode.1 hτ
    obtain ⟨rfl, ha⟩ := pair_inj.1 he
    exact ⟨Cond.ext ha ▸ hqa, z, hz, hq⟩
  · rintro ⟨hqo, z, hz, hq⟩
    exact ⟨checkCode o.val z, o, mem_checkCode.2 ⟨z, hz, rfl⟩, hqo, hq⟩

/-- **Rigidity of canonical names.** A condition `p` compatible with the condition `o` from which
the canonical names are built forces the canonical names of `x` and `y` equal exactly when
`x = y`. -/
theorem forcesEq_decodeName_checkCode_decodeName_checkCode_iff {o : P.Cond}
    (hpo : ∃ r, r ≤ p ∧ r ≤ o) :
    (P.decodeName (checkCode o.val x)).ForcesEq (P.decodeName (checkCode o.val y)) p ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ PName.forcesEq_self _ p⟩
  induction x using ZFSet.inductionOn generalizing y p with
  | h x ih =>
    -- Each child of either name carries `o`, so it is active at a common strengthening `r` of `p`
    -- and `o`; a child of the other name forced equal to it below `r` is the canonical name of the
    -- same set, by induction.
    obtain ⟨r, hrp, hro⟩ := hpo
    rw [forcesEq_decodeName_iff] at h
    ext z
    constructor
    · intro hz
      obtain ⟨q, hqr, τ, b, hτ, -, hq⟩ := h.1 _ o (mem_checkCode.2 ⟨z, hz, rfl⟩) r hrp hro
      obtain ⟨w, hw, he⟩ := mem_checkCode.1 hτ
      obtain ⟨rfl, -⟩ := pair_inj.1 he
      exact (ih z hz ⟨q, le_rfl, hqr.trans hro⟩ hq) ▸ hw
    · intro hz
      obtain ⟨q, hqr, σ, a, hσ, -, hq⟩ := h.2 _ o (mem_checkCode.2 ⟨z, hz, rfl⟩) r hrp hro
      obtain ⟨w, hw, he⟩ := mem_checkCode.1 hσ
      obtain ⟨rfl, -⟩ := pair_inj.1 he
      exact (ih w hw ⟨q, le_rfl, hqr.trans hro⟩ hq).symm ▸ hw

/-! ### Quantifiers over conditions and pairs as quantifiers over the ground -/

section Transitive

variable (hM : M.IsTransitive)
include hM

/-- Over a transitive set, a strengthening `q` of `r` below the condition `b` of a pair
`⟨τ', b⟩ ∈ τ` can be quantified over the ground. -/
private theorem exists_le_exists_pair_mem_iff {τ : ZFSet.{u}} (hτ : τ ∈ M) {r : P.Cond}
    {R : ZFSet.{u} → P.Cond → Prop} {S : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : ∀ τ' b (q : P.Cond), pair τ' b ∈ τ → (R τ' q ↔ S τ' q.val)) :
    (∃ q ≤ r, ∃ τ', ∃ b : P.Cond, pair τ' b.val ∈ τ ∧ q ≤ b ∧ R τ' q) ↔
      ∃ q τ' b : M, pair (q : ZFSet.{u}) r.val ∈ (P.rel : ZFSet.{u}) ∧
        pair (τ' : ZFSet.{u}) b ∈ τ ∧ pair (q : ZFSet.{u}) b ∈ (P.rel : ZFSet.{u}) ∧ S τ' q := by
  constructor
  · rintro ⟨q, hqr, τ', b, hτ', hqb, hR⟩
    have hpM := hM.mem_trans hτ' hτ
    exact ⟨⟨q.val, q.val_mem hM⟩, ⟨τ', hM.mem_of_pair_mem_left hpM⟩,
      ⟨b.val, hM.mem_of_pair_mem_right hpM⟩, Cond.le_def.1 hqr, hτ', Cond.le_def.1 hqb,
      (h τ' b.val q hτ').1 hR⟩
  · rintro ⟨q, τ', b, hqr, hτ', hqb, hS⟩
    obtain ⟨hq, hb⟩ := P.mem_carrier_of_pair_mem_rel hqb
    exact ⟨⟨q, hq⟩, Cond.le_def.2 hqr, τ', ⟨b, hb⟩, hτ', Cond.le_def.2 hqb,
      (h τ' b ⟨q, hq⟩ hτ').2 hS⟩

/-- Over a transitive set, the clause of forced equality for the pairs of one name, matched by the
pairs of another, can be quantified over the ground. -/
private theorem forall_pair_mem_forall_le_iff {σ τ : ZFSet.{u}} (hσ : σ ∈ M) (hτ : τ ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → P.Cond → Prop} {S : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : ∀ σ' a τ' b (q : P.Cond), pair σ' a ∈ σ → pair τ' b ∈ τ →
      (R σ' τ' q ↔ S σ' τ' q.val)) :
    (∀ σ' (a : P.Cond), pair σ' a.val ∈ σ → ∀ r ≤ p, r ≤ a →
      ∃ q ≤ r, ∃ τ', ∃ b : P.Cond, pair τ' b.val ∈ τ ∧ q ≤ b ∧ R σ' τ' q) ↔
    ∀ σ' a r : M, pair (σ' : ZFSet.{u}) a ∈ σ → pair (r : ZFSet.{u}) p.val ∈ (P.rel : ZFSet.{u}) →
      pair (r : ZFSet.{u}) a ∈ (P.rel : ZFSet.{u}) →
      ∃ q τ' b : M, pair (q : ZFSet.{u}) r ∈ (P.rel : ZFSet.{u}) ∧
        pair (τ' : ZFSet.{u}) b ∈ τ ∧ pair (q : ZFSet.{u}) b ∈ (P.rel : ZFSet.{u}) ∧
        S σ' τ' q := by
  constructor
  · intro H σ' a r hσ' hrp hra
    obtain ⟨hr, ha⟩ := P.mem_carrier_of_pair_mem_rel hra
    exact (exists_le_exists_pair_mem_iff hM hτ (r := ⟨r, hr⟩) fun τ' b q hτ' ↦
      h σ' a τ' b q hσ' hτ').1 (H σ' ⟨a, ha⟩ hσ' ⟨r, hr⟩ (Cond.le_def.2 hrp) (Cond.le_def.2 hra))
  · intro H σ' a hσ' r hrp hra
    have hpM := hM.mem_trans hσ' hσ
    exact (exists_le_exists_pair_mem_iff hM hτ fun τ' b q hτ' ↦ h σ' a.val τ' b q hσ' hτ').2
      (H ⟨σ', hM.mem_of_pair_mem_left hpM⟩ ⟨a.val, hM.mem_of_pair_mem_right hpM⟩
        ⟨r.val, r.val_mem hM⟩ hσ' (Cond.le_def.1 hrp) (Cond.le_def.1 hra))

end Transitive

/-! ### The recursion computing atomic forcing in the ground -/

variable (P) in
/-- The atomic forcing relation for equality restricted to the elements of `M` of rank smaller than
that of `y`: the triples `⟨p, ⟨σ, τ⟩⟩` such that the condition `p` forces the names coded by `σ`
and `τ` equal. -/
private noncomputable def forcesEqSet (y : ZFSet.{u}) : ZFSet.{u} :=
  (prod P.carrier (prod (M ∩ V_ (rank y)) (M ∩ V_ (rank y)))).sep fun t ↦
    ∃ (p : P.Cond) (σ τ : ZFSet.{u}),
      t = pair p.val (pair σ τ) ∧ (P.decodeName σ).ForcesEq (P.decodeName τ) p

/-- A triple `⟨q, ⟨σ, τ⟩⟩` belongs to the restriction of forced equality to the elements of `M` of
rank smaller than that of `y` when `q` is a condition forcing the names coded by `σ` and `τ` equal,
for two such elements `σ` and `τ`. -/
private theorem pair_mem_forcesEqSet_iff {q σ τ : ZFSet.{u}} :
    pair q (pair σ τ) ∈ forcesEqSet P y ↔ ∃ hq : q ∈ (P.carrier : ZFSet.{u}),
      (σ ∈ M ∧ rank σ < rank y) ∧ (τ ∈ M ∧ rank τ < rank y) ∧
        (P.decodeName σ).ForcesEq (P.decodeName τ) ⟨q, hq⟩ := by
  simp only [forcesEqSet, mem_sep, pair_mem_prod, mem_inter, mem_vonNeumann]
  constructor
  · rintro ⟨⟨hq, hσ, hτ⟩, p, σ', τ', he, hF⟩
    obtain ⟨rfl, he'⟩ := pair_inj.1 he
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he'
    exact ⟨hq, hσ, hτ, hF⟩
  · rintro ⟨hq, hσ, hτ, hF⟩
    exact ⟨⟨hq, hσ, hτ⟩, ⟨q, hq⟩, σ, τ, rfl, hF⟩

/-- Membership of a triple `⟨q, ⟨σ, τ⟩⟩` in the restrictions of atomic forcing to the elements of
`y` is forced equality, when `σ` and `τ` have rank smaller than some element of `y`. -/
private theorem pair_mem_sUnion_range_forcesEqSet_iff {q σ τ : ZFSet.{u}} (hσ : σ ∈ M)
    (hτ : τ ∈ M) (h : ∃ z ∈ y, rank σ < rank z ∧ rank τ < rank z) :
    pair q (pair σ τ) ∈ ⋃₀ range (fun z : y ↦ forcesEqSet P z.val) ↔
      ∃ hq : q ∈ (P.carrier : ZFSet.{u}), (P.decodeName σ).ForcesEq (P.decodeName τ) ⟨q, hq⟩ := by
  simp only [mem_sUnion, mem_range, Subtype.exists, exists_prop, exists_exists_and_eq_and,
    pair_mem_forcesEqSet_iff]
  constructor
  · rintro ⟨z, -, hq, -, -, hF⟩
    exact ⟨hq, hF⟩
  · rintro ⟨hq, hF⟩
    obtain ⟨z, hz, hσz, hτz⟩ := h
    exact ⟨z, hz, hq, ⟨hσ, hσz⟩, ⟨hτ, hτz⟩, hF⟩

variable (P) in
/-- Half of the recursion clause of forced equality at a condition `p` and two sets `σ` and `τ`:
for each pair `⟨σ', a⟩ ∈ σ`, below each common strengthening `r` of `p` and `a` lies a condition `q`
below the condition `b` of some pair `⟨τ', b⟩ ∈ τ` with `⟨q, ⟨σ', τ'⟩⟩ ∈ E`. The quantifiers range
over `M`, and the forced equalities between the entries of the pairs are read off the set `E` of
triples. -/
private def ForcesEqHalf (p σ τ E : ZFSet.{u}) : Prop :=
  ∀ σ' a r : M, pair (σ' : ZFSet.{u}) a ∈ σ → pair (r : ZFSet.{u}) p ∈ (P.rel : ZFSet.{u}) →
    pair (r : ZFSet.{u}) a ∈ (P.rel : ZFSet.{u}) →
    ∃ q τ' b : M, pair (q : ZFSet.{u}) r ∈ (P.rel : ZFSet.{u}) ∧ pair (τ' : ZFSet.{u}) b ∈ τ ∧
      pair (q : ZFSet.{u}) b ∈ (P.rel : ZFSet.{u}) ∧ pair (q : ZFSet.{u}) (pair σ' τ') ∈ E

variable (P) in
/-- The recursion clause of forced equality at a condition `p` and two sets `σ` and `τ`, read off
a set `E` of triples: its half for the pairs of `σ` and its half for the pairs of `τ`. Each half
reads `E` with the entry of the pair of its own name first, which is harmless because forced
equality is symmetric. -/
private def ForcesEqClause (p σ τ E : ZFSet.{u}) : Prop :=
  ForcesEqHalf P p σ τ E ∧ ForcesEqHalf P p τ σ E

variable (P) in
/-- The step of the recursion computing `forcesEqSet`: the triples `⟨p, ⟨σ, τ⟩⟩` of a condition
and two elements of `M` of rank smaller than that of `y` satisfying the recursion clause of forced
equality, read off the union of `C`. -/
private noncomputable def forcesEqStep (y C : ZFSet.{u}) : ZFSet.{u} :=
  (prod P.carrier (prod (M ∩ V_ (rank y)) (M ∩ V_ (rank y)))).sep fun t ↦
    ∃ p σ τ : M, t = pair (p : ZFSet.{u}) (pair σ τ) ∧ ForcesEqClause P p σ τ (⋃₀ C)

/-- Forced equality between names coded in `M` of rank smaller than that of `y` satisfies its
recursion clause, read off the restrictions of forced equality to the elements of `y`. -/
private theorem forcesEq_iff_forcesEqClause (hM : M.IsTransitive) {σ τ : ZFSet.{u}}
    (hσ : σ ∈ M ∧ rank σ < rank y) (hτ : τ ∈ M ∧ rank τ < rank y) (p : P.Cond) :
    (P.decodeName σ).ForcesEq (P.decodeName τ) p ↔
      ForcesEqClause P p.val σ τ (⋃₀ range fun z : y ↦ forcesEqSet P z.val) := by
  -- The entries of the pairs of `σ` and `τ` have rank smaller than some element of `y`.
  have hmem {σ₀ τ₀ σ' a τ' b : ZFSet.{u}} (hσ₀ : σ₀ ∈ M ∧ rank σ₀ < rank y)
      (hτ₀ : τ₀ ∈ M ∧ rank τ₀ < rank y) (hσ' : pair σ' a ∈ σ₀) (hτ' : pair τ' b ∈ τ₀)
      (q : P.Cond) : (P.decodeName σ').ForcesEq (P.decodeName τ') q ↔
        pair q.val (pair σ' τ') ∈ ⋃₀ range fun z : y ↦ forcesEqSet P z.val := by
    rw [pair_mem_sUnion_range_forcesEqSet_iff
      (hM.mem_of_pair_mem_left (hM.mem_trans hσ' hσ₀.1))
      (hM.mem_of_pair_mem_left (hM.mem_trans hτ' hτ₀.1))
      (exists_mem_rank_lt_and_rank_lt ((rank_lt_rank_pair_left _ _).trans (rank_lt_of_mem hσ'))
        hσ₀.2 ((rank_lt_rank_pair_left _ _).trans (rank_lt_of_mem hτ')) hτ₀.2)]
    exact ⟨fun h ↦ ⟨q.mem_carrier, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [forcesEq_decodeName_iff, ForcesEqClause, ForcesEqHalf, ForcesEqHalf]
  exact and_congr
    (forall_pair_mem_forall_le_iff hM hσ.1 hτ.1
      (R := fun σ' τ' q ↦ (P.decodeName σ').ForcesEq (P.decodeName τ') q)
      (S := fun σ' τ' q ↦ pair q (pair σ' τ') ∈ ⋃₀ range fun z : y ↦ forcesEqSet P z.val)
      fun _ _ _ _ q hσ' hτ' ↦ hmem hσ hτ hσ' hτ' q)
    (forall_pair_mem_forall_le_iff hM hτ.1 hσ.1
      (R := fun τ' σ' q ↦ (P.decodeName σ').ForcesEq (P.decodeName τ') q)
      (S := fun τ' σ' q ↦ pair q (pair τ' σ') ∈ ⋃₀ range fun z : y ↦ forcesEqSet P z.val)
      fun _ _ _ _ q hτ' hσ' ↦ PName.forcesEq_comm.trans (hmem hτ hσ hτ' hσ' q))

/-- **The recursion equation of atomic forcing.** The restriction of forced equality to the
elements of `M` of rank smaller than that of `y` is computed from its restrictions for the
elements of `y`. -/
private theorem forcesEqSet_eq_forcesEqStep (hM : M.IsTransitive) (y : ZFSet.{u}) :
    forcesEqSet P y = forcesEqStep P y (range fun z : y ↦ forcesEqSet P z.val) := by
  ext t
  simp only [forcesEqSet, forcesEqStep, mem_sep]
  refine and_congr_right fun ht ↦ ?_
  obtain ⟨p, hp, s, hs, rfl⟩ := mem_prod.1 ht
  obtain ⟨σ, hσ, τ, hτ, rfl⟩ := mem_prod.1 hs
  simp only [mem_inter, mem_vonNeumann] at hσ hτ
  constructor
  · rintro ⟨p', σ', τ', he, hF⟩
    obtain ⟨rfl, he'⟩ := pair_inj.1 he
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he'
    exact ⟨⟨_, p'.val_mem hM⟩, ⟨_, hσ.1⟩, ⟨_, hτ.1⟩, rfl,
      (forcesEq_iff_forcesEqClause hM hσ hτ p').1 hF⟩
  · rintro ⟨p', σ', τ', he, hC⟩
    obtain ⟨rfl, he'⟩ := pair_inj.1 he
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he'
    exact ⟨⟨_, hp⟩, σ', τ', rfl, (forcesEq_iff_forcesEqClause hM hσ hτ ⟨_, hp⟩).2 hC⟩

/-! ### Definability of the recursion over the ground -/

section Definable

variable (hM : M.IsTransitive)
include hM

/-- Half of the recursion clause of forced equality is definable over a transitive set. -/
private theorem definable_forcesEqHalf {α : Type} (i j k l : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M |
      ForcesEqHalf P (v i) (v j) (v k) (⋃₀ (v l : ZFSet.{u}))} := by
  -- The union is unfolded into a quantifier over the members of `v l`, which belong to `M`.
  have hdef : (Set.univ : Set M).Definable Language.set {v : α → M |
      ∀ σ' a r : M, pair (σ' : ZFSet.{u}) a ∈ (v j : ZFSet.{u}) →
        pair (r : ZFSet.{u}) (v i) ∈ (P.rel : ZFSet.{u}) →
        pair (r : ZFSet.{u}) a ∈ (P.rel : ZFSet.{u}) →
        ∃ q τ' b : M, pair (q : ZFSet.{u}) r ∈ (P.rel : ZFSet.{u}) ∧
          pair (τ' : ZFSet.{u}) b ∈ (v k : ZFSet.{u}) ∧
          pair (q : ZFSet.{u}) b ∈ (P.rel : ZFSet.{u}) ∧
          ∃ e : M, (e : ZFSet.{u}) ∈ (v l : ZFSet.{u}) ∧
            pair (q : ZFSet.{u}) (pair σ' τ') ∈ (e : ZFSet.{u})} := by
    refine Set.Definable.ofPred_forall (L := Language.set) <|
      Set.Definable.ofPred_forall (L := Language.set) <|
      Set.Definable.ofPred_forall (L := Language.set) <|
      (hM.definable_pair_mem _ _ _ _).ofPred_imp <| (P.definable_pair_mem_rel hM _ _).ofPred_imp <|
      (P.definable_pair_mem_rel hM _ _).ofPred_imp ?_
    exact Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      (P.definable_pair_mem_rel hM _ _).inter <| (hM.definable_pair_mem _ _ _ _).inter <|
      (P.definable_pair_mem_rel hM _ _).inter <| Set.Definable.ofPred_exists (L := Language.set)
        ((definable_mem _ _ _).inter (hM.definable_pair_pair_mem _ _ _ _ _))
  convert hdef using 1
  ext v
  simp only [ForcesEqHalf, Set.mem_ofPred_eq, mem_sUnion, Subtype.exists, exists_prop,
    hM.exists_mem_and_iff_exists_mem (v l).prop]

/-- The recursion clause of forced equality is definable over a transitive set. -/
private theorem definable_forcesEqClause {α : Type} (i j k l : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M |
      ForcesEqClause P (v i) (v j) (v k) (⋃₀ (v l : ZFSet.{u}))} :=
  (definable_forcesEqHalf hM i j k l).inter (definable_forcesEqHalf hM i k j l)

/-- The condition defining the members of a step of the recursion, the recursion clause at the
entries of a triple, is definable over a transitive set. -/
private theorem definable_exists_eq_pair_pair_and_forcesEqClause {α : Type} (i l : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M | ∃ p σ τ : M,
      (v i : ZFSet.{u}) = pair (p : ZFSet.{u}) (pair σ τ) ∧
        ForcesEqClause P p σ τ (⋃₀ (v l : ZFSet.{u}))} :=
  Set.Definable.ofPred_exists (L := Language.set) <|
    Set.Definable.ofPred_exists (L := Language.set) <|
    Set.Definable.ofPred_exists (L := Language.set) <|
    (hM.definable_eq_pair_pair _ _ _ _ _).inter (definable_forcesEqClause hM _ _ _ _)

variable [M ⊨ Theory.zf]

/-- A transitive model of ZF is closed under the step of the recursion. -/
private theorem forcesEqStep_mem {C : ZFSet.{u}} (hy : y ∈ M) (hC : C ∈ M) :
    forcesEqStep P y C ∈ M := by
  have hW := hM.inter_vonNeumann_rank_mem hy
  refine hM.sep_mem_of_definable ?_
    (hM.prod_mem P.carrier.prop (hM.prod_mem hW hW))
  exact Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → M) (C : M) ↦
    ∃ p σ τ : M, (v 0 : ZFSet.{u}) = pair (p : ZFSet.{u}) (pair σ τ) ∧
      ForcesEqClause P p σ τ (⋃₀ (C : ZFSet.{u})))
    (definable_exists_eq_pair_pair_and_forcesEqClause hM _ _) (Set.mem_univ ⟨C, hC⟩)

/-- In a transitive model of ZF, the graph of the step of the recursion is definable. -/
private theorem definable_eq_forcesEqStep :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 3 → M | (v 2 : ZFSet.{u}) = forcesEqStep P (v 0) (v 1)} := by
  -- The members of a step are the triples of the product satisfying the recursion clause.
  have hW {α : Type} (i j : α) : (Set.univ : Set M).Definable Language.set
      {v : α → M | (v j : ZFSet.{u}) = M ∩ V_ (rank (v i : ZFSet.{u}))} := by
    simpa using hM.definable_eq_inter_vonNeumann_rank.preimage_comp ![i, j]
  have hprod : (Set.univ : Set M).Definable Language.set {v : Fin 3 ⊕ Unit → M |
      ∃ W : M, (W : ZFSet.{u}) = M ∩ V_ (rank (v (Sum.inl 0) : ZFSet.{u})) ∧
        ∃ p σ τ : M, (v (Sum.inr ()) : ZFSet.{u}) = pair (p : ZFSet.{u}) (pair σ τ) ∧
          (p : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧ (σ : ZFSet.{u}) ∈ (W : ZFSet.{u}) ∧
          (τ : ZFSet.{u}) ∈ (W : ZFSet.{u})} :=
    Set.Definable.ofPred_exists (L := Language.set) <| (hW _ _).inter <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      (hM.definable_eq_pair_pair _ _ _ _ _).inter <| (P.definable_mem_carrier _).inter <|
      (definable_mem _ _ _).inter (definable_mem _ _ _)
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M | ∀ t : M,
      (t : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔
        (∃ W : M, (W : ZFSet.{u}) = M ∩ V_ (rank (v 0 : ZFSet.{u})) ∧
          ∃ p σ τ : M, (t : ZFSet.{u}) = pair (p : ZFSet.{u}) (pair σ τ) ∧
            (p : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧ (σ : ZFSet.{u}) ∈ (W : ZFSet.{u}) ∧
            (τ : ZFSet.{u}) ∈ (W : ZFSet.{u})) ∧
        ∃ p σ τ : M, (t : ZFSet.{u}) = pair (p : ZFSet.{u}) (pair σ τ) ∧
          ForcesEqClause P p σ τ (⋃₀ (v 1 : ZFSet.{u}))} :=
    Set.Definable.ofPred_forall (L := Language.set) <| (definable_mem _ _ _).ofPred_iff <|
      hprod.inter (definable_exists_eq_pair_pair_and_forcesEqClause hM _ _)
  convert hdef using 1
  ext v
  have hsub := hM.subset_of_mem (forcesEqStep_mem (P := P) hM (v 0).prop (v 1).prop)
  simp only [Set.mem_ofPred_eq, hM.coe_eq_iff_forall_mem (v 2) hsub]
  refine forall_congr' fun t ↦ ?_
  rw [forcesEqStep, mem_sep]
  -- Membership in the product bounding the step is witnessed by the set `M ∩ V_(rank y)`.
  refine iff_congr Iff.rfl (and_congr_left' ?_)
  rw [mem_prod]
  constructor
  · rintro ⟨p, hp, s, hs, ht⟩
    obtain ⟨σ, hσ, τ, hτ, rfl⟩ := mem_prod.1 hs
    exact ⟨⟨_, hM.inter_vonNeumann_rank_mem (v 0).prop⟩, rfl,
      ⟨p, hM.mem_trans hp P.carrier.prop⟩, ⟨σ, (mem_inter.1 hσ).1⟩, ⟨τ, (mem_inter.1 hτ).1⟩, ht,
      hp, hσ, hτ⟩
  · rintro ⟨W, hW, p, σ, τ, ht, hp, hσ, hτ⟩
    rw [hW] at hσ hτ
    exact ⟨p, hp, _, mem_prod.2 ⟨σ, hσ, τ, hτ, rfl⟩, ht⟩

/-- A transitive model of ZF contains the restriction of forced equality to the elements of rank
smaller than that of each of its elements. -/
private theorem forcesEqSet_mem (hy : y ∈ M) : forcesEqSet P y ∈ M :=
  hM.apply_mem_of_recursion (forcesEqSet_eq_forcesEqStep hM) (definable_eq_forcesEqStep hM)
    (fun _ hy _ hC ↦ forcesEqStep_mem hM hy hC) hy

/-- In a transitive model of ZF, the graph of the restrictions of forced equality is definable. -/
private theorem definable_eq_forcesEqSet :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = forcesEqSet P (v 0)} :=
  hM.definable_eq_apply_of_recursion (forcesEqSet_eq_forcesEqStep hM)
    (definable_eq_forcesEqStep hM) (fun _ hy _ hC ↦ forcesEqStep_mem hM hy hC)

end Definable

/-! ### Definability of atomic forcing -/

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **Definability of forced equality.** Over a transitive model `M` of ZF, the relation that a
condition `p` forces the names coded by `x` and `y` equal is definable, as a relation between
elements `p`, `x` and `y` of `M`. -/
theorem definable_forcesEq :
    (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      ∃ h : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (v 1)).ForcesEq (P.decodeName (v 2)) ⟨v 0, h⟩} := by
  -- The triple `⟨p, ⟨x, y⟩⟩` belongs to the restriction of forced equality to the elements of
  -- rank smaller than that of `⟨x, y⟩`.
  have hset {α : Type} (i j : α) : (Set.univ : Set M).Definable Language.set
      {v : α → M | (v j : ZFSet.{u}) = forcesEqSet P (v i)} := by
    simpa using (definable_eq_forcesEqSet hM).preimage_comp ![i, j]
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M | ∃ s e : M,
      (s : ZFSet.{u}) = pair (v 1 : ZFSet.{u}) (v 2) ∧ (e : ZFSet.{u}) = forcesEqSet P s ∧
        pair (v 0 : ZFSet.{u}) (pair (v 1 : ZFSet.{u}) (v 2)) ∈ (e : ZFSet.{u})} :=
    Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      (hM.definable_eq_pair _ _ _ _).inter <| (hset _ _).inter
        (hM.definable_pair_pair_mem _ _ _ _ _)
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hF⟩
    have hs := hM.pair_mem (v 1).prop (v 2).prop
    exact ⟨⟨_, hs⟩, ⟨_, forcesEqSet_mem hM hs⟩, rfl, rfl, pair_mem_forcesEqSet_iff.2
      ⟨h, ⟨(v 1).prop, rank_lt_rank_pair_left _ _⟩, ⟨(v 2).prop, rank_lt_rank_pair_right _ _⟩, hF⟩⟩
  · rintro ⟨s, e, hs, he, hmem⟩
    rw [he, hs] at hmem
    obtain ⟨h, -, -, hF⟩ := pair_mem_forcesEqSet_iff.1 hmem
    exact ⟨h, hF⟩

/-- **Definability of forced membership.** Over a transitive model `M` of ZF, the relation that a
condition `p` forces the name coded by `x` to belong to the name coded by `y` is definable, as a
relation between elements `p`, `x` and `y` of `M`. -/
theorem definable_forcesMem :
    (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      ∃ h : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (v 1)).ForcesMem (P.decodeName (v 2)) ⟨v 0, h⟩} := by
  have hF {α : Type} (i j k : α) : (Set.univ : Set M).Definable Language.set {v : α → M |
      ∃ h : (v i : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (v j)).ForcesEq (P.decodeName (v k)) ⟨v i, h⟩} := by
    simpa using (definable_forcesEq hM).preimage_comp ![i, j, k]
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧
        ∀ r : M, pair (r : ZFSet.{u}) (v 0) ∈ (P.rel : ZFSet.{u}) →
          ∃ q τ b : M, pair (q : ZFSet.{u}) r ∈ (P.rel : ZFSet.{u}) ∧
            pair (τ : ZFSet.{u}) b ∈ (v 2 : ZFSet.{u}) ∧
            pair (q : ZFSet.{u}) b ∈ (P.rel : ZFSet.{u}) ∧
            ∃ h : (q : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
              (P.decodeName (v 1)).ForcesEq (P.decodeName τ) ⟨q, h⟩} :=
    (P.definable_mem_carrier _).inter <| Set.Definable.ofPred_forall (L := Language.set) <|
      (P.definable_pair_mem_rel hM _ _).ofPred_imp <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      (P.definable_pair_mem_rel hM _ _).inter <| (hM.definable_pair_mem _ _ _ _).inter <|
      (P.definable_pair_mem_rel hM _ _).inter (hF _ _ _)
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  -- Quantifiers over conditions become quantifiers over the elements of `M`.
  have hiff (h : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) :
      (P.decodeName (v 1)).ForcesMem (P.decodeName (v 2)) ⟨v 0, h⟩ ↔
        ∀ r : M, pair (r : ZFSet.{u}) (v 0) ∈ (P.rel : ZFSet.{u}) →
          ∃ q τ b : M, pair (q : ZFSet.{u}) r ∈ (P.rel : ZFSet.{u}) ∧
            pair (τ : ZFSet.{u}) b ∈ (v 2 : ZFSet.{u}) ∧
            pair (q : ZFSet.{u}) b ∈ (P.rel : ZFSet.{u}) ∧
            ∃ h : (q : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
              (P.decodeName (v 1)).ForcesEq (P.decodeName τ) ⟨q, h⟩ := by
    rw [forcesMem_decodeName_iff]
    refine forall_le_iff_forall_pair_mem_rel hM (Ψ := fun r ↦ ∃ q τ b : M,
        pair (q : ZFSet.{u}) r ∈ (P.rel : ZFSet.{u}) ∧ pair (τ : ZFSet.{u}) b ∈ (v 2 : ZFSet.{u}) ∧
        pair (q : ZFSet.{u}) b ∈ (P.rel : ZFSet.{u}) ∧
        ∃ h : (q : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName (v 1)).ForcesEq (P.decodeName τ) ⟨q, h⟩)
      fun r ↦ exists_le_exists_pair_mem_iff hM (v 2).prop
      (R := fun τ q ↦ (P.decodeName (v 1)).ForcesEq (P.decodeName τ) q)
      (S := fun τ q ↦ ∃ h : q ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (v 1)).ForcesEq (P.decodeName τ) ⟨q, h⟩) fun _ _ q _ ↦ ?_
    exact ⟨fun h ↦ ⟨q.mem_carrier, h⟩, fun ⟨_, h⟩ ↦ h⟩
  exact ⟨fun ⟨h, hm⟩ ↦ ⟨h, (hiff h).1 hm⟩, fun ⟨h, hm⟩ ↦ ⟨h, (hiff h).2 hm⟩⟩

/-- Over a transitive model `M` of ZF, a ground name `σ` and a condition `o`, the relation between
codes of conditions `p` and sets `y` of `M` saying that `p` forces the canonical name of `y` built
from `o` to belong to `σ` is definable over `M`. -/
theorem definable_forcesMem_decodeName_checkCode
    {σ : PName.{u + 1, u} P.Cond} (hσ : σ ∈ P.groundNames) {o : ZFSet.{u}} (ho : o ∈ M) :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (checkCode o (v 1))).ForcesMem σ ⟨v 0, hc⟩} := by
  obtain ⟨y, hy, -, rfl⟩ := mem_groundNames_iff.1 hσ
  -- Forced membership in the name coded by `y`, with `y` as a parameter.
  have hF : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
      ∃ hc : (w (Sum.inl 0) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w (Sum.inr ()))).ForcesMem (P.decodeName y) ⟨_, hc⟩} := by
    have h₀ : (Set.univ : Set M).Definable Language.set {w : (Fin 2 ⊕ Unit) ⊕ Unit → M |
        ∃ hc : (w (Sum.inl (Sum.inl 0)) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName (w (Sum.inl (Sum.inr ())))).ForcesMem (P.decodeName (w (Sum.inr ())))
            ⟨_, hc⟩} := by
      simpa using (definable_forcesMem (P := P) hM).preimage_comp
        ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inr ()), Sum.inr ()]
    exact Set.Definable.ofPred_const (L := Language.set) (p := fun (w : Fin 2 ⊕ Unit → M) (Y : M) ↦
      ∃ hc : (w (Sum.inl 0) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w (Sum.inr ()))).ForcesMem (P.decodeName Y) ⟨_, hc⟩) h₀
      (Set.mem_univ ⟨y, hy⟩)
  -- The canonical name of `v 1` is coded by an element `c` of `M`.
  have hcheck : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
      (w (Sum.inr ()) : ZFSet.{u}) = checkCode o (w (Sum.inl 1))} := by
    simpa using (definable_eq_checkCode hM ho).preimage_comp ![Sum.inl 1, Sum.inr ()]
  have h : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∃ c : M,
      (c : ZFSet.{u}) = checkCode o (v 1) ∧ ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName c).ForcesMem (P.decodeName y) ⟨v 0, hc⟩} :=
    Set.Definable.ofPred_exists (L := Language.set) (hcheck.inter hF)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hF⟩
    exact ⟨⟨_, checkCode_mem hM ho (v 1).prop⟩, rfl, hc, hF⟩
  · rintro ⟨c, hc, hp, hF⟩
    rw [hc] at hF
    exact ⟨hp, hF⟩

/-- **Forced equality between ground names is coded in the ground.** For two ground names over a
transitive model `M` of ZF, the set of conditions forcing them equal is coded in `M`. -/
theorem isCoded_setOf_forcesEq {σ τ : PName.{u + 1, u} P.Cond} (hσ : σ ∈ P.groundNames)
    (hτ : τ ∈ P.groundNames) : P.IsCoded {p | σ.ForcesEq τ p} := by
  obtain ⟨x, hx, -, rfl⟩ := mem_groundNames_iff.1 hσ
  obtain ⟨y, hy, -, rfl⟩ := mem_groundNames_iff.1 hτ
  exact isCoded_setOf_of_definable hM
    (R := fun x y p ↦ (P.decodeName x).ForcesEq (P.decodeName y) p) (definable_forcesEq hM) hx hy

/-- **Forced membership between ground names is coded in the ground.** For two ground names over
a transitive model `M` of ZF, the set of conditions forcing the first to belong to the second is
coded in `M`. -/
theorem isCoded_setOf_forcesMem {σ τ : PName.{u + 1, u} P.Cond} (hσ : σ ∈ P.groundNames)
    (hτ : τ ∈ P.groundNames) : P.IsCoded {p | σ.ForcesMem τ p} := by
  obtain ⟨x, hx, -, rfl⟩ := mem_groundNames_iff.1 hσ
  obtain ⟨y, hy, -, rfl⟩ := mem_groundNames_iff.1 hτ
  exact isCoded_setOf_of_definable hM
    (R := fun x y p ↦ (P.decodeName x).ForcesMem (P.decodeName y) p) (definable_forcesMem hM) hx
    hy

end Ground

end TauCeti.Forcing.CodedPreorder
