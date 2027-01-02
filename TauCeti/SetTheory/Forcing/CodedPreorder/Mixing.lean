/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Choice
public import TauCeti.ModelTheory.SetTheory.Collection
public import TauCeti.SetTheory.Forcing.CodedPreorder.Separation

/-!
# Mixing ground names and the witness principle

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of set theory. This
file proves the mixing lemma for the names coded in `M`, and derives from it, when `M` satisfies
ZFC, that a formula whose witnesses can be drawn from a set of names of the ground has a single
witness, and, by Collection in `M`, that every existential formula forced at a condition has a
single ground name as a witness there.

**Mixing.** Let `W` be a set of pairs `⟨r, x⟩` of a condition `r` and a set `x`, read as the
instruction "below `r`, be the name coded by `x`". The *mixture* of `W`
(`TauCeti.Forcing.CodedPreorder.mixCode`) is the set of pairs `⟨π, t⟩` such that, for some
`⟨r, x⟩ ∈ W` and `⟨π, s⟩ ∈ x`, the condition `t` lies below both `r` and `s`. When the
instructions are compatible, any common strengthening `t` of `r` and `r'` for `⟨r, x⟩` and
`⟨r', x'⟩` in `W` forcing the names coded by `x` and `x'` to be equal, each `r` forces the mixture
to equal the name coded by its `x` (`TauCeti.Forcing.CodedPreorder.forcesEq_decodeName_mixCode`).
This holds in particular when the conditions of `W` form an antichain and `W` is a function. Over
a transitive model of ZF, the mixture of an element of `M` is an element of `M`
(`TauCeti.Forcing.CodedPreorder.mixCode_mem`), so it codes a ground name.

**The witness principle.** Let `M` be a transitive model of ZFC, `φ` a formula of set theory
with parameters assigned ground names, and `S ∈ M` a set of name codes. There is one ground name
`σ` forced to witness `φ` at every condition `p` below which the conditions forcing `φ` of some
name coded in `S` are dense
(`TauCeti.Forcing.CodedPreorder.exists_forall_forces_of_forall_exists_mem`). The witness is a
mixture. A well-ordering of `S` in `M` (`ZFSet.IsTransitive.exists_mem_isInjFunc_toZFSet`)
orders the candidates; the instruction `⟨t, x⟩` is kept when `t` forces `φ(x)` and the negation
of `φ(y)` for every `y ∈ S` before `x`. Two kept instructions with compatible conditions have the
same `x`, by the injectivity of the well-ordering, so they are compatible, and the set of kept
instructions belongs to `M` by Separation, forcing being definable over the ground
(`TauCeti.Forcing.CodedPreorder.definable_forces_snoc`). The conditions of kept instructions are
dense below `p`: below any `r ≤ p`, take a candidate of least position forced by some `q ≤ r`.

Since the quantifiers of forcing range over the ground names, the conditions forcing `∃ x, φ(x)`
are those below which witnesses are dense (`TauCeti.Forcing.PName.forces_ex`), but the witnesses
need not lie in a set of `M` fixed in advance. Such a set is available for a quantifier bounded by
a ground name `τ`: the witnesses can be taken among the names `π` with `⟨π, s⟩` in the code of
`τ`. So when witnesses forced to belong to `τ` are dense below `p`, one ground name witnesses `φ`
at `p` (`TauCeti.Forcing.CodedPreorder.exists_forall_forces_of_forall_exists_forcesMem`).

For an unbounded quantifier, Collection in `M`
(`ZFSet.IsTransitive.exists_mem_forall_exists_mem_of_definable`) supplies the set: the relation
between a condition `q` and a name code `x` saying that `q` forces `φ(x)` is definable over `M`, so
some set of `M` contains, for each condition forcing `φ` at some ground name, the code of such a
name. Hence one ground name `σ` witnesses `∃ x, φ(x)` at every condition forcing it, and a
condition forces `∃ x, φ(x)` exactly when it forces `φ(σ)`
(`TauCeti.Forcing.CodedPreorder.exists_forall_forces_ex_iff`). Definability of forcing needs the
free variables of `φ` to be finitely many; an arbitrary formula is reduced to the finitely many
free variables occurring in it (`TauCeti.Forcing.PName.forces_restrictFreeVar`).

## Main declarations

* `TauCeti.Forcing.CodedPreorder.mixCode`: the mixture of a set of pairs of a condition and a
  name code, with `TauCeti.Forcing.CodedPreorder.mem_mixCode`,
  `TauCeti.Forcing.CodedPreorder.pair_mem_mixCode`,
  `TauCeti.Forcing.CodedPreorder.isNameCode_mixCode` and
  `TauCeti.Forcing.CodedPreorder.mixCode_mem`.
* `TauCeti.Forcing.CodedPreorder.forcesEq_decodeName_mixCode`: **the mixing lemma**.
* `TauCeti.Forcing.CodedPreorder.exists_forall_forces_of_forall_exists_mem`: **the witness
  principle** for witnesses drawn from a set of name codes of the ground.
* `TauCeti.Forcing.CodedPreorder.exists_forall_forces_of_forall_exists_forcesMem`: the witness
  principle for witnesses forced to belong to a ground name.
* `TauCeti.Forcing.CodedPreorder.exists_forall_forces_ex_iff`: **the witness principle for an
  unbounded quantifier**, one ground name witnessing `∃ x, φ(x)` at every condition forcing it.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1: the mixing lemma, and the
  maximum principle, whose proof refines the values of the candidates along a well-ordering of
  them, keeping for each candidate the part of its value outside the values of the earlier ones.
  The witness here is constructed in the same way, with forcing in place of Boolean values. The
  external counterparts for Boolean-valued names are `TauCeti.Forcing.BName.le_eqVal_mix` and
  `TauCeti.Forcing.BName.exists_mem_eq_biSup`.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14: the mixing
  lemma and the maximal principle for Boolean-valued models, and their use for forcing over a
  ground model.
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3: the definability of forcing over the ground, which puts the set of kept
  instructions in the ground model.
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet

variable {M : ZFSet.{u}} {P : CodedPreorder M} {W x : ZFSet.{u}}

/-! ### Mixtures of name codes -/

variable (P) in
/-- The **mixture** of a set `W` of pairs `⟨r, x⟩` of a condition `r` and a set `x`: the set of
pairs `⟨π, t⟩` such that, for some `⟨r, x⟩ ∈ W` and some condition `s` with `⟨π, s⟩ ∈ x`, the
condition `t` lies below both `r` and `s`. It is the separation name, over the set containing the
elements of all the `x`, by this property. -/
noncomputable def mixCode (W : ZFSet.{u}) : ZFSet.{u} :=
  P.sepCode (⋃₀ ⋃₀ ⋃₀ W) fun π t ↦
    ∃ (r : P.Cond) (x : ZFSet.{u}) (s : P.Cond), pair r.val x ∈ W ∧ pair π s.val ∈ x ∧ t ≤ r ∧ t ≤ s

/-- A pair `⟨π, t⟩` with `t` a condition belongs to the mixture of `W` exactly when, for some
`⟨r, x⟩ ∈ W` and some condition `s` with `⟨π, s⟩ ∈ x`, the condition `t` lies below `r` and `s`. -/
@[simp]
theorem pair_mem_mixCode {π : ZFSet.{u}} {t : P.Cond} :
    pair π t.val ∈ P.mixCode W ↔
      ∃ (r : P.Cond) (x : ZFSet.{u}) (s : P.Cond),
        pair r.val x ∈ W ∧ pair π s.val ∈ x ∧ t ≤ r ∧ t ≤ s := by
  rw [mixCode, pair_mem_sepCode, and_iff_right_iff_imp]
  rintro ⟨r, x, s, hrx, hπ, -, hts⟩
  -- The pair `⟨π, s⟩ ∈ x` lies in `⋃₀ ⋃₀ ⋃₀ W`, as `x ∈ {r, x} ∈ ⟨r, x⟩ ∈ W`.
  exact ⟨s, mem_sUnion_of_mem hπ <|
    mem_sUnion_of_mem (mem_pair.2 (.inr rfl)) (mem_sUnion_of_mem (pair_mem_pair _ _) hrx), hts⟩

/-- The elements of the mixture of `W` are the pairs `⟨π, t⟩` of a set and a condition such that,
for some `⟨r, x⟩ ∈ W` and some condition `s` with `⟨π, s⟩ ∈ x`, the condition `t` lies below `r`
and `s`. -/
theorem mem_mixCode {w : ZFSet.{u}} :
    w ∈ P.mixCode W ↔ ∃ (π : ZFSet.{u}) (t : P.Cond), w = pair π t.val ∧
      ∃ (r : P.Cond) (x : ZFSet.{u}) (s : P.Cond),
        pair r.val x ∈ W ∧ pair π s.val ∈ x ∧ t ≤ r ∧ t ≤ s := by
  constructor
  · intro hw
    obtain ⟨π, t, -, rfl, -⟩ := mem_sepCode.1 hw
    exact ⟨π, t, rfl, pair_mem_mixCode.1 hw⟩
  · rintro ⟨π, t, rfl, h⟩
    exact pair_mem_mixCode.2 h

/-- The mixture of a set of pairs whose second entries are name codes is a name code. -/
theorem isNameCode_mixCode (hW : ∀ r x, pair r x ∈ W → P.IsNameCode x) :
    P.IsNameCode (P.mixCode W) := by
  refine isNameCode_iff.2 fun w hw ↦ ?_
  obtain ⟨π, t, rfl, r, x, s, hrx, hπ, -⟩ := mem_mixCode.1 hw
  exact ⟨π, t.val, t.mem_carrier, rfl, ((hW _ _ hrx).of_pair_mem hπ).1⟩

/-- **The mixing lemma.** Let `W` be a set of pairs `⟨r, x⟩` of a condition `r` and a set `x`,
compatible in the sense that every common strengthening `t` of the conditions `r` and `r'` of two
pairs `⟨r, x⟩` and `⟨r', x'⟩` of `W` forces the names coded by `x` and `x'` to be equal. Then, for
each `⟨r, x⟩ ∈ W`, the condition `r` forces the name coded by the mixture of `W` to equal the name
coded by `x`. -/
theorem forcesEq_decodeName_mixCode
    (hW : ∀ (r r' : P.Cond) (x x' : ZFSet.{u}), pair r.val x ∈ W → pair r'.val x' ∈ W →
      ∀ t ≤ r, t ≤ r' → (P.decodeName x).ForcesEq (P.decodeName x') t)
    {r : P.Cond} (hx : pair r.val x ∈ W) :
    (P.decodeName (P.mixCode W)).ForcesEq (P.decodeName x) r := by
  refine PName.forcesEq_iff_forcesMem.2 ⟨forall_index_decodeName_iff
    (φ := fun c τ ↦ ∀ t ≤ r, t ≤ c → τ.ForcesMem (P.decodeName x) t) |>.2 ?_,
    forall_index_decodeName_iff
      (φ := fun c τ ↦ ∀ t ≤ r, t ≤ c → τ.ForcesMem (P.decodeName (P.mixCode W)) t) |>.2 ?_⟩
  · -- A child `⟨π, t₀⟩` of the mixture comes from `⟨π, s⟩ ∈ x₀` with `⟨r₀, x₀⟩ ∈ W`; below `r`
    -- and `t₀`, the names coded by `x₀` and `x` are forced equal.
    intro π t₀ hπ t htr htt₀
    obtain ⟨r₀, x₀, s, hrx₀, hπs, ht₀r₀, ht₀s⟩ := pair_mem_mixCode.1 hπ
    obtain ⟨j, hj, hjc⟩ := exists_child_decodeName_of_pair_mem hπs
    have hmem := PName.child_forcesMem (P.decodeName x₀) j (hjc ▸ htt₀.trans ht₀s)
    rw [hj] at hmem
    exact hmem.congr_right (hW r₀ r x₀ x hrx₀ hx t (htt₀.trans ht₀r₀) htr)
  · -- A child `⟨π, s⟩` of `x` gives the child `⟨π, t⟩` of the mixture, for each `t ≤ r, s`.
    intro π s hπ t htr hts
    obtain ⟨j, hj, hjc⟩ :=
      exists_child_decodeName_of_pair_mem (pair_mem_mixCode.2 ⟨r, x, s, hx, hπ, htr, hts⟩)
    rw [← hj]
    exact PName.child_forcesMem _ j hjc.ge

/-- **The mixture lies in the ground.** Over a transitive model `M` of ZF, the mixture of an
element of `M` is an element of `M`. -/
theorem mixCode_mem (hM : M.IsTransitive) [M ⊨ Theory.zf] (hW : W ∈ M) : P.mixCode W ∈ M := by
  refine sepCode_mem hM (hM.sUnion_mem (hM.sUnion_mem (hM.sUnion_mem hW))) ?_
  -- The entries of the tuples below are `t`, `π`, and then `r`, `x` and `s`.
  have h : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∃ r x s : M,
      pair (r : ZFSet.{u}) x ∈ W ∧ pair (v 1 : ZFSet.{u}) s ∈ (x : ZFSet.{u}) ∧
        pair (v 0 : ZFSet.{u}) r ∈ (P.rel : ZFSet.{u}) ∧
        pair (v 0 : ZFSet.{u}) s ∈ (P.rel : ZFSet.{u})} :=
    Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      (hM.definable_pair_mem_const hW _ _).inter <| (hM.definable_pair_mem _ _ _ _).inter <|
      (P.definable_pair_mem_rel hM _ _).inter (P.definable_pair_mem_rel hM _ _)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, r, x, s, hrx, hπ, htr, hts⟩
    exact ⟨⟨r.val, r.val_mem hM⟩, ⟨x, hM.mem_of_pair_mem_right (hM.mem_trans hrx hW)⟩,
      ⟨s.val, s.val_mem hM⟩, hrx, hπ, Cond.le_def.1 htr, Cond.le_def.1 hts⟩
  · rintro ⟨r, x, s, hrx, hπ, htr, hts⟩
    exact ⟨(P.mem_carrier_of_pair_mem_rel htr).1, ⟨r, (P.mem_carrier_of_pair_mem_rel htr).2⟩, x,
      ⟨s, (P.mem_carrier_of_pair_mem_rel hts).2⟩, hrx, hπ, Cond.le_def.2 htr, Cond.le_def.2 hts⟩

/-! ### The witness principle -/

section Witness

variable {α : Type*} {n : ℕ}

/-- The condition `t` forces the formula `ψ` at the ground name coded by `x`, the last bound
variable, with the other variables assigned `v` and `xs`. -/
private def ForcesAt (ψ : Language.set.BoundedFormula α (n + 1)) (v : α → P.groundNames)
    (xs : Fin n → P.groundNames) (t : P.Cond) (x : ZFSet.{u}) : Prop :=
  ∃ (hxM : x ∈ M) (hx : P.IsNameCode x), PName.Forces P.groundNames ψ v
    (Fin.snoc xs ⟨P.decodeName x, decodeName_mem_groundNames hxM hx⟩) t

/-- The instruction `⟨t, x⟩` is kept for the witness of `φ` from the candidates `S`, ordered by
the injection `f` of `S` into an ordinal: `x ∈ S`, the condition `t` forces `φ(x)`, and it forces
the negation of `φ(y)` for every `y ∈ S` sent by `f` below `x`. -/
private def IsLeastWitness (φ : Language.set.BoundedFormula α (n + 1)) (v : α → P.groundNames)
    (xs : Fin n → P.groundNames) (S f : ZFSet.{u}) (t : P.Cond) (x : ZFSet.{u}) : Prop :=
  x ∈ S ∧ ForcesAt φ v xs t x ∧ ∀ y ∈ S, (∃ a b, pair y a ∈ f ∧ pair x b ∈ f ∧ a ∈ b) →
    ForcesAt φ.not v xs t y

/-- Two kept instructions with compatible conditions have the same name code. -/
private theorem IsLeastWitness.eq {φ : Language.set.BoundedFormula α (n + 1)}
    {v : α → P.groundNames} {xs : Fin n → P.groundNames} {S f : ZFSet.{u}} {o : Ordinal.{u}}
    (hf : IsInjFunc S o.toZFSet f) {t t' t'' : P.Cond} {x x' : ZFSet.{u}}
    (hx : IsLeastWitness φ v xs S f t x) (hx' : IsLeastWitness φ v xs S f t' x')
    (ht : t'' ≤ t) (ht' : t'' ≤ t') : x = x' := by
  -- If the position of `x` were before that of `x'`, the condition `t''` would force both `φ(x)`
  -- and its negation; and symmetrically.
  have key {t₁ t₂ : P.Cond} {x₁ x₂ : ZFSet.{u}} (h₁ : IsLeastWitness φ v xs S f t₁ x₁)
      (h₂ : IsLeastWitness φ v xs S f t₂ x₂) (ht₁ : t'' ≤ t₁) (ht₂ : t'' ≤ t₂) {a b : ZFSet.{u}}
      (ha : pair x₁ a ∈ f) (hb : pair x₂ b ∈ f) : a ∉ b := fun hab ↦ by
    obtain ⟨_, _, hF⟩ := h₁.2.1
    obtain ⟨_, _, hF'⟩ := h₂.2.2 x₁ h₁.1 ⟨a, b, ha, hb, hab⟩
    exact (PName.forces_not _).1 hF' t'' ht₂ (hF.mono ht₁)
  obtain ⟨a, ha, hxa⟩ := hf.isFunc.exists_mem hx.1
  obtain ⟨b, hb, hxb⟩ := hf.isFunc.exists_mem hx'.1
  rcases ((isOrdinal_toZFSet o).mem ha).mem_trichotomous ((isOrdinal_toZFSet o).mem hb) with
    hab | rfl | hba
  · exact (key hx hx' ht ht' hxa hxb hab).elim
  · exact hf.eq_of_pair_mem hxa hxb
  · exact (key hx' hx ht' ht hxb hxa hba).elim

/-- Below a condition `r` some condition of a kept instruction lies, as soon as some condition
below `r` forces `φ` of a name coded in `S`: take such a candidate of least position. -/
private theorem exists_le_isLeastWitness {φ : Language.set.BoundedFormula α (n + 1)}
    {v : α → P.groundNames} {xs : Fin n → P.groundNames} {S f : ZFSet.{u}} {o : Ordinal.{u}}
    (hS : ∀ y ∈ S, y ∈ M ∧ P.IsNameCode y) (hf : IsInjFunc S o.toZFSet f) {r : P.Cond}
    (h : ∃ q ≤ r, ∃ x ∈ S, ForcesAt φ v xs q x) :
    ∃ q ≤ r, ∃ x, IsLeastWitness φ v xs S f q x := by
  set B : Set ZFSet.{u} := {b | ∃ q ≤ r, ∃ x ∈ S, pair x b ∈ f ∧ ForcesAt φ v xs q x}
  have hB : B.Nonempty := by
    obtain ⟨q, hqr, x, hxS, hF⟩ := h
    obtain ⟨b, -, hb⟩ := hf.isFunc.exists_mem hxS
    exact ⟨b, q, hqr, x, hxS, hb, hF⟩
  obtain ⟨q, hqr, x, hxS, hxb, hF⟩ := mem_wf.min_mem B hB
  refine ⟨q, hqr, x, hxS, hF, fun y hyS ⟨a, b, hya, hxb', hab⟩ ↦ ?_⟩
  obtain rfl := hf.isFunc.eq_of_pair_mem hxb' hxb
  -- A condition below `q` forcing `φ(y)` would put the position `a` of `y` in `B`, below the least.
  obtain ⟨hyM, hyc⟩ := hS y hyS
  exact ⟨hyM, hyc, (PName.forces_not _).2 fun q' hq' hF' ↦
    mem_wf.not_lt_min B ⟨q', hq'.trans hqr, y, hyS, hya, hyM, hyc, hF'⟩ hab⟩

/-- Over a transitive model `M` of ZF, the kept instructions, as elements `⟨t, x⟩`, are definable
over `M` when the candidates `S` and the injection `f` belong to `M`. -/
private theorem definable_isLeastWitness (hM : M.IsTransitive) [M ⊨ Theory.zf] [Finite α]
    (φ : Language.set.BoundedFormula α (n + 1)) (v : α → P.groundNames)
    (xs : Fin n → P.groundNames) {S f : ZFSet.{u}} (hS : S ∈ M) (hf : f ∈ M) :
    (Set.univ : Set M).Definable Language.set {w : Fin 1 → M | ∃ (t : P.Cond) (x : ZFSet.{u}),
      (w 0 : ZFSet.{u}) = pair t.val x ∧ IsLeastWitness φ v xs S f t x} := by
  -- The entries of the tuples below are `w`, then `t` and `x`, and then a candidate `y`.
  have hprec : (Set.univ : Set M).Definable Language.set
      {w : ((Fin 1 ⊕ Unit) ⊕ Unit) ⊕ Unit → M | ∃ a b : M,
        pair (w (Sum.inr ()) : ZFSet.{u}) a ∈ f ∧
          pair (w (Sum.inl (Sum.inr ())) : ZFSet.{u}) b ∈ f ∧ (a : ZFSet.{u}) ∈ (b : ZFSet.{u})} :=
    Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <|
      (hM.definable_pair_mem_const hf _ _).inter <| (hM.definable_pair_mem_const hf _ _).inter <|
      definable_mem _ _ _
  have hnot := (definable_forces_snoc (P := P) hM φ.not v xs).preimage_comp
    (![Sum.inl (Sum.inl (Sum.inr ())), Sum.inr ()] : Fin 2 → ((Fin 1 ⊕ Unit) ⊕ Unit) ⊕ Unit)
  have hforces := (definable_forces_snoc (P := P) hM φ v xs).preimage_comp
    (![Sum.inl (Sum.inr ()), Sum.inr ()] : Fin 2 → (Fin 1 ⊕ Unit) ⊕ Unit)
  have h : (Set.univ : Set M).Definable Language.set {w : Fin 1 → M | ∃ t x : M,
      (w 0 : ZFSet.{u}) = pair (t : ZFSet.{u}) x ∧ (x : ZFSet.{u}) ∈ S ∧
      (∃ (hc : (t : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (hx : P.IsNameCode x),
        PName.Forces P.groundNames φ v
          (Fin.snoc xs ⟨P.decodeName x, decodeName_mem_groundNames x.prop hx⟩) ⟨t, hc⟩) ∧
      ∀ y : M, (y : ZFSet.{u}) ∈ S →
        (∃ a b : M, pair (y : ZFSet.{u}) a ∈ f ∧ pair (x : ZFSet.{u}) b ∈ f ∧
          (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) →
        ∃ (hc : (t : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (hy : P.IsNameCode y),
          PName.Forces P.groundNames φ.not v
            (Fin.snoc xs ⟨P.decodeName y, decodeName_mem_groundNames y.prop hy⟩) ⟨t, hc⟩} :=
    Set.Definable.ofPred_exists (L := Language.set) <|
    Set.Definable.ofPred_exists (L := Language.set) <|
    (hM.definable_eq_pair _ _ _ _).inter <| (definable_mem_const hS _).inter <|
    hforces.inter <| Set.Definable.ofPred_forall (L := Language.set) <|
    (definable_mem_const hS _).ofPred_imp (hprec.ofPred_imp hnot)
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq, IsLeastWitness, ForcesAt]
  constructor
  · rintro ⟨t, x, hw, hxS, ⟨hxM, hx, hF⟩, hlt⟩
    refine ⟨⟨t.val, t.val_mem hM⟩, ⟨x, hxM⟩, hw, hxS, ⟨t.mem_carrier, hx, hF⟩, fun y hyS hyx ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hyx
    obtain ⟨_, hy, hF'⟩ := hlt y hyS ⟨a, b, ha, hb, hab⟩
    exact ⟨t.mem_carrier, hy, hF'⟩
  · rintro ⟨t, x, hw, hxS, ⟨ht, hx, hF⟩, hlt⟩
    refine ⟨⟨t, ht⟩, x, hw, hxS, ⟨x.prop, hx, hF⟩, fun y hyS ⟨a, b, ha, hb, hab⟩ ↦ ?_⟩
    have hyM := hM.mem_trans hyS hS
    obtain ⟨_, hy, hF'⟩ := hlt ⟨y, hyM⟩ hyS
      ⟨⟨a, hM.mem_of_pair_mem_right (hM.mem_trans ha hf)⟩,
        ⟨b, hM.mem_of_pair_mem_right (hM.mem_trans hb hf)⟩, ha, hb, hab⟩
    exact ⟨hyM, hy, hF'⟩

/-- **The witness principle.** Let `M` be a transitive model of ZFC, `P` a preorder coded in `M`,
`φ` a bounded formula of set theory with its free variables assigned the ground names `v` and its
bound variables other than the last one the ground names `xs`, and `S ∈ M` a set of name codes.
There is one ground name `σ` with the following property: every condition `p` below which the
conditions forcing `φ(τ)` for some name `τ` coded by an element of `S` are dense forces `φ(σ)`,
the quantifiers ranging over the ground names. The name `σ` does not depend on `p`. -/
theorem exists_forall_forces_of_forall_exists_mem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (hC : M ⊨ set.choice) [Finite α] (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) {S : ZFSet.{u}} (hS : S ∈ M)
    (hSc : ∀ x ∈ S, P.IsNameCode x) :
    ∃ σ : P.groundNames, ∀ p : P.Cond,
      (∀ r ≤ p, ∃ q ≤ r, ∃ τ : P.groundNames, (∃ x ∈ S, P.decodeName x = τ) ∧
        PName.Forces P.groundNames φ v (Fin.snoc xs τ) q) →
      PName.Forces P.groundNames φ v (Fin.snoc xs σ) p := by
  obtain ⟨o, -, f, hfM, hf⟩ := hM.exists_mem_isInjFunc_toZFSet hC hS
  -- The kept instructions form a set `W` of the ground; its mixture is the witness.
  set W := (prod (P.carrier : ZFSet.{u}) S).sep fun w ↦
    ∃ (t : P.Cond) (x : ZFSet.{u}), w = pair t.val x ∧ IsLeastWitness φ v xs S f t x
  have hW {t : P.Cond} {x : ZFSet.{u}} : pair t.val x ∈ W ↔ IsLeastWitness φ v xs S f t x := by
    refine mem_sep.trans ⟨fun ⟨_, t', x', he, h⟩ ↦ ?_, fun h ↦ ⟨pair_mem_prod.2
      ⟨t.mem_carrier, h.1⟩, t, x, rfl, h⟩⟩
    obtain ⟨ht, rfl⟩ := pair_inj.1 he
    exact Cond.ext ht ▸ h
  have hWM : W ∈ M :=
    hM.sep_mem_of_definable (definable_isLeastWitness hM φ v xs hS hfM)
      (hM.prod_mem P.carrier.prop hS)
  have hμ : P.IsNameCode (P.mixCode W) := isNameCode_mixCode fun r x h ↦ by
    obtain ⟨-, t, x', he, hL⟩ := mem_sep.1 h
    obtain ⟨-, rfl⟩ := pair_inj.1 he
    exact hSc x hL.1
  refine ⟨⟨P.decodeName (P.mixCode W), decodeName_mem_groundNames (mixCode_mem hM hWM) hμ⟩,
    fun p hp ↦ PName.forces_iff_dense.2 fun r hr ↦ ?_⟩
  obtain ⟨q, hqr, τ, ⟨x, hxS, hx⟩, hF⟩ := hp r hr
  obtain rfl : τ = ⟨P.decodeName x, decodeName_mem_groundNames (hM.mem_trans hxS hS) (hSc x hxS)⟩ :=
    Subtype.ext hx.symm
  obtain ⟨q₀, hq₀, x₀, hL⟩ := exists_le_isLeastWitness
    (fun y hy ↦ ⟨hM.mem_trans hy hS, hSc y hy⟩) hf
    ⟨q, hqr, x, hxS, hM.mem_trans hxS hS, hSc x hxS, hF⟩
  -- Below `q₀`, the mixture is forced equal to the name coded by `x₀`, a witness at `q₀`.
  have heq := forcesEq_decodeName_mixCode (W := W) (fun _ _ _ _ h h' _ ht ht' ↦ by
    obtain rfl := (hW.1 h).eq hf (hW.1 h') ht ht'
    exact PName.forcesEq_self _ _) (hW.2 hL)
  obtain ⟨_, _, hF₀⟩ := hL.2.1
  exact ⟨q₀, hq₀, hF₀.of_forall_forcesEq (fun _ ↦ PName.forcesEq_self _ _)
    (PName.forcesEq_snoc (fun _ ↦ PName.forcesEq_self _ _) (PName.forcesEq_comm.1 heq))⟩

/-- **The witness principle for a quantifier bounded by a ground name.** Let `M` be a transitive
model of ZFC, `P` a preorder coded in `M`, `φ` a bounded formula of set theory with its free
variables assigned the ground names `v` and its bound variables other than the last one the
ground names `xs`, and `τ` a ground name. There is one ground name `σ` with the following
property: every condition `p` below which the conditions `q` forcing both `π ∈ τ` and `φ(π)`, for
some ground name `π`, are dense forces `φ(σ)`, the quantifiers ranging over the ground names. The
name `σ` does not depend on `p`. -/
theorem exists_forall_forces_of_forall_exists_forcesMem (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (hC : M ⊨ set.choice) [Finite α] (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) (τ : P.groundNames) :
    ∃ σ : P.groundNames, ∀ p : P.Cond,
      (∀ r ≤ p, ∃ q ≤ r, ∃ π : P.groundNames, π.val.ForcesMem τ.val q ∧
        PName.Forces P.groundNames φ v (Fin.snoc xs π) q) →
      PName.Forces P.groundNames φ v (Fin.snoc xs σ) p := by
  rcases τ with ⟨_, hτ⟩
  obtain ⟨c, hcM, hc, rfl⟩ := mem_groundNames_iff.1 hτ
  -- The witnesses can be drawn from the first entries of the pairs in the code `c` of `τ`.
  obtain ⟨σ, hσ⟩ := exists_forall_forces_of_forall_exists_mem hM hC φ v xs
    (hM.sep_mem_of_definable (definable_isNameCode hM) (hM.sUnion_mem (hM.sUnion_mem hcM)))
    (S := (⋃₀ ⋃₀ c).sep P.IsNameCode) fun x hx ↦ (mem_sep.1 hx).2
  refine ⟨σ, fun p hp ↦ hσ p fun r hr ↦ ?_⟩
  obtain ⟨q, hqr, π, hπ, hF⟩ := hp r hr
  obtain ⟨q', hq', j, -, heq⟩ := PName.forcesMem_iff.1 hπ q le_rfl
  obtain ⟨y, hy, hyj⟩ := exists_pair_mem_of_decodeName j
  rw [← hyj] at heq
  have hyc := (hc.of_pair_mem hy).1
  refine ⟨q', hq'.trans hqr, ⟨P.decodeName y, decodeName_mem_groundNames
    (hM.mem_of_pair_mem_left (hM.mem_trans hy hcM)) hyc⟩, ⟨y, mem_sep.2 ⟨mem_sUnion_of_mem
      (mem_singleton.2 rfl) (mem_sUnion_of_mem (singleton_mem_pair _ _) hy), hyc⟩, rfl⟩, ?_⟩
  exact (hF.mono hq').of_forall_forcesEq (fun _ ↦ PName.forcesEq_self _ _)
    (PName.forcesEq_snoc (fun _ ↦ PName.forcesEq_self _ _) heq)

/-- Over a transitive model `M` of ZF, Collection in `M` bounds the witnesses of `φ`: some set
`S ∈ M` of name codes contains, for each condition `q` forcing `φ(τ)` at some ground name `τ`, the
code of a ground name `σ` with `q ⊩ φ(σ)`. -/
private theorem exists_mem_forall_forces_exists_mem_forcesAt (hM : M.IsTransitive)
    [M ⊨ Theory.zf] [Finite α] (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    ∃ S ∈ M, (∀ x ∈ S, P.IsNameCode x) ∧ ∀ (q : P.Cond) (τ : P.groundNames),
      PName.Forces P.groundNames φ v (Fin.snoc xs τ) q → ∃ x ∈ S, ForcesAt φ v xs q x := by
  -- Collect in `M`, for each condition `q` forcing `φ` at some ground name, the code `x` of such a
  -- name; the relation is definable by the definability of forcing.
  have hR : (Set.univ : Set M).Definable Language.set {w : Fin 2 → M |
      ∃ q : P.Cond, (w 0 : ZFSet.{u}) = q.val ∧ ForcesAt φ v xs q (w 1)} := by
    convert definable_forces_snoc (P := P) hM φ v xs using 1
    ext w
    simp only [Set.mem_ofPred_eq, ForcesAt]
    constructor
    · rintro ⟨⟨q, hq⟩, rfl, _, hx, hF⟩
      exact ⟨hq, hx, hF⟩
    · rintro ⟨hc, hx, hF⟩
      exact ⟨⟨w 0, hc⟩, rfl, (w 1).prop, hx, hF⟩
  obtain ⟨b, hbM, hb⟩ := hM.exists_mem_forall_exists_mem_of_definable
    (R := fun c x ↦ ∃ q : P.Cond, c = q.val ∧ ForcesAt φ v xs q x) hR P.carrier.prop
  refine ⟨b.sep P.IsNameCode, hM.sep_mem_of_definable (definable_isNameCode hM) hbM,
    fun x hx ↦ (mem_sep.1 hx).2, fun q ⟨τ, hτ⟩ hF ↦ ?_⟩
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hτ
  obtain ⟨y, hyb, q', hq', hy⟩ := hb q.val q.mem_carrier ⟨x, hxM, q, rfl, hxM, hx, hF⟩
  obtain rfl : q = q' := Cond.ext hq'
  exact ⟨y, mem_sep.2 ⟨hyb, hy.2.1⟩, hy⟩

/-- The witness principle for a formula with finitely many free variables. -/
private theorem exists_forall_forces_of_forces_ex_of_finite (hM : M.IsTransitive)
    [M ⊨ Theory.zf] (hC : M ⊨ set.choice) [Finite α] (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    ∃ σ : P.groundNames, ∀ p : P.Cond, PName.Forces P.groundNames φ.ex v xs p →
      PName.Forces P.groundNames φ v (Fin.snoc xs σ) p := by
  obtain ⟨S, hSM, hSc, hS⟩ := exists_mem_forall_forces_exists_mem_forcesAt hM φ v xs
  obtain ⟨σ, hσ⟩ := exists_forall_forces_of_forall_exists_mem hM hC φ v xs hSM hSc
  refine ⟨σ, fun p hp ↦ hσ p fun r hr ↦ ?_⟩
  obtain ⟨q, hqr, τ, hF⟩ := (PName.forces_ex φ).1 hp r hr
  obtain ⟨x, hxS, hxM, hx, hFx⟩ := hS q τ hF
  exact ⟨q, hqr, ⟨P.decodeName x, decodeName_mem_groundNames hxM hx⟩, ⟨x, hxS, rfl⟩, hFx⟩

/-- **The witness principle for an unbounded quantifier.** Let `M` be a transitive model of ZFC,
`P` a preorder coded in `M`, and `φ` a bounded formula of set theory with its free variables
assigned the ground names `v` and its bound variables other than the last one the ground names
`xs`. There is one ground name `σ` such that every condition forces `∃ x, φ(x)` exactly when it
forces `φ(σ)`, the quantifiers ranging over the ground names. -/
theorem exists_forall_forces_ex_iff (hM : M.IsTransitive) [M ⊨ Theory.zf]
    (hC : M ⊨ set.choice) (φ : Language.set.BoundedFormula α (n + 1)) (v : α → P.groundNames)
    (xs : Fin n → P.groundNames) :
    ∃ σ : P.groundNames, ∀ p : P.Cond,
      PName.Forces P.groundNames φ.ex v xs p ↔
        PName.Forces P.groundNames φ v (Fin.snoc xs σ) p := by
  classical
  -- Only the finitely many free variables occurring in `φ` matter.
  obtain ⟨σ, hσ⟩ := exists_forall_forces_of_forces_ex_of_finite hM hC (φ.restrictFreeVar id)
    (v ∘ (↑)) xs
  have h {ys : Fin (n + 1) → P.groundNames} {q : P.Cond} :
      PName.Forces P.groundNames (φ.restrictFreeVar id) (v ∘ (↑)) ys q ↔
        PName.Forces P.groundNames φ v ys q :=
    PName.forces_restrictFreeVar (f := id) (v := v ∘ (↑)) v (fun _ ↦ rfl) ys
  refine ⟨σ, fun p ↦ ⟨fun hp ↦ h.1 (hσ p ?_),
    fun hp ↦ (PName.forces_ex φ).2 fun r hr ↦ ⟨r, le_rfl, σ, hp.mono hr⟩⟩⟩
  rw [PName.forces_ex] at hp ⊢
  simpa only [h] using hp

end Witness

end TauCeti.Forcing.CodedPreorder
