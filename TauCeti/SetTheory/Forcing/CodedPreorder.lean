/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Pair
public import TauCeti.Order.PFilter

/-!
# Preorders of forcing conditions coded in a set

A forcing notion of a transitive ground model `M` is given inside `M` by two sets: a set `C ∈ M`
of conditions and a set `R ∈ M` of Kuratowski ordered pairs, with `⟨p, q⟩ ∈ R` meaning that `p`
is a stronger condition than `q`. A `TauCeti.Forcing.CodedPreorder M` records these two codes,
together with the requirements that `R` is a relation on `C` which is reflexive and transitive.

Its *external* condition type `TauCeti.Forcing.CodedPreorder.Cond` has the elements of `C` as its
terms and carries the preorder decoded from `R`. The codes and the decoded preorder are kept
apart: the codes are elements of `M`, on which formulas of set theory are evaluated in `M`, while
the condition type is an ordinary Lean preorder, on which the order-theoretic notions of forcing
(density, filters, antichains) are stated. A set `X` decodes to the set
`TauCeti.Forcing.CodedPreorder.decode X` of conditions belonging to it; every set of conditions is
the decoding of a subset of `C`, but only those coded by an element of `M` are visible to `M`.

The elementary order assertions used by genericity are written as formulas of the language of set
theory in the codes, and are absolute: for a transitive `M`, the formula holds in `M` exactly when
the decoded assertion holds of the condition type. This is proved for being a preorder
(`TauCeti.Forcing.CodedPreorder.realize_preorderFormula`), for density, for lower and upper sets,
for downward directedness and filters, for compatibility of two conditions, for antichains of
pairwise incompatible conditions, and for predensity. In particular a set of conditions coded in
`M` that `M` regards as dense is dense, and conversely, and similarly for filters and antichains.
Genericity over `M` quantifies over the dense sets coded in `M`; by these results it can be stated
either inside `M` or for the condition type.

## Main declarations

* `TauCeti.Forcing.CodedPreorder M`: a preorder coded in the set `M`.
* `TauCeti.Forcing.CodedPreorder.Cond`: its external condition type, a preorder
  characterized by `TauCeti.Forcing.CodedPreorder.Cond.le_def`.
* `TauCeti.Forcing.CodedPreorder.decode`: the set of conditions belonging to a set.
* `TauCeti.Forcing.CodedPreorder.realize_preorderFormula`: two elements of a transitive set `M`
  satisfy in `M` the formula saying they code a preorder exactly when they are the codes of a
  `TauCeti.Forcing.CodedPreorder M`.
* `TauCeti.Forcing.CodedPreorder.realize_denseFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_lowerFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_upperFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_directedFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_filterFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_antichainFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_predenseFormula`: absoluteness of density, of being a
  lower or an upper set, of directedness, of being a filter, of being an antichain and of
  predensity, for the decoding of an element of a transitive set.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter IV (relativization to transitive models and absoluteness) and Chapter VII (forcing
  notions in a transitive model and generic filters over it).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

universe u

namespace TauCeti.Forcing

open FirstOrder Language Structure BoundedFormula ZFSet

/-- A preorder coded in a set `M`: the code `carrier ∈ M` of a set of conditions and the code
`rel ∈ M` of the order, a set of Kuratowski ordered pairs of conditions, `⟨p, q⟩ ∈ rel` meaning
`p ≤ q`, which is reflexive and transitive. -/
@[ext]
structure CodedPreorder (M : ZFSet.{u}) where
  /-- The code of the set of conditions. -/
  carrier : M
  /-- The code of the order: the set of ordered pairs `⟨p, q⟩` of conditions with `p ≤ q`. -/
  rel : M
  /-- The order is a relation on the conditions. -/
  rel_subset : (rel : ZFSet.{u}) ⊆ prod carrier carrier
  /-- The order is reflexive. -/
  pair_mem_rel_refl : ∀ p ∈ (carrier : ZFSet.{u}), pair p p ∈ (rel : ZFSet.{u})
  /-- The order is transitive. -/
  pair_mem_rel_trans : ∀ p q r, pair p q ∈ (rel : ZFSet.{u}) → pair q r ∈ (rel : ZFSet.{u}) →
    pair p r ∈ (rel : ZFSet.{u})

namespace CodedPreorder

variable {M : ZFSet.{u}} (P : CodedPreorder M)

/-- The two entries of a pair in the order of a coded preorder are conditions. -/
theorem mem_carrier_of_pair_mem_rel {p q : ZFSet.{u}} (h : pair p q ∈ (P.rel : ZFSet.{u})) :
    p ∈ (P.carrier : ZFSet.{u}) ∧ q ∈ (P.carrier : ZFSet.{u}) :=
  pair_mem_prod.1 (P.rel_subset h)

/-- The external condition type of a coded preorder: the elements of its set of conditions. -/
@[ext]
structure Cond where
  /-- The set that is the condition. -/
  val : ZFSet.{u}
  /-- A condition belongs to the set of conditions. -/
  mem_carrier : val ∈ (P.carrier : ZFSet.{u})

/-- The preorder of conditions decoded from the order of a coded preorder. -/
instance : Preorder P.Cond where
  le p q := pair p.val q.val ∈ (P.rel : ZFSet.{u})
  le_refl p := P.pair_mem_rel_refl _ p.mem_carrier
  le_trans _ _ _ := P.pair_mem_rel_trans _ _ _

variable {P}

/-- A condition is stronger than another when their ordered pair belongs to the code of the
order. -/
theorem Cond.le_def {p q : P.Cond} : p ≤ q ↔ pair p.val q.val ∈ (P.rel : ZFSet.{u}) :=
  Iff.rfl

/-- In a transitive set, the conditions of a coded preorder are elements of the set. -/
theorem Cond.val_mem (hM : M.IsTransitive) (p : P.Cond) : p.val ∈ M :=
  hM.mem_trans p.mem_carrier P.carrier.prop

variable (P) in
/-- The set of conditions of a coded preorder that belong to a set `X`. When `X` is an element of
the ground, this is a set of conditions coded in the ground. -/
def decode (X : ZFSet.{u}) : Set P.Cond :=
  {p | p.val ∈ X}

/-- A condition belongs to the decoding of `X` exactly when it is an element of `X`. -/
@[simp]
theorem mem_decode {X : ZFSet.{u}} {p : P.Cond} : p ∈ P.decode X ↔ p.val ∈ X :=
  Iff.rfl

/-- The set of conditions decodes to the set of all conditions. -/
@[simp]
theorem decode_carrier : P.decode P.carrier = Set.univ :=
  Set.eq_univ_of_forall fun p ↦ p.mem_carrier

/-- Two subsets of the set of conditions are equal exactly when they decode to the same set of
conditions. -/
theorem decode_inj {X Y : ZFSet.{u}} (hX : X ⊆ P.carrier) (hY : Y ⊆ P.carrier) :
    P.decode X = P.decode Y ↔ X = Y := by
  refine ⟨fun h ↦ ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, fun h ↦ h ▸ rfl⟩
  · exact (Set.ext_iff.1 h ⟨z, hX hz⟩).1 hz
  · exact (Set.ext_iff.1 h ⟨z, hY hz⟩).2 hz

variable (P) in
/-- Every set of conditions is the decoding of a subset of the set of conditions. Only the sets of
conditions decoded from an element of the ground are coded in the ground. -/
theorem exists_subset_decode_eq (S : Set P.Cond) :
    ∃ X ⊆ (P.carrier : ZFSet.{u}), P.decode X = S := by
  classical
  refine ⟨(P.carrier : ZFSet.{u}).sep fun x ↦ ∃ h, (⟨x, h⟩ : P.Cond) ∈ S,
    fun z hz ↦ (mem_sep.1 hz).1, Set.ext fun p ↦ ?_⟩
  simp only [mem_decode, mem_sep]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨p.mem_carrier, p.mem_carrier, h⟩⟩

/-! ### Formulas in the codes and their absoluteness

The formulas below have their free variables indexed by `Fin 2`, `Fin 3` or `Fin 4`: variable `0`
is the set of conditions, variable `1` the order, and the remaining variables the sets or the
conditions the assertion is about. Their quantifiers range over the conditions, which keeps them
absolute for transitive sets. -/

section Formulas

/-- A quantifier over the elements of the set of conditions is a quantifier over conditions. -/
private theorem forall_mem_carrier_iff {φ : ZFSet.{u} → Prop} :
    (∀ a ∈ (P.carrier : ZFSet.{u}), φ a) ↔ ∀ p : P.Cond, φ p.val :=
  ⟨fun h p ↦ h _ p.mem_carrier, fun h a ha ↦ h ⟨a, ha⟩⟩

private theorem exists_mem_carrier_iff {φ : ZFSet.{u} → Prop} :
    (∃ a ∈ (P.carrier : ZFSet.{u}), φ a) ↔ ∃ p : P.Cond, φ p.val :=
  ⟨fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩, fun ⟨p, h⟩ ↦ ⟨_, p.mem_carrier, h⟩⟩

/-- The formula saying that `R` (variable `1`) codes a preorder on `C` (variable `0`): every
element of `R` is an ordered pair of elements of `C`, `R` is reflexive on `C`, and `R` is
transitive. -/
def preorderFormula : Language.set.Formula (Fin 2) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 1)) ⟹
      ∃' (mem.boundedFormula₂ &1 (var (Sum.inl 0)) ⊓ ∃' (mem.boundedFormula₂ &2 (var (Sum.inl 0)) ⊓
        BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inr 0] set.pairFormula))) ⊓
    ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 0, Sum.inl 1] set.pairMemFormula) ⊓
    ∀' ∀' ∀' (
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 1] set.pairMemFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl 1] set.pairMemFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 2, Sum.inl 1] set.pairMemFormula)

/-- Two elements of a transitive set `M` satisfy in `M` the formula saying that they code a
preorder exactly when they are the codes of a preorder coded in `M`. -/
theorem realize_preorderFormula (hM : M.IsTransitive) (v : Fin 2 → M) :
    preorderFormula.Realize v ↔ ∃ P : CodedPreorder M, P.carrier = v 0 ∧ P.rel = v 1 := by
  rw [preorderFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    hM.realize_pairFormula, Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply,
    realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
    relMap_mem_coe, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons, Subtype.exists, Subtype.forall, exists_prop,
    and_assoc]
  simp only [hM.forall_mem_imp_iff_forall_mem (v 1).prop,
    hM.forall_mem_imp_iff_forall_mem (v 0).prop, hM.exists_mem_and_iff_exists_mem (v 0).prop,
    ← mem_prod, ← subset_def]
  refine ⟨fun ⟨hsub, hrefl, htrans⟩ ↦ ⟨⟨v 0, v 1, hsub, hrefl, fun p q r hpq hqr ↦ ?_⟩, rfl, rfl⟩,
    ?_⟩
  · have hpq' := pair_mem_prod.1 (hsub hpq)
    exact htrans p (hM.mem_trans hpq'.1 (v 0).prop) q (hM.mem_trans hpq'.2 (v 0).prop) r
      (hM.mem_trans (pair_mem_prod.1 (hsub hqr)).2 (v 0).prop) hpq hqr
  · rintro ⟨P, h₀, h₁⟩
    rw [← h₀, ← h₁]
    exact ⟨P.rel_subset, P.pair_mem_rel_refl, fun p _ q _ r _ ↦ P.pair_mem_rel_trans p q r⟩

/-- The formula saying that the conditions in `X` (variable `2`) are dense: below every condition
lies a condition in `X`. -/
def denseFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
    ∃' (mem.boundedFormula₂ &1 (var (Sum.inl 0)) ⊓ mem.boundedFormula₂ &1 (var (Sum.inl 2)) ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl 1] set.pairMemFormula))

/-- **Absoluteness of density**: in a transitive set, the conditions coded by `X` are dense in the
sense of the set exactly when they are dense. -/
theorem realize_denseFormula (hM : M.IsTransitive) (X : M) :
    denseFormula.Realize ![P.carrier, P.rel, X] ↔ IsCoinitial (P.decode X) := by
  rw [denseFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply, realize_rel₂, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, relMap_mem_coe, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Subtype.exists, Subtype.forall, exists_prop, and_assoc,
    hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    hM.exists_mem_and_iff_exists_mem P.carrier.prop, forall_mem_carrier_iff, exists_mem_carrier_iff,
    IsCoinitial, mem_decode, Cond.le_def]

/-- The formula saying that the conditions in `X` (variable `2`) form a lower set: a condition
stronger than a condition in `X` is in `X`. -/
def lowerFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹ ∀' (mem.boundedFormula₂ &1 (var (Sum.inl 0)) ⟹
    BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl 1] set.pairMemFormula ⟹
      mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⟹ mem.boundedFormula₂ &1 (var (Sum.inl 2))))

/-- In a transitive set, the conditions coded by `X` form a lower set in the sense of the set
exactly when they form a lower set. -/
theorem realize_lowerFormula (hM : M.IsTransitive) (X : M) :
    lowerFormula.Realize ![P.carrier, P.rel, X] ↔ IsLowerSet (P.decode X) := by
  rw [lowerFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply, realize_rel₂, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, relMap_mem_coe, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Subtype.forall, hM.forall_mem_imp_iff_forall_mem P.carrier.prop, forall_mem_carrier_iff,
    IsLowerSet, mem_decode, Cond.le_def]

/-- The formula saying that the conditions in `X` (variable `2`) form an upper set: a condition
weaker than a condition in `X` is in `X`. -/
def upperFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹ ∀' (mem.boundedFormula₂ &1 (var (Sum.inl 0)) ⟹
    BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 1] set.pairMemFormula ⟹
      mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⟹ mem.boundedFormula₂ &1 (var (Sum.inl 2))))

/-- In a transitive set, the conditions coded by `X` form an upper set in the sense of the set
exactly when they form an upper set. -/
theorem realize_upperFormula (hM : M.IsTransitive) (X : M) :
    upperFormula.Realize ![P.carrier, P.rel, X] ↔ IsUpperSet (P.decode X) := by
  rw [upperFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply, realize_rel₂, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, relMap_mem_coe, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Subtype.forall, hM.forall_mem_imp_iff_forall_mem P.carrier.prop, forall_mem_carrier_iff,
    IsUpperSet, mem_decode, Cond.le_def]

/-- The formula saying that the conditions in `X` (variable `2`) are downward directed: any two
conditions in `X` have a common strengthening in `X`. -/
def directedFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹ mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⟹
    ∀' (mem.boundedFormula₂ &1 (var (Sum.inl 0)) ⟹ mem.boundedFormula₂ &1 (var (Sum.inl 2)) ⟹
      ∃' (mem.boundedFormula₂ &2 (var (Sum.inl 0)) ⊓ mem.boundedFormula₂ &2 (var (Sum.inl 2)) ⊓
        BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 0, Sum.inl 1] set.pairMemFormula ⊓
        BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 1, Sum.inl 1] set.pairMemFormula)))

/-- In a transitive set, the conditions coded by `X` are downward directed in the sense of the set
exactly when they are downward directed. -/
theorem realize_directedFormula (hM : M.IsTransitive) (X : M) :
    directedFormula.Realize ![P.carrier, P.rel, X] ↔ DirectedOn (· ≥ ·) (P.decode X) := by
  rw [directedFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply, realize_rel₂, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, relMap_mem_coe, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Subtype.exists, Subtype.forall, exists_prop, and_assoc,
    hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    hM.exists_mem_and_iff_exists_mem P.carrier.prop, forall_mem_carrier_iff, exists_mem_carrier_iff,
    DirectedOn, mem_decode, Cond.le_def, ge_iff_le]

/-- The formula saying that some condition is in `X` (variable `2`). -/
def nonemptyFormula : Language.set.Formula (Fin 3) :=
  ∃' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⊓ mem.boundedFormula₂ &0 (var (Sum.inl 2)))

/-- In a transitive set, some condition is in `X` in the sense of the set exactly when the set of
conditions coded by `X` is nonempty. -/
theorem realize_nonemptyFormula (hM : M.IsTransitive) (X : M) :
    nonemptyFormula.Realize ![P.carrier, P.rel, X] ↔ (P.decode X).Nonempty := by
  rw [nonemptyFormula, Formula.Realize]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply, realize_rel₂, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, relMap_mem_coe, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.Fin.snoc_vecEmpty, Subtype.exists, exists_prop,
    hM.exists_mem_and_iff_exists_mem P.carrier.prop, exists_mem_carrier_iff, Set.Nonempty,
    mem_decode]

/-- The formula saying that the conditions in `X` (variable `2`) form a filter: they are
nonempty, downward directed and an upper set. -/
def filterFormula : Language.set.Formula (Fin 3) :=
  nonemptyFormula ⊓ directedFormula ⊓ upperFormula

/-- **Absoluteness of filters**: in a transitive set, the conditions coded by `X` form a filter in
the sense of the set exactly when they form a filter. -/
theorem realize_filterFormula (hM : M.IsTransitive) (X : M) :
    filterFormula.Realize ![P.carrier, P.rel, X] ↔ Order.IsPFilter (P.decode X) := by
  rw [filterFormula, Formula.realize_inf, Formula.realize_inf, realize_nonemptyFormula hM,
    realize_directedFormula hM, realize_upperFormula hM, Order.isPFilter_iff, and_assoc]

/-- The formula saying that the conditions `p` (variable `2`) and `q` (variable `3`) are
compatible: they have a common strengthening. -/
def compatibleFormula : Language.set.Formula (Fin 4) :=
  ∃' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 2, Sum.inl 1] set.pairMemFormula ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 3, Sum.inl 1] set.pairMemFormula)

/-- In a transitive set, `p` and `q` are compatible in the sense of the set exactly when some
element of the set of conditions is below both of them. -/
theorem realize_compatibleFormula (hM : M.IsTransitive) (v : Fin 4 → M) :
    compatibleFormula.Realize v ↔ ∃ r ∈ (v 0 : ZFSet.{u}),
      pair r (v 2 : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧
        pair r (v 3 : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) := by
  rw [compatibleFormula, Formula.Realize]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula,
    Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply, realize_rel₂, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, relMap_mem_coe, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.Fin.snoc_vecEmpty, Subtype.exists, exists_prop,
    and_assoc]
  exact hM.exists_mem_and_iff_exists_mem (v 0).prop

/-- The formula saying that the conditions in `A` (variable `2`) form an antichain: two distinct
conditions in `A` are incompatible. -/
def antichainFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹ mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⟹
    ∀' (mem.boundedFormula₂ &1 (var (Sum.inl 0)) ⟹ mem.boundedFormula₂ &1 (var (Sum.inl 2)) ⟹
      ∼(&0 =' &1) ⟹
      ∼(BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
        compatibleFormula)))

/-- **Absoluteness of antichains**: in a transitive set, the conditions coded by `A` form an
antichain of pairwise incompatible conditions in the sense of the set exactly when they do. -/
theorem realize_antichainFormula (hM : M.IsTransitive) (A : M) :
    antichainFormula.Realize ![P.carrier, P.rel, A] ↔
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) := by
  rw [antichainFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    Formula.boundedFormula_realize_relabel, realize_compatibleFormula hM,
    Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply, realize_rel₂, realize_bdEqual,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, relMap_mem_coe,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.Fin.snoc_vecEmpty,
    Matrix.Fin.snoc_vecCons, Subtype.forall, Subtype.mk.injEq,
    hM.forall_mem_imp_iff_forall_mem P.carrier.prop, forall_mem_carrier_iff, exists_mem_carrier_iff,
    IsAntichain, Set.Pairwise, mem_decode, Cond.le_def, Cond.ext_iff, ne_eq, Pi.compl_apply,
    compl_iff_not]

/-- The formula saying that the conditions in `A` (variable `2`) are predense: every condition is
compatible with a condition in `A`. -/
def predenseFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
    ∃' (mem.boundedFormula₂ &1 (var (Sum.inl 0)) ⊓ mem.boundedFormula₂ &1 (var (Sum.inl 2)) ⊓
      BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
        compatibleFormula))

/-- **Absoluteness of predensity**: in a transitive set, the conditions coded by `A` are predense
in the sense of the set exactly when every condition is compatible with one of them. -/
theorem realize_predenseFormula (hM : M.IsTransitive) (A : M) :
    predenseFormula.Realize ![P.carrier, P.rel, A] ↔
      ∀ p : P.Cond, ∃ q ∈ P.decode A, ∃ r, r ≤ p ∧ r ≤ q := by
  rw [predenseFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, Formula.boundedFormula_realize_relabel,
    realize_compatibleFormula hM, Matrix.empty_eq (default : Fin 0 → M), Function.comp_apply,
    realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
    relMap_mem_coe, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons, Subtype.exists, Subtype.forall, exists_prop,
    and_assoc, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    hM.exists_mem_and_iff_exists_mem P.carrier.prop, forall_mem_carrier_iff, exists_mem_carrier_iff,
    mem_decode, Cond.le_def]

end Formulas

end CodedPreorder

end TauCeti.Forcing
