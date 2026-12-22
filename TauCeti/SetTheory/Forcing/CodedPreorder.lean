/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Pair
public import TauCeti.Order.PFilter
import TauCeti.Data.Fin.VecNotation
import TauCeti.SetTheory.ZFC.Basic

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
pairwise incompatible conditions, for predensity, and for regular cuts, the elements of the
regular-open completion. In particular a set of conditions coded in `M` that `M` regards as dense
is dense, and conversely, and similarly for filters, antichains and regular cuts. Further formulas
code the pseudocomplement of a set of conditions and the union and the intersection of the regular
cuts in a set, from which `M` computes the Boolean operations of the regular-open completion: the
complement of a regular cut is its pseudocomplement, and the join of regular cuts is the double
pseudocomplement of their union.
Genericity over `M` quantifies over the dense sets coded in `M`; by these results, which coded sets
are dense can be decided either inside `M` or in the condition type.

## Main declarations

* `TauCeti.Forcing.CodedPreorder M`: a preorder coded in the set `M`.
* `TauCeti.Forcing.CodedPreorder.Cond`: its external condition type, a preorder
  characterized by `TauCeti.Forcing.CodedPreorder.Cond.le_def`.
* `TauCeti.Forcing.CodedPreorder.Cond.forall_mem_carrier_iff`,
  `TauCeti.Forcing.CodedPreorder.Cond.exists_mem_carrier_iff`: quantifiers over the elements of
  the set of conditions are quantifiers over the condition type.
* `TauCeti.Forcing.CodedPreorder.forall_le_iff_forall_pair_mem_rel`: over a transitive set, a
  quantifier over the strengthenings of a condition is a quantifier over the elements of the set.
* `TauCeti.Forcing.CodedPreorder.decode`: the set of conditions belonging to a set.
* `TauCeti.Forcing.CodedPreorder.realize_preorderFormula`: two elements of a transitive set `M`
  satisfy in `M` the formula saying they code a preorder exactly when they are the codes of a
  `TauCeti.Forcing.CodedPreorder M`.
* `TauCeti.Forcing.CodedPreorder.realize_preorderTopFormula`: absoluteness of the formula saying
  that a relation is reflexive on a set and transitive, with a greatest element in the set.
* `TauCeti.Forcing.CodedPreorder.realize_compatibleFormula_cond`: absoluteness of compatibility of
  two conditions.
* `TauCeti.Forcing.CodedPreorder.realize_denseFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_lowerFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_upperFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_directedFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_filterFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_antichainFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_predenseFormula`: absoluteness of density, of being a
  lower or an upper set, of directedness, of being a filter, of being an antichain and of
  predensity, for the decoding of an element of a transitive set.
* `TauCeti.Forcing.CodedPreorder.realize_regularFormula`: absoluteness of regular cuts.
* `TauCeti.Forcing.CodedPreorder.realize_complFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_memSUnionRegularFormula`,
  `TauCeti.Forcing.CodedPreorder.realize_memSInterRegularFormula`: the formulas computing the
  pseudocomplement of a set of conditions, and the union and the intersection of the regular cuts
  in a set.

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

/-- A universal quantifier over the elements of the set of conditions is a universal quantifier
over conditions. -/
theorem Cond.forall_mem_carrier_iff {φ : ZFSet.{u} → Prop} :
    (∀ a ∈ (P.carrier : ZFSet.{u}), φ a) ↔ ∀ p : P.Cond, φ p.val :=
  ⟨fun h p ↦ h _ p.mem_carrier, fun h a ha ↦ h ⟨a, ha⟩⟩

/-- An existential quantifier over the elements of the set of conditions is an existential
quantifier over conditions. -/
theorem Cond.exists_mem_carrier_iff {φ : ZFSet.{u} → Prop} :
    (∃ a ∈ (P.carrier : ZFSet.{u}), φ a) ↔ ∃ p : P.Cond, φ p.val :=
  ⟨fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩, fun ⟨p, h⟩ ↦ ⟨_, p.mem_carrier, h⟩⟩

/-- In a transitive set `M`, a universal quantifier over the strengthenings `r` of a condition `p`
is a universal quantifier over the elements `r` of `M` with `⟨r, p⟩` in the code of the order. -/
theorem forall_le_iff_forall_pair_mem_rel (hM : M.IsTransitive) {p : P.Cond}
    {Φ : P.Cond → Prop} {Ψ : ZFSet.{u} → Prop} (h : ∀ r : P.Cond, Φ r ↔ Ψ r.val) :
    (∀ r ≤ p, Φ r) ↔ ∀ r : M, pair (r : ZFSet.{u}) p.val ∈ (P.rel : ZFSet.{u}) → Ψ r := by
  refine ⟨fun H r hr ↦ ?_, fun H r hr ↦ (h r).2 (H ⟨r.val, r.val_mem hM⟩ (Cond.le_def.1 hr))⟩
  obtain ⟨hr', -⟩ := P.mem_carrier_of_pair_mem_rel hr
  exact (h ⟨r, hr'⟩).1 (H _ (Cond.le_def.2 hr))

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

variable (P) in
/-- Only the codes of conditions in a set matter to its decoding. -/
@[simp]
theorem decode_inter_carrier (X : ZFSet.{u}) : P.decode (X ∩ P.carrier) = P.decode X :=
  Set.ext fun p ↦ by simp [p.mem_carrier]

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
conditions the assertion is about. Most quantifiers are bounded by the set of conditions, the
order or a pair. The others, in the transitivity clause of `preorderFormula` and in the singleton
and unordered-pair equalities inside the ordered-pair formulas, range over all of `M`; they are
absolute because `M` is transitive (and, for transitivity of the order, because the order is a
relation on the set of conditions). -/

section Formulas

/-- Unfolds the satisfaction in a set of one of the formulas below: the connectives, the
relabellings and the variable assignments, down to membership between the coerced sets, with the
quantifiers over the set written as bounded quantifiers. The listed lemmas are the absoluteness and
quantifier lemmas that carry the content of each proof. -/
local macro "simp_realize" " [" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_bdEqual, Formula.boundedFormula_realize_relabel, Matrix.empty_eq (default : Fin 0 → _),
    Function.comp_apply, realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val, Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons, Subtype.exists,
    Subtype.forall, exists_prop, and_assoc, $args,*])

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
  simp_realize [hM.realize_pairMemFormula, hM.realize_pairFormula]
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

/-- The formula saying that `R` (variable `1`) is reflexive on `C` (variable `0`) and transitive,
and that `t` (variable `2`) is a greatest element of `C`: `t ∈ C` and `⟨x, t⟩ ∈ R` for every
`x ∈ C`. Unlike `TauCeti.Forcing.CodedPreorder.preorderFormula`, it does not ask `R` to be a
relation on `C`. -/
-- Exposed so that `TauCeti.Forcing.CodedPreorder.forces_preorderTopFormula_iff` can unfold it.
@[expose]
def preorderTopFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 0, Sum.inl 1] set.pairMemFormula) ⊓
    ∀' ∀' ∀' (
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 1] set.pairMemFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl 1] set.pairMemFormula ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 2, Sum.inl 1] set.pairMemFormula) ⊓
    mem.boundedFormula₂ (var (Sum.inl 2)) (var (Sum.inl 0)) ⊓
    ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 2, Sum.inl 1] set.pairMemFormula)

/-- **Absoluteness of `preorderTopFormula`.** In a transitive set `M`, the formula holds of
`C`, `R` and `t` exactly when `R` is reflexive on `C` and transitive, `t ∈ C`, and `⟨x, t⟩ ∈ R`
for every `x ∈ C`. -/
theorem realize_preorderTopFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    preorderTopFormula.Realize v ↔
      (∀ x ∈ (v 0 : ZFSet.{u}), pair x x ∈ (v 1 : ZFSet.{u})) ∧
      (∀ x y z, pair x y ∈ (v 1 : ZFSet.{u}) → pair y z ∈ (v 1 : ZFSet.{u}) →
        pair x z ∈ (v 1 : ZFSet.{u})) ∧
      (v 2 : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) ∧
      ∀ x ∈ (v 0 : ZFSet.{u}), pair x (v 2 : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) := by
  rw [preorderTopFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula, realize_rel₂,
    Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, relMap_mem_coe,
    Matrix.empty_eq (default : Fin 0 → M), Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Subtype.forall,
    hM.forall_mem_imp_iff_forall_mem (v 0).prop, and_assoc]
  -- The variables of the transitivity clause range over `M`; a pair in `v 1` has its entries in
  -- `M`, by transitivity.
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h x y z hxy hyz ↦ h x ?_ y ?_ z ?_ hxy hyz, fun h x _ y _ z _ ↦ h x y z⟩
  · exact hM.mem_of_pair_mem_left (hM.mem_trans hxy (v 1).prop)
  · exact hM.mem_of_pair_mem_right (hM.mem_trans hxy (v 1).prop)
  · exact hM.mem_of_pair_mem_right (hM.mem_trans hyz (v 1).prop)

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
  simp_realize [hM.realize_pairMemFormula, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    hM.exists_mem_and_iff_exists_mem P.carrier.prop, Cond.forall_mem_carrier_iff,
    Cond.exists_mem_carrier_iff, IsCoinitial, mem_decode, Cond.le_def]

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
  simp_realize [hM.realize_pairMemFormula, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    Cond.forall_mem_carrier_iff, IsLowerSet, mem_decode, Cond.le_def]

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
  simp_realize [hM.realize_pairMemFormula, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    Cond.forall_mem_carrier_iff, IsUpperSet, mem_decode, Cond.le_def]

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
  simp_realize [hM.realize_pairMemFormula, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    hM.exists_mem_and_iff_exists_mem P.carrier.prop, Cond.forall_mem_carrier_iff,
    Cond.exists_mem_carrier_iff, DirectedOn, mem_decode, Cond.le_def, ge_iff_le]

/-- The formula saying that some condition is in `X` (variable `2`). -/
def nonemptyFormula : Language.set.Formula (Fin 3) :=
  ∃' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⊓ mem.boundedFormula₂ &0 (var (Sum.inl 2)))

/-- In a transitive set, some condition is in `X` in the sense of the set exactly when the set of
conditions coded by `X` is nonempty. -/
theorem realize_nonemptyFormula (hM : M.IsTransitive) (X : M) :
    nonemptyFormula.Realize ![P.carrier, P.rel, X] ↔ (P.decode X).Nonempty := by
  rw [nonemptyFormula, Formula.Realize]
  simp_realize [hM.exists_mem_and_iff_exists_mem P.carrier.prop, Cond.exists_mem_carrier_iff,
    Set.Nonempty, mem_decode]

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
  simp_realize [hM.realize_pairMemFormula]
  exact hM.exists_mem_and_iff_exists_mem (v 0).prop

/-- **Absoluteness of compatibility**: in a transitive set, two conditions are compatible in the
sense of the set exactly when they have a common strengthening. -/
theorem realize_compatibleFormula_cond (hM : M.IsTransitive) (p q : P.Cond) :
    compatibleFormula.Realize ![P.carrier, P.rel, ⟨p.val, p.val_mem hM⟩, ⟨q.val, q.val_mem hM⟩] ↔
      ∃ r : P.Cond, r ≤ p ∧ r ≤ q := by
  rw [realize_compatibleFormula hM]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Cond.le_def]
  exact Cond.exists_mem_carrier_iff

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
  simp_realize [realize_compatibleFormula hM, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    Cond.forall_mem_carrier_iff, Cond.exists_mem_carrier_iff, IsAntichain, Set.Pairwise, mem_decode,
    Cond.le_def, Subtype.mk.injEq, Cond.ext_iff, ne_eq, Pi.compl_apply, compl_iff_not]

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
  simp_realize [realize_compatibleFormula hM, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    hM.exists_mem_and_iff_exists_mem P.carrier.prop, Cond.forall_mem_carrier_iff,
    Cond.exists_mem_carrier_iff, mem_decode, Cond.le_def]

/-- The formula saying that `X` (variable `2`) contains every condition each of whose
strengthenings has a strengthening in `X`: for a lower set `X`, its double pseudocomplement `Xᶜᶜ` is
contained in `X`. -/
def complComplSubsetFormula : Language.set.Formula (Fin 3) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
    (∀' (mem.boundedFormula₂ &1 (var (Sum.inl 0)) ⟹
      BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl 1] set.pairMemFormula ⟹
        ∃' (mem.boundedFormula₂ &2 (var (Sum.inl 0)) ⊓
          BoundedFormula.relabel (k := 0) ![Sum.inr 2, Sum.inr 1, Sum.inl 1] set.pairMemFormula ⊓
          mem.boundedFormula₂ &2 (var (Sum.inl 2))))) ⟹
      mem.boundedFormula₂ &0 (var (Sum.inl 2)))

/-- In a transitive set, the formula `complComplSubsetFormula` holds of `X` exactly when every
condition each of whose strengthenings has a strengthening in `X` belongs to `X`. -/
theorem realize_complComplSubsetFormula (hM : M.IsTransitive) (X : M) :
    complComplSubsetFormula.Realize ![P.carrier, P.rel, X] ↔
      ∀ p, (∀ q ≤ p, ∃ r ≤ q, r ∈ P.decode X) → p ∈ P.decode X := by
  rw [complComplSubsetFormula, Formula.Realize]
  simp_realize [hM.realize_pairMemFormula, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    hM.exists_mem_and_iff_exists_mem P.carrier.prop, Cond.forall_mem_carrier_iff,
    Cond.exists_mem_carrier_iff, mem_decode, Cond.le_def]

/-- The formula saying that the conditions in `X` (variable `2`) form a regular cut: a lower set
containing every condition each of whose strengthenings has a strengthening in it. Regular cuts
are the elements of the regular-open completion of the order. -/
def regularFormula : Language.set.Formula (Fin 3) :=
  lowerFormula ⊓ complComplSubsetFormula

/-- **Absoluteness of regular cuts**: in a transitive set, the conditions coded by `X` form a
regular cut in the sense of the set exactly when they form a lower set containing every condition
each of whose strengthenings has a strengthening in it. -/
theorem realize_regularFormula (hM : M.IsTransitive) (X : M) :
    regularFormula.Realize ![P.carrier, P.rel, X] ↔ IsLowerSet (P.decode X) ∧
      ∀ p, (∀ q ≤ p, ∃ r ≤ q, r ∈ P.decode X) → p ∈ P.decode X := by
  rw [regularFormula, Formula.realize_inf, realize_lowerFormula hM,
    realize_complComplSubsetFormula hM]

/-- The formula saying that no strengthening of the condition `p` (variable `3`) is in `X`
(variable `2`). For a lower set `X`, it defines the pseudocomplement of `X` in the frame of lower
sets, which is the complement of `X` in the regular-open completion when `X` is a regular cut. -/
def complFormula : Language.set.Formula (Fin 4) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⟹
    BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 3, Sum.inl 1] set.pairMemFormula ⟹
      ∼(mem.boundedFormula₂ &0 (var (Sum.inl 2))))

/-- In a transitive set, the formula `complFormula` holds of a condition `p` exactly when no
strengthening of `p` is in `X`. -/
theorem realize_complFormula (hM : M.IsTransitive) (X : M) (p : P.Cond) :
    complFormula.Realize ![P.carrier, P.rel, X, ⟨p.val, p.val_mem hM⟩] ↔
      ∀ q ≤ p, q ∉ P.decode X := by
  rw [complFormula, Formula.Realize]
  simp_realize [hM.realize_pairMemFormula, hM.forall_mem_imp_iff_forall_mem P.carrier.prop,
    Cond.forall_mem_carrier_iff, mem_decode, Cond.le_def]

/-- The formula saying that the condition `p` (variable `3`) belongs to some member of `F`
(variable `2`) that is a regular cut: in a ground, `p` lies in the union of the regular cuts in
`F`. -/
def memSUnionRegularFormula : Language.set.Formula (Fin 4) :=
  ∃' (mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] regularFormula ⊓
    mem.boundedFormula₂ (var (Sum.inl 3)) &0)

/-- In a transitive set, the formula `memSUnionRegularFormula` holds of a condition `p` exactly
when `p` belongs to a member of `F` that is a regular cut in the sense of the set. -/
theorem realize_memSUnionRegularFormula (hM : M.IsTransitive) (F : M) (p : P.Cond) :
    memSUnionRegularFormula.Realize ![P.carrier, P.rel, F, ⟨p.val, p.val_mem hM⟩] ↔
      ∃ X : M, (X : ZFSet.{u}) ∈ (F : ZFSet.{u}) ∧
        regularFormula.Realize ![P.carrier, P.rel, X] ∧ p ∈ P.decode X := by
  rw [memSUnionRegularFormula, Formula.Realize]
  simp_realize [Matrix.sumElim_comp_vecCons_inl_inl_inr, mem_decode]

/-- The formula saying that the condition `p` (variable `3`) belongs to every member of `F`
(variable `2`) that is a regular cut: in a ground, `p` lies in the intersection of the regular
cuts in `F`. -/
def memSInterRegularFormula : Language.set.Formula (Fin 4) :=
  ∀' (mem.boundedFormula₂ &0 (var (Sum.inl 2)) ⟹
    BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] regularFormula ⟹
    mem.boundedFormula₂ (var (Sum.inl 3)) &0)

/-- In a transitive set, the formula `memSInterRegularFormula` holds of a condition `p` exactly
when `p` belongs to every member of `F` that is a regular cut in the sense of the set. -/
theorem realize_memSInterRegularFormula (hM : M.IsTransitive) (F : M) (p : P.Cond) :
    memSInterRegularFormula.Realize ![P.carrier, P.rel, F, ⟨p.val, p.val_mem hM⟩] ↔
      ∀ X : M, (X : ZFSet.{u}) ∈ (F : ZFSet.{u}) →
        regularFormula.Realize ![P.carrier, P.rel, X] → p ∈ P.decode X := by
  rw [memSInterRegularFormula, Formula.Realize]
  simp_realize [Matrix.sumElim_comp_vecCons_inl_inl_inr, mem_decode]

end Formulas

end CodedPreorder

end TauCeti.Forcing
