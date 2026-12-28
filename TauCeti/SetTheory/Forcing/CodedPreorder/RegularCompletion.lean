/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.BooleanSubalgebra
public import TauCeti.ModelTheory.SetTheory.Definable
public import TauCeti.SetTheory.Forcing.CodedPreorder
public import TauCeti.SetTheory.Forcing.RegularCompletion
import TauCeti.Data.Fin.VecNotation
import TauCeti.SetTheory.Forcing.CodedPreorder.Definable

/-!
# The ground-internal regular completion of a coded preorder

Let `P` be a preorder of forcing conditions coded in a transitive set `M` that is a model of ZF.
Inside `M`, the regular-open completion `RO(P)` is computed from the codes: its elements are the
regular cuts of `P` that belong to `M` (subsets `X ∈ M` of the set of conditions that `M` regards
as regular cuts, `TauCeti.Forcing.CodedPreorder.regularFormula`), and its operations are computed
in `M` by Separation. This algebra `RO(P)^M` is complete only from the point of view of `M`: a
family of its elements has a join and a meet as soon as the family is itself an element of `M`.
Externally it need not be complete.

This file realizes `RO(P)^M` inside the external regular completion `RO(P)` of the decoded
preorder `P.Cond`, by decoding each regular cut of `M` to the set of conditions it contains:

* a set of conditions is *coded in the ground* (`TauCeti.Forcing.CodedPreorder.IsCoded`) when it is
  the decoding of an element of `M`. In a transitive model of ZF, each set of conditions defined by
  a formula with parameters in `M` is coded in `M`, by Separation, and the coded sets are closed
  under intersections, unions, complements, pseudocomplements, downward closures, and the unions
  and intersections of the regular cuts in a member of `M`;
* the *ground-internal completion* `TauCeti.Forcing.CodedPreorder.internalCompletion` is the
  Boolean subalgebra of `RO(P)` of the regular cuts coded in `M`. Its finite Boolean operations are
  those of `RO(P)`, so the inclusion `RO(P)^M → RO(P)` is an injective homomorphism of Boolean
  algebras (`BooleanSubalgebra.subtype`);
* the regular cuts of `M` form an element of `M`
  (`TauCeti.Forcing.CodedPreorder.regularCuts`), obtained by Separation from the set that Power
  Set provides, and decoding is a bijection from its members onto the ground-internal completion
  (`TauCeti.Forcing.CodedPreorder.regularCodeEquiv`);
* the family of regular cuts decoded from the members of an element `F` of `M` has a join and a
  meet in the ground-internal completion, and the inclusion sends them to the join and the meet of
  that family in `RO(P)`
  (`TauCeti.Forcing.CodedPreorder.isLUB_decodeFamily`,
  `TauCeti.Forcing.CodedPreorder.isGLB_decodeFamily`);
* the canonical map of a condition to its regular cut lands in the ground-internal completion, and
  is a completion map into it (`TauCeti.Forcing.CodedPreorder.internalCompletionMap`), that is,
  a monotone map into the nonzero elements with dense range, such that conditions whose images
  meet are compatible, in the sense of `TauCeti.Forcing.CompletionMap`; the ground-internal
  completion need not be externally complete.

Only Power Set and the instances of the Separation schema are used from the theory of `M`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.IsCoded`: the sets of conditions coded in the ground, with
  `TauCeti.Forcing.CodedPreorder.isCoded_of_forall_mem_iff_realize` for the sets defined by a
  formula in the ground and `TauCeti.Forcing.CodedPreorder.isCoded_of_definable` and
  `TauCeti.Forcing.CodedPreorder.isCoded_setOf_of_definable` for the sets definable over the
  ground, and `TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_mem_val` and
  `TauCeti.Forcing.CodedPreorder.isCoded_setOf_val_subset` for the conditions meeting, or
  contained in, an element of the ground.
* `TauCeti.Forcing.CodedPreorder.decodeFamily`: the elements of `RO(P)` decoded from the members
  of a set.
* `TauCeti.Forcing.CodedPreorder.internalCompletion`: the ground-internal regular completion, as
  a Boolean subalgebra of `RO(P)`, characterized by
  `TauCeti.Forcing.CodedPreorder.mem_internalCompletion`.
* `TauCeti.Forcing.CodedPreorder.regularCuts`: the set of the regular cuts of the ground, an
  element of the ground, characterized by `TauCeti.Forcing.CodedPreorder.mem_regularCuts`.
* `TauCeti.Forcing.CodedPreorder.regularCodeEquiv`: decoding identifies the regular cuts of the
  ground with the ground-internal completion.
* `TauCeti.Forcing.CodedPreorder.sSup_decodeFamily_mem_internalCompletion`,
  `TauCeti.Forcing.CodedPreorder.sInf_decodeFamily_mem_internalCompletion`,
  `TauCeti.Forcing.CodedPreorder.isLUB_decodeFamily`,
  `TauCeti.Forcing.CodedPreorder.isGLB_decodeFamily`: joins and meets of ground-coded families.
* `TauCeti.Forcing.CodedPreorder.internalCompletionMap`: the completion map of the decoded
  preorder into its ground-internal completion.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter IV (relativization to transitive models) and Chapter VII, §7 (the regular-open
  completion of a forcing poset in the ground model).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the Boolean
  completion of a partial order in the ground model).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language Structure BoundedFormula ZFSet

variable {M : ZFSet.{u}} {P : CodedPreorder M}

/-! ### Sets of conditions coded in the ground -/

variable (P) in
/-- A set of conditions is coded in the ground when it is the decoding of an element of the
ground. -/
def IsCoded (S : Set P.Cond) : Prop :=
  ∃ X : M, P.decode X = S

theorem isCoded_iff {S : Set P.Cond} : P.IsCoded S ↔ ∃ X : M, P.decode X = S :=
  Iff.rfl

/-- The decoding of an element of the ground is coded in the ground. -/
@[simp]
theorem isCoded_decode (X : M) : P.IsCoded (P.decode X) :=
  ⟨X, rfl⟩

/-- The set of all conditions is coded in the ground, by the set of conditions. -/
@[simp]
theorem isCoded_univ : P.IsCoded Set.univ :=
  ⟨P.carrier, P.decode_carrier⟩

variable (P) in
/-- The elements of the regular completion `RO(P)` decoded from the members of a set `F`. A member
of `F` contributes the set of conditions it contains when these form a regular cut, and nothing
otherwise; a member that is not a subset of the set of conditions contributes its intersection
with it. For a family `F` of regular cuts of the ground, these are the regular cuts of the ground
that are members of `F` (`TauCeti.Forcing.CodedPreorder.coe_regularCodeEquiv_mem_decodeFamily_iff`).
-/
def decodeFamily (F : ZFSet.{u}) : Set (RegularCompletion P.Cond) :=
  {b | ∃ X ∈ F, P.decode X = (b : LowerSet P.Cond)}

@[simp]
theorem mem_decodeFamily {F : ZFSet.{u}} {b : RegularCompletion P.Cond} :
    b ∈ P.decodeFamily F ↔ ∃ X ∈ F, P.decode X = (b : LowerSet P.Cond) :=
  Iff.rfl

/-- In a transitive set, an element `X` is a regular cut in the sense of the set exactly when the
conditions it contains form an element of the regular completion `RO(P)`. -/
theorem realize_regularFormula_iff_exists_coe_eq (hM : M.IsTransitive) (X : M) :
    regularFormula.Realize ![P.carrier, P.rel, X] ↔
      ∃ b : RegularCompletion P.Cond, ((b : LowerSet P.Cond) : Set P.Cond) = P.decode X := by
  rw [realize_regularFormula hM]
  refine ⟨fun ⟨hl, hc⟩ ↦ ⟨⟨⟨_, hl⟩, LowerSet.isRegular_iff.2 hc⟩, rfl⟩, ?_⟩
  rintro ⟨b, hb⟩
  rw [← hb]
  exact ⟨b.val.lower, LowerSet.isRegular_iff.1 b.prop⟩

/-- In a transitive set, the regular cuts decoded from the members of an element `F` are the
decodings of the members of `F` that the set regards as regular cuts. -/
theorem exists_mem_decodeFamily_iff (hM : M.IsTransitive) (F : M) {φ : Set P.Cond → Prop} :
    (∃ b ∈ P.decodeFamily F, φ (b : LowerSet P.Cond)) ↔ ∃ X : M, (X : ZFSet.{u}) ∈ (F : ZFSet.{u}) ∧
      regularFormula.Realize ![P.carrier, P.rel, X] ∧ φ (P.decode X) := by
  refine ⟨fun ⟨b, ⟨X, hXF, hXb⟩, h⟩ ↦ ⟨⟨X, hM.mem_trans hXF F.prop⟩, hXF,
    (realize_regularFormula_iff_exists_coe_eq hM _).2 ⟨b, hXb.symm⟩, hXb ▸ h⟩, ?_⟩
  rintro ⟨X, hXF, hX, h⟩
  obtain ⟨b, hb⟩ := (realize_regularFormula_iff_exists_coe_eq hM X).1 hX
  exact ⟨b, ⟨X, hXF, hb.symm⟩, hb ▸ h⟩

/-- In a transitive set, a property holds of the regular cuts decoded from the members of an
element `F` exactly when it holds of the decodings of the members of `F` that the set regards as
regular cuts. -/
theorem forall_mem_decodeFamily_iff (hM : M.IsTransitive) (F : M) {φ : Set P.Cond → Prop} :
    (∀ b ∈ P.decodeFamily F, φ (b : LowerSet P.Cond)) ↔ ∀ X : M, (X : ZFSet.{u}) ∈ (F : ZFSet.{u}) →
      regularFormula.Realize ![P.carrier, P.rel, X] → φ (P.decode X) := by
  refine ⟨fun h X hXF hX ↦ ?_, fun h b ⟨X, hXF, hXb⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (realize_regularFormula_iff_exists_coe_eq hM X).1 hX
    exact hb ▸ h b ⟨X, hXF, hb.symm⟩
  · exact hXb ▸ h ⟨X, hM.mem_trans hXF F.prop⟩ hXF
      ((realize_regularFormula_iff_exists_coe_eq hM _).2 ⟨b, hXb.symm⟩)

section Separation

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

variable (P) in
/-- In a transitive model of ZF, the set of conditions satisfying a formula `φ` in the ground,
with parameters `v` in the ground, is coded in the ground by a subset of the set of conditions:
the subset given by Separation. The condition is the last variable of `φ`. -/
theorem exists_subset_decode_eq_setOf_realize {n : ℕ} (φ : Language.set.Formula (Fin (n + 1)))
    (v : Fin n → M) : ∃ X : M, (X : ZFSet.{u}) ⊆ P.carrier ∧
      P.decode X = {p | φ.Realize (Fin.snoc v ⟨p.val, p.val_mem hM⟩)} := by
  -- Separation is stated with the parameters and the separated variable in a sum type.
  let g : Fin (n + 1) → Fin n ⊕ Fin 1 := Fin.lastCases (Sum.inr 0) Sum.inl
  have hg (x : M) : Sum.elim v ![x] ∘ g = Fin.snoc v x := by
    funext i
    cases i using Fin.lastCases <;> simp [g]
  obtain ⟨X, hX⟩ : ∃ X : M, (X : ZFSet.{u}) = (P.carrier : ZFSet.{u}).sep
      fun x ↦ ∃ hx : x ∈ M, (φ.relabel g).Realize (Sum.elim v ![⟨x, hx⟩]) :=
    ⟨⟨_, hM.sep_mem_of_realize_separation (set.realize_separation_of_model_zf (φ.relabel g)) v
      P.carrier.prop⟩, rfl⟩
  refine ⟨X, hX ▸ sep_subset, Set.ext fun p ↦ ?_⟩
  simp [hX, Formula.realize_relabel, hg, p.mem_carrier, p.val_mem hM]

/-- In a transitive model of ZF, a set of conditions defined in the ground by a formula with
parameters in the ground is coded in the ground. -/
theorem isCoded_of_forall_mem_iff_realize {S : Set P.Cond} {n : ℕ}
    (φ : Language.set.Formula (Fin (n + 1))) (v : Fin n → M)
    (h : ∀ p, p ∈ S ↔ φ.Realize (Fin.snoc v ⟨p.val, p.val_mem hM⟩)) : P.IsCoded S := by
  obtain ⟨X, -, hX⟩ := P.exists_subset_decode_eq_setOf_realize hM φ v
  exact ⟨X, hX.trans (Set.ext h).symm⟩

/-- In a transitive model of ZF, a set of conditions is coded in the ground as soon as the
conditions in it, as elements of the ground, form a set definable over the ground. -/
theorem isCoded_of_definable {S : Set P.Cond}
    (h : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v 0, hc⟩ : P.Cond) ∈ S}) :
    P.IsCoded S := by
  refine ⟨⟨_, hM.sep_mem_of_definable
    (p := fun c ↦ ∃ hc : c ∈ (P.carrier : ZFSet.{u}), (⟨c, hc⟩ : P.Cond) ∈ S) h
    P.carrier.prop⟩, Set.ext fun p ↦ ?_⟩
  simp only [mem_decode, mem_sep]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨p.mem_carrier, p.mem_carrier, h⟩⟩

/-- In a transitive model of ZF, a set of conditions given by a relation between a condition and
two parameters `x` and `y` in the ground is coded in the ground, as soon as the relation, between
elements of the ground, is definable over the ground. -/
theorem isCoded_setOf_of_definable {x y : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → P.Cond → Prop}
    (h : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), R (v 1) (v 2) ⟨v 0, hc⟩})
    (hx : x ∈ M) (hy : y ∈ M) : P.IsCoded {p | R x y p} := by
  -- Fix the two parameters.
  have h₁ := Set.Definable.ofPred_const (L := Language.set)
    (p := fun (w : Fin 1 ⊕ Unit → M) (Y : M) ↦
      ∃ hc : (w (Sum.inl 0) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), R (w (Sum.inr ())) Y ⟨_, hc⟩)
    (by simpa using h.preimage_comp ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inr ()), Sum.inr ()])
    (Set.mem_univ ⟨y, hy⟩)
  exact isCoded_of_definable hM (Set.Definable.ofPred_const (L := Language.set)
    (p := fun (v : Fin 1 → M) (X : M) ↦
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), R X y ⟨_, hc⟩) h₁ (Set.mem_univ ⟨x, hx⟩))

/-- In a transitive model of ZF, for an element `X` of the ground, the conditions that contain some
element of `X` form a set coded in the ground. -/
theorem isCoded_setOf_exists_mem_val {X : ZFSet.{u}} (hX : X ∈ M) :
    P.IsCoded {p | ∃ x ∈ X, x ∈ p.val} := by
  refine isCoded_of_definable hM ?_
  convert (P.definable_mem_carrier (0 : Fin 1)).inter (hM.definable_exists_mem hX
    (p := fun (v : Fin 1 → M) x ↦ x ∈ (v 0 : ZFSet.{u})) (definable_mem _ (Sum.inr ()) (Sum.inl 0)))
    using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, exists_prop]

/-- In a transitive model of ZF, for an element `g` of the ground, the conditions contained in `g`
form a set coded in the ground. -/
theorem isCoded_setOf_val_subset {g : ZFSet.{u}} (hg : g ∈ M) : P.IsCoded {p | p.val ⊆ g} :=
  isCoded_iff.2 ⟨⟨M ∩ powerset g, hM.inter_powerset_mem hg⟩,
    Set.ext fun p ↦ by simp [mem_inter, mem_powerset, p.val_mem hM]⟩

/-- In a transitive model of ZF, a set of conditions coded in the ground is coded by a subset of
the set of conditions. -/
theorem IsCoded.exists_subset_decode_eq {S : Set P.Cond} (hS : P.IsCoded S) :
    ∃ X : M, (X : ZFSet.{u}) ⊆ P.carrier ∧ P.decode X = S := by
  obtain ⟨X, rfl⟩ := hS
  obtain ⟨Y, hYC, hY⟩ := P.exists_subset_decode_eq_setOf_realize hM
    (mem.formula₂ (var 1) (var 0)) ![X]
  refine ⟨Y, hYC, hY.trans (Set.ext fun p ↦ ?_)⟩
  simp

/-- In a transitive model of ZF, the intersection of two sets of conditions coded in the ground is
coded in the ground. -/
theorem IsCoded.inter {S T : Set P.Cond} (hS : P.IsCoded S) (hT : P.IsCoded T) :
    P.IsCoded (S ∩ T) := by
  obtain ⟨X, rfl⟩ := hS
  obtain ⟨Y, rfl⟩ := hT
  refine isCoded_of_forall_mem_iff_realize hM
    (mem.formula₂ (var 2) (var 0) ⊓ mem.formula₂ (var 2) (var 1)) ![X, Y] fun p ↦ ?_
  simp

/-- In a transitive model of ZF, the union of two sets of conditions coded in the ground is coded
in the ground. -/
theorem IsCoded.union {S T : Set P.Cond} (hS : P.IsCoded S) (hT : P.IsCoded T) :
    P.IsCoded (S ∪ T) := by
  obtain ⟨X, rfl⟩ := hS
  obtain ⟨Y, rfl⟩ := hT
  refine isCoded_of_forall_mem_iff_realize hM
    (mem.formula₂ (var 2) (var 0) ⊔ mem.formula₂ (var 2) (var 1)) ![X, Y] fun p ↦ ?_
  simp

/-- In a transitive model of ZF, a set of conditions is coded in the ground exactly when its
complement is. -/
@[simp]
theorem isCoded_compl_iff {S : Set P.Cond} : P.IsCoded Sᶜ ↔ P.IsCoded S := by
  -- The complement of a set coded by `X` is coded by the conditions not in `X`.
  have h {S : Set P.Cond} (hS : P.IsCoded S) : P.IsCoded Sᶜ := by
    obtain ⟨X, rfl⟩ := hS
    exact isCoded_of_forall_mem_iff_realize hM (∼(mem.formula₂ (var 1) (var 0))) ![X]
      fun p ↦ by simp
  exact ⟨fun hS ↦ compl_compl S ▸ h hS, h⟩

/-- In a transitive model of ZF, the downward closure of a set of conditions coded in the ground is
coded in the ground. -/
theorem IsCoded.lowerClosure {S : Set P.Cond} (hS : P.IsCoded S) :
    P.IsCoded (lowerClosure S : Set P.Cond) := by
  obtain ⟨X, rfl⟩ := hS
  -- The condition `p` (variable `2`) lies below some member of `X` (variable `0`) in the order
  -- (variable `1`).
  refine isCoded_of_forall_mem_iff_realize hM (∃' (mem.boundedFormula₂ &0 (var (Sum.inl 0)) ⊓
    BoundedFormula.relabel (k := 0) ![Sum.inl 2, Sum.inr 0, Sum.inl 1] set.pairMemFormula))
    ![X, P.rel] fun p ↦ ?_
  rw [Formula.Realize]
  suffices (∃ q : P.Cond, q.val ∈ (X : ZFSet.{u}) ∧ p ≤ q) ↔
      ∃ a ∈ (X : ZFSet.{u}), a ∈ M ∧ pair p.val a ∈ (P.rel : ZFSet.{u}) by
    simpa [Formula.boundedFormula_realize_relabel, Matrix.empty_eq (default : Fin 0 → M),
      hM.realize_pairMemFormula]
  exact ⟨fun ⟨q, hqX, hpq⟩ ↦ ⟨q.val, hqX, q.val_mem hM, Cond.le_def.1 hpq⟩,
    fun ⟨a, haX, _, hpa⟩ ↦
      ⟨⟨a, (P.mem_carrier_of_pair_mem_rel hpa).2⟩, haX, Cond.le_def.2 hpa⟩⟩

/-- In a transitive model of ZF, the pseudocomplement of a lower set of conditions coded in the
ground is coded in the ground. -/
theorem IsCoded.compl {s : LowerSet P.Cond} (hs : P.IsCoded s) : P.IsCoded ↑sᶜ := by
  obtain ⟨X, hX⟩ := hs
  refine isCoded_of_forall_mem_iff_realize hM complFormula ![P.carrier, P.rel, X] fun p ↦ ?_
  simp only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, realize_complFormula hM, hX,
    SetLike.mem_coe, LowerSet.mem_compl_iff_forall_le_notMem]

/-- In a transitive model of ZF, the set of strengthenings of a condition is coded in the
ground. -/
theorem isCoded_Iic (q : P.Cond) : P.IsCoded (Set.Iic q) := by
  refine isCoded_of_forall_mem_iff_realize hM (set.pairMemFormula.relabel ![2, 1, 0])
    ![P.rel, ⟨q.val, q.val_mem hM⟩] fun p ↦ ?_
  simp [Formula.realize_relabel, hM.realize_pairMemFormula, Cond.le_def]

/-- In a transitive model of ZF, the conditions incompatible with a condition `q` form a set coded
in the ground: they are the pseudocomplement of the lower set of strengthenings of `q`. -/
theorem isCoded_setOf_not_compatible (q : P.Cond) : P.IsCoded {r | ¬∃ s, s ≤ r ∧ s ≤ q} := by
  have h : P.IsCoded (LowerSet.Iic q : Set P.Cond) := by
    rw [LowerSet.coe_Iic]
    exact isCoded_Iic hM q
  convert h.compl hM using 1
  ext r
  simp [LowerSet.mem_compl_iff_forall_le_notMem]

/-- In a transitive model of ZF, the union of the regular cuts in a member `F` of the ground is
coded in the ground. -/
theorem isCoded_biUnion_decodeFamily (F : M) :
    P.IsCoded (⋃ b ∈ P.decodeFamily F, (b : LowerSet P.Cond)) := by
  refine isCoded_of_forall_mem_iff_realize hM memSUnionRegularFormula ![P.carrier, P.rel, F]
    fun p ↦ ?_
  simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, realize_memSUnionRegularFormula hM,
    Set.mem_iUnion₂, exists_prop] using exists_mem_decodeFamily_iff hM F (φ := (p ∈ ·))

/-- In a transitive model of ZF, the intersection of the regular cuts in a member `F` of the
ground is coded in the ground. -/
theorem isCoded_biInter_decodeFamily (F : M) :
    P.IsCoded (⋂ b ∈ P.decodeFamily F, (b : LowerSet P.Cond)) := by
  refine isCoded_of_forall_mem_iff_realize hM memSInterRegularFormula ![P.carrier, P.rel, F]
    fun p ↦ ?_
  simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, realize_memSInterRegularFormula hM,
    Set.mem_iInter₂] using forall_mem_decodeFamily_iff hM F (φ := (p ∈ ·))

end Separation

/-! ### The ground-internal completion -/

section InternalCompletion

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- In a transitive model of ZF, the complement in `RO(P)` of a regular cut coded in the ground is
coded in the ground. -/
private theorem isCoded_coe_compl {b : RegularCompletion P.Cond}
    (hb : P.IsCoded (b : LowerSet P.Cond)) :
    P.IsCoded ((bᶜ : RegularCompletion P.Cond) : LowerSet P.Cond) := by
  rw [Heyting.Regular.coe_compl]
  exact hb.compl hM

/-- In a transitive model of ZF, the meet in `RO(P)` of two regular cuts coded in the ground is
coded in the ground. -/
private theorem isCoded_coe_inf {a b : RegularCompletion P.Cond}
    (ha : P.IsCoded (a : LowerSet P.Cond)) (hb : P.IsCoded (b : LowerSet P.Cond)) :
    P.IsCoded ((a ⊓ b : RegularCompletion P.Cond) : LowerSet P.Cond) := by
  rw [Heyting.Regular.coe_inf, LowerSet.coe_inf]
  exact ha.inter hM hb

variable (P) in
/-- The **ground-internal regular completion** `RO(P)^M` of a preorder coded in a transitive
model `M` of ZF, realized inside the regular completion `RO(P)` of the decoded preorder: the
Boolean subalgebra of the regular cuts coded in the ground. Its finite Boolean operations are
those of `RO(P)`; it is closed under the joins and meets of the families coded in the ground
(`TauCeti.Forcing.CodedPreorder.isLUB_decodeFamily`), but need not be externally complete. -/
def internalCompletion : BooleanSubalgebra (RegularCompletion P.Cond) where
  carrier := {b | P.IsCoded (b : LowerSet P.Cond)}
  supClosed' a ha b hb := by
    -- A join is the complement of the meet of the complements.
    rw [← compl_compl (a ⊔ b), compl_sup]
    exact isCoded_coe_compl hM
      (isCoded_coe_inf hM (isCoded_coe_compl hM ha) (isCoded_coe_compl hM hb))
  infClosed' _ ha _ hb := isCoded_coe_inf hM ha hb
  compl_mem' := isCoded_coe_compl hM
  bot_mem' := by
    rw [← compl_top]
    exact isCoded_coe_compl hM (by simp)

/-- An element of `RO(P)` belongs to the ground-internal completion exactly when it is coded in
the ground. -/
@[simp]
theorem mem_internalCompletion {b : RegularCompletion P.Cond} :
    b ∈ P.internalCompletion hM ↔ P.IsCoded (b : LowerSet P.Cond) :=
  Iff.rfl

/-- The image of each condition in `RO(P)` belongs to the ground-internal completion. -/
theorem regularCondition_mem_internalCompletion (p : P.Cond) :
    regularCondition p ∈ P.internalCompletion hM := by
  have hp := isCoded_Iic hM p
  rw [← LowerSet.coe_Iic] at hp
  rw [mem_internalCompletion, coe_regularCondition]
  exact (hp.compl hM).compl hM

/-- The regular cuts decoded from the members of an element of the ground belong to the
ground-internal completion. -/
theorem decodeFamily_subset_internalCompletion (F : M) :
    P.decodeFamily F ⊆ P.internalCompletion hM :=
  fun _ ⟨X, hXF, hX⟩ ↦ ⟨⟨X, hM.mem_trans hXF F.prop⟩, hX⟩

/-- The join in `RO(P)` of the regular cuts in a member of the ground belongs to the
ground-internal completion. -/
theorem sSup_decodeFamily_mem_internalCompletion (F : M) :
    sSup (P.decodeFamily F) ∈ P.internalCompletion hM := by
  have hF := isCoded_biUnion_decodeFamily (P := P) hM F
  rw [← Set.biUnion_image (f := ((↑) : RegularCompletion P.Cond → LowerSet P.Cond))
    (g := ((↑) : LowerSet P.Cond → Set P.Cond)), ← LowerSet.coe_sSup] at hF
  rw [mem_internalCompletion, Heyting.Regular.coe_sSup]
  exact (hF.compl hM).compl hM

/-- The meet in `RO(P)` of the regular cuts in a member of the ground belongs to the
ground-internal completion. -/
theorem sInf_decodeFamily_mem_internalCompletion (F : M) :
    sInf (P.decodeFamily F) ∈ P.internalCompletion hM := by
  have hF := isCoded_biInter_decodeFamily (P := P) hM F
  rw [← Set.biInter_image (f := ((↑) : RegularCompletion P.Cond → LowerSet P.Cond))
    (g := ((↑) : LowerSet P.Cond → Set P.Cond)), ← LowerSet.coe_sInf] at hF
  rwa [mem_internalCompletion, Heyting.Regular.coe_sInf]

/-- The regular cuts in a member `F` of the ground have a join in the ground-internal completion,
which the inclusion into `RO(P)` sends to their join in `RO(P)`. -/
theorem isLUB_decodeFamily (F : M) :
    IsLUB {b : P.internalCompletion hM | (b : RegularCompletion P.Cond) ∈ P.decodeFamily F}
      ⟨sSup (P.decodeFamily F), sSup_decodeFamily_mem_internalCompletion hM F⟩ :=
  -- The order of a Boolean subalgebra is the order of `RO(P)` on its elements.
  ⟨fun _ hb ↦ (le_sSup hb : (_ : RegularCompletion P.Cond) ≤ _), fun c hc ↦
    (sSup_le fun b hb ↦ @hc ⟨b, decodeFamily_subset_internalCompletion hM F hb⟩ hb :
      _ ≤ (c : RegularCompletion P.Cond))⟩

/-- The regular cuts in a member `F` of the ground have a meet in the ground-internal completion,
which the inclusion into `RO(P)` sends to their meet in `RO(P)`. -/
theorem isGLB_decodeFamily (F : M) :
    IsGLB {b : P.internalCompletion hM | (b : RegularCompletion P.Cond) ∈ P.decodeFamily F}
      ⟨sInf (P.decodeFamily F), sInf_decodeFamily_mem_internalCompletion hM F⟩ :=
  -- The order of a Boolean subalgebra is the order of `RO(P)` on its elements.
  ⟨fun _ hb ↦ (sInf_le hb : _ ≤ (_ : RegularCompletion P.Cond)), fun c hc ↦
    (le_sInf fun b hb ↦ @hc ⟨b, decodeFamily_subset_internalCompletion hM F hb⟩ hb :
      (c : RegularCompletion P.Cond) ≤ _)⟩

variable (P) in
/-- In a transitive model of ZF, some element of the ground has as members exactly the regular
cuts of the ground: the subsets of the set of conditions that the ground regards as regular cuts.
It is obtained by Separation from a set containing the subsets of the set of conditions in the
ground, which Power Set provides. -/
theorem exists_forall_mem_iff_regularFormula : ∃ R : M, ∀ X : M,
    (X : ZFSet.{u}) ∈ (R : ZFSet.{u}) ↔
      (X : ZFSet.{u}) ⊆ P.carrier ∧ regularFormula.Realize ![P.carrier, P.rel, X] := by
  obtain ⟨Y, hY⟩ := set.realize_powerSet.1 set.realize_powerSet_of_model_zf P.carrier
  -- Separate the members of `Y` that are subsets of the set of conditions and regular cuts.
  let ψ : Language.set.Formula (Fin 2 ⊕ Fin 1) :=
    ∀' (mem.boundedFormula₂ &0 (var (Sum.inl (Sum.inr 0))) ⟹
      mem.boundedFormula₂ &0 (var (Sum.inl (Sum.inl 0))))
  refine ⟨⟨_, hM.sep_mem_of_realize_separation (set.realize_separation_of_model_zf
    (ψ ⊓ regularFormula.relabel ![Sum.inl 0, Sum.inl 1, Sum.inr 0])) ![P.carrier, P.rel] Y.prop⟩,
    fun X ↦ ?_⟩
  have hsub : ψ.Realize (Sum.elim ![P.carrier, P.rel] ![X]) ↔ (X : ZFSet.{u}) ⊆ P.carrier := by
    simp only [ψ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr, relMap_mem_coe]
    exact ⟨fun h Z hZ ↦ h ⟨Z, hM.mem_trans hZ X.prop⟩ hZ, fun h Z hZ ↦ h hZ⟩
  simp only [mem_sep, X.prop, exists_true_left, Subtype.coe_eta, Formula.realize_inf,
    Formula.realize_relabel, Matrix.sumElim_comp_vecCons_inl_inl_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsub]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hY X fun _ hZ ↦ h.1 hZ, h⟩⟩

variable (P) in
/-- The **set of regular cuts** of a preorder coded in a transitive model of ZF: the element of
the ground whose members are the subsets of the set of conditions that the ground regards as
regular cuts. -/
noncomputable def regularCuts : M :=
  (P.exists_forall_mem_iff_regularFormula hM).choose

/-- An element of the ground is a member of the set of regular cuts exactly when it is a subset
of the set of conditions that the ground regards as a regular cut. -/
@[simp]
theorem mem_regularCuts {X : M} : (X : ZFSet.{u}) ∈ (P.regularCuts hM : ZFSet.{u}) ↔
    (X : ZFSet.{u}) ⊆ P.carrier ∧ regularFormula.Realize ![P.carrier, P.rel, X] :=
  (P.exists_forall_mem_iff_regularFormula hM).choose_spec X

/-- Decoding identifies the members of the set of regular cuts of the ground with the elements of
the ground-internal completion. -/
noncomputable def regularCodeEquiv :
    {X : M // (X : ZFSet.{u}) ∈ (P.regularCuts hM : ZFSet.{u})} ≃ P.internalCompletion hM :=
  Equiv.ofBijective
    (fun X ↦ have hX := (realize_regularFormula hM X).1 ((mem_regularCuts hM).1 X.property).2
      ⟨⟨⟨P.decode X, hX.1⟩, LowerSet.isRegular_iff.2 hX.2⟩, X.val, rfl⟩) <| by
    refine ⟨fun X Y h ↦ Subtype.ext ?_, fun b ↦ ?_⟩
    · -- Distinct subsets of the set of conditions decode to distinct sets of conditions.
      refine Subtype.ext ((P.decode_inj ((mem_regularCuts hM).1 X.property).1
        ((mem_regularCuts hM).1 Y.property).1).1 ?_)
      exact congrArg (fun b : P.internalCompletion hM ↦
        (((b : RegularCompletion P.Cond) : LowerSet P.Cond) : Set P.Cond)) h
    · obtain ⟨X, hXC, hX⟩ := (mem_internalCompletion hM).1 b.prop |>.exists_subset_decode_eq hM
      exact ⟨⟨X, (mem_regularCuts hM).2
        ⟨hXC, (realize_regularFormula_iff_exists_coe_eq hM X).2 ⟨b, hX.symm⟩⟩⟩,
        Subtype.ext (Subtype.ext (SetLike.coe_injective hX))⟩

/-- The element of the ground-internal completion decoded from a regular cut of the ground
consists of the conditions in the cut. -/
@[simp]
theorem coe_regularCodeEquiv_apply
    (X : {X : M // (X : ZFSet.{u}) ∈ (P.regularCuts hM : ZFSet.{u})}) :
    (((P.regularCodeEquiv hM X : RegularCompletion P.Cond) : LowerSet P.Cond) : Set P.Cond) =
      P.decode X :=
  (rfl)

/-- The regular cut of the ground corresponding to an element of the ground-internal completion
decodes to the conditions in that element. -/
@[simp]
theorem decode_regularCodeEquiv_symm_apply (b : P.internalCompletion hM) :
    P.decode ((P.regularCodeEquiv hM).symm b : M) =
      (((b : RegularCompletion P.Cond) : LowerSet P.Cond) : Set P.Cond) := by
  rw [← coe_regularCodeEquiv_apply, Equiv.apply_symm_apply]

/-- For a set `F` of subsets of the set of conditions, in particular a family of regular cuts of
the ground, the element of the ground-internal completion decoded from a regular cut `X` of the
ground is among the regular cuts decoded from the members of `F` exactly when `X` belongs to
`F`. -/
theorem coe_regularCodeEquiv_mem_decodeFamily_iff {F : ZFSet.{u}}
    (hF : ∀ Y ∈ F, Y ⊆ P.carrier)
    (X : {X : M // (X : ZFSet.{u}) ∈ (P.regularCuts hM : ZFSet.{u})}) :
    (P.regularCodeEquiv hM X : RegularCompletion P.Cond) ∈ P.decodeFamily F ↔
      ((X : M) : ZFSet.{u}) ∈ F := by
  rw [mem_decodeFamily, coe_regularCodeEquiv_apply]
  refine ⟨fun ⟨Y, hYF, hY⟩ ↦ ?_, fun hX ↦ ⟨_, hX, rfl⟩⟩
  rwa [← (P.decode_inj (hF Y hYF) ((mem_regularCuts hM).1 X.property).1).1 hY]

variable (P) in
/-- The canonical map of the decoded preorder into its ground-internal completion, sending a
condition to its regular cut. It is a completion map: a monotone map into the nonzero elements
with dense range, such that conditions whose images meet are compatible. The ground-internal
completion need not be externally complete. -/
def internalCompletionMap : CompletionMap P.Cond (P.internalCompletion hM) where
  toFun p := ⟨regularCondition p, regularCondition_mem_internalCompletion hM p⟩
  monotone' _ _ h := regularCondition_mono h
  ne_bot' p h := regularCondition_ne_bot p (congrArg Subtype.val h)
  exists_le_le_of_inf_ne_bot' _ _ h :=
    regularCondition_inf_regularCondition_ne_bot_iff.1 fun h' ↦ h (Subtype.ext h')
  exists_le' _ hb := exists_regularCondition_le fun h ↦ hb (Subtype.ext h)

/-- The inclusion into `RO(P)` sends the image of a condition in the ground-internal completion
to its image in `RO(P)`. -/
@[simp]
theorem coe_internalCompletionMap_apply (p : P.Cond) :
    (P.internalCompletionMap hM p : RegularCompletion P.Cond) = regularCondition p :=
  (rfl)

end InternalCompletion

end TauCeti.Forcing.CodedPreorder
