/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Forces
public import TauCeti.SetTheory.Forcing.CodedPreorder.RegularCompletion
public import TauCeti.SetTheory.Forcing.PName.Completion

/-!
# Ground-internal Boolean values of formulas

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF. For a bounded
formula `φ` of set theory with finitely many free variables, assigned ground names `τ`, the set of
conditions forcing `φ(τ)`, the quantifiers ranging over the ground names, is

* a lower set, by persistence of forcing (`TauCeti.Forcing.PName.Forces.mono`);
* a regular cut, since a condition below which the conditions forcing `φ(τ)` are dense forces
  `φ(τ)` (`TauCeti.Forcing.PName.forces_iff_dense`);
* coded in `M`, by the definability of forcing formula by formula
  (`TauCeti.Forcing.CodedPreorder.isCoded_setOf_forces`).

So it is an element of the ground-internal completion `RO(P)^M`
(`TauCeti.Forcing.CodedPreorder.internalCompletion`), the *ground-internal Boolean value*
`‖φ(τ)‖ = {p | p ⊩ φ(τ)}` (`TauCeti.Forcing.CodedPreorder.internalTruth`). This file develops it:

* **Comparison with the external Boolean value.** Under the inclusion of `RO(P)^M` into the
  external regular completion `RO(P)` of the decoded preorder, `‖φ(τ)‖` is the Boolean value of
  `φ` in the Boolean-valued universe over `RO(P)`, at the relabelled names, the quantifiers ranging
  over the relabelled ground names (`TauCeti.Forcing.CodedPreorder.coe_internalTruth`). The same
  holds in any complete Boolean algebra `B` receiving a completion map of the decoded preorder,
  through the isomorphism `RO(P) ≃o B` that this map induces
  (`TauCeti.Forcing.CodedPreorder.regularCompletionOrderIso_internalTruth`). Both are corollaries
  of the comparison `p ⊩ φ ↔ e p ≤ ⟦φ⟧` between forcing and Boolean values
  (`TauCeti.Forcing.CompletionMap.forces_iff_le_truth`): an element `b` of `RO(P)` is the set of
  the conditions `p` whose image lies below `b`. The algebra `RO(P)^M` is not externally
  complete, and none of this uses its joins.
* **The recursive equations.** The Boolean value of `⊥` is `⊥`, an implication has the Heyting
  implication of the values, and so on for the other connectives
  (`TauCeti.Forcing.CodedPreorder.internalTruth_imp` and its neighbours). The value of `∀ x, φ` is
  the greatest lower bound in `RO(P)^M` of the values of the instances `φ(σ)` at the ground names
  `σ`, and the value of `∃ x, φ` their least upper bound
  (`TauCeti.Forcing.CodedPreorder.isGLB_internalTruth_all`,
  `TauCeti.Forcing.CodedPreorder.isLUB_internalTruth_ex`).
* **The attained values form a set of the ground.** For fixed names of the other variables, the
  values `‖φ(τ, σ)‖` at the ground names `σ` are the regular cuts decoded from the members of one
  element of `M` (`TauCeti.Forcing.CodedPreorder.exists_decodeFamily_eq_range_internalTruth`). It
  is obtained by Separation from the set of the regular cuts of `M`, the defining property being
  definable over `M` by the definability of forcing
  (`TauCeti.Forcing.CodedPreorder.definable_forces_snoc`). So the bounds of the previous item are
  the meet and the join of a family coded in the ground, which `RO(P)^M` has by
  `TauCeti.Forcing.CodedPreorder.isGLB_decodeFamily` and
  `TauCeti.Forcing.CodedPreorder.isLUB_decodeFamily`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.internalTruth`: the ground-internal Boolean value of a formula,
  with `TauCeti.Forcing.CodedPreorder.mem_internalTruth_iff` and
  `TauCeti.Forcing.CodedPreorder.internalCompletionMap_le_internalTruth_iff`.
* `TauCeti.Forcing.CodedPreorder.coe_internalTruth`,
  `TauCeti.Forcing.CodedPreorder.regularCompletionOrderIso_internalTruth`: it is the external
  Boolean value over the relabelled ground names.
* `TauCeti.Forcing.CodedPreorder.isGLB_internalTruth_all`,
  `TauCeti.Forcing.CodedPreorder.isLUB_internalTruth_ex`: the quantifier equations in
  `RO(P)^M`.
* `TauCeti.Forcing.CodedPreorder.exists_decodeFamily_eq_range_internalTruth`: the values of the
  instances of a formula form a family coded in the ground.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §7 (the Boolean value of a formula in the regular-open completion computed in the
  ground model, as the regular open set of the conditions forcing it).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the Boolean
  values of the forcing language and the forcing relation, `p ⊩ φ` exactly when the image of `p`
  lies below `‖φ‖`).
-/

public section

universe u v

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet BoundedFormula Set

variable {M : ZFSet.{u}} {P : CodedPreorder M} {α : Type*} [Finite α] {n : ℕ}

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]

variable (P) in
/-- The **ground-internal Boolean value** `‖φ(v, xs)‖` of a bounded formula `φ` of set theory,
with finitely many free variables, at ground names `v` and `xs` assigned to its free and bound
variables: the regular cut of the conditions forcing `φ`, the quantifiers ranging over the ground
names, as an element of the ground-internal completion `RO(P)^M`. -/
def internalTruth (φ : Language.set.BoundedFormula α n) (v : α → P.groundNames)
    (xs : Fin n → P.groundNames) : P.internalCompletion hM :=
  ⟨⟨⟨{p | PName.Forces P.groundNames φ v xs p}, fun _ _ hqp hp ↦ hp.mono hqp⟩,
    LowerSet.isRegular_iff.2 fun _ h ↦ PName.forces_iff_dense.2 h⟩,
    (mem_internalCompletion hM).2 (isCoded_setOf_forces hM φ v xs)⟩

variable {φ : Language.set.BoundedFormula α n} {v : α → P.groundNames}
  {xs : Fin n → P.groundNames} {p : P.Cond}

/-- The conditions in the ground-internal Boolean value of `φ` are the conditions forcing `φ`. -/
@[simp]
theorem mem_internalTruth_iff :
    p ∈ ((P.internalTruth hM φ v xs : RegularCompletion P.Cond) : LowerSet P.Cond) ↔
      PName.Forces P.groundNames φ v xs p :=
  Iff.rfl

/-- A condition forces `φ` exactly when its image in the ground-internal completion lies below the
ground-internal Boolean value of `φ`. -/
@[simp]
theorem internalCompletionMap_le_internalTruth_iff :
    P.internalCompletionMap hM p ≤ P.internalTruth hM φ v xs ↔
      PName.Forces P.groundNames φ v xs p := by
  rw [← Subtype.coe_le_coe, coe_internalCompletionMap_apply, regularCondition_le_iff,
    mem_internalTruth_iff]

/-- **The ground-internal Boolean value is the external Boolean value.** Under the inclusion of the
ground-internal completion into the regular completion `RO(P)` of the decoded preorder, the
ground-internal Boolean value of `φ` is the Boolean value of `φ` in the Boolean-valued universe
over `RO(P)`, the quantifiers ranging over the relabellings of the ground names and the variables
being assigned the relabellings of `v` and `xs`. -/
theorem coe_internalTruth (φ : Language.set.BoundedFormula α n) (v : α → P.groundNames)
    (xs : Fin n → P.groundNames) :
    (P.internalTruth hM φ v xs : RegularCompletion P.Cond) =
      BName.truth (PName.relabel regularCompletionMap '' P.groundNames) φ
        (imageFactorization (PName.relabel regularCompletionMap) _ ∘ v)
        (imageFactorization (PName.relabel regularCompletionMap) _ ∘ xs) := by
  -- Both sides contain a condition exactly when it forces `φ`.
  have h (p : P.Cond) : regularCompletionMap p ≤ (P.internalTruth hM φ v xs : _) ↔
      PName.Forces P.groundNames φ v xs p := by
    rw [coe_regularCompletionMap, regularCondition_le_iff, mem_internalTruth_iff]
  refine le_antisymm (regularCompletionMap.le_of_forall_le_imp_le fun p hp ↦ ?_)
    (regularCompletionMap.le_of_forall_le_imp_le fun p hp ↦ ?_)
  · exact (regularCompletionMap.forces_iff_le_truth φ v xs).1 ((h p).1 hp)
  · exact (h p).2 ((regularCompletionMap.forces_iff_le_truth φ v xs).2 hp)

/-- **The ground-internal Boolean value in any completion.** Let `e` be a completion map of the
decoded preorder into a complete Boolean algebra `B`. The isomorphism `RO(P) ≃o B` induced by `e`
sends the ground-internal Boolean value of `φ` to the Boolean value of `φ` in the Boolean-valued
universe over `B`, the quantifiers ranging over the relabellings along `e` of the ground names and
the variables being assigned the relabellings of `v` and `xs`. -/
theorem regularCompletionOrderIso_internalTruth {B : Type v} [CompleteBooleanAlgebra B]
    (e : CompletionMap P.Cond B) (φ : Language.set.BoundedFormula α n) (v : α → P.groundNames)
    (xs : Fin n → P.groundNames) :
    e.regularCompletionOrderIso (P.internalTruth hM φ v xs : RegularCompletion P.Cond) =
      BName.truth (PName.relabel e '' P.groundNames) φ
        (imageFactorization (PName.relabel e) _ ∘ v)
        (imageFactorization (PName.relabel e) _ ∘ xs) := by
  -- Both sides lie above the image of a condition exactly when it forces `φ`.
  have h (p : P.Cond) : e p ≤ e.regularCompletionOrderIso (P.internalTruth hM φ v xs : _) ↔
      PName.Forces P.groundNames φ v xs p := by
    rw [← e.regularCompletionOrderIso_regularCondition, OrderIso.le_iff_le,
      regularCondition_le_iff, mem_internalTruth_iff]
  refine le_antisymm (e.le_of_forall_le_imp_le fun p hp ↦ ?_)
    (e.le_of_forall_le_imp_le fun p hp ↦ ?_)
  · exact (e.forces_iff_le_truth φ v xs).1 ((h p).1 hp)
  · exact (h p).2 ((e.forces_iff_le_truth φ v xs).2 hp)

/-! ### The recursive equations -/

/-- No condition forces `⊥`: its ground-internal Boolean value is `⊥`. -/
@[simp]
theorem internalTruth_falsum :
    P.internalTruth hM (falsum : Language.set.BoundedFormula α n) v xs = ⊥ :=
  Subtype.ext <| by simp [coe_internalTruth, BName.truth_falsum]

/-- The ground-internal Boolean value of `⊥` is `⊥`. -/
@[simp]
theorem internalTruth_bot : P.internalTruth hM (⊥ : Language.set.BoundedFormula α n) v xs = ⊥ :=
  internalTruth_falsum hM

/-- The ground-internal Boolean value of `⊤` is `⊤`. -/
@[simp]
theorem internalTruth_top : P.internalTruth hM (⊤ : Language.set.BoundedFormula α n) v xs = ⊤ :=
  Subtype.ext <| by simp [coe_internalTruth, BName.truth_top]

/-- The ground-internal Boolean value of an implication is the Heyting implication of the
values. -/
@[simp]
theorem internalTruth_imp (φ ψ : Language.set.BoundedFormula α n) :
    P.internalTruth hM (φ.imp ψ) v xs = P.internalTruth hM φ v xs ⇨ P.internalTruth hM ψ v xs :=
  Subtype.ext <| by simp [coe_internalTruth, BName.truth_imp]

/-- The ground-internal Boolean value of a negation is the complement of the value. -/
@[simp]
theorem internalTruth_not (φ : Language.set.BoundedFormula α n) :
    P.internalTruth hM φ.not v xs = (P.internalTruth hM φ v xs)ᶜ :=
  Subtype.ext <| by simp [coe_internalTruth, BName.truth_not]

/-- The ground-internal Boolean value of a conjunction is the meet of the values. -/
@[simp]
theorem internalTruth_inf (φ ψ : Language.set.BoundedFormula α n) :
    P.internalTruth hM (φ ⊓ ψ) v xs = P.internalTruth hM φ v xs ⊓ P.internalTruth hM ψ v xs :=
  Subtype.ext <| by simp [coe_internalTruth, BName.truth_inf]

/-- The ground-internal Boolean value of a disjunction is the join of the values. -/
@[simp]
theorem internalTruth_sup (φ ψ : Language.set.BoundedFormula α n) :
    P.internalTruth hM (φ ⊔ ψ) v xs = P.internalTruth hM φ v xs ⊔ P.internalTruth hM ψ v xs :=
  Subtype.ext <| by simp [coe_internalTruth, BName.truth_sup]

/-- The ground-internal Boolean value of a biconditional is the biimplication of the values. -/
@[simp]
theorem internalTruth_iff (φ ψ : Language.set.BoundedFormula α n) :
    P.internalTruth hM (φ.iff ψ) v xs =
      bihimp (P.internalTruth hM φ v xs) (P.internalTruth hM ψ v xs) := by
  simp [BoundedFormula.iff, bihimp, inf_comm]

/-- In `RO(P)`, the Boolean value of a universal formula is the meet of the Boolean values of its
instances at the ground names. -/
theorem coe_internalTruth_all (φ : Language.set.BoundedFormula α (n + 1)) :
    (P.internalTruth hM φ.all v xs : RegularCompletion P.Cond) =
      ⨅ σ, (P.internalTruth hM φ v (Fin.snoc xs σ) : RegularCompletion P.Cond) := by
  simp only [coe_internalTruth, BName.truth_all, Fin.comp_snoc]
  exact (imageFactorization_surjective.iInf_comp (g := fun d ↦ BName.truth _ φ _
    (Fin.snoc (imageFactorization (PName.relabel regularCompletionMap) _ ∘ xs) d))).symm

/-- In `RO(P)`, the Boolean value of an existential formula is the join of the Boolean values of
its instances at the ground names. -/
theorem coe_internalTruth_ex (φ : Language.set.BoundedFormula α (n + 1)) :
    (P.internalTruth hM φ.ex v xs : RegularCompletion P.Cond) =
      ⨆ σ, (P.internalTruth hM φ v (Fin.snoc xs σ) : RegularCompletion P.Cond) := by
  simp only [coe_internalTruth, BName.truth_ex, Fin.comp_snoc]
  exact (imageFactorization_surjective.iSup_comp (g := fun d ↦ BName.truth _ φ _
    (Fin.snoc (imageFactorization (PName.relabel regularCompletionMap) _ ∘ xs) d))).symm

/-- **The universal quantifier in the ground-internal completion.** The ground-internal Boolean
value of `∀ x, φ` is the greatest lower bound in `RO(P)^M` of the values of the instances of `φ` at
the ground names. -/
theorem isGLB_internalTruth_all (φ : Language.set.BoundedFormula α (n + 1)) :
    IsGLB (range fun σ ↦ P.internalTruth hM φ v (Fin.snoc xs σ))
      (P.internalTruth hM φ.all v xs) := by
  refine IsGLB.of_image (f := ((↑) : P.internalCompletion hM → RegularCompletion P.Cond))
    Subtype.coe_le_coe ?_
  rw [← range_comp, coe_internalTruth_all]
  exact isGLB_iInf

/-- **The existential quantifier in the ground-internal completion.** The ground-internal Boolean
value of `∃ x, φ` is the least upper bound in `RO(P)^M` of the values of the instances of `φ` at
the ground names. -/
theorem isLUB_internalTruth_ex (φ : Language.set.BoundedFormula α (n + 1)) :
    IsLUB (range fun σ ↦ P.internalTruth hM φ v (Fin.snoc xs σ))
      (P.internalTruth hM φ.ex v xs) := by
  refine IsLUB.of_image (f := ((↑) : P.internalCompletion hM → RegularCompletion P.Cond))
    Subtype.coe_le_coe ?_
  rw [← range_comp, coe_internalTruth_ex]
  exact isLUB_iSup

/-! ### The values of the instances of a formula form a set of the ground -/

/-- **The values of the instances of a formula are coded in the ground.** For ground names `v` and
`xs` assigned to the free variables and the first `n` bound variables of `φ`, some element `F` of
the ground has as decoded regular cuts exactly the ground-internal Boolean values of `φ` at `v`,
`xs` and a ground name for the last bound variable. -/
theorem exists_decodeFamily_eq_range_internalTruth (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    ∃ F : M, P.decodeFamily F =
      range fun σ ↦ (P.internalTruth hM φ v (Fin.snoc xs σ) : RegularCompletion P.Cond) := by
  -- The members of `F` are the regular cuts `X` of the ground such that, for some name code `x`,
  -- the members of `X` are the conditions forcing `φ` at the ground name coded by `x`.
  let S : ZFSet.{u} → M → Prop := fun q x ↦ ∃ (hc : q ∈ (P.carrier : ZFSet.{u}))
    (hx : P.IsNameCode x), PName.Forces P.groundNames φ v
      (Fin.snoc xs ⟨P.decodeName x, decodeName_mem_groundNames x.prop hx⟩) ⟨q, hc⟩
  let R : ZFSet.{u} → Prop := fun X ↦ ∃ x : M, P.IsNameCode x ∧ ∀ q : M, (q : ZFSet.{u}) ∈ X ↔ S q x
  have h₁ : (Set.univ : Set M).Definable Language.set {z : (Fin 1 ⊕ Unit) ⊕ Unit → M |
      (z (Sum.inr ()) : ZFSet.{u}) ∈ (z (Sum.inl (Sum.inl 0)) : ZFSet.{u}) ↔
        S (z (Sum.inr ())) (z (Sum.inl (Sum.inr ())))} :=
    (definable_mem _ _ _).ofPred_iff ((definable_forces_snoc (P := P) hM φ v xs).preimage_comp
      ![Sum.inr (), Sum.inl (Sum.inr ())])
  have h₂ : (Set.univ : Set M).Definable Language.set {w : Fin 1 ⊕ Unit → M |
      P.IsNameCode (w (Sum.inr ())) ∧ ∀ q : M, (q : ZFSet.{u}) ∈ (w (Sum.inl 0) : ZFSet.{u}) ↔
        S q (w (Sum.inr ()))} :=
    ((definable_isNameCode (P := P) hM).preimage_comp ![Sum.inr ()]).inter
      (Set.Definable.ofPred_forall (L := Language.set) h₁)
  have hR : (Set.univ : Set M).Definable Language.set {w : Fin 1 → M | R (w 0)} :=
    Set.Definable.ofPred_exists (L := Language.set) h₂
  refine ⟨⟨_, hM.sep_mem_of_definable hR (P.regularCuts hM).prop⟩, Set.ext fun b ↦ ?_⟩
  simp only [mem_decodeFamily, ZFSet.mem_sep, Set.mem_range]
  constructor
  · -- A member of `F` coding `b` decodes to the value at the name coded by its witness `x`.
    rintro ⟨X, ⟨-, x, hx, hX⟩, hXb⟩
    refine ⟨⟨P.decodeName x, decodeName_mem_groundNames x.prop hx⟩,
      Heyting.Regular.coe_injective (SetLike.coe_injective (Set.ext fun p ↦ ?_))⟩
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_internalTruth_iff, ← SetLike.mem_coe, ← hXb,
      mem_decode, hX ⟨p.val, p.val_mem hM⟩]
    exact ⟨fun h ↦ ⟨p.mem_carrier, hx, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · -- The value at a ground name coded by `x` is decoded from a regular cut of the ground, which
    -- has `x` as a witness.
    rintro ⟨⟨σ, hσ⟩, rfl⟩
    obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hσ
    set Y := (P.regularCodeEquiv hM).symm
      (P.internalTruth hM φ v (Fin.snoc xs ⟨P.decodeName x, hσ⟩))
    have hY := decode_regularCodeEquiv_symm_apply hM
      (P.internalTruth hM φ v (Fin.snoc xs ⟨P.decodeName x, hσ⟩))
    refine ⟨Y.val, ⟨Y.prop, ⟨x, hxM⟩, hx, fun q ↦ ⟨fun hq ↦ ?_, fun ⟨hc, _, hF⟩ ↦ ?_⟩⟩, hY⟩
    · have hc := ((mem_regularCuts hM).1 Y.prop).1 hq
      have hqY : (⟨q, hc⟩ : P.Cond) ∈ P.decode (Y : M) := mem_decode.2 hq
      rw [hY, SetLike.mem_coe, mem_internalTruth_iff] at hqY
      exact ⟨hc, hx, hqY⟩
    · have hqY : (⟨q, hc⟩ : P.Cond) ∈ P.decode (Y : M) := by
        rw [hY, SetLike.mem_coe, mem_internalTruth_iff]
        exact hF
      exact mem_decode.1 hqY

end Ground

end TauCeti.Forcing.CodedPreorder
