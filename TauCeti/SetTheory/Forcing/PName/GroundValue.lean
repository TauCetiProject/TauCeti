/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.SetTheory.Forcing.Antichain
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.PName.Forces
public import TauCeti.SetTheory.ZFC.PSet

/-!
# The deciding antichain of a name forced into a ground set

Let `P` be a preorder of forcing conditions with a weakest condition, `x` a pre-set, a ground set
through its canonical name `x.toPName`, and `τ` a poset name. If a condition `p` forces
`τ ∈ x.toPName`, then the conditions forcing `τ` equal to the canonical name of some member of `x`
are dense below `p` (`TauCeti.Forcing.PName.forcesMem_toPName_iff`). Refining them to an antichain
gives the *deciding antichain* of `τ` below `p`: an antichain `A` of conditions below `p`, predense
below `p`, each of whose conditions `a` forces `τ` equal to the canonical name of a chosen member
`x.Func (g a)` of `x`. The chosen members are the *possible values* of `τ` below `p`: they form a
sub-pre-set `y ⊆ x` with at most as many members as `A` has conditions, and `p` already forces
`τ ∈ y.toPName`.

A chain condition on `P` therefore bounds the possible values: when every antichain of
conditions has cardinality less than `κ`, `y` has fewer than `κ` members, and when `P` is ccc, `y`
is countable.
For a family of names indexed by `ι`, the union of these covers bounds the possible values of all
of them at once: by `#ι * μ` when antichains have cardinality at most `μ`, and by less than `κ`
when `κ` is regular, antichains have cardinality less than `κ` and `ι` has fewer than `κ` members.

The same argument applies to an existential statement over a ground set, for the forcing relation
of formulas over a family `N` of names containing the canonical names of the members of `x`: if
`p` forces `∃ y, y ∈ x.toPName ∧ φ(y)`, then densely below `p` conditions force `φ` of the canonical
name of a member of `x` drawn from a set of members no larger than an antichain. This is the form
in which the argument bounds the values of a function forced to map into a ground set, a step
towards the preservation of cardinals and cofinalities at least `κ` by a forcing with the
`κ`-chain condition, for `κ` regular. Countability and the chain conditions are external here, so
these bounds alone do not give preservation over a material ground model: that needs the chain
condition to hold inside the ground and the covers to be coded in the ground. The Boolean-valued
form of these bounds is
`TauCeti.Forcing.CompletionMap.exists_subset_lift_mk_lt_forall_le_exists_le_eqVal`.

## Main declarations

* `TauCeti.Forcing.PName.ForcesMem.exists_isAntichain_forcesEq_toPName`: the deciding antichain of
  a name forced into the canonical name of a pre-set.
* `TauCeti.Forcing.PName.ForcesMem.exists_subset_forcesMem_toPName_lift_mk_le`: the possible
  values form a sub-pre-set no larger than an antichain.
* `TauCeti.Forcing.PName.ForcesMem.exists_subset_lift_mk_lt_forcesMem_toPName`,
  `TauCeti.Forcing.PName.ForcesMem.exists_subset_lift_mk_le_forcesMem_toPName`,
  `TauCeti.Forcing.IsCCC.exists_subset_countable_forcesMem_toPName`: a chain condition bounds the
  number of possible values.
* `TauCeti.Forcing.PName.exists_subset_lift_mk_le_forall_forcesMem_toPName`,
  `TauCeti.Forcing.PName.exists_subset_lift_mk_lt_forall_forcesMem_toPName`,
  `TauCeti.Forcing.IsCCC.exists_subset_mk_le_forall_forcesMem_toPName`: a single cover of the
  possible values of a family of names.
* `TauCeti.Forcing.PName.exists_isAntichain_lift_mk_le_forall_le_exists_le_forces`,
  `TauCeti.Forcing.PName.exists_lift_mk_lt_forall_le_exists_le_forces`,
  `TauCeti.Forcing.IsCCC.exists_countable_forall_le_exists_le_forces`: the possible witnesses of an
  existential statement over a ground set.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, Lemma 5.5 (a forcing with the `κ`-chain condition approximates functions into the
  ground by sets of fewer than `κ` possible values) and Theorem 5.10 (preservation of cardinals and
  cofinalities).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

universe u w

open Cardinal Set FirstOrder Language BoundedFormula

namespace TauCeti.Forcing

namespace PName

variable {P : Type u} [Preorder P] [OrderTop P] {τ : PName.{u, w} P} {x : PSet.{w}} {p : P}

/-! ### The deciding antichain of a name forced into a ground set -/

/-- **The deciding antichain.** If `p` forces a name `τ` to belong to the canonical name of a
pre-set `x`, there is an antichain `A` of conditions below `p`, predense below `p`, and an
assignment `g` of a member of `x` to each condition of `A`, such that each `a ∈ A` forces `τ` equal
to the canonical name of `x.Func (g a)`, and the conditions forcing `τ` equal to one of these
canonical names are dense below `p`. -/
theorem ForcesMem.exists_isAntichain_forcesEq_toPName (h : τ.ForcesMem x.toPName p) :
    ∃ A ⊆ Iic p, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧
      (∀ q ≤ p, ∃ a ∈ A, ∃ r, r ≤ q ∧ r ≤ a) ∧
      ∃ g : A → x.Type, (∀ a, τ.ForcesEq (x.Func (g a)).toPName a) ∧
        ∀ r ≤ p, ∃ q ≤ r, ∃ a, τ.ForcesEq (x.Func (g a)).toPName q :=
  exists_isAntichain_forall_mem_forall_le_exists_le_mem
    (R := fun a ↦ {q | τ.ForcesEq (x.Func a).toPName q}) (fun _ _ _ hba ha ↦ ha.mono hba)
    (forcesMem_toPName_iff.1 h)

/-- **The possible values of a name forced into a ground set.** If `p` forces `τ` to belong to the
canonical name of a pre-set `x`, there is a sub-pre-set `y ⊆ x` such that `p` forces `τ` to belong
to the canonical name of `y`, together with an antichain of conditions with at least as many
conditions as `y` has members. -/
theorem ForcesMem.exists_subset_forcesMem_toPName_lift_mk_le (h : τ.ForcesMem x.toPName p) :
    ∃ y : PSet.{w}, y ⊆ x ∧ τ.ForcesMem y.toPName p ∧
      ∃ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧
        lift.{u} #y.Type ≤ lift.{w} #A := by
  obtain ⟨A, -, hA, -, g, -, hg⟩ := h.exists_isAntichain_forcesEq_toPName
  refine ⟨⟨range g, fun a ↦ x.Func a⟩, fun a ↦ ⟨a.val, PSet.Equiv.refl _⟩,
    forcesMem_toPName_iff.2 fun r hr ↦ ?_, A, hA, mk_range_le_lift⟩
  obtain ⟨q, hqr, a, hq⟩ := hg r hr
  exact ⟨q, hqr, ⟨g a, mem_range_self a⟩, hq⟩

/-- If every antichain of conditions has cardinality less than `κ`, a name `τ` forced at `p` into
the canonical name of a pre-set `x` has fewer than `κ` possible values: there is a sub-pre-set
`y ⊆ x` with fewer than `κ` members such that `p` forces `τ` into the canonical name of `y`. -/
theorem ForcesMem.exists_subset_lift_mk_lt_forcesMem_toPName {κ : Cardinal.{max u w}}
    (hP : ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → lift.{w} #A < κ)
    (h : τ.ForcesMem x.toPName p) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{u} #y.Type < κ ∧ τ.ForcesMem y.toPName p := by
  obtain ⟨y, hyx, hy, A, hA, hyA⟩ := h.exists_subset_forcesMem_toPName_lift_mk_le
  exact ⟨y, hyx, hyA.trans_lt (hP A hA), hy⟩

/-- If every antichain of conditions has cardinality at most `μ`, a name `τ` forced at `p` into the
canonical name of a pre-set `x` has at most `μ` possible values: there is a sub-pre-set `y ⊆ x`
with at most `μ` members such that `p` forces `τ` into the canonical name of `y`. -/
theorem ForcesMem.exists_subset_lift_mk_le_forcesMem_toPName {μ : Cardinal.{max u w}}
    (hP : ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → lift.{w} #A ≤ μ)
    (h : τ.ForcesMem x.toPName p) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{u} #y.Type ≤ μ ∧ τ.ForcesMem y.toPName p := by
  obtain ⟨y, hyx, hy, A, hA, hyA⟩ := h.exists_subset_forcesMem_toPName_lift_mk_le
  exact ⟨y, hyx, hyA.trans (hP A hA), hy⟩

/-- If every antichain of conditions has cardinality at most `μ`, a family `τ` of names indexed by
`ι`, each forced at `p` into the canonical name of a pre-set `x`, has at most `#ι * μ` possible
values: there is a sub-pre-set `y ⊆ x` with at most `#ι * μ` members such that `p` forces each
`τ i` into the canonical name of `y`. -/
theorem exists_subset_lift_mk_le_forall_forcesMem_toPName {ι : Type w}
    (τ : ι → PName.{u, w} P) {μ : Cardinal.{max u w}}
    (hP : ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → lift.{w} #A ≤ μ)
    (h : ∀ i, (τ i).ForcesMem x.toPName p) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{u} #y.Type ≤ lift.{u} #ι * μ ∧
      ∀ i, (τ i).ForcesMem y.toPName p := by
  choose y hyx hy hτy using fun i ↦ (h i).exists_subset_lift_mk_le_forcesMem_toPName hP
  exact ⟨⋃₀ PSet.mk ι y, PSet.sUnion_subset hyx, PSet.lift_mk_sUnion_mk_le hy,
    fun i ↦ (hτy i).toPName_mono (PSet.func_subset_sUnion (PSet.mk ι y) i)⟩

/-- If `κ` is regular and every antichain of conditions has cardinality less than `κ`, a family
`τ` of fewer than `κ` names, each forced at `p` into the canonical name of a pre-set `x`, has fewer
than `κ` possible values: there is a sub-pre-set `y ⊆ x` with fewer than `κ` members such that `p`
forces each `τ i` into the canonical name of `y`. -/
theorem exists_subset_lift_mk_lt_forall_forcesMem_toPName {ι : Type w}
    (τ : ι → PName.{u, w} P) {κ : Cardinal.{max u w}} (hκ : κ.IsRegular) (hι : lift.{u} #ι < κ)
    (hP : ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → lift.{w} #A < κ)
    (h : ∀ i, (τ i).ForcesMem x.toPName p) :
    ∃ y : PSet.{w}, y ⊆ x ∧ lift.{u} #y.Type < κ ∧ ∀ i, (τ i).ForcesMem y.toPName p := by
  choose y hyx hy hτy using fun i ↦ (h i).exists_subset_lift_mk_lt_forcesMem_toPName hP
  exact ⟨⋃₀ PSet.mk ι y, PSet.sUnion_subset hyx, PSet.lift_mk_sUnion_mk_lt hκ hι hy,
    fun i ↦ (hτy i).toPName_mono (PSet.func_subset_sUnion (PSet.mk ι y) i)⟩

/-! ### Existential statements over a ground set -/

variable {N : Set (PName.{u, w} P)} {α : Type*} {n : ℕ} {v : α → N} {xs : Fin n → N}

/-- **The possible witnesses of an existential statement over a ground set.** Let `c` be a free
variable assigned the canonical name of a pre-set `x`, whose members have their canonical names in
the family `N`. If `p` forces `∃ y, y ∈ c ∧ φ(y)`, there is a set `S` of members of `x`, no larger
than an antichain of conditions, such that conditions forcing `φ` of the canonical name of a member
of `S` are dense below `p`. -/
theorem exists_isAntichain_lift_mk_le_forall_le_exists_le_forces
    {φ : Language.set.BoundedFormula α (n + 1)} (hx : ∀ a, (x.Func a).toPName ∈ N) {c : α}
    (hc : (v c).val = x.toPName)
    (h : Forces N (mem.boundedFormula₂ &(Fin.last n) (var (Sum.inl c)) ⊓ φ).ex v xs p) :
    ∃ S : Set x.Type, (∃ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A ∧
      lift.{u} #S ≤ lift.{w} #A) ∧
      ∀ r ≤ p, ∃ q ≤ r, ∃ a ∈ S, Forces N φ v (Fin.snoc xs ⟨(x.Func a).toPName, hx a⟩) q := by
  -- Densely below `p`, some condition forces `φ` of a witness `σ` and forces `σ` equal to the
  -- canonical name of a member of `x`; substituting that canonical name for `σ` preserves `φ`.
  have hdense (r : P) (hr : r ≤ p) : ∃ q ≤ r, ∃ a : x.Type,
      Forces N φ v (Fin.snoc xs ⟨(x.Func a).toPName, hx a⟩) q := by
    obtain ⟨q, hqr, σ, hq⟩ := (forces_ex _).1 h r hr
    simp only [forces_inf, forces_mem_boundedFormula₂, Function.comp_apply, Term.toVar_var,
      Sum.elim_inr, Sum.elim_inl, Fin.snoc_last, hc] at hq
    obtain ⟨s, hsq, a, hs⟩ := forcesMem_toPName_iff.1 hq.1 q le_rfl
    exact ⟨s, hsq.trans hqr, a, (hq.2.mono hsq).of_forall_forcesEq (fun _ ↦ forcesEq_self _ _)
      (forcesEq_snoc (fun _ ↦ forcesEq_self _ _) hs)⟩
  obtain ⟨A, -, hA, -, g, -, hg⟩ := exists_isAntichain_forall_mem_forall_le_exists_le_mem
    (R := fun a ↦ {q | Forces N φ v (Fin.snoc xs ⟨(x.Func a).toPName, hx a⟩) q})
    (fun _ _ _ hba ha ↦ ha.mono hba) hdense
  refine ⟨range g, ⟨A, hA, mk_range_le_lift⟩, fun r hr ↦ ?_⟩
  obtain ⟨q, hqr, a, hq⟩ := hg r hr
  exact ⟨q, hqr, g a, mem_range_self a, hq⟩

/-- If every antichain of conditions has cardinality less than `κ` and `p` forces
`∃ y, y ∈ c ∧ φ(y)`, with `c` assigned the canonical name of a pre-set `x`, there is a set `S` of
fewer than `κ` members of `x` such that conditions forcing `φ` of the canonical name of a member of
`S` are dense below `p`. -/
theorem exists_lift_mk_lt_forall_le_exists_le_forces {κ : Cardinal.{max u w}}
    (hP : ∀ A : Set P, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) A → lift.{w} #A < κ)
    {φ : Language.set.BoundedFormula α (n + 1)} (hx : ∀ a, (x.Func a).toPName ∈ N) {c : α}
    (hc : (v c).val = x.toPName)
    (h : Forces N (mem.boundedFormula₂ &(Fin.last n) (var (Sum.inl c)) ⊓ φ).ex v xs p) :
    ∃ S : Set x.Type, lift.{u} #S < κ ∧
      ∀ r ≤ p, ∃ q ≤ r, ∃ a ∈ S, Forces N φ v (Fin.snoc xs ⟨(x.Func a).toPName, hx a⟩) q := by
  obtain ⟨S, ⟨A, hA, hSA⟩, hS⟩ := exists_isAntichain_lift_mk_le_forall_le_exists_le_forces hx hc h
  exact ⟨S, hSA.trans_lt (hP A hA), hS⟩

end PName

/-! ### Countable chain condition -/

variable {P : Type u} [Preorder P] [OrderTop P] {x : PSet.{w}} {p : P}

/-- For a ccc preorder of conditions, a name `τ` forced at `p` into the canonical name of a pre-set
`x` has countably many possible values: there is a countable sub-pre-set `y ⊆ x` such that `p`
forces `τ` into the canonical name of `y`. Countability is external. -/
theorem IsCCC.exists_subset_countable_forcesMem_toPName (hP : IsCCC P) {τ : PName.{u, w} P}
    (h : τ.ForcesMem x.toPName p) :
    ∃ y : PSet.{w}, y ⊆ x ∧ Countable y.Type ∧ τ.ForcesMem y.toPName p := by
  obtain ⟨y, hyx, hy, hτy⟩ :=
    h.exists_subset_lift_mk_le_forcesMem_toPName fun _ hA ↦ hP.lift_mk_le_aleph0 hA
  exact ⟨y, hyx, mk_le_aleph0_iff.1 (lift_le_aleph0.1 hy), hτy⟩

/-- For a ccc preorder of conditions, a family `τ` of names indexed by `ι`, each forced at `p` into
the canonical name of a pre-set `x`, has at most `#ι * ℵ₀` possible values: there is a sub-pre-set
`y ⊆ x` with at most `#ι * ℵ₀` members such that `p` forces each `τ i` into the canonical name of
`y`. Countability is external. -/
theorem IsCCC.exists_subset_mk_le_forall_forcesMem_toPName (hP : IsCCC P) {ι : Type w}
    (τ : ι → PName.{u, w} P) (h : ∀ i, (τ i).ForcesMem x.toPName p) :
    ∃ y : PSet.{w}, y ⊆ x ∧ #y.Type ≤ #ι * ℵ₀ ∧ ∀ i, (τ i).ForcesMem y.toPName p := by
  obtain ⟨y, hyx, hy, hτy⟩ := PName.exists_subset_lift_mk_le_forall_forcesMem_toPName τ (μ := ℵ₀)
    (fun _ hA ↦ hP.lift_mk_le_aleph0 hA) h
  rw [← lift_aleph0.{u, w}, ← lift_mul, lift_le] at hy
  exact ⟨y, hyx, hy, hτy⟩

/-- For a ccc preorder of conditions, if `p` forces `∃ y, y ∈ c ∧ φ(y)`, with `c` assigned the
canonical name of a pre-set `x`, there is a countable set `S` of members of `x` such that
conditions forcing `φ` of the canonical name of a member of `S` are dense below `p`. Countability
is external. -/
theorem IsCCC.exists_countable_forall_le_exists_le_forces (hP : IsCCC P)
    {N : Set (PName.{u, w} P)} {α : Type*} {n : ℕ} {v : α → N} {xs : Fin n → N}
    {φ : Language.set.BoundedFormula α (n + 1)} (hx : ∀ a, (x.Func a).toPName ∈ N) {c : α}
    (hc : (v c).val = x.toPName)
    (h : PName.Forces N (mem.boundedFormula₂ &(Fin.last n) (var (Sum.inl c)) ⊓ φ).ex v xs p) :
    ∃ S : Set x.Type, S.Countable ∧ ∀ r ≤ p, ∃ q ≤ r, ∃ a ∈ S,
      PName.Forces N φ v (Fin.snoc xs ⟨(x.Func a).toPName, hx a⟩) q := by
  obtain ⟨S, ⟨A, hA, hSA⟩, hS⟩ :=
    PName.exists_isAntichain_lift_mk_le_forall_le_exists_le_forces hx hc h
  exact ⟨S, le_aleph0_iff_set_countable.1 (lift_le_aleph0.1 (hSA.trans (hP.lift_mk_le_aleph0 hA))),
    hS⟩

end TauCeti.Forcing
