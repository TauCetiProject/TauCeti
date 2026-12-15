/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.BName.Check

/-!
# Poset names and their valuations

A name over a preorder `P` of forcing conditions is a well-founded tree whose children carry
conditions: the name `mk ι child cond` has the children `child i` for `i : ι`, and `cond i` is
the condition under which `child i` is asserted to belong to it. These are the names of set
forcing (the `P`-names of the literature) from which a generic extension is built: the valuation
`τ.val G` of a name `τ` at a set `G` of conditions, in practice a generic filter, is the pre-set of
the valuations of the children whose condition lies in `G`. Child indices live in a universe `w`
separate from the universe of `P`, as in Mathlib's pre-sets `PSet`. Nothing in this file uses the
order on `P`, so the declarations are stated for an arbitrary type of conditions.

Poset names have the same shape as the Boolean-weighted names `TauCeti.Forcing.BName`, but the
labels play different roles: a condition is a strengthening requirement on the generic filter,
while a weight is a truth value. Relabelling a poset name along a map of conditions into a Boolean
algebra, in practice a completion map, turns it into a Boolean-weighted name, and valuation commutes
with this translation once sets of truth values are pulled back to sets of conditions
(`TauCeti.Forcing.PName.val_relabel`).

The file develops:

* the children of a name, the immediate-subname relation, which is well-founded, and the closure
  of a family of names under subnames; the valuations of the members of a subname-closed family
  form a transitive family of pre-sets;
* the valuation of a name at a set of conditions;
* the canonical name `x.toPName` of a pre-set `x` (the check name of the literature), whose
  children carry the weakest condition `⊤`, and whose valuation at any set of conditions
  containing `⊤` is equivalent to `x`;
* the generic name of a coded family of conditions, whose valuation at a set of conditions
  containing `⊤` consists of the codes of the conditions in that set;
* the relabelling of poset names as Boolean-weighted names;
* the ordinal rank of a name, the rank of its relabelling along the identity, which bounds the rank
  of its valuation at any set of conditions.

## Main declarations

* `TauCeti.Forcing.PName P`: names over the conditions `P`, with the accessors
  `TauCeti.Forcing.PName.Index`, `TauCeti.Forcing.PName.child` and
  `TauCeti.Forcing.PName.cond`.
* `TauCeti.Forcing.PName.IsChild`, `TauCeti.Forcing.PName.wellFounded_isChild`: the
  immediate-subname relation and its well-foundedness.
* `TauCeti.Forcing.PName.SubnameClosed`, `TauCeti.Forcing.PName.subnameClosure`: families of
  names closed under subnames, and the least such family containing a given one.
* `TauCeti.Forcing.PName.val`: the valuation of a name at a set of conditions, characterised by
  `TauCeti.Forcing.PName.mem_val_iff`.
* `TauCeti.Forcing.PName.SubnameClosed.exists_mem_equiv_val_of_mem_val`,
  `TauCeti.Forcing.PName.SubnameClosed.exists_mem_eq_mk_val_of_mem_mk_val`: the valuations of a
  subname-closed family form a transitive family of pre-sets, and of sets.
* `PSet.toPName`, `PSet.toPName_val_equiv`: the canonical name of a pre-set and its valuation;
  `TauCeti.Forcing.PName.subnameClosed_range_toPName`: canonical names form a subname-closed
  family.
* `TauCeti.Forcing.PName.generic`, `TauCeti.Forcing.PName.mem_val_generic_iff`: the generic name
  and its valuation.
* `TauCeti.Forcing.PName.relabel`, `TauCeti.Forcing.PName.val_relabel`,
  `TauCeti.Forcing.PName.val_relabel_of_forall_mem_iff`: relabelling along a map into a Boolean
  algebra, and its valuation.
* `TauCeti.Forcing.PName.rank`: the ordinal rank of a name, with
  `TauCeti.Forcing.PName.rank_lt_of_isChild`, its preservation by relabelling
  (`TauCeti.Forcing.PName.rank_relabel`), and `PSet.rank_toPName`; by
  `TauCeti.Forcing.PName.rank_val_le` the rank of a valuation is at most the rank of the name.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §2 (`P`-names, their valuations and the rank bound for valuations, the canonical
  names of ground sets and the name `Γ` of the generic filter).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (`P`-names
  and their interpretation by a generic filter).
-/

public section

universe u v w

namespace TauCeti.Forcing

/-- Well-founded names over a type `P` of forcing conditions: a name `mk ι child cond` has the
children `child i` for `i : ι`, and `cond i` is the condition under which `child i` is asserted to
belong to the name. Its valuation at a set of conditions `G` keeps the children whose condition
lies in `G` (`TauCeti.Forcing.PName.val`). -/
inductive PName (P : Type u) : Type (max u (w + 1))
  | mk (ι : Type w) (child : ι → PName P) (cond : ι → P)

namespace PName

variable {P : Type u}

/-! ### Children and conditions -/

-- The three accessors are exposed so that their values on `mk` reduce in downstream statements,
-- such as `child_mk`, whose type mentions `(mk ι c p).Index`.

/-- The index type of the children of a name. -/
@[expose]
def Index : PName.{u, w} P → Type w
  | mk ι _ _ => ι

/-- The children of a name. -/
@[expose]
def child : (τ : PName.{u, w} P) → τ.Index → PName.{u, w} P
  | mk _ c _ => c

/-- The conditions attached to the children of a name. -/
@[expose]
def cond : (τ : PName.{u, w} P) → τ.Index → P
  | mk _ _ p => p

@[simp]
theorem index_mk (ι : Type w) (c : ι → PName.{u, w} P) (p : ι → P) : (mk ι c p).Index = ι :=
  (rfl)

@[simp]
theorem child_mk (ι : Type w) (c : ι → PName.{u, w} P) (p : ι → P) : (mk ι c p).child = c :=
  (rfl)

@[simp]
theorem cond_mk (ι : Type w) (c : ι → PName.{u, w} P) (p : ι → P) : (mk ι c p).cond = p :=
  (rfl)

/-- A name is determined by its children and their conditions. -/
@[simp]
theorem eta (τ : PName.{u, w} P) : mk τ.Index τ.child τ.cond = τ := by
  cases τ
  rfl

/-! ### Subnames -/

/-- `σ` is an immediate subname of `τ`: it is one of the children of `τ`. -/
def IsChild (σ τ : PName.{u, w} P) : Prop :=
  ∃ i, τ.child i = σ

theorem isChild_iff {σ τ : PName.{u, w} P} : IsChild σ τ ↔ ∃ i, τ.child i = σ :=
  Iff.rfl

theorem isChild_child (τ : PName.{u, w} P) (i : τ.Index) : IsChild (τ.child i) τ :=
  ⟨i, rfl⟩

@[simp]
theorem isChild_mk_iff {σ : PName.{u, w} P} {ι : Type w} {c : ι → PName.{u, w} P} {p : ι → P} :
    IsChild σ (mk ι c p) ↔ ∃ i, c i = σ :=
  Iff.rfl

/-- The immediate-subname relation is well-founded: there is no infinite descending sequence of
names, each a child of the previous one. -/
theorem wellFounded_isChild : WellFounded (IsChild : PName.{u, w} P → PName.{u, w} P → Prop) := by
  refine ⟨fun τ ↦ ?_⟩
  induction τ with
  | mk ι c p ih =>
    refine ⟨_, fun σ hσ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hσ
    exact ih i

/-- A family of names is closed under subnames when it contains the children of its members,
hence, by induction, all their hereditary subnames. -/
def SubnameClosed (N : Set (PName.{u, w} P)) : Prop :=
  ∀ ⦃τ⦄, τ ∈ N → ∀ i, τ.child i ∈ N

/-- The closure of a family of names under subnames: the names reached from a member of the
family by passing to children finitely often. -/
def subnameClosure (N : Set (PName.{u, w} P)) : Set (PName.{u, w} P) :=
  {σ | ∃ τ ∈ N, Relation.ReflTransGen IsChild σ τ}

variable {N M : Set (PName.{u, w} P)} {σ τ : PName.{u, w} P}

theorem subnameClosed_iff : SubnameClosed N ↔ ∀ τ ∈ N, ∀ i, τ.child i ∈ N :=
  Iff.rfl

/-- A subname-closed family contains the children of its members. -/
theorem SubnameClosed.child_mem (hN : SubnameClosed N) (hτ : τ ∈ N) (i : τ.Index) :
    τ.child i ∈ N :=
  hN hτ i

theorem mem_subnameClosure_iff :
    σ ∈ subnameClosure N ↔ ∃ τ ∈ N, Relation.ReflTransGen IsChild σ τ :=
  Iff.rfl

theorem subset_subnameClosure : N ⊆ subnameClosure N :=
  fun τ hτ ↦ ⟨τ, hτ, .refl⟩

theorem subnameClosed_subnameClosure : SubnameClosed (subnameClosure N) := by
  rintro σ ⟨τ, hτ, hστ⟩ i
  exact ⟨τ, hτ, .head (isChild_child σ i) hστ⟩

/-- A subname-closed family containing a hereditary subname's ancestor contains the subname. -/
theorem SubnameClosed.mem_of_reflTransGen (hN : SubnameClosed N) (hτ : τ ∈ N)
    (hστ : Relation.ReflTransGen IsChild σ τ) : σ ∈ N := by
  induction hστ using Relation.ReflTransGen.head_induction_on with
  | refl => exact hτ
  | head hab _ ih =>
    obtain ⟨i, rfl⟩ := hab
    exact hN.child_mem ih i

/-- The subname closure of `N` is the least subname-closed family containing `N`. -/
theorem SubnameClosed.subnameClosure_subset (hM : SubnameClosed M) (h : N ⊆ M) :
    subnameClosure N ⊆ M := by
  rintro σ ⟨τ, hτ, hστ⟩
  exact hM.mem_of_reflTransGen (h hτ) hστ

theorem subnameClosure_subset_iff (hM : SubnameClosed M) : subnameClosure N ⊆ M ↔ N ⊆ M :=
  ⟨subset_subnameClosure.trans, hM.subnameClosure_subset⟩

theorem subnameClosure_eq_self_iff : subnameClosure N = N ↔ SubnameClosed N :=
  ⟨fun h ↦ h ▸ subnameClosed_subnameClosure, fun hN ↦
    (hN.subnameClosure_subset le_rfl).antisymm subset_subnameClosure⟩

theorem subnameClosure_mono (h : N ⊆ M) : subnameClosure N ⊆ subnameClosure M :=
  subnameClosed_subnameClosure.subnameClosure_subset (h.trans subset_subnameClosure)

/-! ### Valuations -/

/-- The valuation of a name at a set `G` of conditions, in practice a generic filter: the pre-set
of the valuations of the children whose condition lies in `G`. -/
def val : PName.{u, w} P → Set P → PSet.{w}
  | mk _ c p, G => ⟨{i // p i ∈ G}, fun i ↦ val (c i.val) G⟩

@[simp]
theorem val_mk (ι : Type w) (c : ι → PName.{u, w} P) (p : ι → P) (G : Set P) :
    (mk ι c p).val G = ⟨{i // p i ∈ G}, fun i ↦ (c i.val).val G⟩ := by
  rw [val]

/-- The valuation of `τ` at `G` is the pre-set of the valuations of the children of `τ` whose
condition lies in `G`. -/
theorem val_def (τ : PName.{u, w} P) (G : Set P) :
    τ.val G = ⟨{i : τ.Index // τ.cond i ∈ G}, fun i ↦ (τ.child i.val).val G⟩ := by
  cases τ
  exact val_mk _ _ _ _

/-- A pre-set belongs to the valuation of `τ` at `G` exactly when it is equivalent to the
valuation of a child of `τ` whose condition lies in `G`. -/
theorem mem_val_iff {G : Set P} {z : PSet.{w}} :
    z ∈ τ.val G ↔ ∃ i, τ.cond i ∈ G ∧ z.Equiv ((τ.child i).val G) := by
  rw [val_def, PSet.mem_def]
  simp only [Subtype.exists, exists_prop]

/-- The valuation of a child whose condition lies in `G` belongs to the valuation of the name. -/
theorem val_child_mem_val {G : Set P} {i : τ.Index} (h : τ.cond i ∈ G) :
    (τ.child i).val G ∈ τ.val G :=
  mem_val_iff.2 ⟨i, h, PSet.Equiv.refl _⟩

/-- The valuations of the members of a subname-closed family form a transitive family of pre-sets:
each member of such a valuation is equivalent to the valuation of a member of the family. -/
theorem SubnameClosed.exists_mem_equiv_val_of_mem_val (hN : SubnameClosed N) (hτ : τ ∈ N)
    {G : Set P} {z : PSet.{w}} (hz : z ∈ τ.val G) : ∃ σ ∈ N, z.Equiv (σ.val G) := by
  obtain ⟨i, -, hi⟩ := mem_val_iff.1 hz
  exact ⟨τ.child i, hN.child_mem hτ i, hi⟩

/-- The valuations of the members of a subname-closed family, as sets, form a transitive family:
each element of such a valuation is the valuation of a member of the family. -/
theorem SubnameClosed.exists_mem_eq_mk_val_of_mem_mk_val (hN : SubnameClosed N) (hτ : τ ∈ N)
    {G : Set P} {z : ZFSet.{w}} (hz : z ∈ ZFSet.mk (τ.val G)) :
    ∃ σ ∈ N, z = ZFSet.mk (σ.val G) := by
  rw [← ZFSet.mk_out z, ZFSet.mk_mem_iff] at hz
  obtain ⟨σ, hσ, he⟩ := hN.exists_mem_equiv_val_of_mem_val hτ hz
  exact ⟨σ, hσ, (ZFSet.mk_out z).symm.trans (ZFSet.sound he)⟩

end PName

end TauCeti.Forcing

/-! ### Canonical names -/

namespace PSet

open TauCeti.Forcing

variable {P : Type u}

/-- The canonical name of a pre-set `x`, the check name of the literature: the poset name whose
children are the canonical names of the members of `x`, each with the weakest condition `⊤`. -/
def toPName [Top P] : PSet.{w} → PName.{u, w} P
  | ⟨α, A⟩ => .mk α (fun a ↦ toPName (A a)) fun _ ↦ ⊤

@[simp]
theorem toPName_mk [Top P] (α : Type w) (A : α → PSet.{w}) :
    (mk α A).toPName = PName.mk α (fun a ↦ (A a).toPName) (fun _ ↦ (⊤ : P)) := by
  rw [toPName]

/-- The canonical name of `x` has the canonical names of the members of `x` as children, each
with the condition `⊤`. -/
theorem toPName_def [Top P] (x : PSet.{w}) :
    (x.toPName : PName.{u, w} P) =
      PName.mk x.Type (fun a ↦ (x.Func a).toPName) (fun _ ↦ ⊤) := by
  cases x
  exact toPName_mk _ _

/-- The valuation of the canonical name `x.toPName` at a set of conditions containing `⊤`, such as
any filter of a preorder with a greatest element, is equivalent to `x`. -/
@[simp]
theorem toPName_val_equiv [Top P] (x : PSet.{w}) {G : Set P} (hG : ⊤ ∈ G) :
    ((x.toPName : PName.{u, w} P).val G).Equiv x := by
  induction x with
  | mk α A ih =>
    rw [toPName_mk, PName.val_mk, equiv_iff]
    exact ⟨fun a ↦ ⟨a.val, ih a.val⟩, fun a ↦ ⟨⟨a, hG⟩, ih a⟩⟩

end PSet

namespace TauCeti.Forcing.PName

variable {P : Type u}

/-- The canonical names of pre-sets form a subname-closed family: the children of `x.toPName` are
the canonical names of the members of `x`. -/
theorem subnameClosed_range_toPName [Top P] :
    SubnameClosed (Set.range (PSet.toPName : PSet.{w} → PName.{u, w} P)) := by
  rintro _ ⟨x, rfl⟩ a
  cases x
  -- `(PSet.mk α A).toPName` reduces to its defining `PName.mk` (`PSet.toPName_mk`), whose child
  -- at `a` is `(A a).toPName`; the index `a` depends on the name, so the equation is not rewritten.
  exact ⟨_, rfl⟩

/-! ### The generic name -/

/-- The generic name of a family of conditions `cond i`, coded by the pre-sets `code i`: the name
whose children are the canonical names of the codes, the child `(code i).toPName` carrying the
condition `cond i`. For a forcing poset coded in a ground model, with `code` listing the codes of
its conditions and `cond` decoding them, this is the canonical name of the generic filter: its
valuation at a set of conditions containing `⊤` consists of the codes of the conditions in that set
(`TauCeti.Forcing.PName.mem_val_generic_iff`). -/
-- Exposed so that the statements of `child_generic` and `cond_generic`, which identify
-- `(generic cond code).Index` with `ι`, typecheck in downstream modules.
@[expose]
def generic [Top P] {ι : Type w} (cond : ι → P) (code : ι → PSet.{w}) : PName.{u, w} P :=
  mk ι (fun i ↦ (code i).toPName) cond

theorem generic_def [Top P] {ι : Type w} (cond : ι → P) (code : ι → PSet.{w}) :
    generic cond code = mk ι (fun i ↦ (code i).toPName) cond :=
  (rfl)

@[simp]
theorem index_generic [Top P] {ι : Type w} (cond : ι → P) (code : ι → PSet.{w}) :
    (generic cond code).Index = ι :=
  (rfl)

@[simp]
theorem child_generic [Top P] {ι : Type w} (cond : ι → P) (code : ι → PSet.{w}) :
    (generic cond code).child = fun i ↦ (code i).toPName :=
  (rfl)

@[simp]
theorem cond_generic [Top P] {ι : Type w} (p : ι → P) (code : ι → PSet.{w}) :
    (generic p code).cond = p :=
  (rfl)

/-- The valuation of the generic name at a set `G` of conditions containing `⊤` consists of the
codes of the conditions in `G`. -/
theorem mem_val_generic_iff [Top P] {ι : Type w} {cond : ι → P} {code : ι → PSet.{w}} {G : Set P}
    (hG : ⊤ ∈ G) {z : PSet.{w}} :
    z ∈ (generic cond code).val G ↔ ∃ i, cond i ∈ G ∧ z.Equiv (code i) := by
  simp only [mem_val_iff, child_generic, cond_generic]
  exact exists_congr fun i ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.trans ((code i).toPName_val_equiv hG),
      fun h ↦ h.trans ((code i).toPName_val_equiv hG).symm⟩

/-! ### Relabelling as Boolean-weighted names -/

variable {B : Type v}

/-- The relabelling of a poset name along a map `f` of conditions into a type of truth values, in
practice a completion map into a complete Boolean algebra: the Boolean-weighted name with the same
children, relabelled recursively, in which the child labelled `p` carries the weight `f p`. -/
def relabel (f : P → B) : PName.{u, w} P → BName.{v, w} B
  | mk ι c p => .mk ι (fun i ↦ relabel f (c i)) fun i ↦ f (p i)

@[simp]
theorem relabel_mk (f : P → B) (ι : Type w) (c : ι → PName.{u, w} P) (p : ι → P) :
    (mk ι c p).relabel f = .mk ι (fun i ↦ (c i).relabel f) fun i ↦ f (p i) := by
  rw [relabel]

/-- The relabelling of `τ` has the relabelled children of `τ` as children, the child labelled `p`
carrying the weight `f p`. -/
theorem relabel_def (f : P → B) (τ : PName.{u, w} P) :
    τ.relabel f = .mk τ.Index (fun i ↦ (τ.child i).relabel f) fun i ↦ f (τ.cond i) := by
  cases τ
  exact relabel_mk _ _ _ _

/-- A poset name and its relabelling along `f` have the same valuation once a set `U` of truth
values is pulled back to the set of conditions `f ⁻¹' U`: a child labelled `p` is kept on one side
exactly when the child labelled `f p` is kept on the other. The preimage of a filter of truth
values along a completion map need not be a filter of conditions. -/
theorem val_relabel (f : P → B) (U : Set B) (τ : PName.{u, w} P) :
    (τ.relabel f).val U = τ.val (f ⁻¹' U) := by
  induction τ with
  | mk ι c p ih =>
    rw [relabel_mk, BName.val_mk, val_mk]
    simp only [ih]
    -- The index types `{i // f (p i) ∈ U}` and `{i // p i ∈ f ⁻¹' U}` agree because membership
    -- in a preimage unfolds to membership of the image (`Set.mem_preimage` is proved by `rfl`);
    -- `simp` cannot rewrite it, as the family of children depends on the index type.
    rfl

/-- If the map `f` sends exactly the conditions of `G` into the set `U` of truth values, the
valuation of the relabelling of a poset name at `U` is the valuation of the poset name at `G`. -/
theorem val_relabel_of_forall_mem_iff {f : P → B} {U : Set B} {G : Set P}
    (hG : ∀ p, f p ∈ U ↔ p ∈ G) (τ : PName.{u, w} P) : (τ.relabel f).val U = τ.val G := by
  rw [val_relabel]
  congr 1
  ext p
  exact hG p

/-- Relabelling along a map preserving `⊤` sends the canonical poset name of a pre-set to its
canonical Boolean-weighted name. -/
@[simp]
theorem relabel_toPName [Top P] [Top B] {f : P → B} (hf : f ⊤ = ⊤) (x : PSet.{w}) :
    (x.toPName : PName.{u, w} P).relabel f = x.toBName := by
  induction x with
  | mk α A ih =>
    rw [PSet.toPName_mk, relabel_mk, PSet.toBName_mk]
    simp only [ih, hf]

/-- The relabellings of the members of a subname-closed family of poset names are closed under
children: the children of `τ.relabel f` are the relabellings of the children of `τ`. -/
theorem SubnameClosed.child_mem_image_relabel {N : Set (PName.{u, w} P)} (hN : SubnameClosed N)
    (f : P → B) {x : BName.{v, w} B} (hx : x ∈ relabel f '' N) (i : x.Index) :
    x.child i ∈ relabel f '' N := by
  obtain ⟨⟨ι, c, p⟩, hτ, rfl⟩ := hx
  -- The child of `(mk ι c p).relabel f` at `i` is `(c i).relabel f` (`relabel_mk`), and
  -- `c i = (mk ι c p).child i` lies in `N`; both identities hold by unfolding the accessors.
  exact ⟨c i, hN.child_mem hτ i, rfl⟩

/-! ### Rank

The rank of a poset name is the rank `TauCeti.Forcing.BName.rank` of its relabelling along the
identity, which has the same branching structure, so the recursion defining the rank is not
repeated. The constructor equation `TauCeti.Forcing.PName.rank_mk` is transferred from
`TauCeti.Forcing.BName.rank_mk` through `TauCeti.Forcing.PName.relabel_mk`, and the remaining
lemmas, which mirror `TauCeti.Forcing.BName.rank_def`, `TauCeti.Forcing.BName.rank_le_iff`,
`TauCeti.Forcing.BName.lt_rank_iff` and `TauCeti.Forcing.BName.rank_child_lt`, follow from it. -/

/-- The ordinal rank of a name: the least ordinal strictly above the ranks of its children
(`TauCeti.Forcing.PName.rank_def`). It is the rank of the Boolean-weighted name obtained by
relabelling along the identity. -/
noncomputable def rank (τ : PName.{u, w} P) : Ordinal.{w} :=
  (τ.relabel id).rank

/-- The rank of `mk ι c p` is the supremum of the successors of the ranks of the children `c i`. -/
@[simp]
theorem rank_mk (ι : Type w) (c : ι → PName.{u, w} P) (p : ι → P) :
    rank (mk ι c p) = ⨆ i, Order.succ (rank (c i)) := by
  simp only [rank, relabel_mk, BName.rank_mk]

/-- The rank of a name is the supremum of the successors of the ranks of its children. -/
theorem rank_def (τ : PName.{u, w} P) : rank τ = ⨆ i, Order.succ (rank (τ.child i)) := by
  cases τ
  exact rank_mk _ _ _

/-- The rank of a name is at most `o` exactly when every child has rank smaller than `o`. -/
theorem rank_le_iff {τ : PName.{u, w} P} {o : Ordinal.{w}} :
    rank τ ≤ o ↔ ∀ i, rank (τ.child i) < o := by
  rw [rank_def τ, Ordinal.iSup_le_iff]
  simp only [Order.succ_le_iff]

/-- An ordinal is smaller than the rank of a name exactly when it is at most the rank of some
child. -/
theorem lt_rank_iff {τ : PName.{u, w} P} {o : Ordinal.{w}} :
    o < rank τ ↔ ∃ i, o ≤ rank (τ.child i) := by
  simpa only [not_le, not_forall, not_lt] using rank_le_iff.not

/-- The rank strictly decreases from a name to each of its children. -/
theorem rank_child_lt (τ : PName.{u, w} P) (i : τ.Index) : rank (τ.child i) < rank τ :=
  rank_le_iff.1 le_rfl i

/-- The rank strictly decreases from a name to each of its immediate subnames. -/
@[grind →]
theorem rank_lt_of_isChild {σ τ : PName.{u, w} P} (h : IsChild σ τ) : rank σ < rank τ := by
  obtain ⟨i, rfl⟩ := h
  exact rank_child_lt τ i

/-- Relabelling preserves the rank of a name: it preserves the branching structure, relabelling the
children recursively. -/
@[simp]
theorem rank_relabel (f : P → B) (τ : PName.{u, w} P) : (τ.relabel f).rank = τ.rank := by
  induction τ with
  | mk ι c p ih => simp only [relabel_mk, BName.rank_mk, rank_mk, ih]

/-- **Rank bound for valuations.** The valuation of a name at any set of conditions has rank at
most the rank of the name. -/
theorem rank_val_le (τ : PName.{u, w} P) (G : Set P) : (τ.val G).rank ≤ τ.rank := by
  -- Relabelling along the identity is rank-preserving and does not change the valuation.
  have h := (τ.relabel id).rank_val_le G
  rwa [val_relabel, Set.preimage_id, rank_relabel] at h

end TauCeti.Forcing.PName

namespace PSet

open TauCeti.Forcing

variable {P : Type u}

/-- The canonical name of a pre-set has the rank of the pre-set. -/
@[simp]
theorem rank_toPName [Top P] (x : PSet.{w}) : (x.toPName : PName.{u, w} P).rank = x.rank := by
  rw [PName.rank, PName.relabel_toPName (f := id) rfl, rank_toBName]

end PSet
