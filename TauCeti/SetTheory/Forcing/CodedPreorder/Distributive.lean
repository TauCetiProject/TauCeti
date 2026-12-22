/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Truth
public import TauCeti.SetTheory.Forcing.Distributive

/-!
# Distributivity of a coded preorder in the ground, and functions of the generic extension

For a preorder `P` coded in a transitive set `M` and a set `A`, the preorder is *`A`-distributive in
`M`* when every family of dense lower sets of conditions indexed by `A` and belonging to `M`, coded
as a set `D ∈ M` whose section `{p | ⟨a, p⟩ ∈ D}` at `a ∈ A` is the `a`-th member, has a dense
intersection (`TauCeti.Forcing.CodedPreorder.IsDistributive`). For `A` of size less than a cardinal
`κ` in `M`, this is the `<κ`-distributivity of `P` as computed in `M`, restricted to families indexed
by `A`. As with the chain condition in the ground, it quantifies over the families that belong to
`M`, so it is not the external distributivity of the decoded preorder `P.Cond`. One direction
survives: an externally `<κ`-distributive preorder is `A`-distributive in `M` for every `A` of
external cardinality less than `κ`
(`TauCeti.Forcing.IsLtDistributive.isDistributive`).

The main theorem is that distributivity in the ground adds no new functions on its index set.
Let `M` be a transitive model of ZF, `G` a filter generic over `M`, and `P` `A`-distributive in `M`
for some `A ∈ M`. Then every set `f` of the generic extension `M[G]` consisting of ordered pairs
`⟨a, b⟩` with `a ∈ A` and `b ∈ M`, and taking at most one value at each `a`, already belongs to `M`
(`TauCeti.Forcing.CodedPreorder.IsDistributive.mem_of_mem_extension`). Since the ordinals of
`M[G]` are those of `M`, this holds in particular for every partial function in `M[G]` from `A` to
the ordinals (`TauCeti.Forcing.CodedPreorder.IsDistributive.mem_of_mem_extension_of_isOrdinal`).
So a forcing that is `α`-distributive in the ground for every ordinal `α < κ` of `M` adds no new
sequences of ordinals of length less than `κ`, and one that is `ω`-distributive in the ground adds
no new function from `ω` to `2`, that is, no new real. No Choice is assumed in `M`.

The proof follows the classical argument. Let `τ` be a ground name for `f`, and `o ∈ G`. For each
`a ∈ A`, the conditions `q` that either force `⟨a, b⟩` into `τ` for some `b` in a set `B ∈ M`
containing the values of `f`, or below which no condition forces this for any `b ∈ B`, form a dense
lower set `D_a`; here ground sets are named by their canonical names built from `o`. The family
`(D_a)_{a ∈ A}` belongs to `M` by the definability of forced membership
(`TauCeti.Forcing.CodedPreorder.definable_forcesMem`) and Separation, so its intersection is dense
and coded in `M`, and `G` meets it at some `q`. By the truth lemma for membership, `q` decides
every value of `f`, so `f` is the set of pairs `⟨a, b⟩ ∈ A × B` such that `q` forces `⟨a, b⟩` into
`τ`, an element of `M` by Separation.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.IsDistributive`: `A`-distributivity in the ground.
* `TauCeti.Forcing.IsLtDistributive.isDistributive`: external `<κ`-distributivity gives
  distributivity in the ground for index sets of external cardinality less than `κ`.
* `TauCeti.Forcing.CodedPreorder.IsDistributive.mem_of_mem_extension`,
  `TauCeti.Forcing.CodedPreorder.IsDistributive.mem_of_mem_extension_of_isOrdinal`: distributivity
  in the ground adds no new partial functions on its index set, into the ground or into the
  ordinals.

## References

* Asaf Karagila, *Forcing and Symmetric Extensions*, version of 24 August 2026, §4.2,
  Definition 4.14 and Theorem 4.16 (a `κ`-distributive forcing adds no new functions from `κ` to
  the ground).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 15
  (distributivity and the absence of new functions from small sets into the ground).
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §6 (closed forcing adds no new functions from small sets into the ground).
-/

public section

universe u

namespace TauCeti.Forcing

open Cardinal FirstOrder Language Order ZFSet

namespace CodedPreorder

variable {M : ZFSet.{u}} {P : CodedPreorder M} {A : ZFSet.{u}}

/-! ### Distributivity in the ground -/

variable (P) in
/-- A preorder `P` coded in `M` is *`A`-distributive in `M`* when every family of dense lower sets
of conditions indexed by `A` and belonging to `M` has a dense intersection. The family is coded by
a set `D ∈ M`, whose member indexed by `a ∈ A` is the set of conditions `p` with `⟨a, p⟩ ∈ D`. -/
def IsDistributive (A : ZFSet.{u}) : Prop :=
  ∀ D ∈ M, (∀ a ∈ A, IsCoinitial {p : P.Cond | pair a p.val ∈ D}) →
    (∀ a ∈ A, IsLowerSet {p : P.Cond | pair a p.val ∈ D}) →
      IsCoinitial {p : P.Cond | ∀ a ∈ A, pair a p.val ∈ D}

/-- `A`-distributivity in the ground, restated. The body of
`TauCeti.Forcing.CodedPreorder.IsDistributive` is not exposed outside this module. -/
theorem isDistributive_iff : P.IsDistributive A ↔
    ∀ D ∈ M, (∀ a ∈ A, IsCoinitial {p : P.Cond | pair a p.val ∈ D}) →
      (∀ a ∈ A, IsLowerSet {p : P.Cond | pair a p.val ∈ D}) →
        IsCoinitial {p : P.Cond | ∀ a ∈ A, pair a p.val ∈ D} :=
  Iff.rfl

/-- In an `A`-distributive preorder in `M`, the intersection of a family in `M` of dense lower sets
indexed by `A` is dense. -/
theorem IsDistributive.isCoinitial (h : P.IsDistributive A) {D : ZFSet.{u}} (hDM : D ∈ M)
    (hD : ∀ a ∈ A, IsCoinitial {p : P.Cond | pair a p.val ∈ D})
    (hD' : ∀ a ∈ A, IsLowerSet {p : P.Cond | pair a p.val ∈ D}) :
    IsCoinitial {p : P.Cond | ∀ a ∈ A, pair a p.val ∈ D} :=
  h D hDM hD hD'

end CodedPreorder

/-- An externally `<κ`-distributive coded preorder is `A`-distributive in the ground for every set
`A` of external cardinality less than `κ`: a family of dense lower sets indexed by `A` that belongs
to the ground is in particular a family indexed by the elements of `A`. -/
theorem IsLtDistributive.isDistributive {M : ZFSet.{u}} {P : CodedPreorder M}
    {κ : Cardinal.{u + 1}} (h : IsLtDistributive κ P.Cond) {A : ZFSet.{u}}
    (hA : lift.{u + 1} (card A) < κ) : P.IsDistributive A := fun D _ hD hD' ↦ by
  convert h.isCoinitial_iInter (by rwa [cardinalMk_coe_sort]) (D := fun a : A ↦ {p : P.Cond | pair a.val p.val ∈ D})
    (fun a ↦ hD a a.prop) (fun a ↦ hD' a a.prop) using 1
  ext p
  simp

namespace CodedPreorder

/-! ### No new functions on the index set -/

variable {M : ZFSet.{u}} {P : CodedPreorder M}

/-- The condition `q` decides, through the canonical names built from `o`, the value at `a` of a
name `τ` of a function with values in `B`: either `q` forces `⟨a, b⟩` into `τ` for some `b ∈ B`, or
no strengthening of `q` forces this for any `b ∈ B`. -/
private def Decides (τ : PName.{u + 1, u} P.Cond) (o : P.Cond) (B a : ZFSet.{u}) (q : P.Cond) :
    Prop :=
  (∃ b ∈ B, (P.decodeName (checkCode o.val (pair a b))).ForcesMem τ q) ∨
    ∀ r ≤ q, ∀ b ∈ B, ¬(P.decodeName (checkCode o.val (pair a b))).ForcesMem τ r

variable (τ : PName.{u + 1, u} P.Cond) (o : P.Cond) (B a : ZFSet.{u}) in
/-- The conditions deciding the value at `a` in `B` of a name `τ` are dense: a condition with no
strengthening forcing `⟨a, b⟩` into `τ` for any `b ∈ B` itself decides it. -/
private theorem isCoinitial_setOf_decides : IsCoinitial {q : P.Cond | Decides τ o B a q} := by
  intro p
  by_cases h : ∃ r ≤ p, ∃ b ∈ B, (P.decodeName (checkCode o.val (pair a b))).ForcesMem τ r
  · obtain ⟨r, hrp, hr⟩ := h
    exact ⟨r, .inl hr, hrp⟩
  · push Not at h
    exact ⟨p, .inr h, le_rfl⟩

variable (τ : PName.{u + 1, u} P.Cond) (o : P.Cond) (B a : ZFSet.{u}) in
/-- The conditions deciding the value at `a` in `B` of a name `τ` form a lower set. -/
private theorem isLowerSet_setOf_decides : IsLowerSet {q : P.Cond | Decides τ o B a q} := by
  rintro q r hrq (⟨b, hb, hF⟩ | hn)
  exacts [.inl ⟨b, hb, hF.mono hrq⟩, .inr fun s hs ↦ hn s (hs.trans hrq)]

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf] {τ : PName.{u + 1, u} P.Cond} {A : ZFSet.{u}}
include hM

/-- Over a transitive model `M` of ZF, for a ground name `τ` and a condition `o`, the relation
between elements `y` and `q` of `M` saying that `q` is a condition forcing the canonical name of
`y` built from `o` to belong to `τ` is definable over `M`. -/
private theorem definable_forcesMem_decodeName_checkCode (hτ : τ ∈ P.groundNames) (o : P.Cond)
    {β : Type} (i j : β) : (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (checkCode o.val (v i))).ForcesMem τ ⟨v j, h⟩} := by
  obtain ⟨t, ht, -, rfl⟩ := mem_groundNames_iff.1 hτ
  have hoM := o.val_mem hM
  have hcheck {γ : Type} (a b : γ) : (Set.univ : Set M).Definable Language.set
      {w : γ → M | (w b : ZFSet.{u}) = checkCode o.val (w a)} := by
    simpa using (definable_eq_checkCode hM hoM).preimage_comp ![a, b]
  have hforces {γ : Type} (a b c : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ h : (w a : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w b)).ForcesMem (P.decodeName (w c)) ⟨w a, h⟩} := by
    simpa using (definable_forcesMem hM).preimage_comp ![a, b, c]
  -- The canonical name of `y` is coded by an element `c` of `M`, and the code `t` of `τ` is a
  -- parameter.
  have hdef : (Set.univ : Set M).Definable Language.set {w : β ⊕ Unit → M |
      ∃ c : M, (c : ZFSet.{u}) = checkCode o.val (w (Sum.inl i)) ∧
        ∃ h : (w (Sum.inl j) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName c).ForcesMem (P.decodeName (w (Sum.inr ()))) ⟨w (Sum.inl j), h⟩} :=
    Set.Definable.ofPred_exists (L := Language.set) ((hcheck _ _).inter (hforces _ _ _))
  convert Set.Definable.ofPred_const (L := Language.set) (p := fun (v : β → M) (T : M) ↦
    ∃ c : M, (c : ZFSet.{u}) = checkCode o.val (v i) ∧
      ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName c).ForcesMem (P.decodeName T) ⟨v j, h⟩) hdef (Set.mem_univ ⟨t, ht⟩) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hF⟩
    exact ⟨⟨_, checkCode_mem hM hoM (v i).prop⟩, rfl, h, hF⟩
  · rintro ⟨c, hc, h, hF⟩
    rw [hc] at hF
    exact ⟨h, hF⟩

/-- Over a transitive model `M` of ZF, for a ground name `τ`, a condition `o` and an element `B` of
`M`, the relation between elements `a` and `q` of `M` saying that `q` is a condition forcing the
canonical name of `⟨a, b⟩` built from `o` to belong to `τ`, for some `b ∈ B`, is definable over
`M`. -/
private theorem definable_exists_mem_forcesMem (hτ : τ ∈ P.groundNames) (o : P.Cond)
    {B : ZFSet.{u}} (hBM : B ∈ M) {β : Type} (i j : β) :
    (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), ∃ b ∈ B,
        (P.decodeName (checkCode o.val (pair (v i : ZFSet.{u}) b))).ForcesMem τ ⟨v j, h⟩} := by
  -- The pair `⟨a, b⟩` is named by an element `y` of `M`.
  convert hM.definable_exists_mem hBM (p := fun (v : β → M) b ↦ ∃ y : M,
      (y : ZFSet.{u}) = pair (v i : ZFSet.{u}) b ∧ ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (checkCode o.val y)).ForcesMem τ ⟨v j, h⟩)
    (Set.Definable.ofPred_exists (L := Language.set) <| (hM.definable_eq_pair _ _ _ _).inter
      (definable_forcesMem_decodeName_checkCode hM hτ o _ _)) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, b, hb, hF⟩
    exact ⟨b, hb, ⟨_, hM.pair_mem (v i).prop (hM.mem_trans hb hBM)⟩, rfl, h, hF⟩
  · rintro ⟨b, hb, y, hy, h, hF⟩
    rw [hy] at hF
    exact ⟨h, b, hb, hF⟩

/-- Over a transitive model `M` of ZF, for a ground name `τ`, a condition `o` and an element `B` of
`M`, the relation between elements `a` and `q` of `M` saying that `q` is a condition deciding the
value at `a` of `τ` in `B` is definable over `M`. -/
private theorem definable_decides (hτ : τ ∈ P.groundNames) (o : P.Cond) {B : ZFSet.{u}}
    (hBM : B ∈ M) {β : Type} (i j : β) : (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Decides τ o B (v i) ⟨v j, h⟩} := by
  have hdef := (definable_exists_mem_forcesMem hM hτ o hBM i j).union <|
    (P.definable_mem_carrier j).inter <| Set.Definable.ofPred_forall (L := Language.set)
      (p := fun (v : β → M) (r : M) ↦ pair (r : ZFSet.{u}) (v j) ∈ (P.rel : ZFSet.{u}) →
        ¬∃ h : (r : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), ∃ b ∈ B,
          (P.decodeName (checkCode o.val (pair (v i : ZFSet.{u}) b))).ForcesMem τ ⟨r, h⟩) <|
      (P.definable_pair_mem_rel hM _ _).ofPred_imp
        (definable_exists_mem_forcesMem hM hτ o hBM (Sum.inl i) (Sum.inr ())).compl
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  -- Strengthenings of the condition are the elements `r` of `M` below it in the order.
  have key (h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) :=
    forall_le_iff_forall_pair_mem_rel hM (p := ⟨v j, h⟩)
      (Φ := fun r ↦ ∀ b ∈ B, ¬(P.decodeName (checkCode o.val (pair (v i : ZFSet.{u}) b))).ForcesMem τ r)
      (Ψ := fun r ↦ ¬∃ h : r ∈ (P.carrier : ZFSet.{u}), ∃ b ∈ B,
        (P.decodeName (checkCode o.val (pair (v i : ZFSet.{u}) b))).ForcesMem τ ⟨r, h⟩)
      fun r ↦ ⟨fun H ⟨_, b, hb, hF⟩ ↦ H b hb hF, fun H b hb hF ↦ H ⟨r.mem_carrier, b, hb, hF⟩⟩
  constructor
  · rintro ⟨h, hd | hd⟩
    exacts [.inl ⟨h, hd⟩, .inr ⟨h, (key h).1 hd⟩]
  · rintro (⟨h, hd⟩ | ⟨h, hd⟩)
    exacts [⟨h, .inl hd⟩, ⟨h, .inr ((key h).2 hd)⟩]

/-- Over a transitive model `M` of ZF, the conditions forcing the canonical names of the elements of
a set `X ∈ M`, built from a condition `o`, to belong to a ground name `τ` are, in a fixed condition
`q`, the elements of a set of `M`. -/
private theorem sep_forcesMem_decodeName_checkCode_mem (hτ : τ ∈ P.groundNames) (o q : P.Cond)
    {X : ZFSet.{u}} (hXM : X ∈ M) :
    X.sep (fun w ↦ (P.decodeName (checkCode o.val w)).ForcesMem τ q) ∈ M := by
  refine hM.sep_mem_of_definable ?_ hXM
  convert Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → M) (r : M) ↦
    ∃ h : (r : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
      (P.decodeName (checkCode o.val (v 0))).ForcesMem τ ⟨r, h⟩)
    (definable_forcesMem_decodeName_checkCode hM hτ o (Sum.inl 0) (Sum.inr ()))
    (Set.mem_univ ⟨q.val, q.val_mem hM⟩) using 1
  ext v
  exact ⟨fun h ↦ ⟨q.mem_carrier, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Over a transitive model `M` of ZF, for `A, B ∈ M`, the family of the sets of conditions
deciding the value at `a` in `B` of a ground name `τ`, indexed by `a ∈ A`, belongs to `M`. -/
private theorem exists_mem_forall_pair_mem_iff_decides (hτ : τ ∈ P.groundNames) (o : P.Cond)
    (hAM : A ∈ M) {B : ZFSet.{u}} (hBM : B ∈ M) :
    ∃ D ∈ M, ∀ a ∈ A, ∀ q : P.Cond, pair a q.val ∈ D ↔ Decides τ o B a q := by
  refine ⟨_, hM.sep_mem_of_definable (p := fun w ↦ ∃ a q : M, w = pair (a : ZFSet.{u}) q ∧
      ∃ h : (q : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Decides τ o B a ⟨q, h⟩)
    (Set.Definable.ofPred_exists (L := Language.set) <|
      Set.Definable.ofPred_exists (L := Language.set) <| (hM.definable_eq_pair _ _ _ _).inter
        (definable_decides hM hτ o hBM _ _)) (hM.prod_mem hAM P.carrier.prop), fun a ha q ↦ ?_⟩
  simp only [mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨-, a', q', he, h, hd⟩
    obtain ⟨rfl, hq⟩ := pair_inj.1 he
    obtain rfl : q = ⟨q', h⟩ := Cond.ext hq
    exact hd
  · exact fun hd ↦ ⟨⟨ha, q.mem_carrier⟩, ⟨a, hM.mem_trans ha hAM⟩, ⟨q.val, q.val_mem hM⟩, rfl,
      q.mem_carrier, hd⟩

/-- Over a transitive model `M` of ZF, if `P` is `A`-distributive in `M` for some `A ∈ M`, then a
filter generic over `M` contains a condition deciding, for every `a ∈ A`, the value at `a` in a set
`B ∈ M` of a ground name `τ`. -/
private theorem IsDistributive.exists_mem_forall_decides (hA : P.IsDistributive A) (hAM : A ∈ M)
    {B : ZFSet.{u}} (hBM : B ∈ M) {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets)
    (hτ : τ ∈ P.groundNames) (o : P.Cond) : ∃ q ∈ G, ∀ a ∈ A, Decides τ o B a q := by
  obtain ⟨D, hDM, hD⟩ := exists_mem_forall_pair_mem_iff_decides hM hτ o hAM hBM
  -- Each member of the family is dense and a lower set, so their intersection is dense.
  have hI := hA.isCoinitial hDM
    (fun a ha ↦ by simpa only [hD a ha] using isCoinitial_setOf_decides τ o B a)
    (fun a ha ↦ by simpa only [hD a ha] using isLowerSet_setOf_decides τ o B a)
  -- The intersection is coded in `M`.
  have hIc : P.IsCoded {p : P.Cond | ∀ a ∈ A, pair a p.val ∈ D} := by
    refine isCoded_of_definable hM ?_
    convert (P.definable_mem_carrier 0).inter (hM.definable_exists_mem hAM
      (p := fun (v : Fin 1 → M) a ↦ pair a (v 0 : ZFSet.{u}) ∉ D)
      (hM.definable_pair_mem_const hDM _ _).compl).compl using 1
    ext v
    simp
  obtain ⟨q, hqG, hq⟩ := hG.exists_mem (mem_codedDenseSets.2 ⟨hIc, hI⟩)
  exact ⟨q, hqG, fun a ha ↦ (hD a ha q).1 (hq a ha)⟩

/-- Distributivity in the ground adds no new partial functions from its index set `A` into a set
`B` of the ground; the general form, with values in the ground, is
`TauCeti.Forcing.CodedPreorder.IsDistributive.mem_of_mem_extension`. -/
private theorem IsDistributive.mem_of_subset_prod (hA : P.IsDistributive A) (hAM : A ∈ M)
    {B : ZFSet.{u}} (hBM : B ∈ M) {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets)
    {f : ZFSet.{u}} (hf : f ∈ PName.extension P.groundNames G) (hfAB : f ⊆ prod A B)
    (hfun : ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b') : f ∈ M := by
  obtain ⟨τ, hτ, rfl⟩ := PName.mem_extension_iff.1 hf
  obtain ⟨o, ho⟩ := G.nonempty
  -- The truth lemma for membership of a ground set, named by its canonical name built from `o`.
  have hGa : G.IsGeneric (PName.atomicTests P.groundNames) := hG.subset fun _ hD ↦
    mem_codedDenseSets.2 ⟨isCoded_of_mem_atomicTests hM hD, PName.isCoinitial_of_mem_atomicTests hD⟩
  have htruth {a b : ZFSet.{u}} (ha : a ∈ A) (hb : b ∈ B) : pair a b ∈ ZFSet.mk (τ.val G) ↔
      ∃ p ∈ G, (P.decodeName (checkCode o.val (pair a b))).ForcesMem τ p := by
    have hy := hM.pair_mem (hM.mem_trans ha hAM) (hM.mem_trans hb hBM)
    rw [← PName.val_mem_val_iff_exists_forcesMem (subnameClosed_groundNames hM) hGa
      (decodeName_checkCode_mem_groundNames hM o.mem_carrier hy) hτ, ← ZFSet.mk_mem_iff,
      mk_val_decodeName_checkCode ho]
  -- A condition `q ∈ G` decides every value, so `f` is the set of pairs forced by `q`.
  obtain ⟨q, hqG, hq⟩ := hA.exists_mem_forall_decides hM hAM hBM hG hτ o
  convert sep_forcesMem_decodeName_checkCode_mem hM hτ o q (hM.prod_mem hAM hBM) using 1
  ext w
  rw [mem_sep]
  constructor
  · intro hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 (hfAB hw)
    refine ⟨hfAB hw, ?_⟩
    obtain ⟨p, hpG, hp⟩ := (htruth ha hb).1 hw
    rcases hq a ha with ⟨b', hb', hF⟩ | hn
    · rwa [hfun a b b' hw ((htruth ha hb').2 ⟨q, hqG, hF⟩)]
    · obtain ⟨r, -, hrp, hrq⟩ := G.directed p hpG q hqG
      exact (hn r hrq b hb (hp.mono hrp)).elim
  · rintro ⟨hw, hF⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hw
    exact (htruth ha hb).2 ⟨q, hqG, hF⟩

/-- **Distributivity in the ground adds no new functions.** Let `M` be a transitive model of ZF,
`P` a preorder coded in `M` and `A`-distributive in `M` for some `A ∈ M`, and `G` a filter generic
over `M`. Let `f` be a set of the generic extension `M[G]` contained in `A × M`, that is, whose
elements are ordered pairs `⟨a, b⟩` with `a ∈ A` and `b ∈ M`, and which contains at most one pair
`⟨a, b⟩` for each `a`. Then `f` belongs to `M`. -/
theorem IsDistributive.mem_of_mem_extension (hA : P.IsDistributive A) (hAM : A ∈ M)
    {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets) {f : ZFSet.{u}}
    (hf : f ∈ PName.extension P.groundNames G) (hfA : f ⊆ prod A M)
    (hfun : ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b') : f ∈ M := by
  obtain ⟨τ, hτ, hfτ⟩ := PName.mem_extension_iff.1 hf
  have hrank : rank f < rank M := hfτ ▸ rank_mk_val_lt_rank hτ G
  -- The values of `f` lie in the elements of `M` of rank smaller than that of `f`.
  refine hA.mem_of_subset_prod hM hAM (hM.inter_vonNeumann_mem hrank) hG hf (fun w hw ↦ ?_) hfun
  obtain ⟨a, ha, b, hbM, rfl⟩ := mem_prod.1 (hfA hw)
  exact pair_mem_prod.2 ⟨ha, mem_inter.2 ⟨hbM, mem_vonNeumann.2
    ((rank_lt_rank_pair_right a b).trans (rank_lt_of_mem hw))⟩⟩

/-- **Distributivity in the ground adds no new sequences of ordinals.** Let `M` be a transitive
model of ZF, `P` a preorder coded in `M` and `A`-distributive in `M` for some `A ∈ M`, and `G` a
filter generic over `M`. Let `f` be a set of the generic extension `M[G]` whose elements are ordered
pairs `⟨a, b⟩` with `a ∈ A` and `b` an ordinal, and which contains at most one pair `⟨a, b⟩` for
each `a`. Then `f` belongs to `M`. -/
theorem IsDistributive.mem_of_mem_extension_of_isOrdinal (hA : P.IsDistributive A) (hAM : A ∈ M)
    {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets) {f : ZFSet.{u}}
    (hf : f ∈ PName.extension P.groundNames G)
    (hfA : ∀ w ∈ f, ∃ a ∈ A, ∃ b, b.IsOrdinal ∧ w = pair a b)
    (hfun : ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b') : f ∈ M := by
  refine hA.mem_of_mem_extension hM hAM hG hf (fun w hw ↦ ?_) hfun
  obtain ⟨a, ha, b, hb, rfl⟩ := hfA w hw
  refine pair_mem_prod.2 ⟨ha, ?_⟩
  -- The value `b` lies in the extension, which is transitive, and has the ordinals of `M`.
  have hN := subnameClosed_groundNames hM (P := P)
  have hbG : b ∈ PName.extension P.groundNames G :=
    hN.mem_extension_of_mem (hN.mem_extension_of_mem (hN.mem_extension_of_mem hf hw)
      (pair_mem_pair a b)) (mem_pair.2 (.inr rfl))
  exact (exists_mem_groundNames_mk_val_eq_iff hM G.nonempty hb).1 (PName.mem_extension_iff.1 hbG)

end Ground

end CodedPreorder

end TauCeti.Forcing
