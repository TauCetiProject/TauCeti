/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.GroundValue
public import TauCeti.SetTheory.Forcing.CodedPreorder.Truth

/-!
# Approximating functions of the generic extension by the ground

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF satisfying the
Axiom of Choice, with the `κ`-chain condition in `M`, and `G` a filter generic over `M`. Let `f` be
an element of the extension `M[G]` which is the graph of a partial function from `A` to `B`, for
sets `A` and `B` of `M`. This file shows that `f` is covered by a relation `F` of the ground whose
sections have fewer than `κ` elements as `M` sees them: `M` contains a subset `F` of `A × B`
containing `f`, such that for each `a ∈ A`, `M` contains no injection of `κ` into the set of the
`b` with `⟨a, b⟩ ∈ F`
(`TauCeti.Forcing.CodedPreorder.IsChainCondition.exists_mem_superset_subset_prod_not_isInjFunc`).
When `κ` is a cardinal of `M`, comparability of cardinalities in `M` makes this the statement, in
`M`, that each section has fewer than `κ` elements; for `κ` the `ℵ₁` of `M`, the sections are
countable in `M`. This is the form in which the chain condition in the ground controls functions of
the extension, and through which a forcing with the chain condition preserves the cardinals and
cofinalities of the ground.

Let `σ` be a ground name with valuation `f`. Some condition `p` of `G` forces `f` to be single
valued at the canonical names of the elements of `A × B`: a condition below `p` forcing the
canonical names of `⟨a, b⟩` and `⟨a, b'⟩` into `σ` has `b = b'`. Indeed the conditions forcing two
such pairs with `b ≠ b'` into `σ` form a set coded in the ground, by the definability of atomic
forcing, and by the truth lemma no member of `G` lies in it; by genericity some member of `G` is
incompatible with all of them. The relation `F` consists of the pairs of `A × B` whose canonical
names are forced into `σ` by some condition below `p`. It belongs to `M` by Separation in `M`, and
contains `f` by the truth lemma. The values `b` with `⟨a, b⟩ ∈ F` are decided by pairwise
incompatible conditions below `p`, so `M` maps them injectively into an antichain of conditions
(`TauCeti.Forcing.CodedPreorder.exists_isAntichain_isInjFunc_sep`), and the chain condition in `M`
bounds them.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.IsChainCondition.exists_mem_superset_subset_prod_not_isInjFunc`:
  a partial function from `A` to `B` in the extension is contained in a relation of the ground
  whose sections, in the ground, admit no injection of `κ`.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, Lemma 5.5 (a function of the extension by a forcing with the `κ`-chain condition in
  the ground is approximated by a function of the ground with values of size less than `κ`), whose
  proof this file follows, with a generic filter in place of a condition forcing that the name is a
  function.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the
  approximation of functions of the extension by a `κ`-c.c. forcing, and the preservation of
  cardinals).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} (hM : M.IsTransitive) [M ⊨ Theory.zf]
  {σ : PName.{u + 1, u} P.Cond} {o p : P.Cond} {A B : ZFSet.{u}}
include hM

/-- Over a transitive model `M` of ZF, for a ground name `σ` and conditions `o` and `p`, the
relation between elements `a`, `b` and `q` of `M` saying that `q` is a condition below `p` forcing
the canonical name of `⟨a, b⟩` built from `o` to belong to `σ` is definable over `M`. -/
private theorem definable_le_and_forcesMem_checkCode_pair (hσ : σ ∈ P.groundNames) {β : Type}
    (i j k : β) : (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ h : (v k : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v k, h⟩ : P.Cond) ≤ p ∧
        (P.decodeName (checkCode o.val (pair (v i : ZFSet.{u}) (v j)))).ForcesMem σ ⟨v k, h⟩} := by
  -- The pair `⟨a, b⟩` is an element `c` of `M`, named by a quantifier.
  convert Set.Definable.ofPred_exists (L := Language.set) (p := fun (v : β → M) (c : M) ↦
    (c : ZFSet.{u}) = pair (v i : ZFSet.{u}) (v j) ∧
      ∃ h : (v k : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v k, h⟩ : P.Cond) ≤ p ∧
        (P.decodeName (checkCode o.val c)).ForcesMem σ ⟨v k, h⟩)
    ((hM.definable_eq_pair _ _ _ _).inter
      (definable_le_and_decodeName_checkCode hM (R := fun π σ q ↦ π.ForcesMem σ q)
        (definable_forcesMem hM) hσ _ _)) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hv ↦ ⟨⟨_, hM.pair_mem (v i).prop (v j).prop⟩, rfl, hv⟩, ?_⟩
  rintro ⟨c, hc, hv⟩
  rwa [hc] at hv

/-- Let `M` be a transitive model of ZF, `G` a filter generic over `M` with a member `o`, `A` and
`B` elements of `M`, and `σ` a ground name whose valuation at `G` is single valued: two of its pairs
with the same first entry have the same second entry. Then some member `p` of `G` forces this at
the elements of `A × B`: if a condition below `p` forces the canonical names of `⟨a, b⟩` and
`⟨a, b'⟩` built from `o` to belong to `σ`, with `a ∈ A` and `b, b' ∈ B`, then `b = b'`. -/
private theorem exists_mem_forall_le_forcesMem_forcesMem_eq {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (hσ : σ ∈ P.groundNames) (ho : o ∈ G) (hAM : A ∈ M)
    (hBM : B ∈ M)
    (hfun : ∀ a b b', pair a b ∈ ZFSet.mk (σ.val G) → pair a b' ∈ ZFSet.mk (σ.val G) → b = b') :
    ∃ p ∈ G, ∀ r ≤ p, ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B,
      (P.decodeName (checkCode o.val (pair a b))).ForcesMem σ r →
        (P.decodeName (checkCode o.val (pair a b'))).ForcesMem σ r → b = b' := by
  -- The conditions below `o` forcing two pairs with the same first entry and distinct second
  -- entries into `σ`.
  set D : Set P.Cond := {r | ∃ a ∈ A, ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ r ≤ o ∧
    (P.decodeName (checkCode o.val (pair a b))).ForcesMem σ r ∧
    (P.decodeName (checkCode o.val (pair a b'))).ForcesMem σ r}
  have hne {γ : Type} (k l : γ) : (Set.univ : Set M).Definable Language.set
      {w : γ → M | (w k : ZFSet.{u}) ≠ w l} := by
    convert ((Set.DefinableFun.proj Language.set (A := Set.univ) (i := k)).ofPred_eq
      (Set.DefinableFun.proj Language.set (i := l))).compl using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, Subtype.coe_inj]
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M |
      ∃ a ∈ A, ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧
        (∃ h : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v 0, h⟩ : P.Cond) ≤ o ∧
          (P.decodeName (checkCode o.val (pair a b))).ForcesMem σ ⟨v 0, h⟩) ∧
        ∃ h : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v 0, h⟩ : P.Cond) ≤ o ∧
          (P.decodeName (checkCode o.val (pair a b'))).ForcesMem σ ⟨v 0, h⟩} :=
    hM.definable_exists_mem hAM <| hM.definable_exists_mem hBM <|
      hM.definable_exists_mem hBM <| (hne _ _).inter <|
        (definable_le_and_forcesMem_checkCode_pair hM hσ _ _ _).inter
        (definable_le_and_forcesMem_checkCode_pair hM hσ _ _ _)
  have hD : P.IsCoded D := by
    refine isCoded_of_definable hM ?_
    convert hdef using 1
    ext v
    simp only [Set.mem_ofPred_eq, D]
    constructor
    · rintro ⟨hc, a, ha, b, hb, b', hb', hne, hro, hF, hF'⟩
      exact ⟨a, ha, b, hb, b', hb', hne, ⟨hc, hro, hF⟩, hc, hro, hF'⟩
    · rintro ⟨a, ha, b, hb, b', hb', hne, ⟨hc, hro, hF⟩, _, -, hF'⟩
      exact ⟨hc, a, ha, b, hb, b', hb', hne, hro, hF, hF'⟩
  obtain ⟨r, hrG, a, ha, b, hb, b', hb', hbb', -, hF, hF'⟩ | ⟨p', hp'G, hp'⟩ :=
    exists_mem_or_exists_mem_forall_not_compatible_of_isGeneric hM hG hD
  · -- No member of `G` lies in `D`, by the truth lemma.
    have hmem {b : ZFSet.{u}} (hb : b ∈ B)
        (hF : (P.decodeName (checkCode o.val (pair a b))).ForcesMem σ r) :
        pair a b ∈ ZFSet.mk (σ.val G) :=
      (mem_mk_val_iff_exists_forcesMem_decodeName_checkCode hM hG hσ ho
        (hM.pair_mem (hM.mem_trans ha hAM) (hM.mem_trans hb hBM))).2 ⟨r, hrG, hF⟩
    exact (hbb' (hfun a b b' (hmem hb hF) (hmem hb' hF'))).elim
  · -- A member of `G` below `o` and `p'` is incompatible with every member of `D`.
    obtain ⟨p, hpG, hpp', hpo⟩ := G.directed p' hp'G o ho
    refine ⟨p, hpG, fun r hrp a ha b hb b' hb' hF hF' ↦ ?_⟩
    by_contra hbb'
    exact hp' r ⟨a, ha, b, hb, b', hb', hbb', hrp.trans hpo, hF, hF'⟩ ⟨r, hrp.trans hpp', le_rfl⟩

/-- **Approximation of functions of the generic extension by the ground.** Let `M` be a transitive
model of ZF satisfying the Axiom of Choice, `P` a preorder coded in `M` with the `κ`-chain
condition in `M`, and `G` a filter generic over `M`. Let `f` be an element of the extension `M[G]`
which is the graph of a partial function from `A` to `B`, for elements `A` and `B` of `M`: a subset
of `A × B` with at most one pair of each first entry. Then `M` contains a subset `F` of `A × B`
containing `f` such that, for each `a ∈ A`, `M` contains no injection of `κ` into the set of the
`b ∈ B` with `⟨a, b⟩ ∈ F`. -/
theorem IsChainCondition.exists_mem_superset_subset_prod_not_isInjFunc {κ : ZFSet.{u}}
    (hκ : P.IsChainCondition κ) (hC : M ⊨ set.choice) {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (hAM : A ∈ M) (hBM : B ∈ M) {f : ZFSet.{u}}
    (hf : f ∈ PName.extension P.groundNames (G : Set P.Cond)) (hfAB : f ⊆ prod A B)
    (hfun : ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b') :
    ∃ F ∈ M, f ⊆ F ∧ F ⊆ prod A B ∧
      ∀ a ∈ A, ∀ g ∈ M, ¬IsInjFunc κ (B.sep fun b ↦ pair a b ∈ F) g := by
  obtain ⟨σ, hσ, rfl⟩ := PName.mem_extension_iff.1 hf
  obtain ⟨o, ho⟩ := G.nonempty
  obtain ⟨p, hpG, hp⟩ :=
    exists_mem_forall_le_forcesMem_forcesMem_eq hM hG hσ ho hAM hBM hfun
  have hABM := hM.prod_mem hAM hBM
  -- The pairs of `A × B` whose canonical names are forced into `σ` below `p`.
  have hΦ := definable_le_and_decodeName_checkCode hM (p := p) (o := o)
    (R := fun π σ q ↦ π.ForcesMem σ q) (definable_forcesMem hM) hσ (0 : Fin 2) 1
  refine ⟨_, sep_exists_mem hM
    (Φ := fun w q ↦ q ≤ p ∧ (P.decodeName (checkCode o.val w)).ForcesMem σ q) hABM hΦ,
    fun w hw ↦ ?_, sep_subset, fun a ha ↦ ?_⟩
  · obtain ⟨q, hqG, hq⟩ := (mem_mk_val_iff_exists_forcesMem_decodeName_checkCode hM hG hσ ho
      (hM.mem_trans (hfAB hw) hABM)).1 hw
    obtain ⟨r, -, hrq, hrp⟩ := G.directed q hqG p hpG
    exact mem_sep.2 ⟨hfAB hw, r, hrp, hq.mono hrq⟩
  -- The section at `a` consists of the values decided by pairwise incompatible conditions below
  -- `p`, which index an antichain of the ground.
  have haM := hM.mem_trans ha hAM
  have hΦa : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ h : (v 1 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v 1, h⟩ : P.Cond) ≤ p ∧
        (P.decodeName (checkCode o.val (pair a (v 0)))).ForcesMem σ ⟨v 1, h⟩} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 2 → M) (a' : M) ↦
      ∃ h : (v 1 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v 1, h⟩ : P.Cond) ≤ p ∧
        (P.decodeName (checkCode o.val (pair (a' : ZFSet.{u}) (v 0)))).ForcesMem σ ⟨v 1, h⟩)
      (definable_le_and_forcesMem_checkCode_pair hM hσ _ _ _) (Set.mem_univ ⟨a, haM⟩)
  obtain ⟨A', hA'M, hA'C, hA', k, hkM, hk, -, -⟩ := exists_isAntichain_isInjFunc_sep hM hC hBM
    (Φ := fun b q ↦ q ≤ p ∧ (P.decodeName (checkCode o.val (pair a b))).ForcesMem σ q) hΦa
    fun b hb b' hb' q q' r hq hq' hrq hrq' ↦
      hp r (hrq.trans hq.1) a ha b hb b' hb' (hq.2.mono hrq) (hq'.2.mono hrq')
  have hsec : (B.sep fun b ↦ pair a b ∈ (prod A B).sep fun w ↦
      ∃ q ≤ p, (P.decodeName (checkCode o.val w)).ForcesMem σ q) =
      B.sep fun b ↦ ∃ q ≤ p, (P.decodeName (checkCode o.val (pair a b))).ForcesMem σ q := by
    refine ZFSet.ext fun b ↦ ?_
    simp only [mem_sep, pair_mem_prod]
    exact and_congr_right fun hb ↦ ⟨fun ⟨_, hF⟩ ↦ hF, fun hF ↦ ⟨⟨ha, hb⟩, hF⟩⟩
  rw [hsec]
  exact hκ.not_isInjFunc_of_isInjFunc hM hA'M hA'C hA' hkM hk

end TauCeti.Forcing.CodedPreorder
