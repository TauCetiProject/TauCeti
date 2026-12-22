/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Atomic
public import TauCeti.SetTheory.Forcing.CodedPreorder.ChainCondition

/-!
# The possible values of a ground name, computed in the ground

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF satisfying the
Axiom of Choice, `o` a condition, and `x` an element of `M`, a ground set through its canonical
name built from `o`. Let `τ` be a ground name and `p` a condition forcing `τ` to belong to the
canonical name of `x`. The *possible values* of `τ` below `p` are the `y ∈ x` such that some
strengthening of `p` forces `τ` equal to the canonical name of `y`. This file shows that the ground
computes them and bounds their number by an antichain of the ground:

* `M` contains a subset `Y` of `x`, constructed as the set of possible values, such that `p`
  already forces `τ` into the canonical name of `Y`;
* `M` contains an antichain `A` of conditions and an injection of `Y` onto `A`, sending each
  `y ∈ Y` to a strengthening of `p` forcing `τ` equal to the canonical name of `y`
  (`TauCeti.Forcing.CodedPreorder.exists_mem_subset_forcesMem_isAntichain_isInjFunc`). This
  antichain only bounds the possible values: it need not be predense below `p`, so it is not the
  maximal deciding antichain of the deciding-antichain theorem;
* hence, if `P` has the `κ`-chain condition in `M`, then `M` contains no injection of `κ` into `Y`
  (`TauCeti.Forcing.CodedPreorder.IsChainCondition.exists_mem_subset_forcesMem_not_isInjFunc`).
  When `κ` is a cardinal of `M`, comparability of cardinalities in `M` makes this the statement, in
  `M`, that `Y` has fewer than `κ` elements; for `κ` the `ℵ₁` of `M` and `P` ccc in `M`, the
  possible values form a set that `M` regards as countable.

This is the ground-internal form of the external bound
`TauCeti.Forcing.PName.ForcesMem.exists_subset_lift_mk_lt_forcesMem_toPName`, where both the chain
condition and the set of possible values are external: that bound says nothing about the possible
values as seen by an externally countable ground. The bound computed in the ground is the step by
which a forcing with the chain condition in the ground preserves the ground's cardinals.

The set `Y` is the separation of `x` by a property definable over `M`, by the definability of
atomic forcing (`TauCeti.Forcing.CodedPreorder.definable_forcesEq`). Below `p`, the conditions below
`o` are dense, and canonical names built from `o` are rigid at such conditions
(`TauCeti.Forcing.CodedPreorder.forcesEq_decodeName_checkCode_decodeName_checkCode_iff`). So if
two elements `y` and `y'` of `x` are decided by compatible conditions below `p`, then some condition
forces the canonical names of `y` and `y'` equal and lies below `o`, and `y = y'`.

The antichain comes from a general principle, stated for any relation `Φ` between sets and
conditions definable over `M` (`TauCeti.Forcing.CodedPreorder.exists_isAntichain_isInjFunc_sep`):
if elements of `x` related by `Φ` to compatible conditions are equal, then Choice in `M` selects,
for each `y ∈ x` related by `Φ` to some condition, such a condition `q_y`
(`ZFSet.IsTransitive.exists_mem_isFunc_subset`), and the selected conditions form an antichain of
`M`, indexed injectively by these `y`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.sep_exists_mem`,
  `TauCeti.Forcing.CodedPreorder.exists_isAntichain_isInjFunc_sep`: the elements of a set of the
  ground related to some condition by a definable relation form a set of the ground, and, when
  compatible conditions relate only equal elements, the ground maps this set injectively onto an
  antichain of related conditions.
* `TauCeti.Forcing.CodedPreorder.definable_le_and_decodeName_checkCode`: the conditions below `p`
  related to the canonical name of `y` and a ground name by a relation definable in the codes of
  names, such as atomic forcing, are definable over the ground, as a relation of `y` and the
  condition.
* `TauCeti.Forcing.CodedPreorder.exists_mem_subset_forcesMem_isAntichain_isInjFunc`: the possible
  values of a ground name forced into a ground set lie in a set of the ground, mapped injectively
  in the ground onto an antichain of deciding conditions.
* `TauCeti.Forcing.CodedPreorder.IsChainCondition.exists_mem_subset_forcesMem_not_isInjFunc`:
  under the `κ`-chain condition in the ground, the ground contains no injection of `κ` into such a
  set of possible values.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, Lemma 5.5 (a forcing with the `κ`-chain condition in the ground approximates
  functions into the ground by sets of the ground with fewer than `κ` elements).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the
  `κ`-chain condition and the preservation of cardinals).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet

variable {M : ZFSet.{u}} {P : CodedPreorder M} (hM : M.IsTransitive) [M ⊨ Theory.zf]
  {τ : PName.{u + 1, u} P.Cond} {o p : P.Cond} {x : ZFSet.{u}} {Φ : ZFSet.{u} → P.Cond → Prop}
include hM

/-! ### Values decided by pairwise incompatible conditions -/

omit hM [M ⊨ Theory.zf] in
/-- A relation between sets and conditions definable over `M` stays definable at any two entries of
a tuple of elements of `M`. -/
private theorem definable_reindex
    (hΦ : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ h : (v 1 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Φ (v 0) ⟨v 1, h⟩})
    {β : Type} (i j : β) : (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Φ (v i) ⟨v j, h⟩} := by
  simpa using hΦ.preimage_comp ![i, j]

/-- Over a transitive model `M` of ZF, if a relation `Φ` between sets and conditions is definable
over `M`, then the elements `y` of an element `x` of `M` such that `Φ y q` for some condition `q`
form an element of `M`. -/
theorem sep_exists_mem (hxM : x ∈ M)
    (hΦ : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ h : (v 1 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Φ (v 0) ⟨v 1, h⟩}) :
    x.sep (fun y ↦ ∃ q, Φ y q) ∈ M := by
  refine hM.sep_mem_of_definable ?_ hxM
  convert hM.definable_exists_mem P.carrier.prop (p := fun (v : Fin 1 → M) z ↦
    ∃ h : z ∈ (P.carrier : ZFSet.{u}), Φ (v 0) ⟨z, h⟩)
    (definable_reindex hΦ _ _) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.val, q.mem_carrier, q.mem_carrier, hq⟩, fun ⟨_, _, h, hq⟩ ↦ ⟨_, hq⟩⟩

/-- Let `M` be a transitive model of ZF satisfying the Axiom of Choice, `Φ` a relation between sets
and conditions definable over `M`, and `Y` an element of `M` each of whose elements `y` has
`Φ y q` for some condition `q`. Then `M` contains the graph of a function from `Y` to the
conditions choosing such a condition for each `y`. -/
private theorem exists_mem_isFunc_of_definable (hC : M ⊨ set.choice)
    (hΦ : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ h : (v 1 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Φ (v 0) ⟨v 1, h⟩})
    {Y : ZFSet.{u}} (hYM : Y ∈ M) (hY : ∀ y ∈ Y, ∃ q, Φ y q) :
    ∃ f ∈ M, IsFunc Y P.carrier f ∧
      ∀ y q, pair y q ∈ f → ∃ h : q ∈ (P.carrier : ZFSet.{u}), Φ y ⟨q, h⟩ := by
  have hCM : (P.carrier : ZFSet.{u}) ∈ M := P.carrier.prop
  -- The relation between the elements of `Y` and the conditions related to them by `Φ`.
  have hRM : (prod Y (P.carrier : ZFSet.{u})).sep (fun w ↦ ∃ y ∈ Y,
      ∃ q ∈ (P.carrier : ZFSet.{u}), w = pair y q ∧
        ∃ h : q ∈ (P.carrier : ZFSet.{u}), Φ y ⟨q, h⟩) ∈ M :=
    hM.sep_mem_of_definable (hM.definable_exists_mem hYM <| hM.definable_exists_mem hCM <|
      (hM.definable_eq_pair _ _ _ _).inter (definable_reindex hΦ _ _)) (hM.prod_mem hYM hCM)
  obtain ⟨f, hfM, hf, hfR⟩ := hM.exists_mem_isFunc_subset hC hYM hCM hRM fun y hy ↦ by
    obtain ⟨q, hq⟩ := hY y hy
    exact ⟨q.val, q.mem_carrier, mem_sep.2 ⟨pair_mem_prod.2 ⟨hy, q.mem_carrier⟩, y, hy, q.val,
      q.mem_carrier, rfl, q.mem_carrier, hq⟩⟩
  refine ⟨f, hfM, hf, fun y q hyq ↦ ?_⟩
  obtain ⟨-, y', -, q', -, he, hΦ⟩ := mem_sep.1 (hfR hyq)
  obtain ⟨rfl, rfl⟩ := pair_inj.1 he
  exact hΦ

/-- **Values decided by pairwise incompatible conditions index an antichain of the ground.** Let
`M` be a transitive model of ZF satisfying the Axiom of Choice, `x` an element of `M`, and `Φ` a
relation between sets and conditions definable over `M`, such that elements `y` and `y'` of `x`
related by `Φ` to compatible conditions are equal. Then `M` contains an antichain `A` of
conditions and an injection `f` onto `A` of the set of the `y ∈ x` related by `Φ` to some
condition, such that `Φ y (f y)` for each such `y`. -/
theorem exists_isAntichain_isInjFunc_sep (hC : M ⊨ set.choice) (hxM : x ∈ M)
    (hΦ : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ h : (v 1 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), Φ (v 0) ⟨v 1, h⟩})
    (heq : ∀ y ∈ x, ∀ y' ∈ x, ∀ q q' r : P.Cond, Φ y q → Φ y' q' → r ≤ q → r ≤ q' → y = y') :
    ∃ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) ∧
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) ∧
      ∃ f ∈ M, IsInjFunc (x.sep fun y ↦ ∃ q, Φ y q) A f ∧
        (∀ q ∈ P.decode A, ∃ y ∈ x.sep (fun y ↦ ∃ q, Φ y q), pair y q.val ∈ f) ∧
        ∀ y (q : P.Cond), pair y q.val ∈ f → Φ y q := by
  set Y := x.sep fun y ↦ ∃ q, Φ y q
  obtain ⟨f, hfM, hf, hpairf⟩ := exists_mem_isFunc_of_definable hM hC hΦ (sep_exists_mem hM hxM hΦ)
    fun y hy ↦ (mem_sep.1 hy).2
  have hfx {y q : ZFSet.{u}} (h : pair y q ∈ f) : y ∈ x :=
    (mem_sep.1 (pair_mem_prod.1 (hf.1 h)).1).1
  -- The antichain is the range of the choice of related conditions.
  set A := (P.carrier : ZFSet.{u}).sep fun q ↦ ∃ y ∈ Y, pair y q ∈ f
  have hAM : A ∈ M :=
    hM.sep_mem_of_definable
      (hM.definable_exists_mem (sep_exists_mem hM hxM hΦ) (hM.definable_pair_mem_const hfM _ _))
      P.carrier.prop
  refine ⟨A, hAM, sep_subset, ?_, f, hfM, isInjFunc_iff.2 ⟨⟨fun w hw ↦ ?_, hf.2⟩,
    fun y y' q hy hy' ↦ ?_⟩, fun q hq ↦ (mem_sep.1 (mem_decode.1 hq)).2, fun y q hyq ↦ ?_⟩
  · rintro a ha b hb hab ⟨r, hra, hrb⟩
    obtain ⟨-, y, -, hya⟩ := mem_sep.1 (mem_decode.1 ha)
    obtain ⟨-, y', -, hyb⟩ := mem_sep.1 (mem_decode.1 hb)
    obtain ⟨_, haΦ⟩ := hpairf _ _ hya
    obtain ⟨_, hbΦ⟩ := hpairf _ _ hyb
    obtain rfl := heq y (hfx hya) y' (hfx hyb) _ _ r haΦ hbΦ hra hrb
    exact hab (Cond.ext (hf.eq_of_pair_mem hya hyb))
  · obtain ⟨y, hy, q, hq, rfl⟩ := mem_prod.1 (hf.1 hw)
    exact pair_mem_prod.2 ⟨hy, mem_sep.2 ⟨hq, y, hy, hw⟩⟩
  · obtain ⟨_, hΦ⟩ := hpairf _ _ hy
    obtain ⟨_, hΦ'⟩ := hpairf _ _ hy'
    exact heq y (hfx hy) y' (hfx hy') _ _ _ hΦ hΦ' le_rfl le_rfl
  · exact (hpairf _ _ hyq).elim fun _ h ↦ h

/-! ### The possible values of a ground name -/

/-- Over a transitive model `M` of ZF, let `R` be a relation between two names and a condition,
definable over `M` in the codes of the names, as atomic forcing is
(`TauCeti.Forcing.CodedPreorder.definable_forcesEq`,
`TauCeti.Forcing.CodedPreorder.definable_forcesMem`), and let `τ` be a ground name. For conditions
`o` and `p`, the relation between elements `y` and `q` of `M` saying that `q` is a condition below
`p` and `R` relates the canonical name of `y` built from `o`, the name `τ` and `q`, is definable
over `M`. -/
theorem definable_le_and_decodeName_checkCode
    {R : PName.{u + 1, u} P.Cond → PName.{u + 1, u} P.Cond → P.Cond → Prop}
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      ∃ h : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        R (P.decodeName (v 1)) (P.decodeName (v 2)) ⟨v 0, h⟩})
    (hτ : τ ∈ P.groundNames) {β : Type} (i j : β) :
    (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v j, h⟩ : P.Cond) ≤ p ∧
        R (P.decodeName (checkCode o.val (v i))) τ ⟨v j, h⟩} := by
  obtain ⟨t, ht, -, rfl⟩ := mem_groundNames_iff.1 hτ
  have hoM := o.val_mem hM
  have hcheck {γ : Type} (a b : γ) : (Set.univ : Set M).Definable Language.set
      {w : γ → M | (w b : ZFSet.{u}) = checkCode o.val (w a)} := by
    simpa using (definable_eq_checkCode hM hoM).preimage_comp ![a, b]
  have hR' {γ : Type} (a b c : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ h : (w a : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        R (P.decodeName (w b)) (P.decodeName (w c)) ⟨w a, h⟩} := by
    simpa using hR.preimage_comp ![a, b, c]
  -- The canonical name of `y` is coded by an element `c` of `M`; the codes `t` of `τ` and `p` are
  -- parameters.
  have hdef {γ : Type} (a b k l : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ c : M, (c : ZFSet.{u}) = checkCode o.val (w a) ∧
        pair (w b : ZFSet.{u}) (w l : ZFSet.{u}) ∈ (P.rel : ZFSet.{u}) ∧
        ∃ h : (w b : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          R (P.decodeName c) (P.decodeName (w k)) ⟨w b, h⟩} :=
    Set.Definable.ofPred_exists (L := Language.set) <|
      (hcheck _ _).inter <| (P.definable_pair_mem_rel hM _ _).inter (hR' _ _ _)
  -- The parameters `t` and `p.val` fill the last two variables of `hdef`.
  have hpar : (Set.univ : Set M).DefinableMap Language.set
      fun (v : β → M) ↦ Sum.elim (v ∘ ![i, j]) ![⟨t, ht⟩, ⟨p.val, p.val_mem hM⟩] := fun
    | .inl _ => Set.DefinableFun.proj Language.set
    | .inr _ => Language.set.definableFun_const _ (Set.mem_univ _)
  convert (hdef (.inl 0) (.inl 1) (.inr 0) (.inr 1)).preimage_map hpar using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hle, hR⟩
    exact ⟨⟨_, checkCode_mem hM hoM (v i).prop⟩, rfl, Cond.le_def.1 hle, h, hR⟩
  · rintro ⟨c, hc, hle, h, hR⟩
    rw [hc] at hR
    exact ⟨h, Cond.le_def.2 hle, hR⟩

/-- **The possible values of a ground name, indexing an antichain of the ground.** Let `M` be a
transitive model of ZF satisfying the Axiom of Choice, `τ` a ground name, `x` an element of `M`, and
`p` a condition forcing `τ` to belong to the canonical name of `x` built from a condition `o`. Then
`M` contains a subset `Y` of `x` such that `p` forces `τ` to belong to the canonical name of `Y`, an
antichain `A` of conditions, and an injection `f` of `Y` onto `A`, such that each condition `f(y)`
is below `p` and forces `τ` equal to the canonical name of `y`. So every member of `A` decides `τ`,
but `A` need not be predense below `p`: this bounds the possible values of `τ`, and is not the
maximal deciding antichain. -/
theorem exists_mem_subset_forcesMem_isAntichain_isInjFunc (hC : M ⊨ set.choice)
    (hτ : τ ∈ P.groundNames) (hxM : x ∈ M)
    (h : τ.ForcesMem (P.decodeName (checkCode o.val x)) p) :
    ∃ Y ∈ M, Y ⊆ x ∧ τ.ForcesMem (P.decodeName (checkCode o.val Y)) p ∧
      ∃ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) ∧
        IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) ∧
        ∃ f ∈ M, IsInjFunc Y A f ∧ (∀ q ∈ P.decode A, ∃ y ∈ Y, pair y q.val ∈ f) ∧
          ∀ y (q : P.Cond), pair y q.val ∈ f →
            q ≤ p ∧ τ.ForcesEq (P.decodeName (checkCode o.val y)) q := by
  -- The possible values `Y` of `τ` below `p`: the relation between `y` and the conditions below
  -- `p` forcing `τ` equal to the canonical name of `y` is definable over `M`.
  have hΦ := definable_le_and_decodeName_checkCode hM (p := p) (o := o)
    (R := fun π τ q ↦ τ.ForcesEq π q)
    (by simpa using (definable_forcesEq hM).preimage_comp ![0, 2, 1]) hτ (0 : Fin 2) 1
  -- Two elements of `x` decided at compatible conditions below `p` are equal: the conditions below
  -- `o` are dense below `p`, and there the canonical names are rigid.
  have heq (y : ZFSet.{u}) (_ : y ∈ x) (y' : ZFSet.{u}) (_ : y' ∈ x) (q q' r : P.Cond)
      (hq : q ≤ p ∧ τ.ForcesEq (P.decodeName (checkCode o.val y)) q)
      (hq' : q' ≤ p ∧ τ.ForcesEq (P.decodeName (checkCode o.val y')) q') (hrq : r ≤ q)
      (hrq' : r ≤ q') : y = y' := by
    obtain ⟨s, hsr, hso, -⟩ := forcesMem_decodeName_checkCode_iff.1 h r (hrq.trans hq.1)
    exact (forcesEq_decodeName_checkCode_decodeName_checkCode_iff ⟨s, le_rfl, hso⟩).1
      ((PName.forcesEq_comm.1 (hq.2.mono (hsr.trans hrq))).trans (hq'.2.mono (hsr.trans hrq')))
  obtain ⟨A, hAM, hAC, hA, f, hfM, hf, hfA, hfΦ⟩ :=
    exists_isAntichain_isInjFunc_sep hM hC hxM hΦ heq
  refine ⟨_, sep_exists_mem hM hxM hΦ, sep_subset,
    forcesMem_decodeName_checkCode_iff.2 fun r hr ↦ ?_, A, hAM, hAC, hA, f, hfM, hf, hfA, hfΦ⟩
  obtain ⟨q, hqr, hqo, z, hz, hF⟩ := forcesMem_decodeName_checkCode_iff.1 h r hr
  exact ⟨q, hqr, hqo, z, mem_sep.2 ⟨hz, q, hqr.trans hr, hF⟩, hF⟩

/-- **The possible values of a ground name under the chain condition in the ground.** Let `M` be a
transitive model of ZF satisfying the Axiom of Choice, and suppose that `P` has the `κ`-chain
condition in `M`. Let `τ` be a ground name, `x` an element of `M`, and `p` a condition forcing `τ`
to belong to the canonical name of `x` built from a condition `o`. Then `M` contains a subset `Y`
of `x` such that `p` forces `τ` to belong to the canonical name of `Y`, and
`M` contains no injection of `κ` into `Y`. -/
theorem IsChainCondition.exists_mem_subset_forcesMem_not_isInjFunc {κ : ZFSet.{u}}
    (hκ : P.IsChainCondition κ) (hC : M ⊨ set.choice) (hτ : τ ∈ P.groundNames) (hxM : x ∈ M)
    (h : τ.ForcesMem (P.decodeName (checkCode o.val x)) p) :
    ∃ Y ∈ M, Y ⊆ x ∧ τ.ForcesMem (P.decodeName (checkCode o.val Y)) p ∧
      ∀ g ∈ M, ¬IsInjFunc κ Y g := by
  obtain ⟨Y, hYM, hYx, hY, A, hAM, hAC, hA, f, hfM, hf, -, -⟩ :=
    exists_mem_subset_forcesMem_isAntichain_isInjFunc hM hC hτ hxM h
  exact ⟨Y, hYM, hYx, hY, hκ.not_isInjFunc_of_isInjFunc hM hAM hAC hA hfM hf⟩

end TauCeti.Forcing.CodedPreorder
