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
* `M` contains an antichain `A` of conditions and an injection of `Y` into `A`, sending each
  `y ∈ Y` to a strengthening of `p` forcing `τ` equal to the canonical name of `y`
  (`TauCeti.Forcing.CodedPreorder.exists_mem_subset_forcesMem_isAntichain_isInjFunc`);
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
atomic forcing (`TauCeti.Forcing.CodedPreorder.definable_forcesEq`). Choice in `M` selects, for each
`y ∈ Y`, a strengthening `q_y` of `p` forcing `τ` equal to the canonical name of `y`
(`ZFSet.IsTransitive.exists_mem_isFunc_subset`). Below `p`, the conditions below `o` are dense, and
canonical names built from `o` are rigid at such conditions
(`TauCeti.Forcing.CodedPreorder.forcesEq_decodeName_checkCode_decodeName_checkCode_iff`). So if
`q_y` and `q_y'` are compatible, then some condition forces the canonical names of `y` and `y'`
equal and lies below `o`, and `y = y'`: the selected conditions form an antichain, indexed
injectively by `Y`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.exists_mem_subset_forcesMem_isAntichain_isInjFunc`: the possible
  values of a ground name forced into a ground set lie in a set of the ground, injected in the
  ground into an antichain of deciding conditions.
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
  {τ : PName.{u + 1, u} P.Cond} {o p : P.Cond} {x : ZFSet.{u}}
include hM

/-- Over a transitive model `M` of ZF, for a ground name `τ` and conditions `o` and `p`, the
relation between elements `y` and `q` of `M` saying that `q` is a condition below `p` forcing `τ`
equal to the canonical name of `y` built from `o` is definable over `M`. -/
private theorem definable_le_forcesEq_decodeName_checkCode (hτ : τ ∈ P.groundNames) {β : Type}
    (i j : β) : (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), (⟨v j, h⟩ : P.Cond) ≤ p ∧
        τ.ForcesEq (P.decodeName (checkCode o.val (v i))) ⟨v j, h⟩} := by
  obtain ⟨t, ht, -, rfl⟩ := mem_groundNames_iff.1 hτ
  have hoM := o.val_mem hM
  have hcheck {γ : Type} (a b : γ) : (Set.univ : Set M).Definable Language.set
      {w : γ → M | (w b : ZFSet.{u}) = checkCode o.val (w a)} := by
    simpa using (definable_eq_checkCode hM hoM).preimage_comp ![a, b]
  have hforces {γ : Type} (a b c : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ h : (w a : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w b)).ForcesEq (P.decodeName (w c)) ⟨w a, h⟩} := by
    simpa using (definable_forcesEq hM).preimage_comp ![a, b, c]
  -- The canonical name of `y` is coded by an element `c` of `M`; the codes `t` of `τ` and `p` are
  -- parameters.
  have hdef {γ : Type} (a b k l : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ c : M, (c : ZFSet.{u}) = checkCode o.val (w a) ∧
        pair (w b : ZFSet.{u}) (w l : ZFSet.{u}) ∈ (P.rel : ZFSet.{u}) ∧
        ∃ h : (w b : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName (w k)).ForcesEq (P.decodeName c) ⟨w b, h⟩} :=
    Set.Definable.ofPred_exists (L := Language.set) <|
      (hcheck _ _).inter <| (P.definable_pair_mem_rel hM _ _).inter (hforces _ _ _)
  have h' : (Set.univ : Set M).Definable Language.set {v : β → M |
      ∃ c : M, (c : ZFSet.{u}) = checkCode o.val (v i) ∧
        pair (v j : ZFSet.{u}) p.val ∈ (P.rel : ZFSet.{u}) ∧
        ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName t).ForcesEq (P.decodeName c) ⟨v j, h⟩} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (v : β → M) (Q : M) ↦
        ∃ c : M, (c : ZFSet.{u}) = checkCode o.val (v i) ∧
          pair (v j : ZFSet.{u}) (Q : ZFSet.{u}) ∈ (P.rel : ZFSet.{u}) ∧
          ∃ h : (v j : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
            (P.decodeName t).ForcesEq (P.decodeName c) ⟨v j, h⟩)
      (Set.Definable.ofPred_const (L := Language.set)
        (p := fun (w : β ⊕ Unit → M) (T : M) ↦
          ∃ c : M, (c : ZFSet.{u}) = checkCode o.val (w (Sum.inl i)) ∧
            pair (w (Sum.inl j) : ZFSet.{u}) (w (Sum.inr ()) : ZFSet.{u}) ∈
              (P.rel : ZFSet.{u}) ∧
            ∃ h : (w (Sum.inl j) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
              (P.decodeName T).ForcesEq (P.decodeName c) ⟨w (Sum.inl j), h⟩)
        (hdef _ _ _ _) (Set.mem_univ ⟨t, ht⟩))
      (Set.mem_univ ⟨p.val, p.val_mem hM⟩)
  convert h' using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hle, hF⟩
    exact ⟨⟨_, checkCode_mem hM hoM (v i).prop⟩, rfl, Cond.le_def.1 hle, h, hF⟩
  · rintro ⟨c, hc, hle, h, hF⟩
    rw [hc] at hF
    exact ⟨h, Cond.le_def.2 hle, hF⟩

/-- Over a transitive model `M` of ZF, for a ground name `τ` and conditions `o` and `p`, the
elements `y` of an element `x` of `M` such that some condition below `p` forces `τ` equal to the
canonical name of `y` built from `o` form an element of `M`. -/
private theorem sep_exists_le_forcesEq_mem (hτ : τ ∈ P.groundNames) (hxM : x ∈ M) :
    x.sep (fun y ↦ ∃ q ≤ p, τ.ForcesEq (P.decodeName (checkCode o.val y)) q) ∈ M := by
  refine hM.sep_mem_of_definable ?_ hxM
  convert hM.definable_exists_mem P.carrier.prop (p := fun (v : Fin 1 → M) z ↦
    ∃ h : z ∈ (P.carrier : ZFSet.{u}), (⟨z, h⟩ : P.Cond) ≤ p ∧
      τ.ForcesEq (P.decodeName (checkCode o.val (v 0))) ⟨z, h⟩)
    (definable_le_forcesEq_decodeName_checkCode hM hτ _ _) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨q, hq, hF⟩ ↦ ⟨q.val, q.mem_carrier, q.mem_carrier, hq, hF⟩,
    fun ⟨_, _, h, hq, hF⟩ ↦ ⟨_, hq, hF⟩⟩

/-- Let `M` be a transitive model of ZF satisfying the Axiom of Choice, `τ` a ground name, `o` and
`p` conditions, and `Y` an element of `M` each of whose elements `y` is decided below `p`: some
condition below `p` forces `τ` equal to the canonical name of `y` built from `o`. Then `M` contains
the graph of a function from `Y` to the conditions choosing such a condition for each `y`. -/
private theorem exists_mem_isFunc_forcesEq (hC : M ⊨ set.choice) (hτ : τ ∈ P.groundNames)
    {Y : ZFSet.{u}} (hYM : Y ∈ M)
    (hY : ∀ y ∈ Y, ∃ q ≤ p, τ.ForcesEq (P.decodeName (checkCode o.val y)) q) :
    ∃ f ∈ M, IsFunc Y P.carrier f ∧ ∀ y q, pair y q ∈ f →
      ∃ h : q ∈ (P.carrier : ZFSet.{u}), (⟨q, h⟩ : P.Cond) ≤ p ∧
        τ.ForcesEq (P.decodeName (checkCode o.val y)) ⟨q, h⟩ := by
  have hCM : (P.carrier : ZFSet.{u}) ∈ M := P.carrier.prop
  -- The relation between the elements of `Y` and the conditions deciding them below `p`.
  have hRM : (prod Y (P.carrier : ZFSet.{u})).sep (fun w ↦ ∃ y ∈ Y,
      ∃ q ∈ (P.carrier : ZFSet.{u}), w = pair y q ∧ ∃ h : q ∈ (P.carrier : ZFSet.{u}),
        (⟨q, h⟩ : P.Cond) ≤ p ∧ τ.ForcesEq (P.decodeName (checkCode o.val y)) ⟨q, h⟩) ∈ M :=
    hM.sep_mem_of_definable (hM.definable_exists_mem hYM <| hM.definable_exists_mem hCM <|
      (hM.definable_eq_pair _ _ _ _).inter (definable_le_forcesEq_decodeName_checkCode hM hτ _ _))
      (hM.prod_mem hYM hCM)
  obtain ⟨f, hfM, hf, hfR⟩ := hM.exists_mem_isFunc_subset hC hYM hCM hRM fun y hy ↦ by
    obtain ⟨q, hq, hF⟩ := hY y hy
    exact ⟨q.val, q.mem_carrier, mem_sep.2 ⟨pair_mem_prod.2 ⟨hy, q.mem_carrier⟩, y, hy, q.val,
      q.mem_carrier, rfl, q.mem_carrier, hq, hF⟩⟩
  refine ⟨f, hfM, hf, fun y q hyq ↦ ?_⟩
  obtain ⟨-, y', -, q', -, he, hF⟩ := mem_sep.1 (hfR hyq)
  obtain ⟨rfl, rfl⟩ := pair_inj.1 he
  exact hF

/-- **The deciding antichain in the ground.** Let `M` be a transitive model of ZF satisfying the
Axiom of Choice, `τ` a ground name, `x` an element of `M`, and `p` a condition forcing `τ` to belong
to the canonical name of `x` built from a condition `o`. Then `M` contains a subset `Y` of `x` such
that `p` forces `τ` to belong to the canonical name of `Y`, an antichain `A` of conditions, and an
injection `f` of `Y` into `A`, such that each condition `f(y)` is below `p` and forces `τ` equal to
the canonical name of `y`. -/
theorem exists_mem_subset_forcesMem_isAntichain_isInjFunc (hC : M ⊨ set.choice)
    (hτ : τ ∈ P.groundNames) (hxM : x ∈ M)
    (h : τ.ForcesMem (P.decodeName (checkCode o.val x)) p) :
    ∃ Y ∈ M, Y ⊆ x ∧ τ.ForcesMem (P.decodeName (checkCode o.val Y)) p ∧
      ∃ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) ∧
        IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) ∧
        ∃ f ∈ M, IsInjFunc Y A f ∧ ∀ y (q : P.Cond), pair y q.val ∈ f →
          q ≤ p ∧ τ.ForcesEq (P.decodeName (checkCode o.val y)) q := by
  -- Two elements of `x` decided at compatible conditions below `p` are equal: the conditions below
  -- `o` are dense below `p`, and there the canonical names are rigid.
  have heq {y y' : ZFSet.{u}} {q q' r : P.Cond} (hq : q ≤ p)
      (hτq : τ.ForcesEq (P.decodeName (checkCode o.val y)) q)
      (hτq' : τ.ForcesEq (P.decodeName (checkCode o.val y')) q') (hrq : r ≤ q) (hrq' : r ≤ q') :
      y = y' := by
    obtain ⟨s, hsr, hso, -⟩ := forcesMem_decodeName_checkCode_iff.1 h r (hrq.trans hq)
    exact (forcesEq_decodeName_checkCode_decodeName_checkCode_iff ⟨s, le_rfl, hso⟩).1
      ((PName.forcesEq_comm.1 (hτq.mono (hsr.trans hrq))).trans (hτq'.mono (hsr.trans hrq')))
  -- The possible values `Y` of `τ` below `p`, and a choice of deciding conditions in the ground.
  set Y := x.sep fun y ↦ ∃ q ≤ p, τ.ForcesEq (P.decodeName (checkCode o.val y)) q
  have hYM : Y ∈ M := sep_exists_le_forcesEq_mem hM hτ hxM
  obtain ⟨f, hfM, hf, hpairf⟩ :=
    exists_mem_isFunc_forcesEq hM hC hτ hYM fun y hy ↦ (mem_sep.1 hy).2
  -- The antichain is the range of the choice of deciding conditions.
  set A := (P.carrier : ZFSet.{u}).sep fun q ↦ ∃ y ∈ Y, pair y q ∈ f
  have hAM : A ∈ M := by
    refine hM.sep_mem_of_definable (hM.definable_exists_mem hYM ?_) P.carrier.prop
    exact Set.Definable.ofPred_const (L := Language.set) (p := fun (w : Fin 1 ⊕ Unit → M) (F : M) ↦
      pair (w (Sum.inr ()) : ZFSet.{u}) (w (Sum.inl 0) : ZFSet.{u}) ∈ (F : ZFSet.{u}))
      (hM.definable_pair_mem _ _ _ _) (Set.mem_univ ⟨f, hfM⟩)
  refine ⟨Y, hYM, sep_subset, forcesMem_decodeName_checkCode_iff.2 fun r hr ↦ ?_, A, hAM,
    sep_subset, ?_, f, hfM, isInjFunc_iff.2 ⟨⟨fun w hw ↦ ?_, hf.2⟩, fun y y' q hy hy' ↦ ?_⟩,
    fun y q hyq ↦ ?_⟩
  · obtain ⟨q, hqr, hqo, z, hz, hF⟩ := forcesMem_decodeName_checkCode_iff.1 h r hr
    exact ⟨q, hqr, hqo, z, mem_sep.2 ⟨hz, q, hqr.trans hr, hF⟩, hF⟩
  · rintro a ha b hb hab ⟨r, hra, hrb⟩
    obtain ⟨-, y, -, hya⟩ := mem_sep.1 (mem_decode.1 ha)
    obtain ⟨-, y', -, hyb⟩ := mem_sep.1 (mem_decode.1 hb)
    obtain ⟨_, hap, haF⟩ := hpairf _ _ hya
    obtain ⟨_, -, hbF⟩ := hpairf _ _ hyb
    obtain rfl := heq hap haF hbF hra hrb
    exact hab (Cond.ext (hf.eq_of_pair_mem hya hyb))
  · obtain ⟨y, hy, q, hq, rfl⟩ := mem_prod.1 (hf.1 hw)
    exact pair_mem_prod.2 ⟨hy, mem_sep.2 ⟨hq, y, hy, hw⟩⟩
  · obtain ⟨_, hqp, hF⟩ := hpairf _ _ hy
    obtain ⟨_, -, hF'⟩ := hpairf _ _ hy'
    exact heq hqp hF hF' le_rfl le_rfl
  · exact (hpairf _ _ hyq).elim fun _ h ↦ h

/-- **The possible values of a ground name under the chain condition in the ground.** Let `M` be a
transitive model of ZF satisfying the Axiom of Choice, and suppose that `P` has the `κ`-chain
condition in `M`. Let `τ` be a ground name, `x` an element of `M`, and `p` a condition below a
condition `o` that forces `τ` to belong to the canonical name of `x` built from `o`. Then `M`
contains a subset `Y` of `x` such that `p` forces `τ` to belong to the canonical name of `Y`, and
`M` contains no injection of `κ` into `Y`. -/
theorem IsChainCondition.exists_mem_subset_forcesMem_not_isInjFunc {κ : ZFSet.{u}}
    (hκ : P.IsChainCondition κ) (hC : M ⊨ set.choice) (hτ : τ ∈ P.groundNames) (hxM : x ∈ M)
    (h : τ.ForcesMem (P.decodeName (checkCode o.val x)) p) :
    ∃ Y ∈ M, Y ⊆ x ∧ τ.ForcesMem (P.decodeName (checkCode o.val Y)) p ∧
      ∀ g ∈ M, ¬IsInjFunc κ Y g := by
  obtain ⟨Y, hYM, hYx, hY, A, hAM, hAC, hA, f, hfM, hf, -⟩ :=
    exists_mem_subset_forcesMem_isAntichain_isInjFunc hM hC hτ hxM h
  refine ⟨Y, hYM, hYx, hY, fun g hgM hg ↦ ?_⟩
  obtain ⟨k, hkM, hk⟩ := hM.exists_mem_isInjFunc_of_isInjFunc hgM hfM hg hf
  exact isChainCondition_iff.1 hκ A hAM hAC hA k hkM hk

end TauCeti.Forcing.CodedPreorder
