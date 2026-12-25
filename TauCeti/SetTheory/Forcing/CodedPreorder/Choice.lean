/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Choice
public import TauCeti.SetTheory.Forcing.CodedPreorder.Axioms
public import TauCeti.SetTheory.Forcing.CodedPreorder.Separation

/-!
# Choice in the generic extension

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a filter
of conditions generic over `M`. This file proves that when `M` satisfies the Axiom of Choice, so
does the extension `M[G]`, the valuations at `G` of the ground names
(`TauCeti.Forcing.CodedPreorder.realize_choice_extension`).

The argument transports a well-ordering of names from the ground to the extension. Let `τ` be a
ground name coded by `x ∈ M`. By the well-ordering theorem in `M`
(`ZFSet.IsTransitive.exists_mem_isInjFunc_toZFSet`), an injection `g ∈ M` sends the first entries
`π` of the pairs `⟨π, p⟩ ∈ x` to ordinals below some ordinal `o` of `M`. For a condition `q ∈ G`,
the pairs `⟨op(π, α), p⟩`, for `⟨π, p⟩ ∈ x` and `⟨π, α⟩ ∈ g`, where `op(π, α)` is the ordered pair
name of `π` and of the check name of `α`, both built from `q` (`TauCeti.Forcing.pairCode`,
`TauCeti.Forcing.checkCode`), code a ground name. Its valuation at `G` consists of the pairs
`⟨π[G], g(π)⟩` for the pairs `⟨π, r⟩ ∈ x` with `r ∈ G`
(`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_mem_mk_val_iff_exists_eq_pair`). It
is a relation between `τ[G]` and `o` relating each element of `τ[G]` to some ordinal, the index of
one of its names, and each ordinal to at most one element, since `g` is injective
(`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_subset_prod_toZFSet`). This holds at every
set `G` of conditions.

The extension is the set of the valuations of the name codes in `M`, so it satisfies the same
sentences as that set (`ZFSet.realize_sentence_substructure_iff`). For a filter generic over `M`
it satisfies Separation (`TauCeti.Forcing.CodedPreorder.realize_separation_extension`), so the
relation contains an injection of `τ[G]` into `o` that belongs to the extension
(`ZFSet.IsTransitive.exists_mem_subset_isInjFunc`). A transitive set satisfying Separation and
Union in which every element injects in this way into an ordinal satisfies Choice
(`ZFSet.IsTransitive.realize_choice_of_forall_exists_mem_isInjFunc`).

## Main declarations

* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_mem_mk_val_iff_exists_eq_pair`:
  the pairs `⟨π[G], a⟩` for the pairs `⟨π, r⟩` of a name code with `r ∈ G` and `⟨π, a⟩` in a
  relation of `M` form the valuation of a ground name.
* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_subset_prod_toZFSet`: the valuation of a
  ground name is indexed by an ordinal of `M` through the valuation of another ground name.
* `TauCeti.Forcing.CodedPreorder.realize_choice_extension`: the generic extension of a transitive
  model of ZFC satisfies Choice.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §4 (Choice in `M[G]`: a well-ordering in `M` of the domain of a name gives a name
  for a function from an ordinal onto a superset of its valuation, built from the names `op(σ, τ)`
  of ordered pairs and the check names of ordinals).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the proof of
  the Generic Model Theorem (Theorem 14.5), that the generic extension of a model of ZFC satisfies
  the Axiom of Choice.
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open ZFSet FirstOrder Language Order

variable {M : ZFSet.{u}} {P : CodedPreorder M}

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- Over a transitive model `M` of ZF, for elements `o`, `x` and `g` of `M`, the pairs
`⟨op(π, α), p⟩` for `⟨π, p⟩ ∈ x` and `⟨π, α⟩ ∈ g`, where `op(π, α)` is the ordered pair code of
`π` and the check code of `α`, both relative to `o`, form an element of `M`. -/
private theorem exists_mem_forall_mem_iff_eq_pair_pairCode {o x g : ZFSet.{u}} (ho : o ∈ M)
    (hxM : x ∈ M) (hgM : g ∈ M) : ∃ y ∈ M, ∀ w, w ∈ y ↔
      ∃ π p a, pair π p ∈ x ∧ pair π a ∈ g ∧ w = pair (pairCode o π (checkCode o a)) p := by
  have hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)), M ⊨ set.separation φ :=
    fun _ φ ↦ set.realize_separation_of_model_zf φ
  have hP : M ⊨ set.pairing := Theory.realize_sentence_of_mem Theory.zf (by simp)
  -- A bound in `M`: the codes `op(π, α)` are subsets in `M` of the pairs `⟨s, o⟩` for subsets
  -- `s ∈ M` of the pairs `⟨c, o⟩` with `c ∈ Y = ⋃₀ ⋃₀ x ∪ C`, where `C` is the set of the check
  -- codes of the elements of `⋃₀ ⋃₀ g`.
  set C := range fun a : ⋃₀ ⋃₀ g ↦ checkCode o a
  have hgM' : ⋃₀ ⋃₀ g ∈ M := hM.sUnion_mem (hM.sUnion_mem hgM)
  have hCM : C ∈ M := hM.range_mem_of_definable (definable_eq_checkCode hM ho) hgM'
    fun a ha ↦ checkCode_mem hM ho (hM.mem_trans ha hgM')
  have hupair {Y a b : ZFSet.{u}} (ha : a ∈ Y) (hb : b ∈ Y) (haM : a ∈ M) (hbM : b ∈ M) :
      upairCode o a b ∈ M ∩ powerset (prod Y {o}) := by
    refine mem_inter.2 ⟨upairCode_mem hM hsep hP ho haM hbM, mem_powerset.2 fun z hz ↦ ?_⟩
    rcases mem_upairCode.1 hz with rfl | rfl <;> simp [*]
  have hxM' : ⋃₀ ⋃₀ x ∈ M := hM.sUnion_mem (hM.sUnion_mem hxM)
  set B := prod (M ∩ powerset (prod (M ∩ powerset (prod (⋃₀ ⋃₀ x ∪ C) {o})) {o})) (⋃₀ ⋃₀ x)
  have hBM : B ∈ M := hM.prod_mem (hM.inter_powerset_mem (hM.prod_mem (hM.inter_powerset_mem
    (hM.prod_mem (hM.union_mem hxM' hCM) (hM.singleton_mem ho))) (hM.singleton_mem ho))) hxM'
  -- The pairs are separated from `B` by a predicate definable over `M`.
  have hchk {β : Type} (i j : β) : (Set.univ : Set M).Definable Language.set
      {v : β → M | (v j : ZFSet.{u}) = checkCode o (v i)} := by
    simpa using (definable_eq_checkCode hM ho).preimage_comp ![i, j]
  refine ⟨B.sep fun w ↦ ∃ π p a c d : M, pair (π : ZFSet.{u}) p ∈ x ∧
      pair (π : ZFSet.{u}) a ∈ g ∧ (c : ZFSet.{u}) = checkCode o a ∧
      (d : ZFSet.{u}) = pairCode o π c ∧ w = pair d p,
    hM.sep_mem_of_definable (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
        (hM.definable_pair_mem_const hxM _ _).inter <|
          (hM.definable_pair_mem_const hgM _ _).inter <| (hchk _ _).inter <|
            (definable_eq_pairCode hM ho _ _ _).inter <| hM.definable_eq_pair _ _ _ _) hBM,
    fun w ↦ mem_sep.trans ⟨fun ⟨_, π, p, a, c, d, h, h', hc, hd, hw⟩ ↦
      ⟨π, p, a, h, h', by rw [hw, hd, hc]⟩, ?_⟩⟩
  rintro ⟨π, p, a, h, h', rfl⟩
  have hπp := hM.mem_trans h hxM
  have hπM := hM.mem_of_pair_mem_left hπp
  have haM := hM.mem_of_pair_mem_right (hM.mem_trans h' hgM)
  have hcM := checkCode_mem hM ho haM
  have hπY : π ∈ ⋃₀ ⋃₀ x ∪ C := mem_union.2 (.inl (mem_sUnion_sUnion_of_pair_mem_left h))
  have hcY : checkCode o a ∈ ⋃₀ ⋃₀ x ∪ C :=
    mem_union.2 (.inr (mem_range.2 ⟨⟨a, mem_sUnion_sUnion_of_pair_mem_right h'⟩, rfl⟩))
  refine ⟨pair_mem_prod.2 ⟨?_, mem_sUnion_sUnion_of_pair_mem_right h⟩, ⟨_, hπM⟩,
    ⟨_, hM.mem_of_pair_mem_right hπp⟩, ⟨_, haM⟩, ⟨_, hcM⟩,
    ⟨_, pairCode_mem hM hsep hP ho hπM hcM⟩, h, h', rfl, rfl, rfl⟩
  rw [pairCode_def]
  exact hupair (hupair hπY hπY hπM hπM) (hupair hπY hcY hπM hcM)
    (upairCode_mem hM hsep hP ho hπM hπM) (upairCode_mem hM hsep hP ho hπM hcM)

/-- **The name of a relation from a valuation.** Let `M` be a transitive model of ZF, `x ∈ M` a
name code, `g ∈ M` a set and `G` a set of conditions. The pairs `⟨π[G], a⟩`, for `⟨π, r⟩ ∈ x`
with `r ∈ G` and `⟨π, a⟩ ∈ g`, form the valuation at `G` of a ground name. For nonempty `G` it is
the name coded by the pairs `⟨op(π, a), p⟩` for `⟨π, p⟩ ∈ x` and `⟨π, a⟩ ∈ g`, where `op(π, a)` is
the ordered pair name of `π` and of the check name of `a`, built from a condition in `G`. -/
theorem exists_mem_groundNames_forall_mem_mk_val_iff_exists_eq_pair {x g : ZFSet.{u}}
    (hxM : x ∈ M) (hx : P.IsNameCode x) (hgM : g ∈ M) (G : Set P.Cond) :
    ∃ ρ ∈ P.groundNames, ∀ z, z ∈ ZFSet.mk (ρ.val G) ↔ ∃ π a, ∃ r ∈ G,
      pair π r.val ∈ x ∧ pair π a ∈ g ∧ z = pair (ZFSet.mk ((P.decodeName π).val G)) a := by
  -- At the empty set of conditions every valuation is empty.
  rcases G.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨_, decodeName_mem_groundNames hxM hx, fun z ↦ by simp [mem_mk_val_decodeName_iff]⟩
  obtain ⟨y, hyM, hmemy⟩ := exists_mem_forall_mem_iff_eq_pair_pairCode hM (q.val_mem hM) hxM hgM
  refine ⟨P.decodeName y, decodeName_mem_groundNames hyM (isNameCode_iff.2 fun w hw ↦ ?_),
    fun z ↦ ?_⟩
  · obtain ⟨π, p, a, h, -, rfl⟩ := (hmemy w).1 hw
    exact ⟨_, p, (hx.of_pair_mem h).2, rfl,
      isNameCode_pairCode q.mem_carrier (hx.of_pair_mem h).1 (isNameCode_checkCode q.mem_carrier a)⟩
  rw [mem_mk_val_decodeName_iff]
  constructor
  · rintro ⟨σ, r, hr, hσ, rfl⟩
    obtain ⟨π, p, a, h, h', he⟩ := (hmemy _).1 hσ
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    exact ⟨π, a, r, hr, h, h', by simp [hq]⟩
  · rintro ⟨π, a, r, hr, h, h', rfl⟩
    exact ⟨_, r, hr, (hmemy _).2 ⟨π, r.val, a, h, h', rfl⟩, by simp [hq]⟩

/-- **Indexing the extension by ordinals.** Let `M` be a transitive model of ZF satisfying Choice,
`τ` a ground name and `G` a set of conditions. Then there are an ordinal `o` of `M` and a
ground name `ρ` whose valuation at `G` is a relation between the valuation of `τ` and `o` relating
each element of the valuation of `τ` to some ordinal, and each ordinal to at most one element. -/
theorem exists_mem_groundNames_subset_prod_toZFSet (hC : M ⊨ set.choice)
    {τ : PName.{u + 1, u} P.Cond} (hτ : τ ∈ P.groundNames) (G : Set P.Cond) :
    ∃ o < rank M, ∃ ρ ∈ P.groundNames,
      ZFSet.mk (ρ.val G) ⊆ prod (ZFSet.mk (τ.val G)) o.toZFSet ∧
      (∀ a ∈ ZFSet.mk (τ.val G), ∃ b, pair a b ∈ ZFSet.mk (ρ.val G)) ∧
      ∀ a a' b, pair a b ∈ ZFSet.mk (ρ.val G) → pair a' b ∈ ZFSet.mk (ρ.val G) → a = a' := by
  obtain ⟨x, hxM, hx, rfl⟩ := mem_groundNames_iff.1 hτ
  -- `M` well-orders the first entries `π` of the pairs `⟨π, p⟩ ∈ x`, which lie in `⋃₀ ⋃₀ x`, by
  -- an injection `g` into `o`; the relation pairs `π[G]` with `g(π)`.
  obtain ⟨o, ho, g, hgM, hg⟩ :=
    hM.exists_mem_isInjFunc_toZFSet hC (hM.sUnion_mem (hM.sUnion_mem hxM))
  obtain ⟨ρ, hρ, hval⟩ :=
    exists_mem_groundNames_forall_mem_mk_val_iff_exists_eq_pair hM hxM hx hgM G
  refine ⟨o, ho, ρ, hρ, fun z hz ↦ ?_, fun a ha ↦ ?_, fun a a' b h h' ↦ ?_⟩
  · obtain ⟨π, a, r, hr, h, h', rfl⟩ := (hval z).1 hz
    exact pair_mem_prod.2 ⟨mem_mk_val_decodeName_iff.2 ⟨π, r, hr, h, rfl⟩,
      (pair_mem_prod.1 (hg.isFunc.1 h')).2⟩
  · obtain ⟨π, r, hr, h, rfl⟩ := mem_mk_val_decodeName_iff.1 ha
    obtain ⟨b, -, hb⟩ := hg.isFunc.exists_mem (mem_sUnion_sUnion_of_pair_mem_left h)
    exact ⟨b, (hval _).2 ⟨π, b, r, hr, h, hb, rfl⟩⟩
  · -- Two elements related to the same ordinal have names with the same image under `g`.
    obtain ⟨π, b₁, -, -, -, h₁, he₁⟩ := (hval _).1 h
    obtain ⟨π', b₂, -, -, -, h₂, he₂⟩ := (hval _).1 h'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he₁
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he₂
    rw [hg.eq_of_pair_mem h₁ h₂]

/-- **Choice in the generic extension.** Let `M` be a transitive model of ZF satisfying the Axiom of
Choice, `P` a preorder coded in `M`, and `G` a filter generic over `M`. The extension `M[G]`, the
valuations at `G` of the ground names, satisfies the Axiom of Choice. -/
theorem realize_choice_extension (hC : M ⊨ set.choice) {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) : PName.extension P.groundNames G ⊨ set.choice := by
  -- The extension consists of the elements of the set `E` of valuations of the name codes in `M`.
  set E := range fun c : M.sep P.IsNameCode ↦ ZFSet.mk ((P.decodeName c).val G)
  have hE (z : ZFSet.{u}) : z ∈ PName.extension P.groundNames (G : Set P.Cond) ↔ z ∈ E := by
    simp only [PName.mem_extension_iff, mem_groundNames_iff, E, mem_range, Subtype.exists, mem_sep]
    exact ⟨fun ⟨_, ⟨c, hcM, hc, rfl⟩, h⟩ ↦ ⟨c, ⟨hcM, hc⟩, h⟩,
      fun ⟨c, ⟨hcM, hc⟩, h⟩ ↦ ⟨_, ⟨c, hcM, hc, rfl⟩, h⟩⟩
  have hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)), E ⊨ set.separation φ :=
    fun _ φ ↦ (realize_sentence_substructure_iff hE _).1 (realize_separation_extension hM hG φ)
  have hU : E ⊨ set.union := (realize_sentence_substructure_iff hE _).1
    (realize_union_extension hM (fun _ φ ↦ set.realize_separation_of_model_zf φ)
      (Theory.realize_sentence_of_mem Theory.zf (by simp)) _)
  have hEt : E.IsTransitive := fun z hz w hw ↦ (hE w).1
    ((subnameClosed_groundNames hM).mem_extension_of_mem ((hE z).2 hz) hw)
  refine (realize_sentence_substructure_iff hE _).2
    (hEt.realize_choice_of_forall_exists_mem_isInjFunc hsep hU fun X hX ↦ ?_)
  -- Each element of `E` injects into an ordinal through the relation given by a ground name.
  obtain ⟨τ, hτ, rfl⟩ := PName.mem_extension_iff.1 ((hE X).2 hX)
  obtain ⟨o, -, ρ, hρ, hsub, htot, hinj⟩ :=
    exists_mem_groundNames_subset_prod_toZFSet hM hC hτ G
  obtain ⟨f, hfE, -, hf⟩ := hEt.exists_mem_subset_isInjFunc hsep
    ((hE _).1 (PName.mem_extension_iff.2 ⟨ρ, hρ, rfl⟩)) hsub htot hinj
  exact ⟨o, f, hfE, hf⟩

end Ground

end TauCeti.Forcing.CodedPreorder
