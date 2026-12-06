/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TrivialIntersection
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Induction from a trivial-intersection subgroup

Let `H` be a trivial-intersection subgroup of a finite group `G`: one meeting each of its distinct
conjugates trivially (`TauCeti.IsTISubgroup`).  A class function on `H` that vanishes at the
identity then induces to `G` *without changing its values on `H`*, and therefore without changing
its norm, as long as the relevant group order is invertible in the coefficient field `k`.  This
allows cancellation in the group-sum identity and normalization of the character pairing.
Concretely, if `f` is a class function on `H` with `f 1 = 0` then

`Res_H (Ind_H^G f) = f`  when `(|H| : k)` is a unit,  hence  `⟨Ind f, Ind f⟩_G = ⟨f, f⟩_H`  when
`(|G| : k)` is (which gives the former, by `TauCeti.isUnit_natCard_subgroup`).  All the statements
below carry that hypothesis.

The first statement is `Subgroup.comap_subtype_indClassFunction_eq_self` and the second is
`TauCeti.characterPairing_ind_ind`.  This is the isometry that the exceptional-character route to
Frobenius's theorem runs on: it is what makes a difference `χᵢ - χⱼ` of two *distinct* ordinary
irreducible characters of `H` *of the same degree*, which then vanishes at `1` and has norm `2`,
induce to a norm-`2` virtual character of `G`, so that it is `±` a difference of two irreducible
characters of `G`.  (Both qualifications are needed: `(χᵢ - χⱼ) 1 = χᵢ 1 - χⱼ 1` is the difference
of the two degrees, and the norm is `2` by orthonormality only for distinct ordinary characters.)

The hypothesis is not the tautology that `f` vanishes off `H`, which holds for every class function
on `H` and gives no such conclusion.  What is used is the trivial-intersection condition: for
`y ∉ H`, an element of `H` conjugated by `y` back into `H` must be the identity, where `f` vanishes.
So exactly the terms of the group sum coming from outside `H` drop out, and the remaining `|H|`
terms all equal `f x`.

## Main statements

* `Subgroup.indClassFun_apply_coe`: the induced class function agrees with `f` on `H`.
* `Subgroup.comap_subtype_indClassFunction_eq_self`: restriction undoes induction, `Res ∘ Ind = id`.
* `TauCeti.characterPairing_ind_ind`: induction preserves the character pairing.
* `TauCeti.characterPairing_ind_ind_of_isTISet` and `TauCeti.isometry_ind_of_isTISet`: the same,
  for a class function supported on a trivial-intersection set of a proper trivial-intersection
  subgroup, which is the form Frobenius's theorem uses (applied there to a Frobenius complement).
* `Subgroup.indClassFun_apply_coe_of_isTISet`: a class function supported on a
  trivial-intersection set `S` of `H` induces to a function agreeing with it on `S`, for any
  subgroup `H`.

## Implementation notes

Only `f₂ 1 = 0` is needed for `TauCeti.characterPairing_ind_ind`, not the same hypothesis on `f₁`:
the proof is Frobenius reciprocity `⟨Ind f₁, Ind f₂⟩ = ⟨f₁, Res (Ind f₂)⟩` followed by
`Res (Ind f₂) = f₂`, and only the second factor is restricted.  Since
`TauCeti.ClassFunction.characterPairing_symm` says the pairing is symmetric, the hypothesis may be
put on either argument.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 7, Lemma 7.2 and Theorem 7.5.
-/

public section

namespace TauCeti

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] {H : Subgroup G} {S : Set G}

/-- **A class function vanishing at the identity of a trivial-intersection subgroup induces to a
function agreeing with it on the subgroup.**

In the group-sum form `|H| · (Ind f)(x) = ∑_{y ∈ G} f (y⁻¹ x y)` (terms with `y⁻¹ x y ∉ H` read as
`0`), a term with `y ∉ H` contributes nothing: if `y⁻¹ x y ∈ H` then the trivial-intersection
condition forces `x = 1`, and `f` vanishes there.  The `|H|` terms with `y ∈ H` each equal `f x`,
because `f` is a class function. -/
theorem _root_.Subgroup.indClassFun_apply_coe (H : Subgroup G) [Finite G]
    (hH : IsTISubgroup H) (hk : IsUnit (Nat.card H : k))
    {f : H → k} (hf : f ∈ ClassFunction k H) (hf1 : f 1 = 0) (x : H) :
    Subgroup.indClassFun H f (x : G) = f x := by
  classical
  let := Fintype.ofFinite G
  -- A representative outside `H` contributes nothing.
  have hout : ∀ y : G, y ∉ H → Function.indTerm f (x : G) y = 0 := by
    intro y hy
    rw [Function.indTerm_apply]
    by_cases h : y⁻¹ * (x : G) * y ∈ H
    · rw [dite_eq_left h]
      have hx1 : (x : G) = 1 := hH.eq_one (g := y⁻¹) (by simpa using hy) x.property
          (by simpa using h)
      have hone : (⟨y⁻¹ * (x : G) * y, h⟩ : H) = 1 := by
        ext
        simp [hx1]
      rw [hone, hf1]
    · rw [dite_eq_right h]
  -- A representative inside `H` contributes `f x`, since `f` is a class function.
  have hin : ∀ y : H, Function.indTerm f (x : G) (y : G) = f x := by
    intro y
    have hmem : (y : G)⁻¹ * (x : G) * (y : G) ∈ H :=
      H.mul_mem (H.mul_mem (H.inv_mem y.property) x.property) y.property
    have hcoe : (⟨(y : G)⁻¹ * (x : G) * (y : G), hmem⟩ : H) = y⁻¹ * x * y⁻¹⁻¹ := by
      ext
      simp
    rw [Function.indTerm_apply, dite_eq_left hmem, hcoe]
    exact ClassFunction.mem_iff.mp hf x y⁻¹
  refine mul_left_cancel₀ hk.ne_zero ?_
  rw [← nsmul_eq_mul, Subgroup.natCard_nsmul_indClassFun H (ClassFunction.mem_iff.mp hf)]
  simp only [← Function.indTerm_apply]
  calc ∑ y : G, Function.indTerm f (x : G) y
      = ∑ y ∈ Finset.univ.filter fun y : G => y ∈ H, Function.indTerm f (x : G) y :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy =>
          hout y (by simpa using hy)).symm
    _ = ∑ y : H, Function.indTerm f (x : G) (y : G) := Finset.sum_subtype _ (by simp) _
    _ = ∑ _y : H, f x := Finset.sum_congr rfl fun y _ => hin y
    _ = (Nat.card H : k) * f x := by simp [Nat.card_eq_fintype_card]

/-- **Restriction undoes induction, for a class function on a trivial-intersection subgroup that
vanishes at the identity.**  This is the bundled form of `Subgroup.indClassFun_apply_coe`. -/
theorem _root_.Subgroup.comap_subtype_indClassFunction_eq_self (H : Subgroup G) [Finite G]
    (hH : IsTISubgroup H)
    (hk : IsUnit (Nat.card H : k)) (f : ClassFunction k H) (hf1 : f.val 1 = 0) :
    ClassFunction.comap H.subtype (Subgroup.indClassFunction H f) = f := by
  refine Subtype.ext (funext fun x => ?_)
  simp only [ClassFunction.comap_apply, Subgroup.indClassFunction_apply, Subgroup.coe_subtype]
  exact H.indClassFun_apply_coe hH hk f.property hf1 x

open scoped Classical in
/-- **Induction from a trivial-intersection subgroup preserves the character pairing**, provided
the second argument vanishes at the identity.  This is the isometry the exceptional-character
argument for Frobenius's theorem rests on; taking `f₁ = f₂` gives the preservation of the norm. -/
theorem characterPairing_ind_ind [Fintype G] (hG : IsUnit (Nat.card G : k))
    (hH : IsTISubgroup H) (f₁ f₂ : ClassFunction k H) (hf₂ : f₂.val 1 = 0) :
    ClassFunction.characterPairing (Subgroup.indClassFunction H f₁) (Subgroup.indClassFunction H
      f₂) =
      ClassFunction.characterPairing f₁ f₂ := by
  rw [characterPairing_ind hG,
    H.comap_subtype_indClassFunction_eq_self hH (isUnit_natCard_subgroup H hG) f₂ hf₂]

open scoped Classical in
/-- **A class function supported on a trivial-intersection set of a proper trivial-intersection
subgroup induces isometrically.**  The support condition supplies the vanishing at the identity
that `TauCeti.characterPairing_ind_ind` asks for, because a trivial-intersection set for a proper
subgroup does not contain the identity.  Nontriviality of `H` plays no part, so this asks only for
the two halves of `TauCeti.IsFrobeniusComplement` that the argument uses; for a Frobenius
complement `hH`, pass `hH.isTISubgroup` and `hH.ne_top`. -/
theorem characterPairing_ind_ind_of_isTISet [Fintype G] (hG : IsUnit (Nat.card G : k))
    (hH : IsTISubgroup H) (hne_top : H ≠ ⊤) (hS : IsTISet S H) (f₁ f₂ : ClassFunction k H)
    (hf₂ : ∀ y : H, (y : G) ∉ S → f₂.val y = 0) :
    ClassFunction.characterPairing (Subgroup.indClassFunction H f₁) (Subgroup.indClassFunction H
      f₂) =
      ClassFunction.characterPairing f₁ f₂ :=
  characterPairing_ind_ind hG hH f₁ f₂ (hf₂ 1 (by simpa using hS.one_notMem hne_top))

open scoped Classical in
/-- **Induction from a trivial-intersection set preserves the norm**, the special case of
`TauCeti.characterPairing_ind_ind_of_isTISet` at equal arguments.  A difference of two distinct
ordinary irreducible characters of `H` of the same degree is supported off the identity and has
norm `2`, so it induces to a norm-`2` virtual character of `G`; that is the step the
exceptional-character correspondence begins with.

Preserving the pairing at equal arguments is preservation of the norm, which is what "isometry"
refers to. -/
theorem isometry_ind_of_isTISet [Fintype G] (hG : IsUnit (Nat.card G : k))
    (hH : IsTISubgroup H) (hne_top : H ≠ ⊤) (hS : IsTISet S H) (f : ClassFunction k H)
    (hf : ∀ y : H, (y : G) ∉ S → f.val y = 0) :
    ClassFunction.characterPairing (Subgroup.indClassFunction H f) (Subgroup.indClassFunction H f) =
      ClassFunction.characterPairing f f :=
  characterPairing_ind_ind_of_isTISet hG hH hne_top hS f f hf

/-- **Induction from the subgroup of a trivial-intersection set extends functions supported on the
set.**  If `f` is a class function on `H` vanishing off the trivial-intersection set `S`, then
`Ind_H^G f` agrees with `f` on `S`: a coset representative `t` with `t⁻¹ x t ∈ S` for some `x ∈ S`
lies in `H`, so only the coset `H` itself contributes to the coset formula, with the value
`f x`.  Unlike `Subgroup.indClassFun_apply_coe`, this asks nothing of `H` and nothing of the
coefficients beyond a semiring structure. -/
theorem _root_.Subgroup.indClassFun_apply_coe_of_isTISet {R : Type*} [Semiring R]
    (H : Subgroup G) [H.FiniteIndex] (hS : IsTISet S H) {f : H → R} (hf : f ∈ ClassFunction R H)
    (hfS : ∀ y : H, (y : G) ∉ S → f y = 0) {x : H} (hx : (x : G) ∈ S) :
    Subgroup.indClassFun H f x = f x := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  rw [Subgroup.indClassFun_apply, Fintype.sum_eq_single (QuotientGroup.mk 1 : G ⧸ H)]
  · -- The representative of the coset `H` lies in `H`.
    have hq : (QuotientGroup.mk 1 : G ⧸ H).out ∈ H := by simp
    set q : H := ⟨_, hq⟩
    have hmem : (q : G)⁻¹ * x * q ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hq) x.property) hq
    rw [dite_eq_left hmem]
    have hconj : (⟨(q : G)⁻¹ * x * q, hmem⟩ : H) = q⁻¹ * x * q⁻¹⁻¹ := Subtype.ext (by simp)
    rw [hconj, ClassFunction.mem_iff.mp hf]
  · -- Any other representative conjugates `x` out of `S`, where `f` vanishes.
    intro t ht
    split_ifs with h
    · refine hfS _ fun hxS => ht ?_
      have htH : t.out⁻¹ ∈ H :=
        not_not.1 fun htH => hS.disjoint_conj _ htH x hx (by simpa using hxS)
      rw [← QuotientGroup.out_eq' t, QuotientGroup.eq]
      simpa using htH
    · rfl

end TauCeti
