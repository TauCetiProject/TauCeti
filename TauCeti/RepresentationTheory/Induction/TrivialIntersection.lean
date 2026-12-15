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

Let `H` be a subgroup of finite index in a group `G` that is a trivial-intersection subgroup: one
meeting each of its distinct conjugates trivially (`TauCeti.IsTISubgroup`).  A class function on
`H` that vanishes at the identity then induces to `G` *without changing its values on `H`*, over
any semiring of coefficients, and therefore, for finite `G`, without changing its norm wherever
the character pairing is normalized, that is, when the group order is invertible in the
coefficient field `k`.  Concretely, if `f` is a class function on `H` with `f 1 = 0` then

`Res_H (Ind_H^G f) = f`,  hence  `⟨Ind f, Ind f⟩_G = ⟨f, f⟩_H`  when `(|G| : k)` is a unit.

The first statement is `Subgroup.comap_subtype_indClassFunction_eq_self` and the second is
`TauCeti.characterPairing_ind_ind`.  This is the isometry that the exceptional-character route to
Frobenius's theorem runs on: it is what makes a difference `χᵢ - χⱼ` of two *distinct* ordinary
irreducible characters of `H` *of the same degree*, which then vanishes at `1` and has norm `2`,
induce to a norm-`2` virtual character of `G`, so that it is `±` a difference of two irreducible
characters of `G`.  (Both qualifications are needed: `(χᵢ - χⱼ) 1 = χᵢ 1 - χⱼ 1` is the difference
of the two degrees, and the norm is `2` by orthonormality only for distinct ordinary characters.)

The hypothesis is not the tautology that `f` vanishes off `H`, which holds for every class function
on `H` and gives no such conclusion.  What is used is the trivial-intersection condition: for
`t ∉ H`, an element of `H` conjugated by `t` back into `H` must be the identity, where `f` vanishes.
So in the coset formula for `(Ind f) x` with `x ≠ 1` a coset representative `t ∉ H` conjugates `x`
to a point where `f` vanishes, and only the coset `H` itself contributes, with the value `f x`;
at `x = 1` every summand is `f 1 = 0`.

This agreement holds more generally for a trivial-intersection set `S` of any finite-index subgroup
`H` (`TauCeti.IsTISet`): a class function on `H` vanishing off `S` induces to a function agreeing
with it on `S`.  The trivial-intersection subgroup case is `S = H \ {1}`.

## Main statements

* `Subgroup.indClassFun_apply_coe`: the induced class function agrees with `f` on `H`.
* `Subgroup.comap_subtype_indClassFunction_eq_self`: restriction undoes induction, `Res ∘ Ind = id`.
* `TauCeti.characterPairing_ind_ind`: induction preserves the character pairing.
* `TauCeti.characterPairing_ind_ind_of_isTISet` and `TauCeti.isometry_ind_of_isTISet`: the same,
  for a class function supported on a trivial-intersection set of a proper trivial-intersection
  subgroup, which is the form Frobenius's theorem uses (applied there to a Frobenius complement).
* `Subgroup.indClassFun_apply_coe_of_isTISet`: a class function supported on a
  trivial-intersection set `S` of `H` induces to a function agreeing with it on `S`, for any
  finite-index subgroup `H`.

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

/-- **Induction from the subgroup of a trivial-intersection set extends functions supported on the
set.**  If `f` is a class function on `H` vanishing off the trivial-intersection set `S`, then
`Ind_H^G f` agrees with `f` on `S`: a coset representative `t` with `t⁻¹ x t ∈ S` for some `x ∈ S`
lies in `H`, so only the coset `H` itself contributes to the coset formula, with the value
`f x`.  This asks nothing of the finite-index subgroup `H` beyond the trivial-intersection
condition, and nothing of the coefficients beyond a semiring structure. -/
theorem _root_.Subgroup.indClassFun_apply_coe_of_isTISet {R : Type*} [Semiring R]
    (H : Subgroup G) [H.FiniteIndex] (hS : IsTISet S H) {f : H → R} (hf : f ∈ ClassFunction R H)
    (hfS : ∀ y : H, (y : G) ∉ S → f y = 0) {x : H} (hx : (x : G) ∈ S) :
    Subgroup.indClassFun H f x = f x := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  rw [H.indClassFun_eq_sum_of_smul_eq_self_mem f x Finset.univ fun _ _ => Finset.mem_univ _,
    Fintype.sum_eq_single (QuotientGroup.mk 1 : G ⧸ H)]
  · -- The coset `H` contributes the summand of the representative `1`, which is `f x`.
    rw [Function.indTerm_eq_of_mk_eq f hf x _ 1 (QuotientGroup.out_eq' _), Function.indTerm_one,
      dite_eq_left x.property]
  · -- Any other representative conjugates `x` out of `S`, where `f` vanishes.
    intro t ht
    rw [Function.indTerm_apply]
    split_ifs with h
    · refine hfS _ fun hxS => ht ?_
      have htH : t.out⁻¹ ∈ H :=
        not_not.1 fun htH => hS.disjoint_conj _ htH x hx (by simpa using hxS)
      rw [← QuotientGroup.out_eq' t, QuotientGroup.eq]
      simpa using htH
    · rfl

/-- **A class function vanishing at the identity of a trivial-intersection subgroup induces to a
function agreeing with it on the subgroup.**

Away from the identity this is `Subgroup.indClassFun_apply_coe_of_isTISet` for the
trivial-intersection set `H \ {1}` (`TauCeti.IsTISubgroup.isTISet_diff_one`), off which `f`
vanishes.  At the identity every summand of the coset formula is `f 1 = 0`. -/
theorem _root_.Subgroup.indClassFun_apply_coe {R : Type*} [Semiring R] (H : Subgroup G)
    [H.FiniteIndex] (hH : IsTISubgroup H) {f : H → R} (hf : f ∈ ClassFunction R H)
    (hf1 : f 1 = 0) (x : H) :
    Subgroup.indClassFun H f (x : G) = f x := by
  have hfS : ∀ y : H, (y : G) ∉ (H : Set G) \ {1} → f y = 0 := fun y hy => by
    obtain rfl : y = 1 := Subtype.ext (by simpa using hy)
    exact hf1
  obtain rfl | hx := eq_or_ne x 1
  · rw [hf1]
    exact H.indClassFun_apply_eq_zero_of_forall_conj_notMem hfS (by simp)
  · exact H.indClassFun_apply_coe_of_isTISet hH.isTISet_diff_one hf hfS (by simpa using hx)

/-- **Restriction undoes induction, for a class function on a trivial-intersection subgroup that
vanishes at the identity.**  This is the bundled form of `Subgroup.indClassFun_apply_coe`. -/
theorem _root_.Subgroup.comap_subtype_indClassFunction_eq_self {R : Type*} [Semiring R]
    (H : Subgroup G) [H.FiniteIndex] (hH : IsTISubgroup H) (f : ClassFunction R H)
    (hf1 : f.val 1 = 0) :
    ClassFunction.comap H.subtype (Subgroup.indClassFunction H f) = f := by
  refine Subtype.ext (funext fun x => ?_)
  simp only [ClassFunction.comap_apply, Subgroup.indClassFunction_apply, Subgroup.coe_subtype]
  exact H.indClassFun_apply_coe hH f.property hf1 x

open scoped Classical in
/-- **Induction from a trivial-intersection subgroup preserves the character pairing**, provided
the second argument vanishes at the identity.  This is the isometry the exceptional-character
argument for Frobenius's theorem rests on; taking `f₁ = f₂` gives the preservation of the norm. -/
theorem characterPairing_ind_ind [Fintype G] (hG : IsUnit (Nat.card G : k))
    (hH : IsTISubgroup H) (f₁ f₂ : ClassFunction k H) (hf₂ : f₂.val 1 = 0) :
    ClassFunction.characterPairing (Subgroup.indClassFunction H f₁) (Subgroup.indClassFunction H
      f₂) =
      ClassFunction.characterPairing f₁ f₂ := by
  rw [characterPairing_ind hG, H.comap_subtype_indClassFunction_eq_self hH f₂ hf₂]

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

end TauCeti
