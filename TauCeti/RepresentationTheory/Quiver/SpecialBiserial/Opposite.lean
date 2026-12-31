/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Opposite
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Basic

/-!
# Opposite special biserial presentations and binomial pairs

Reversing every arrow of a special biserial presentation `(Q, I)` yields a special biserial
presentation `(Qᵒᵖ, oppositeIdeal I)` whose bound quiver algebra is `(kQ ⧸ I)ᵐᵒᵖ`.

Under admissibility and unique surviving predecessors, the two paths of a binomial pair have
distinct terminal arrows: if they shared their last arrow, unique predecessors would make one
a proper suffix of the other, and nilpotence of positive-length paths would force the shorter
path into `I`. Reversing both paths therefore yields a binomial pair in the opposite
presentation.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver MulOpposite TauCeti.Quiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

/-- Reversing arrows swaps incoming and outgoing branch bounds. -/
theorem HasTwoBranches.opposite (h : HasTwoBranches Q) : HasTwoBranches Qᵒᵖ where
  outgoing i := by
    let e : (Σ j : Qᵒᵖ, i ⟶ j) ≃ (Σ j : Q, j ⟶ i.unop) :=
      { toFun := fun ⟨j, a⟩ ↦ ⟨j.unop, a.unop⟩
        invFun := fun ⟨j, a⟩ ↦ ⟨Opposite.op j, a.op⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [ENat.card_congr e]
    exact h.incoming i.unop
  incoming i := by
    let e : (Σ j : Qᵒᵖ, j ⟶ i) ≃ (Σ j : Q, i.unop ⟶ j) :=
      { toFun := fun ⟨j, a⟩ ↦ ⟨j.unop, a.unop⟩
        invFun := fun ⟨j, a⟩ ↦ ⟨Opposite.op j, a.op⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [ENat.card_congr e]
    exact h.outgoing i.unop

section Continuation

variable [CommSemiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

private theorem ofArrow_mul_ofArrow_mem_oppositeIdeal_iff {i j l : Qᵒᵖ} (a : i ⟶ j) (b : j ⟶ l) :
    (ofArrow b : pathAlgebra k Qᵒᵖ) * ofArrow a ∈ oppositeIdeal I ↔
      (ofArrow a.unop : pathAlgebra k Q) * ofArrow b.unop ∈ I := by
  have ha : a.unop.op = a := Hom.opEquiv.apply_symm_apply a
  have hb : b.unop.op = b := Hom.opEquiv.apply_symm_apply b
  rw [mem_oppositeIdeal_iff, map_mul]
  conv_lhs => rw [← ha, ← hb]
  rw [oppositeQuiverAlgEquiv_ofArrow, oppositeQuiverAlgEquiv_ofArrow, ← op_mul,
    MulOpposite.unop_op]

/-- Unique surviving successors become unique surviving predecessors in the opposite quiver. -/
theorem HasUniqueSuccessor.opposite (h : HasUniqueSuccessor I) :
    HasUniquePredecessor (oppositeIdeal I) := by
  intro i j a
  refine ⟨fun b c ↦ Subtype.ext ?_⟩
  have hb : (ofArrow b.val.2.unop : pathAlgebra k Q) * ofArrow a.unop ∉ I :=
    fun hm ↦ b.property ((ofArrow_mul_ofArrow_mem_oppositeIdeal_iff b.val.2 a).mpr hm)
  have hc : (ofArrow c.val.2.unop : pathAlgebra k Q) * ofArrow a.unop ∉ I :=
    fun hm ↦ c.property ((ofArrow_mul_ofArrow_mem_oppositeIdeal_iff c.val.2 a).mpr hm)
  have he := congrArg Subtype.val ((h a.unop).allEq ⟨⟨b.val.1.unop, b.val.2.unop⟩, hb⟩
    ⟨⟨c.val.1.unop, c.val.2.unop⟩, hc⟩)
  obtain ⟨⟨b1, b2⟩, _⟩ := b
  obtain ⟨⟨c1, c2⟩, _⟩ := c
  cases b1 with | op b1' =>
  cases c1 with | op c1' =>
  simp only [Opposite.unop_op] at he
  rcases Sigma.mk.inj he with ⟨rfl, h2⟩
  cases eq_of_heq h2
  rfl

/-- Unique surviving predecessors become unique surviving successors in the opposite quiver. -/
theorem HasUniquePredecessor.opposite (h : HasUniquePredecessor I) :
    HasUniqueSuccessor (oppositeIdeal I) := by
  intro i j a
  refine ⟨fun b c ↦ Subtype.ext ?_⟩
  have hb : (ofArrow a.unop : pathAlgebra k Q) * ofArrow b.val.2.unop ∉ I :=
    fun hm ↦ b.property ((ofArrow_mul_ofArrow_mem_oppositeIdeal_iff a b.val.2).mpr hm)
  have hc : (ofArrow a.unop : pathAlgebra k Q) * ofArrow c.val.2.unop ∉ I :=
    fun hm ↦ c.property ((ofArrow_mul_ofArrow_mem_oppositeIdeal_iff a c.val.2).mpr hm)
  have he := congrArg Subtype.val ((h a.unop).allEq ⟨⟨b.val.1.unop, b.val.2.unop⟩, hb⟩
    ⟨⟨c.val.1.unop, c.val.2.unop⟩, hc⟩)
  obtain ⟨⟨b1, b2⟩, _⟩ := b
  obtain ⟨⟨c1, c2⟩, _⟩ := c
  cases b1 with | op b1' =>
  cases c1 with | op c1' =>
  simp only [Opposite.unop_op] at he
  rcases Sigma.mk.inj he with ⟨rfl, h2⟩
  cases eq_of_heq h2
  rfl

/-- Unique continuation passes to the opposite quiver. -/
theorem HasUniqueContinuation.opposite (h : HasUniqueContinuation I) :
    HasUniqueContinuation (oppositeIdeal I) :=
  ⟨HasUniquePredecessor.opposite h.predecessor, HasUniqueSuccessor.opposite h.successor⟩

/-- Special biseriality of a presentation passes to the opposite quiver. -/
theorem IsSpecialBiserialPresentation.opposite (h : IsSpecialBiserialPresentation I) :
    IsSpecialBiserialPresentation (oppositeIdeal I) :=
  ⟨h.isAdmissibleIdeal.opposite, h.hasTwoBranches.opposite, h.hasUniqueContinuation.opposite⟩

end Continuation

section BinomialOpposite

variable [CommRing k] [Finite Q] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- With unique surviving predecessors, two surviving paths ending with the same arrow
are comparable as suffixes. -/
private theorem eq_comp_or_eq_comp_of_same_last_arrow (hp : HasUniquePredecessor I)
    {s₁ s₂ u t : Q} (p : _root_.Quiver.Path s₁ u) (q : _root_.Quiver.Path s₂ u) (d : u ⟶ t)
    (hpI : (ofPath ⟨s₁, t, p.cons d⟩ : pathAlgebra k Q) ∉ I)
    (hqI : (ofPath ⟨s₂, t, q.cons d⟩ : pathAlgebra k Q) ∉ I) :
    (∃ r : _root_.Quiver.Path s₂ s₁, q = r.comp p) ∨
      (∃ r : _root_.Quiver.Path s₁ s₂, p = r.comp q) := by
  induction p generalizing s₂ t with
  | nil => exact Or.inl ⟨q, by simp⟩
  | @cons u' u p' a ih =>
    cases q with
    | nil => exact Or.inr ⟨p'.cons a, by simp⟩
    | @cons v' _ q' b =>
      rw [← ofArrow_mul_ofPath, ← ofArrow_mul_ofPath, ← mul_assoc] at hpI hqI
      have ha : (ofArrow d : pathAlgebra k Q) * ofArrow a ∉ I :=
        fun hm ↦ hpI (I.mul_mem_right _ hm)
      have hb : (ofArrow d : pathAlgebra k Q) * ofArrow b ∉ I :=
        fun hm ↦ hqI (I.mul_mem_right _ hm)
      have he := congrArg Subtype.val ((hp d).allEq ⟨⟨u', a⟩, ha⟩ ⟨⟨v', b⟩, hb⟩)
      rcases Sigma.mk.inj he with ⟨rfl, h2⟩
      cases eq_of_heq h2
      rw [mul_assoc, ofArrow_mul_ofPath] at hpI hqI
      rcases ih q' a (fun hm ↦ hpI (I.mul_mem_left _ hm))
        (fun hm ↦ hqI (I.mul_mem_left _ hm)) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, by rw [hr, Path.comp_cons]⟩
      · exact Or.inr ⟨r, by rw [hr, Path.comp_cons]⟩

private theorem not_eq_comp_pos_of_binomial (hI : IsAdmissibleIdeal I)
    {x y : pathAlgebra k Q} (h : IsBinomialPair I x y)
    {i t : Q} {p q : _root_.Quiver.Path i t} (hx : x = ofPath ⟨i, t, p⟩)
    (hy : y = ofPath ⟨i, t, q⟩) {r : _root_.Quiver.Path i i} (hr : 0 < r.length)
    (hqr : q = r.comp p) : False := by
  obtain ⟨c, hc⟩ := h.exists_unit
  have hnil : IsNilpotent (Ideal.Quotient.mk I (ofPath ⟨i, i, r⟩)) :=
    hI.isNilpotent_mk_of_mem_arrowIdeal (ofPath_mem_arrowIdeal hr)
  have hunit : IsUnit (1 - (c : k) • Ideal.Quotient.mk I (ofPath ⟨i, i, r⟩)) := by
    have hcn : IsNilpotent ((c : k) • Ideal.Quotient.mk I (ofPath ⟨i, i, r⟩)) := by
      rw [Algebra.smul_def]
      exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_left hnil
    simpa only [sub_eq_add_neg] using hcn.neg.isUnit_one_add
  have hmul :
      Ideal.Quotient.mk I x * (1 - (c : k) • Ideal.Quotient.mk I (ofPath ⟨i, i, r⟩)) = 0 := by
    rw [mul_sub, mul_one, mul_smul_comm, hx, ← map_mul, ofPath_mul_ofPath_of_comp, ← hqr, ← hy,
      ← hx, ← Ideal.Quotient.mk_smul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hc
  have hx0 : Ideal.Quotient.mk I x = 0 := (hunit.mul_left_eq_zero).mp hmul
  exact h.left_notMem (Ideal.Quotient.eq_zero_iff_mem.mp hx0)

/-- The two surviving paths of a binomial pair have distinct last arrows. -/
theorem IsBinomialPair.last_arrow_ne (hI : IsAdmissibleIdeal I) (hp : HasUniquePredecessor I)
    {x y : pathAlgebra k Q} (h : IsBinomialPair I x y)
    {i u₁ u₂ t : Q} {p : _root_.Quiver.Path i u₁} {q : _root_.Quiver.Path i u₂}
    {d₁ : u₁ ⟶ t} {d₂ : u₂ ⟶ t}
    (hx : x = ofPath ⟨i, t, p.cons d₁⟩) (hy : y = ofPath ⟨i, t, q.cons d₂⟩) :
    (⟨u₁, t, d₁⟩ : Σ s v : Q, s ⟶ v) ≠ ⟨u₂, t, d₂⟩ := by
  intro heq
  rcases Sigma.mk.inj heq with ⟨rfl, h2⟩
  rcases Sigma.mk.inj (eq_of_heq h2) with ⟨_, h3⟩
  cases eq_of_heq h3
  have hpI : (ofPath ⟨i, t, p.cons d₁⟩ : pathAlgebra k Q) ∉ I := hx ▸ h.left_notMem
  have hqI : (ofPath ⟨i, t, q.cons d₁⟩ : pathAlgebra k Q) ∉ I := hy ▸ h.right_notMem
  rcases eq_comp_or_eq_comp_of_same_last_arrow hp p q d₁ hpI hqI with ⟨r, hr⟩ | ⟨r, hr⟩
  · cases r with
    | nil =>
      rw [Path.nil_comp] at hr
      exact h.ne (by rw [hx, hy, hr])
    | cons r' e =>
      exact not_eq_comp_pos_of_binomial hI h hx hy (r := r'.cons e) (Nat.succ_pos _)
        (by rw [hr, Path.comp_cons])
  · cases r with
    | nil =>
      rw [Path.nil_comp] at hr
      exact h.ne (by rw [hx, hy, hr])
    | cons r' e =>
      exact not_eq_comp_pos_of_binomial hI h.symm hy hx (r := r'.cons e) (Nat.succ_pos _)
        (by rw [hr, Path.comp_cons])

/-- Reversing a surviving path ending with an arrow `d` produces an `ArrowTail` for `d.op`
whose full path is the reversed path. -/
private theorem exists_opposite_arrowTail_cons {i u t : Q} (p' : _root_.Quiver.Path i u)
    (d : u ⟶ t) (hmem : (ofPath ⟨i, t, p'.cons d⟩ : pathAlgebra k Q) ∉ I) :
    ∃ pOp : ArrowTail (oppositeIdeal I) d.op,
      (oppositeQuiverAlgEquiv k Q).symm (op (ofPath ⟨i, t, p'.cons d⟩)) = pOp.fullPath := by
  have hd : d.op.unop = d := Hom.opEquiv.symm_apply_apply d
  have hp' : (ofPath ⟨Opposite.op u, Opposite.op i, p'.op⟩ : pathAlgebra k Qᵒᵖ) *
      ofArrow d.op ∉ oppositeIdeal I := by
    rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp, ofPath_mem_oppositeIdeal_iff]
    simpa only [oppositePaths_apply, Opposite.unop_op, Path.unop_comp, Path.unop_toPath,
      Path.unop_op, Path.comp_toPath_eq_cons, hd] using hmem
  refine ⟨⟨⟨Opposite.op i, p'.op⟩, hp'⟩, (oppositeQuiverAlgEquiv k Q).injective ?_⟩
  rw [AlgEquiv.apply_symm_apply]
  simp only [ArrowTail.fullPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp,
    oppositeQuiverAlgEquiv_ofPath, oppositePaths_apply, Opposite.unop_op, Path.unop_comp,
    Path.unop_toPath, Path.unop_op, Path.comp_toPath_eq_cons, hd]

/-- Reversing the paths of a binomial pair gives a binomial pair in the opposite presentation. -/
theorem IsBinomialPair.opposite (hI : IsAdmissibleIdeal I) (hp : HasUniquePredecessor I)
    {x y : pathAlgebra k Q} (h : IsBinomialPair I x y) :
    IsBinomialPair (oppositeIdeal I)
      ((oppositeQuiverAlgEquiv k Q).symm (op x))
      ((oppositeQuiverAlgEquiv k Q).symm (op y)) := by
  obtain ⟨i, j, l, a, b, ⟨⟨t, p⟩, hp₀⟩, ⟨⟨u, q⟩, hq₀⟩, _, rfl, rfl, c, hc⟩ :=
    isBinomialPair_iff.mp h
  have ht : t = u := ArrowTail.target_eq_of_sub_smul_mem hc
  subst u
  have hx : ArrowTail.fullPath (⟨⟨t, p⟩, hp₀⟩ : ArrowTail I a) =
      ofPath ⟨i, t, a.toPath.comp p⟩ := by
    simp only [ArrowTail.fullPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
  have hy : ArrowTail.fullPath (⟨⟨t, q⟩, hq₀⟩ : ArrowTail I b) =
      ofPath ⟨i, t, b.toPath.comp q⟩ := by
    simp only [ArrowTail.fullPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
  cases hpe : a.toPath.comp p with
  | nil => exact absurd (congrArg Path.length hpe) (by simp)
  | @cons u₁ _ p' d₁ =>
    cases hqe : b.toPath.comp q with
    | nil => exact absurd (congrArg Path.length hqe) (by simp)
    | @cons u₂ _ q' d₂ =>
      rw [hpe] at hx; rw [hqe] at hy
      have hne := h.last_arrow_ne hI hp hx hy
      obtain ⟨pOp, hxOp⟩ := exists_opposite_arrowTail_cons p' d₁ (hx ▸ h.left_notMem)
      obtain ⟨qOp, hyOp⟩ := exists_opposite_arrowTail_cons q' d₂ (hy ▸ h.right_notMem)
      refine isBinomialPair_iff.mpr ⟨Opposite.op t, Opposite.op u₁, Opposite.op u₂, d₁.op, d₂.op,
        pOp, qOp, ?_, hx ▸ hxOp, hy ▸ hyOp, c, ?_⟩
      · intro heq
        rcases Sigma.mk.inj heq with ⟨_, h2⟩
        rcases Sigma.mk.inj (eq_of_heq h2) with ⟨hu, h3⟩
        have hu' : u₁ = u₂ := Opposite.op_injective hu
        subst hu'
        have hd : d₁ = d₂ := Quiver.Hom.opEquiv.injective (eq_of_heq h3)
        subst hd
        exact hne rfl
      · rw [mem_oppositeIdeal_iff, map_sub, map_smul, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply, MulOpposite.unop_sub, MulOpposite.unop_smul,
          MulOpposite.unop_op, MulOpposite.unop_op]
        exact hc

end BinomialOpposite

end TauCeti.PathAlgebra
