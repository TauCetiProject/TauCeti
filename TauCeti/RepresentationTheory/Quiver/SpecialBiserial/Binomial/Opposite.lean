/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Basic
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Opposite

/-!
# Binomial pairs in the opposite quiver

If surviving predecessors are unique and long paths vanish, the two paths of a binomial pair
have distinct last arrows. Reversing both paths therefore gives a binomial pair for the
opposite ideal. See Wald and Waschbüsch, *Tame biserial algebras* (1985), §1.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver MulOpposite TauCeti.Quiver

universe u v w

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Reversing a surviving path ending with an arrow `d` gives a path on the branch of `d.op`. -/
private theorem exists_opposite_arrowTail_cons {i u t : Q} (p : _root_.Quiver.Path i u)
    (d : u ⟶ t) (hmem : (ofPath ⟨i, t, p.cons d⟩ : pathAlgebra k Q) ∉ I) :
    ∃ q : ArrowTail I.oppositeIdeal d.op,
      (oppositeQuiverAlgEquiv k Q).symm (op (ofPath ⟨i, t, p.cons d⟩)) = q.fullPath := by
  have he : (oppositeQuiverAlgEquiv k Q).symm (op (ofPath ⟨i, t, p.cons d⟩)) =
      ofPath ⟨Opposite.op u, Opposite.op i, p.op⟩ * ofArrow d.op := by
    rw [oppositeQuiverAlgEquiv_symm_op_ofPath, oppositePaths_symm_apply, ofArrow_eq_ofPath,
      ofPath_mul_ofPath_of_comp, ← Path.comp_toPath_eq_cons, Path.op_comp, Path.op_toPath]
  refine ⟨⟨⟨Opposite.op i, p.op⟩, ?_⟩, he⟩
  rwa [← he, Ideal.mem_oppositeIdeal_iff, AlgEquiv.apply_symm_apply, unop_op]

omit [I.IsTwoSided] in
/-- The full path of an arrow tail ends with an arrow. -/
private theorem exists_fullPath_eq_ofPath_cons {i j : Q} {a : i ⟶ j} (p : ArrowTail I a) :
    ∃ (u : Q) (p' : _root_.Quiver.Path i u) (d : u ⟶ p.val.1),
      p.fullPath = ofPath ⟨i, p.val.1, p'.cons d⟩ := by
  rw [p.fullPath_eq_ofPath]
  obtain ⟨⟨t, p⟩, _⟩ := p
  cases p with
  | nil => exact ⟨i, .nil, a, rfl⟩
  | cons p d => exact ⟨_, a.toPath.comp p, d, rfl⟩

/-- Reversing the paths of a binomial pair gives a binomial pair for the opposite ideal. -/
theorem IsBinomialPair.opposite (hI : ∃ N, arrowIdeal k Q ^ N ≤ I) (hp : HasUniquePredecessor I)
    {x y : pathAlgebra k Q} (h : IsBinomialPair I x y) :
    IsBinomialPair I.oppositeIdeal
      ((oppositeQuiverAlgEquiv k Q).symm (op x)) ((oppositeQuiverAlgEquiv k Q).symm (op y)) := by
  obtain ⟨c, hc⟩ := h.exists_unit
  obtain ⟨i, j, l, a, b, p, q, _, hx, hy, c', hc'⟩ := isBinomialPair_iff.mp h
  have ht : p.val.1 = q.val.1 := ArrowTail.target_eq_of_sub_smul_mem (hx ▸ hy ▸ hc')
  obtain ⟨u₁, p', d₁, hp'⟩ := exists_fullPath_eq_ofPath_cons p
  obtain ⟨u₂, q', d₂, hq'⟩ := exists_fullPath_eq_ofPath_cons q
  rw [hp'] at hx
  rw [hq'] at hy
  clear hp' hq' hc'
  generalize p.val.1 = t at *
  subst ht
  have hne := h.last_arrow_ne hI hp hx hy
  obtain ⟨r, hr⟩ := exists_opposite_arrowTail_cons p' d₁ (hx ▸ h.left_notMem)
  obtain ⟨s, hs⟩ := exists_opposite_arrowTail_cons q' d₂ (hy ▸ h.right_notMem)
  refine isBinomialPair_iff.mpr ⟨_, _, _, d₁.op, d₂.op, r, s, fun he ↦ hne ?_, hx ▸ hr, hy ▸ hs,
    c, ?_⟩
  · -- Reversing an arrow twice is definitionally the identity.
    exact congrArg (fun z : Σ s t : Qᵒᵖ, s ⟶ t ↦
      (⟨z.2.1.unop, z.1.unop, z.2.2.unop⟩ : Σ s t : Q, s ⟶ t)) he
  · rwa [Ideal.mem_oppositeIdeal_iff, map_sub, map_smul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, ← op_smul, ← op_sub, unop_op]

end TauCeti.PathAlgebra
