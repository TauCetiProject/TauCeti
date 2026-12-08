/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.HomogeneousRelations

/-!
# Lifting homogeneous elements to the quadratic cover

The first-letter presentation determines a linear lift on each homogeneous piece.
To extend the lift by one degree, the only ambiguities are quadratic relations followed
by shorter suffixes. These vanish in the quadratic quotient, by associativity.

Adapted from the earlier unpublished DGAInfinity §11.2 formalization by
The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite

universe u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ)

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1
local notation "Q" => G.quadraticCover

section Multiplication

variable [SetLike.GradedMonoid G.piece]

private abbrev baseLinear {p : ℤ} (f : G.piece p →ₗ[k] Q) :=
  ∀ (s : S₀) (a : G.piece p), f (s • a) = G.quadraticCoverBase s * f a

private def prependLetter {p : ℤ} (f : G.piece p →ₗ[k] Q) (hs : baseLinear G f) :
    G.firstLetterStrand p →ₗ[k] Q :=
  BalancedTensorProduct.lift ((LinearMap.mul k Q).compl₁₂ G.quadraticCoverGenerator f)
    (fun s v a => by
      change G.quadraticCoverGenerator (op s • v) * f a = G.quadraticCoverGenerator v * f (s • a)
      rw [RelativeQuadraticAlgebra.ι_op_smul, hs, mul_assoc])

private theorem prefix_tmul {p : ℤ} (f : G.piece p →ₗ[k] Q) (hs : baseLinear G f)
    (v : V₁) (a : G.piece p) :
    prependLetter G f hs (G.firstLetterTmul v a) = G.quadraticCoverGenerator v * f a :=
  BalancedTensorProduct.lift_tmul ..

private abbrev compatible {p : ℤ} (f : G.piece p →ₗ[k] Q) (g : G.piece (p + 1) →ₗ[k] Q) :=
  ∀ (v : V₁) (a : G.piece p),
    g (G.firstLetterMul p (G.firstLetterTmul v a)) = G.quadraticCoverGenerator v * f a

private theorem prefix_append {p : ℤ} {f : G.piece p →ₗ[k] Q}
    {g : G.piece (p + 1) →ₗ[k] Q} (hg : baseLinear G g) (hc : compatible G f g)
    (a : G.piece p) (w : G.firstLetterStrand 1) :
    prependLetter G g hg (G.appendQuadraticSuffix a w) =
      G.quadraticCoverMk (RelativeTensorAlgebra.ι₂ k S₀ V₁ w) * f a := by
  induction w using BalancedTensorProduct.induction_on with
  | ht v u =>
    change prependLetter G g hg (G.appendQuadraticSuffix a (G.firstLetterTmul v u)) = _
    rw [G.appendQuadraticSuffix_tmul, prefix_tmul]
    have hm : u.val * a.val ∈ G.piece (p + 1) := by
      simpa only [add_comm 1 p] using SetLike.mul_mem_graded u.prop a.prop
    have he : (⟨u.val * a.val, hm⟩ : G.piece (p + 1)) =
        G.firstLetterMul p (G.firstLetterTmul u a) := Subtype.ext (G.firstLetterMul_tmul u a).symm
    rw [he, hc, RelativeTensorAlgebra.ι₂_tmul_eq_mul, map_mul,
      RelativeQuadraticAlgebra.mk_ι, RelativeQuadraticAlgebra.mk_ι, mul_assoc]
  | ha x y hx hy => simp only [map_add, add_mul, hx, hy]

private theorem next_baseLinear {p : ℤ} {g : G.piece p →ₗ[k] Q}
    {j : G.piece (p + 1) →ₗ[k] Q} (hc : compatible G g j)
    (hs : Function.Surjective (G.firstLetterMul p)) : baseLinear G j := by
  intro s a
  obtain ⟨z, rfl⟩ := hs a
  induction z using BalancedTensorProduct.induction_on with
  | ht v b =>
    have he : s • G.firstLetterMul p (G.firstLetterTmul v b) =
        G.firstLetterMul p (G.firstLetterTmul (s • v) b) := by
      apply Subtype.ext
      change s.val * (G.firstLetterMul p (G.firstLetterTmul v b)).val = _
      rw [G.firstLetterMul_tmul, G.firstLetterMul_tmul]
      exact (mul_assoc _ _ _).symm
    change j (s • G.firstLetterMul p (G.firstLetterTmul v b)) = _
    rw [he, hc, RelativeQuadraticAlgebra.ι_smul, mul_assoc, hc]
  | ha x y hx hy => simp only [map_add, smul_add, hx, hy, mul_add]

private structure Adjacent (n : ℕ) where
  lower : G.piece (n : ℤ) →ₗ[k] Q
  upper : G.piece ((n : ℤ) + 1) →ₗ[k] Q
  upper_base : baseLinear G upper
  extendsLower : compatible G lower upper

private def adjacentZero : Adjacent G 0 where
  lower := G.quadraticCoverBase.toLinearMap
  upper := G.quadraticCoverGenerator
  upper_base := RelativeQuadraticAlgebra.ι_smul G.degreeTwoRelations
  extendsLower v a := by
    change S₀ at a
    have he : G.firstLetterMul 0 (G.firstLetterTmul v a) = op a • v :=
      Subtype.ext (G.firstLetterMul_tmul v a)
    exact (congrArg G.quadraticCoverGenerator he).trans
      (RelativeQuadraticAlgebra.ι_op_smul G.degreeTwoRelations a v)

end Multiplication

variable [GradedAlgebra G.piece]

private theorem prefix_kills {p : ℕ} {f : G.piece (p : ℤ) →ₗ[k] Q}
    {g : G.piece ((p : ℤ) + 1) →ₗ[k] Q} (hg : baseLinear G g) (hc : compatible G f g)
    (h : G.IsRightKoszul) :
    LinearMap.ker (G.firstLetterMul ((p : ℤ) + 1)) ≤ LinearMap.ker (prependLetter G g hg) := by
  rw [h.firstLetterKer_eq_span_append, Submodule.span_le]
  rintro _ ⟨w, a, hw, rfl⟩
  change prependLetter G g hg (G.appendQuadraticSuffix a w) = 0
  rw [prefix_append G hg hc]
  have hz : G.quadraticCoverMk (RelativeTensorAlgebra.ι₂ k S₀ V₁ w) = 0 :=
    RelativeQuadraticAlgebra.mk_ι₂_eq_zero G.degreeTwoRelations hw
  rw [hz, zero_mul]

private def adjacentSucc (h : G.IsRightKoszul)
    {n : ℕ} (d : Adjacent G n) : Adjacent G (n + 1) := by
  let m := G.firstLetterMul ((n : ℤ) + 1)
  have hm : Function.Surjective m := h.firstLetterMul_surjective (n + 1)
  let φ := prependLetter G d.upper d.upper_base
  have hk := prefix_kills G d.upper_base d.extendsLower h
  let j := m.liftOfSurjective hm ⟨φ, hk⟩
  have hc : compatible G d.upper j := fun v a =>
    (LinearMap.equivOfSurjective_apply hm hk).trans (prefix_tmul G _ _ v a)
  exact ⟨d.upper, j, next_baseLinear G hc hm, hc⟩

private def adjacent (h : G.IsRightKoszul) :
    (n : ℕ) → Adjacent G n
  | 0 => adjacentZero G
  | n + 1 => adjacentSucc G h (adjacent h n)

variable {G}

/-- The linear lift of each homogeneous component to words modulo the quadratic relations. -/
def IsRightKoszul.quadraticWordLift (h : G.IsRightKoszul)
    (n : ℕ) : G.piece (n : ℤ) →ₗ[k] Q := (adjacent G h n).lower

/-- The lift in degree zero is the base map. -/
theorem IsRightKoszul.quadraticWordLift_zero (h : G.IsRightKoszul) :
    h.quadraticWordLift 0 = G.quadraticCoverBase.toLinearMap := by
  simp only [quadraticWordLift, adjacent, adjacentZero]

/-- Lifting a homogeneous product removes its first letter in the displayed multiplication order. -/
theorem IsRightKoszul.quadraticWordLift_mul (h : G.IsRightKoszul)
    (n : ℕ) (v : V₁) (a : G.piece (n : ℤ)) :
    h.quadraticWordLift (n + 1) (G.firstLetterMul n (G.firstLetterTmul v a)) =
      G.quadraticCoverGenerator v * h.quadraticWordLift n a :=
  by
    simpa only [quadraticWordLift, adjacent, adjacentSucc] using
      (adjacent G h n).extendsLower v a

/-- Each homogeneous lift intertwines the left action of the possibly noncentral base. -/
theorem IsRightKoszul.quadraticWordLift_base (h : G.IsRightKoszul)
    (n : ℕ) (s : S₀) (a : G.piece (n : ℤ)) :
    h.quadraticWordLift n (s • a) = G.quadraticCoverBase s * h.quadraticWordLift n a := by
  cases n with
  | zero => exact G.quadraticCoverBase.map_mul s a
  | succ n =>
    simpa only [quadraticWordLift, adjacent, adjacentSucc] using (adjacent G h n).upper_base s a

end TauCeti.InternalGrading
