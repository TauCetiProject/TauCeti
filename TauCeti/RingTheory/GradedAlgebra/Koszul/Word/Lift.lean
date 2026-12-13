/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from an earlier unpublished formalization by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.HomogeneousRelations

/-!
# Lifting homogeneous elements to the quadratic cover

The first-letter presentation determines a linear lift on each homogeneous piece.
To extend the lift by one degree, the only ambiguities are quadratic relations followed
by shorter suffixes. These vanish in the quadratic quotient, by associativity.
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
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply']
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
      simp only [G.coe_pieceLeftModule_smul, G.firstLetterMul_tmul]
      exact (mul_assoc _ _ _).symm
    rw [he, hc, RelativeQuadraticAlgebra.ι_smul, mul_assoc, hc]
  | ha x y hx hy => simp only [map_add, smul_add, hx, hy, mul_add]

-- For ℤ, Nat.cast_succ holds by rfl. Thus the recursion and the homogeneous lift equations
-- use G.piece ↑(n + 1) and G.piece (↑n + 1) interchangeably.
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
    -- Expose the integer zero index so instance search finds the opposite base action.
    change S₀ at a
    have he : G.firstLetterMul 0 (G.firstLetterTmul v a) = op a • v :=
      Subtype.ext ((G.firstLetterMul_tmul v a).trans (G.coe_pieceRightModule_smul a v).symm)
    exact (congrArg G.quadraticCoverGenerator he).trans
      (RelativeQuadraticAlgebra.ι_op_smul G.degreeTwoRelations a v)

end Multiplication

variable [GradedAlgebra G.piece]

private theorem prefix_kills {p : ℕ} {f : G.piece (p : ℤ) →ₗ[k] Q}
    {g : G.piece ((p : ℤ) + 1) →ₗ[k] Q} (hg : baseLinear G g) (hc : compatible G f g)
    (h : G.IsRightKoszul) :
    LinearMap.ker (G.firstLetterMul ((p : ℤ) + 1)) ≤ LinearMap.ker (prependLetter G g hg) := by
  rw [h.ker_firstLetterMul_eq_span_appendQuadraticSuffix, Submodule.span_le]
  rintro _ ⟨w, a, hw, rfl⟩
  refine LinearMap.mem_ker.mpr ?_
  rw [prefix_append G hg hc]
  have hz : G.quadraticCoverMk (RelativeTensorAlgebra.ι₂ k S₀ V₁ w) = 0 :=
    RelativeQuadraticAlgebra.mk_ι₂_eq_zero G.degreeTwoRelations hw
  rw [hz, zero_mul]

private def adjacentSucc (h : G.IsRightKoszul)
    {n : ℕ} (d : Adjacent G n) : Adjacent G (n + 1) :=
  let m := G.firstLetterMul ((n : ℤ) + 1)
  let hm : Function.Surjective m := h.firstLetterMul_surjective (n + 1)
  let φ := prependLetter G d.upper d.upper_base
  let hk := prefix_kills G d.upper_base d.extendsLower h
  let j := m.liftOfSurjective hm ⟨φ, hk⟩
  let hc : compatible G d.upper j := fun v a =>
    (LinearMap.equivOfSurjective_apply hm hk).trans (prefix_tmul G _ _ v a)
  { lower := d.upper
    upper := j
    upper_base := next_baseLinear G hc hm
    extendsLower := hc }

private def adjacent (h : G.IsRightKoszul) :
    (n : ℕ) → Adjacent G n
  | 0 => adjacentZero G
  | n + 1 => adjacentSucc G h (adjacent h n)

private theorem adjacent_succ_lower (h : G.IsRightKoszul) (n : ℕ) :
    (adjacent G h (n + 1)).lower = (adjacent G h n).upper := rfl

private theorem adjacent_succ_upper (h : G.IsRightKoszul) (n : ℕ)
    (z : G.firstLetterStrand (↑(n + 1) : ℤ)) :
    (adjacent G h (n + 1)).upper (G.firstLetterMul (n + 1 : ℕ) z) =
      prependLetter G (adjacent G h n).upper (adjacent G h n).upper_base z :=
  LinearMap.equivOfSurjective_apply (h.firstLetterMul_surjective (n + 1))
    (prefix_kills G (adjacent G h n).upper_base (adjacent G h n).extendsLower h)

variable {G}

/-- The linear lift of each homogeneous component to words modulo the quadratic relations. -/
def IsRightKoszul.quadraticWordLift (h : G.IsRightKoszul)
    (n : ℕ) : G.piece (n : ℤ) →ₗ[k] Q := (adjacent G h n).lower

/-- The lift in degree zero is the base map. -/
@[simp] theorem IsRightKoszul.quadraticWordLift_zero (h : G.IsRightKoszul) :
    h.quadraticWordLift 0 = G.quadraticCoverBase.toLinearMap := by
  simp only [quadraticWordLift, adjacent, adjacentZero]

-- Omit the bundled linear-map type from the simp key, as for firstLetterInclusion_tmul.
/-- Lifting a homogeneous product removes its first letter in the displayed multiplication order. -/
@[simp] theorem IsRightKoszul.quadraticWordLift_mul (h : G.IsRightKoszul)
    (n : ℕ) (v : V₁) (a : G.piece (n : ℤ)) :
    DFunLike.coe (F := no_index (_)) (h.quadraticWordLift (n + 1))
        (G.firstLetterMul n (G.firstLetterTmul v a)) =
      G.quadraticCoverGenerator v * h.quadraticWordLift n a := by
  cases n with
  | zero =>
    simpa only [quadraticWordLift, adjacent_succ_lower] using (adjacent G h 0).extendsLower v a
  | succ n =>
    simpa only [quadraticWordLift, adjacent_succ_lower, prefix_tmul] using
      adjacent_succ_upper G h n (G.firstLetterTmul v a)

/-- Each homogeneous lift intertwines the left action of the possibly noncentral base. -/
@[simp] theorem IsRightKoszul.quadraticWordLift_smul (h : G.IsRightKoszul)
    (n : ℕ) (s : S₀) (a : G.piece (n : ℤ)) :
    DFunLike.coe (F := no_index (_)) (h.quadraticWordLift n) (s • a) =
      G.quadraticCoverBase s * h.quadraticWordLift n a := by
  cases n with
  | zero =>
    rw [h.quadraticWordLift_zero]
    -- The scalar action still uses the cast-zero index. Expose S₀ so smul_eq_mul matches
    -- the base ring's action on itself.
    change G.quadraticCoverBase (s • (a : S₀)) = G.quadraticCoverBase s * G.quadraticCoverBase a
    rw [smul_eq_mul, map_mul]
  | succ n =>
    simpa only [quadraticWordLift, adjacent_succ_lower] using (adjacent G h n).upper_base s a

end TauCeti.InternalGrading
