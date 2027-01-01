/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc

/-!
# Exchanging two factors of an iterated wedge

In an iterated wedge `(φ ∧ ψ) ∧ χ` of forms of degrees `n`, `a` and `b`, the last two factors may be
exchanged at the cost of the sign `(-1) ^ (a * b)`:

`(φ ∧ ψ) ∧ χ = (-1) ^ (a * b) (φ ∧ χ) ∧ ψ`,

up to the identification of the degrees `n + a + b` and `n + b + a`. The pairings on the two sides
need only have the same trilinear composite, so no associativity or commutativity is needed. For
instance `φ` may have values in the bilinear maps, and both wedges be taken along evaluation.

With the other bracketing the first two factors are exchanged in the same way:
`ψ ∧ (φ ∧ χ) = (-1) ^ (n * a) (φ ∧ ψ) ∧ χ`.

## Main results

* `ContinuousAlternatingMap.pairedWedge_pairedWedge_right_comm`: the exchange of the last two
  factors.
* `ContinuousAlternatingMap.pairedWedge_pairedWedge_eq_smul_pairedWedge_pairedWedge_swap`: the exchange
  of the first two factors.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 14 (the normalization of
  the wedge product and its anticommutativity).
-/

public section

namespace ContinuousAlternatingMap

open Equiv TauCeti

variable {E F₁ F₂ F₃ F₁₂ F₁₃ G : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃]
  [AddCommGroup F₁₂] [Module ℝ F₁₂] [TopologicalSpace F₁₂]
  [IsTopologicalAddGroup F₁₂] [ContinuousConstSMul ℝ F₁₂]
  [AddCommGroup F₁₃] [Module ℝ F₁₃] [TopologicalSpace F₁₃]
  [IsTopologicalAddGroup F₁₃] [ContinuousConstSMul ℝ F₁₃]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousConstSMul ℝ G]
  {n a b : ℕ}

/-- The permutation of `Fin (n + a + b)` that keeps the first `n` indices and exchanges the last
two blocks, of `a` and `b` indices. -/
private def swapLast (n a b : ℕ) : Perm (Fin (n + a + b)) :=
  (finCongr (Nat.add_assoc n a b).symm).permCongr
    (finSumFinEquiv.permCongr
      (Perm.sumCongr (1 : Perm (Fin n)) (finAddFlip.trans (finCongr (Nat.add_comm b a)))))

private theorem sign_swapLast (n a b : ℕ) : Perm.sign (swapLast n a b) = (-1 : ℤˣ) ^ (a * b) := by
  rw [swapLast, Perm.sign_permCongr, Perm.sign_permCongr, Perm.sign_sumCongr, Perm.sign_one,
    one_mul, sign_finAddFlip_trans_finCongr]

private theorem swapLast_left (i : Fin n) :
    swapLast n a b (Fin.castAdd b (Fin.castAdd a i)) =
      Fin.cast (Nat.add_right_comm n b a) (Fin.castAdd a (Fin.castAdd b i)) := by
  have h : (finCongr (Nat.add_assoc n a b).symm).symm (Fin.castAdd b (Fin.castAdd a i)) =
      Fin.castAdd (a + b) i := Fin.ext rfl
  rw [swapLast, permCongr_apply, h, permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  exact Fin.ext rfl

private theorem swapLast_middle (j : Fin a) :
    swapLast n a b (Fin.castAdd b (Fin.natAdd n j)) =
      Fin.cast (Nat.add_right_comm n b a) (Fin.natAdd (n + b) j) := by
  have h : (finCongr (Nat.add_assoc n a b).symm).symm (Fin.castAdd b (Fin.natAdd n j)) =
      Fin.natAdd n (Fin.castAdd b j) := Fin.ext rfl
  rw [swapLast, permCongr_apply, h, permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  ext
  simp [finAddFlip_apply_castAdd, Nat.add_assoc, Nat.add_comm b]

private theorem swapLast_right (r : Fin b) :
    swapLast n a b (Fin.natAdd (n + a) r) =
      Fin.cast (Nat.add_right_comm n b a) (Fin.castAdd a (Fin.natAdd n r)) := by
  have h : (finCongr (Nat.add_assoc n a b).symm).symm (Fin.natAdd (n + a) r) =
      Fin.natAdd n (Fin.natAdd a r) := Fin.ext (Nat.add_assoc n a r)
  rw [swapLast, permCongr_apply, h, permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  ext
  simp [finAddFlip_apply_natAdd]

/-- **Exchanging the last two factors of an iterated wedge**:
`(φ ∧ ψ) ∧ χ = (-1) ^ (a * b) (φ ∧ χ) ∧ ψ` for `ψ` of degree `a` and `χ` of degree `b`, along
pairings with the same trilinear composite `mu (mu₁₂ x y) z = nu (mu₁₃ x z) y`. -/
theorem pairedWedge_pairedWedge_right_comm (mu₁₂ : F₁ →L[ℝ] F₂ →L[ℝ] F₁₂)
    (mu : F₁₂ →L[ℝ] F₃ →L[ℝ] G) (mu₁₃ : F₁ →L[ℝ] F₃ →L[ℝ] F₁₃) (nu : F₁₃ →L[ℝ] F₂ →L[ℝ] G)
    (h₁₂ : Continuous (Function.uncurry fun x y ↦ mu₁₂ x y))
    (hmu : Continuous (Function.uncurry fun x y ↦ mu x y))
    (h₁₃ : Continuous (Function.uncurry fun x y ↦ mu₁₃ x y))
    (hnu : Continuous (Function.uncurry fun x y ↦ nu x y))
    (h : ∀ x y z, nu (mu₁₃ x z) y = mu (mu₁₂ x y) z)
    (φ : E [⋀^Fin n]→L[ℝ] F₁) (ψ : E [⋀^Fin a]→L[ℝ] F₂) (χ : E [⋀^Fin b]→L[ℝ] F₃)
    (v : Fin (n + a + b) → E) :
    pairedWedge mu hmu (pairedWedge mu₁₂ h₁₂ φ ψ) χ v =
      (-1 : ℝ) ^ (a * b) • pairedWedge nu hnu (pairedWedge mu₁₃ h₁₃ φ χ) ψ
        (v ∘ Fin.cast (Nat.add_right_comm n b a)) := by
  -- Reindex the permutation sum on the right by the exchange of the last two blocks.
  let c : Fin (n + b + a) ≃ Fin (n + a + b) := finCongr (Nat.add_right_comm n b a)
  let f (σ : Perm (Fin (n + a + b))) : G :=
    mu (mu₁₂ (φ fun i ↦ v (σ (Fin.castAdd b (Fin.castAdd a i))))
      (ψ fun j ↦ v (σ (Fin.castAdd b (Fin.natAdd n j))))) (χ fun r ↦ v (σ (Fin.natAdd (n + a) r)))
  have hterm (τ : Perm (Fin (n + b + a))) :
      nu (mu₁₃ (φ fun i ↦ (v ∘ Fin.cast (Nat.add_right_comm n b a))
          (τ (Fin.castAdd a (Fin.castAdd b i))))
        (χ fun r ↦ (v ∘ Fin.cast (Nat.add_right_comm n b a)) (τ (Fin.castAdd a (Fin.natAdd n r)))))
        (ψ fun j ↦ (v ∘ Fin.cast (Nat.add_right_comm n b a)) (τ (Fin.natAdd (n + b) j))) =
      f (c.permCongr τ * swapLast n a b) := by
    have hc (i : Fin (n + b + a)) :
        c.permCongr τ (Fin.cast (Nat.add_right_comm n b a) i) =
          Fin.cast (Nat.add_right_comm n b a) (τ i) := by
      simp [c, permCongr_apply]
    simp only [f, h, Perm.mul_apply, swapLast_left, swapLast_middle, swapLast_right, hc,
      Function.comp_apply]
  rw [pairedWedge_pairedWedge_left_apply, pairedWedge_pairedWedge_left_apply]
  simp only [hterm]
  rw [sum_sign_smul_permCongr_mul c (swapLast n a b) f, sign_swapLast, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul, mul_right_comm (n.factorial : ℝ)]
  congr 1
  have hs : (-1 : ℝ) ^ (a * b) * (-1) ^ (a * b) = 1 := by rw [← mul_pow]; norm_num
  push_cast
  linear_combination (-((n.factorial : ℝ) * a.factorial * b.factorial)⁻¹) * hs

/-- **Exchanging the first two factors of an iterated wedge**:
`ψ ∧ (φ ∧ χ) = (-1) ^ (n * a) (φ ∧ ψ) ∧ χ` for `φ` of degree `n` and `ψ` of degree `a`, along
pairings with the same trilinear composite `nu y (mu₁₃ x z) = mu (mu₁₂ x y) z`. -/
theorem pairedWedge_pairedWedge_eq_smul_pairedWedge_pairedWedge_swap (mu₁₂ : F₁ →L[ℝ] F₂ →L[ℝ] F₁₂)
    (mu : F₁₂ →L[ℝ] F₃ →L[ℝ] G) (mu₁₃ : F₁ →L[ℝ] F₃ →L[ℝ] F₁₃) (nu : F₂ →L[ℝ] F₁₃ →L[ℝ] G)
    (h₁₂ : Continuous (Function.uncurry fun x y ↦ mu₁₂ x y))
    (hmu : Continuous (Function.uncurry fun x y ↦ mu x y))
    (h₁₃ : Continuous (Function.uncurry fun x y ↦ mu₁₃ x y))
    (hnu : Continuous (Function.uncurry fun x y ↦ nu x y))
    (h : ∀ x y z, nu y (mu₁₃ x z) = mu (mu₁₂ x y) z)
    (φ : E [⋀^Fin n]→L[ℝ] F₁) (ψ : E [⋀^Fin a]→L[ℝ] F₂) (χ : E [⋀^Fin b]→L[ℝ] F₃)
    (v : Fin (a + (n + b)) → E) :
    pairedWedge nu hnu ψ (pairedWedge mu₁₃ h₁₃ φ χ) v =
      (-1 : ℝ) ^ (n * a) • pairedWedge mu hmu (pairedWedge mu₁₂ h₁₂ φ ψ) χ
        (v ∘ Fin.cast (by omega)) := by
  rw [pairedWedge_pairedWedge_right_comm mu₁₂ mu mu₁₃ (nu.toLinearMap.pairingFlip hnu) h₁₂ hmu h₁₃
    (nu.toLinearMap.continuous_uncurry_pairingFlip hnu) (by simpa using h),
    pairedWedge_flip nu hnu ψ, smul_smul, ← pow_add,
    neg_one_pow_congr (show Even (n * a + a * b) ↔ Even (a * (n + b)) by grind)]
  -- Both sides evaluate the same form on `v`, reindexed by casts between the same types.
  rfl

end ContinuousAlternatingMap
