/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.RingTheory.Idempotents.DirectPower

/-!
# Decomposing induction along a corner

A matrix-unit decomposition `Be ≃ (Bf)^ι` which respects the right action of `A` induces
`Be ⊗_A N ≃ (Bf ⊗_A N)^ι`. The forward map multiplies the first tensor factor by `gₐ`;
the inverse multiplies by `tₐ` and sums. The equivalence is natural in `N`.

This is the tensor form of `TauCeti.piSpanSingletonLinearEquiv`. It applies, in particular,
to induction along divided-power idempotents in quiver Hecke algebras.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., §21.
-/

public section

noncomputable section

namespace IsIdempotentElem.Induction

open scoped Pointwise

variable {A B : Type*} [Ring A] [Ring B] {e f : B}
  (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
  (φ : A →+* he.Corner) (ψ : A →+* hf.Corner)
  {N : Type*} [AddCommGroup N] [Module A N]

/-- Right multiplication by an intertwiner on the first factor of an induced module. -/
def mapCorner (z : B) (hez : e * z = z)
    (hz : ∀ a, (φ a).val * z = z * (ψ a).val) :
    he.Induction φ N →ₗ[B] hf.Induction ψ N :=
  lift
    { toFun n := ⟨tmul hf ψ z n, he.mem_smul_top_iff_smul_eq_self.2 (by
        rw [smul_tmul, hez])⟩
      map_add' n n' := Subtype.ext (tmul_add z n n')
      map_smul' a n := Subtype.ext (by
        simp only [IsIdempotentElem.Corner.coe_smul, tmul_smul, smul_tmul, hz a]) }

/-- The map attached to `z` sends `be ⊗ n` to `bzf ⊗ n`. -/
@[simp]
theorem mapCorner_tmul (z : B) (hez : e * z = z)
    (hz : ∀ a, (φ a).val * z = z * (ψ a).val) (b : B) (n : N) :
    mapCorner he hf φ ψ z hez hz (tmul he φ b n) = tmul hf ψ (b * z) n := by
  simp [mapCorner, smul_tmul]

variable {he hf φ ψ} {ι : Type*} [Fintype ι] [DecidableEq ι] {g t : ι → B}
  (hg : ∀ a, g a * f = g a) (ht : ∀ a, t a * e = t a)
  (htg : ∀ a b, t a * g b = if a = b then f else 0)
  (hgt : ∑ a, g a * t a = e)
  (hcomm : ∀ a x, t a * (φ x).val = (ψ x).val * t a)

include htg hgt hcomm in
/-- In a matrix-unit splitting, intertwining by the `tₐ` implies intertwining by the `gₐ`. -/
theorem mul_g_eq_g_mul (a : ι) (x : A) : (φ x).val * g a = g a * (ψ x).val := by
  calc
    (φ x).val * g a = e * ((φ x).val * g a) := by
      rw [← mul_assoc, he.mul_corner_val]
    _ = ∑ b, g b * ((ψ x).val * (t b * g a)) := by
      exact (congrArg (fun z : B ↦ z * ((φ x).val * g a)) hgt.symm).trans
        (by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by
            simp only [mul_assoc]
            rw [← mul_assoc (t b), hcomm, mul_assoc])
    _ = g a * (ψ x).val := by
      simp only [htg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        hf.corner_val_mul]

/-- A matrix-unit splitting of the inducing idempotent gives a finite direct-power
splitting of every induced module. The maps are `b ⊗ n ↦ (bgₐ ⊗ n)ₐ` and
`(bₐ ⊗ nₐ)ₐ ↦ ∑ₐ bₐtₐ ⊗ nₐ`. -/
def piEquiv : he.Induction φ N ≃ₗ[B] (ι → hf.Induction ψ N) := by
  let G (a : ι) := mapCorner (N := N) he hf φ ψ (g a)
    (TauCeti.mul_eq_self_of_sum_mul_eq hg htg hgt a)
    (mul_g_eq_g_mul htg hgt hcomm a)
  let T (a : ι) := mapCorner (N := N) hf he ψ φ (t a)
    (TauCeti.mul_eq_self_of_mul_eq_ite htg hgt ht a)
    (fun x ↦ (hcomm a x).symm)
  refine LinearEquiv.ofLinearMap (LinearMap.pi G) (∑ a, (T a).comp (LinearMap.proj a)) ?_ ?_
  · apply LinearMap.ext
    intro y
    funext a
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum,
      LinearMap.proj_apply, LinearMap.id_apply]
    have hGT (b : ι) : (G a).comp (T b) = if b = a then LinearMap.id else 0 := by
      apply hom_ext
      intro n
      simp only [LinearMap.comp_apply, G, T, mapCorner_tmul, one_mul, htg]
      split_ifs with h
      · simp
      · simp
    have H (b : ι) : G a (T b (y b)) = if b = a then y b else 0 := by
      rw [← LinearMap.comp_apply, hGT]
      split_ifs <;> rfl
    simp only [H, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · apply hom_ext
    intro n
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
      LinearMap.proj_apply, G, T, mapCorner_tmul, one_mul]
    -- The tensor is additive in its first factor, so the matrix-unit sum contracts to `e`.
    calc
      ∑ a, tmul he φ (g a * t a) n = ∑ a, (g a * t a) • tmul he φ 1 n :=
        Finset.sum_congr rfl fun a _ ↦ tmul_eq_smul_one_tmul _ _
      _ = tmul he φ 1 n := by rw [← Finset.sum_smul, hgt, smul_tmul, mul_one, tmul_self]

/-- On a pure tensor the decomposition multiplies by the corresponding matrix unit. -/
@[simp]
theorem piEquiv_tmul (b : B) (n : N) (a : ι) :
    piEquiv hg ht htg hgt hcomm (tmul he φ b n) a = tmul hf ψ (b * g a) n :=
  mapCorner_tmul _ _ _ _ _ _ _ _ _

/-- The inverse decomposition multiplies each summand by its reverse matrix unit and sums. -/
theorem piEquiv_symm_apply (y : ι → hf.Induction ψ N) :
    (piEquiv hg ht htg hgt hcomm).symm y = ∑ a,
      mapCorner hf he ψ φ (t a) (TauCeti.mul_eq_self_of_mul_eq_ite htg hgt ht a)
        (fun x ↦ (hcomm a x).symm) (y a) := by
  simp [piEquiv]

/-- The decomposition commutes with every map of the module being induced. -/
theorem piEquiv_map {N' : Type*} [AddCommGroup N'] [Module A N'] (u : N →ₗ[A] N')
    (x : he.Induction φ N) (a : ι) :
    piEquiv hg ht htg hgt hcomm (map he φ u x) a =
      map hf ψ u (piEquiv hg ht htg hgt hcomm x a) := by
  induction x using induction_on with
  | tmul b n => simp
  | add x y hx hy => simp [hx, hy]

end IsIdempotentElem.Induction
