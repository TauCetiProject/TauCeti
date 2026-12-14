/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.LinearAlgebra.Pi.Decomposition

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

variable {he hf φ ψ} {ι : Type*} [Fintype ι] [DecidableEq ι] {g t : ι → B}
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

include htg hgt hcomm in
/-- The maps `b ⊗ n ↦ bgₐ ⊗ n` and `b ⊗ n ↦ btₐ ⊗ n` of a matrix-unit splitting decompose the
induced module into a finite product. -/
theorem isPiDecomposition_mapCorner :
    LinearMap.IsPiDecomposition (R := B) (A := fun _ : ι ↦ hf.Induction ψ N)
      (fun a ↦ mapCorner hf ψ he φ (t a) fun x ↦ (hcomm a x).symm)
      (fun a ↦ mapCorner he φ hf ψ (g a) (mul_g_eq_g_mul htg hgt hcomm a)) := by
  have hGT (a b : ι) : mapCorner he φ hf ψ (g a) (mul_g_eq_g_mul htg hgt hcomm a) ∘ₗ
      mapCorner (N := N) hf ψ he φ (t b) (fun x ↦ (hcomm b x).symm) =
        if a = b then LinearMap.id else 0 := hom_ext fun n ↦ by
    by_cases h : a = b <;> simp [htg, h, eq_comm]
  refine ⟨fun a ↦ by simpa using hGT a a, fun a b hab ↦ by simpa [hab] using hGT a b, ?_⟩
  refine hom_ext fun n ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, mapCorner_tmul, one_mul,
    LinearMap.id_apply]
  -- The tensor is additive in its first factor, so the matrix-unit sum contracts to `e`.
  calc
    ∑ a, tmul he φ (g a * t a) n = ∑ a, (g a * t a) • tmul he φ 1 n :=
      Finset.sum_congr rfl fun a _ ↦ tmul_eq_smul_one_tmul _ _
    _ = tmul he φ 1 n := by rw [← Finset.sum_smul, hgt, smul_tmul, mul_one, tmul_self]

/-- A matrix-unit splitting of the inducing idempotent gives a finite direct-power
splitting of every induced module. The maps are `b ⊗ n ↦ (bgₐ ⊗ n)ₐ` and
`(bₐ ⊗ nₐ)ₐ ↦ ∑ₐ bₐtₐ ⊗ nₐ`. -/
def piEquiv : he.Induction φ N ≃ₗ[B] (ι → hf.Induction ψ N) :=
  LinearEquiv.ofPiDecomposition (isPiDecomposition_mapCorner htg hgt hcomm)

/-- Each coordinate of the decomposition multiplies the first tensor factor by the
corresponding matrix unit. -/
@[simp]
theorem piEquiv_apply (x : he.Induction φ N) (a : ι) :
    piEquiv htg hgt hcomm x a =
      mapCorner he φ hf ψ (g a) (mul_g_eq_g_mul htg hgt hcomm a) x :=
  LinearEquiv.ofPiDecomposition_apply x a

/-- On a pure tensor the decomposition multiplies by the corresponding matrix unit. -/
theorem piEquiv_tmul (b : B) (n : N) (a : ι) :
    piEquiv htg hgt hcomm (tmul he φ b n) a = tmul hf ψ (b * g a) n :=
  (LinearEquiv.ofPiDecomposition_apply _ a).trans (mapCorner_tmul _ _ _ _)

/-- The inverse decomposition multiplies each summand by its reverse matrix unit and sums. -/
@[simp]
theorem piEquiv_symm_apply (y : ι → hf.Induction ψ N) :
    (piEquiv htg hgt hcomm).symm y =
      ∑ a, mapCorner hf ψ he φ (t a) (fun x ↦ (hcomm a x).symm) (y a) :=
  LinearEquiv.ofPiDecomposition_symm_apply y

/-- The decomposition commutes with every map of the module being induced. -/
theorem piEquiv_map {N' : Type*} [AddCommGroup N'] [Module A N'] (u : N →ₗ[A] N')
    (x : he.Induction φ N) (a : ι) :
    piEquiv htg hgt hcomm (map he φ u x) a = map hf ψ u (piEquiv htg hgt hcomm x a) := by
  rw [piEquiv_apply, piEquiv_apply]
  induction x using induction_on with
  | tmul b n => simp
  | add x y hx hy => simp [hx, hy]

end IsIdempotentElem.Induction
