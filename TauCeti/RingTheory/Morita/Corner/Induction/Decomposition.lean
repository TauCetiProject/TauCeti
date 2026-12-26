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

Similarly, a split complex `Be₀ → Be₁ → Be₂` of principal left ideals, given by right
multiplication by elements `a₀`, `a₁` with contracting homotopy `b₀`, `b₁` intertwining the
three maps `A → eₖBeₖ`, induces `Be₀ ⊗_A N × Be₂ ⊗_A N ≃ Be₁ ⊗_A N`
(`IsIdempotentElem.Induction.prodEquiv`). This is the tensor form of the three-term case of
`TauCeti.evenOddSpanSingletonLinearEquiv` and applies to the Serre decomposition of quiver Hecke
algebras.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., §21.
-/

public section

noncomputable section

namespace IsIdempotentElem.Induction

open scoped Pointwise

section SplittingIdentities

variable {A B : Type*} [Semiring A] [NonUnitalSemiring B]

variable {e₀ e₁ e₂ a₀ b₀ a₁ b₁ : B} {he₀ : IsIdempotentElem e₀} {he₁ : IsIdempotentElem e₁}
  {he₂ : IsIdempotentElem e₂} {φ₀ : A →+* he₀.Corner} {φ₁ : A →+* he₁.Corner}
  {φ₂ : A →+* he₂.Corner}
  (h₀ : a₀ * b₀ = e₀) (h₂ : b₁ * a₁ = e₂) (h₁ : b₀ * a₀ + a₁ * b₁ = e₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)
  (ha₀ : ∀ x, (φ₀ x).val * a₀ = a₀ * (φ₁ x).val)
  (hb₁ : ∀ x, (φ₂ x).val * b₁ = b₁ * (φ₁ x).val)

include h₀ h₁ hb ha₀ hb₁ in
/-- In a split complex, forward intertwining implies intertwining by the first homotopy. -/
theorem corner_val_mul_homotopy_of_splitting (x : A) :
    (φ₁ x).val * b₀ = b₀ * (φ₀ x).val := by
  calc
    (φ₁ x).val * b₀ = (b₀ * a₀ + a₁ * b₁) * (φ₁ x).val * b₀ := by
      rw [h₁, he₁.mul_corner_val]
    _ = b₀ * (φ₀ x).val * (a₀ * b₀) + a₁ * (φ₂ x).val * (b₁ * b₀) := by
      simp only [add_mul, mul_assoc, ← ha₀ x, ← hb₁ x]
    _ = b₀ * (φ₀ x).val := by
      rw [h₀, hb, mul_zero, add_zero, mul_assoc, he₀.corner_val_mul]

include h₂ h₁ ha ha₀ hb₁ in
/-- In a split complex, forward intertwining implies intertwining by the second differential. -/
theorem corner_val_mul_differential_of_splitting (x : A) :
    (φ₁ x).val * a₁ = a₁ * (φ₂ x).val :=
  corner_val_mul_homotopy_of_splitting h₂ ((add_comm _ _).trans h₁) ha hb₁ ha₀ x

end SplittingIdentities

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
theorem corner_val_mul_eq_mul_corner_val_of_sum_mul_eq (a : ι) (x : A) :
    (φ x).val * g a = g a * (ψ x).val := by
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
      (fun a ↦ mapCorner he φ hf ψ (g a)
        (corner_val_mul_eq_mul_corner_val_of_sum_mul_eq htg hgt hcomm a)) := by
  have hGT (a b : ι) : mapCorner he φ hf ψ (g a)
      (corner_val_mul_eq_mul_corner_val_of_sum_mul_eq htg hgt hcomm a) ∘ₗ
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
      mapCorner he φ hf ψ (g a)
        (corner_val_mul_eq_mul_corner_val_of_sum_mul_eq htg hgt hcomm a) x :=
  LinearEquiv.ofPiDecomposition_apply x a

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
  simp only [piEquiv_apply, mapCorner_map]

section Prod

variable {e₀ e₁ e₂ a₀ b₀ a₁ b₁ : B} {he₀ : IsIdempotentElem e₀} {he₁ : IsIdempotentElem e₁}
  {he₂ : IsIdempotentElem e₂} {φ₀ : A →+* he₀.Corner} {φ₁ : A →+* he₁.Corner}
  {φ₂ : A →+* he₂.Corner}
  (h₀ : a₀ * b₀ = e₀) (h₂ : b₁ * a₁ = e₂) (h₁ : b₀ * a₀ + a₁ * b₁ = e₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)
  (ha₀ : ∀ x, (φ₀ x).val * a₀ = a₀ * (φ₁ x).val)
  (hb₁ : ∀ x, (φ₂ x).val * b₁ = b₁ * (φ₁ x).val)

include h₀ h₂ h₁ ha hb in
/-- **Splitting an induced module along a split complex.** If right multiplication by `a₀`, `a₁`
is a complex `Be₀ → Be₁ → Be₂` with contracting homotopy `b₀`, `b₁` (`a₀ b₀ = e₀`,
`b₁ a₁ = e₂`, `b₀ a₀ + a₁ b₁ = e₁`, `a₀ a₁ = 0`, `b₁ b₀ = 0`), and `a₀`, `b₁` intertwine
the maps `φₖ : A → eₖBeₖ`, then `(x, z) ↦ x a₀ + z b₁` is an isomorphism
`Be₀ ⊗_A N × Be₂ ⊗_A N ≃ Be₁ ⊗_A N`, with inverse `w ↦ (w b₀, w a₁)`. -/
def prodEquiv : (he₀.Induction φ₀ N × he₂.Induction φ₂ N) ≃ₗ[B] he₁.Induction φ₁ N :=
  LinearEquiv.ofLinearMap
    ((mapCorner he₀ φ₀ he₁ φ₁ a₀ ha₀).coprod (mapCorner he₂ φ₂ he₁ φ₁ b₁ hb₁))
    ((mapCorner he₁ φ₁ he₀ φ₀ b₀
      (corner_val_mul_homotopy_of_splitting h₀ h₁ hb ha₀ hb₁)).prod
        (mapCorner he₁ φ₁ he₂ φ₂ a₁
          (corner_val_mul_differential_of_splitting h₂ h₁ ha ha₀ hb₁)))
    (hom_ext fun n ↦ by simp [← add_tmul, h₁])
    (by
      ext n
      · simp [h₀]
      · simp [ha]
      · simp [hb]
      · simp [h₂])

/-- The splitting sends `(x, z)` to `x a₀ + z b₁`. -/
@[simp]
theorem prodEquiv_apply (x : he₀.Induction φ₀ N × he₂.Induction φ₂ N) :
    prodEquiv h₀ h₂ h₁ ha hb ha₀ hb₁ x =
      mapCorner he₀ φ₀ he₁ φ₁ a₀ ha₀ x.1 + mapCorner he₂ φ₂ he₁ φ₁ b₁ hb₁ x.2 :=
  (rfl)

/-- The inverse splitting sends `w` to `(w b₀, w a₁)`. -/
@[simp]
theorem prodEquiv_symm_apply (w : he₁.Induction φ₁ N) :
    (prodEquiv h₀ h₂ h₁ ha hb ha₀ hb₁).symm w =
      (mapCorner he₁ φ₁ he₀ φ₀ b₀
        (corner_val_mul_homotopy_of_splitting h₀ h₁ hb ha₀ hb₁) w,
      mapCorner he₁ φ₁ he₂ φ₂ a₁
        (corner_val_mul_differential_of_splitting h₂ h₁ ha ha₀ hb₁) w) :=
  (rfl)

/-- The splitting commutes with every map of the module being induced. -/
theorem map_prodEquiv {N' : Type*} [AddCommGroup N'] [Module A N'] (u : N →ₗ[A] N')
    (x : he₀.Induction φ₀ N × he₂.Induction φ₂ N) :
    map he₁ φ₁ u (prodEquiv h₀ h₂ h₁ ha hb ha₀ hb₁ x) =
      prodEquiv h₀ h₂ h₁ ha hb ha₀ hb₁ (map he₀ φ₀ u x.1, map he₂ φ₂ u x.2) := by
  simp [mapCorner_map]

end Prod

end IsIdempotentElem.Induction
