/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Summands
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Coefficients
import Mathlib.RingTheory.Congruence.Hom

/-!
# Polynomial scalars over fixed-content cyclotomic algebras

The content summands of the partial cyclotomic modules are modules over
`R^Λ(β)ᵐᵒᵖ[T]`: compressing every coefficient of a polynomial scalar leaves its action
unchanged. The action descends along the surjective compression map because its kernel
annihilates the content summand. These modules are finite for either presenting term of
cyclotomic induction. The differential is linear over these smaller polynomial rings.

This places the fixed-content presentation over the coefficient ring in which the central
resolution polynomial is regular. No projectivity or injectivity assertion is needed for
this change of scalars, and all parameters and commutative coefficient rings are allowed.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11) and Theorem 4.15.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial
open CyclotomicQuiverHeckeAlgebra
  (isIdempotentElem_mkAlgHom_contentIdempotent isMulCentral_mkAlgHom_contentIdempotent)

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

section Block

variable (a n m : ℕ) (h : a + n ≤ m) (β : I →₀ ℕ)
  {b : ℕ} (hb : b + 1 ≤ m) (hab : a + n ≤ b ∨ b + 1 ≤ a) (ν : I →₀ ℕ)

local notation "FullScalars" => Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
local notation "ContentTerm" => polynomialContentSummand P Λ a n m h β hb hab ν

private theorem compression_surjective : Function.Surjective (Polynomial.mapRingHom
    (((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)) := by
  apply Polynomial.map_surjective
  intro z
  obtain ⟨x, hx⟩ := (isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom_surjective k
    (isMulCentral_mkAlgHom_contentIdempotent β) z.unop
  exact ⟨MulOpposite.op x, congrArg MulOpposite.op hx⟩

private def contentPolynomialAction :
    Polynomial
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ →+*
      AddMonoid.End ContentTerm := by
  let f : FullScalars →+* Polynomial
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ :=
    Polynomial.mapRingHom
      (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)
  have hf : Function.Surjective f := compression_surjective P Λ n β
  let g : FullScalars →+* AddMonoid.End ContentTerm :=
    Module.toAddMonoidEnd FullScalars ContentTerm
  refine ((RingCon.ker f).lift g ?_).comp
    (RingCon.quotientKerEquivOfSurjective f hf).symm.toRingHom
  intro p q hpq
  ext x
  have hx := (mem_polynomialContentSummand P Λ a n m h β hb hab ν x.val).mp x.property
  have hv := DFunLike.congr_fun
    (polynomialRightAction_blockContentProjection_eq_of_map_eq P Λ a n m h β hb hab ν p q hpq)
    x.val
  let _ := polynomialModule P Λ a n m h hb hab
  -- Forget the submodule and endomorphism coercions to expose the ambient scalar action.
  change p • x.val = q • x.val
  simp only [polynomialModule_smul]
  simpa only [mul_apply_eq_comp, hx] using hv

/-- The fixed-content summand as a module over polynomials with coefficients in the opposite
content corner. Coefficient compression of the original scalar recovers its action. -/
@[instance_reducible]
def contentPolynomialModule : Module (Polynomial
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ)
    ContentTerm :=
  Module.compHom ContentTerm (contentPolynomialAction P Λ a n m h β hb hab ν)

/-- Compressed polynomial scalars act by the original strand-count polynomial action.
Surjectivity of coefficient compression makes this formula characterize the new action. -/
@[simp]
theorem contentPolynomialModule_map_smul (p : FullScalars) (x : ContentTerm) :
    let _ := contentPolynomialModule P Λ a n m h β hb hab ν
    (p.map (↑((isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := n) (Λ := Λ) β).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent β)) :
      CyclotomicQuiverHeckeAlgebra P n Λ →+*
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := n) (Λ := Λ) β).Corner).op • x : ContentTerm).val =
      polynomialRightAction P Λ a n m h hb hab p x.val := by
  simp only [← AlgHom.toRingHom_eq_coe, ← Polynomial.coe_mapRingHom]
  -- The new module is the pullback of evaluation of its descended endomorphism action.
  change ((contentPolynomialAction P Λ a n m h β hb hab ν _) x).val = _
  unfold contentPolynomialAction
  dsimp only
  rw [RingHom.comp_apply]
  rw [← RingCon.quotientKerEquivOfSurjective_mk _ (compression_surjective P Λ n β) p]
  simp only [RingEquiv.toRingHom_eq_coe]
  erw [RingEquiv.symm_apply_apply, RingCon.lift_coe]
  exact polynomialModule_smul P Λ a n m h hb hab p x.val

end Block

/-- The fixed-content presenting terms are finite over polynomials with coefficients in the
opposite content corner, including when that corner is the zero ring. -/
theorem finite_contentPolynomialModule (a n : ℕ) (h : a + n ≤ n + 1) (β : I →₀ ℕ)
    {b : ℕ} (hb : b + 1 ≤ n + 1) (hab : a + n ≤ b ∨ b + 1 ≤ a) (ν : I →₀ ℕ) :
    let _ := contentPolynomialModule P Λ a n (n + 1) h β hb hab ν
    Module.Finite (Polynomial
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ)
      (polynomialContentSummand P Λ a n (n + 1) h β hb hab ν) := by
  let _ := finite_polynomialContentSummand P Λ a n h β hb hab ν
  let _ := contentPolynomialModule P Λ a n (n + 1) h β hb hab ν
  let _ := polynomialModule P Λ a n (n + 1) h hb hab
  let f : polynomialContentSummand P Λ a n (n + 1) h β hb hab ν →ₛₗ[
      Polynomial.mapRingHom
        (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)]
      polynomialContentSummand P Λ a n (n + 1) h β hb hab ν :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun p x => by
        apply Subtype.ext
        simp only [Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe]
        rw [contentPolynomialModule_map_smul]
        exact polynomialModule_smul P Λ a n (n + 1) h hb hab p x.val }
  exact Module.Finite.of_surjective f (fun x => ⟨x, rfl⟩)

section Resolution

variable (n : ℕ) (β ν : I →₀ ℕ)

/-- The differential of the fixed-content induction presentation, linear over polynomials
with coefficients in the opposite smaller cyclotomic content algebra. -/
def contentResolutionDifferentialCorner :
    letI := contentPolynomialModule P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν
    letI := contentPolynomialModule P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν
    polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν →ₗ[Polynomial
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ]
    polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν := by
  letI := contentPolynomialModule P Λ 1 n (n + 1) (by omega) β
    (b := 0) (by omega) (.inr (by omega)) ν
  letI := contentPolynomialModule P Λ 0 n (n + 1) (by omega) β
    (b := n) (by omega) (.inl (by omega)) ν
  refine
    { toFun := contentResolutionDifferential P Λ n β ν
      map_add' := map_add _
      map_smul' := ?_ }
  intro p x
  obtain ⟨p, rfl⟩ := compression_surjective P Λ n β p
  apply Subtype.ext
  simp only [Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe]
  rw [RingHom.id_apply, coe_contentResolutionDifferential, contentPolynomialModule_map_smul,
    contentPolynomialModule_map_smul, coe_contentResolutionDifferential]
  exact resolutionDifferential_polynomialRightAction P Λ n p x.val

/-- Changing to content-corner coefficients preserves the underlying differential. -/
@[simp]
theorem coe_contentResolutionDifferentialCorner
    (x : polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν) :
    (contentResolutionDifferentialCorner P Λ n β ν x :
      BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) =
      resolutionDifferential P Λ n x := by
  exact coe_contentResolutionDifferential P Λ n β ν x

end Resolution

end TauCeti.KLR.BlockCyclotomicModule
