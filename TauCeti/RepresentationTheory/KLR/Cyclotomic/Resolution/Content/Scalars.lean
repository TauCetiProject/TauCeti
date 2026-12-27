/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Summands
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Coefficients
public import TauCeti.Algebra.Ring.Opposite

/-!
# Polynomial scalars over fixed-content cyclotomic algebras

The content summands of the partial cyclotomic modules are modules over
`R^Λ(β)ᵐᵒᵖ[T]`: compressing every coefficient of a polynomial scalar leaves its action
unchanged. The action descends along the surjective compression map because its kernel
annihilates the content summand. The descent uses Mathlib’s `RingCon.lift`
and `RingCon.quotientKerEquivOfSurjective`. These modules are finite for either presenting
term of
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

/-- Coefficientwise compression onto the opposite content corner is surjective. -/
theorem map_compressAlgHom_op_surjective : Function.Surjective (Polynomial.mapRingHom
    (((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)) := by
  apply Polynomial.map_surjective
  exact (RingHom.surjective_op_iff _).2
    ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom_surjective k
      (isMulCentral_mkAlgHom_contentIdempotent β))

private def contentPolynomialAction :
    Polynomial
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ →+*
      AddMonoid.End ContentTerm := by
  let f : FullScalars →+* Polynomial
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ :=
    Polynomial.mapRingHom
      (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)
  have hf : Function.Surjective f := map_compressAlgHom_op_surjective P Λ n β
  let g : FullScalars →+* AddMonoid.End ContentTerm :=
    Module.toAddMonoidEnd FullScalars ContentTerm
  refine ((RingCon.ker f).lift g ?_).comp
    (RingCon.quotientKerEquivOfSurjective f hf).symm.toRingHom
  intro p q hpq
  apply (RingCon.ker_apply g).mpr
  ext x
  have hx := (mem_polynomialContentSummand P Λ a n m h β hb hab ν x.val).mp x.property
  have hv := DFunLike.congr_fun
    (polynomialRightAction_blockContentProjection_eq_of_map_eq P Λ a n m h β hb hab ν p q
      ((RingCon.ker_apply f).mp hpq)) x.val
  let _ := polynomialModule P Λ a n m h hb hab
  -- The endomorphism ring hom evaluates by scalar multiplication, definitionally.
  -- Only this evaluation is reduced; the submodule and ambient actions use named lemmas.
  change (p • x : ContentTerm).val = (q • x : ContentTerm).val
  simpa only [Submodule.coe_smul, polynomialModule_smul, mul_apply_eq_comp, hx] using hv

private theorem contentPolynomialAction_mapRingHom (p : FullScalars) :
    contentPolynomialAction P Λ a n m h β hb hab ν
      (Polynomial.mapRingHom
        (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op) p) =
      Module.toAddMonoidEnd FullScalars ContentTerm p := by
  let f := Polynomial.mapRingHom
    (((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)
  let e := RingCon.quotientKerEquivOfSurjective f
    (map_compressAlgHom_op_surjective P Λ n β)
  have he : e.symm (f p) = (p : (RingCon.ker f).Quotient) := by
    apply (e.symm_apply_eq).mpr
    exact (RingCon.quotientKerEquivOfSurjective_mk f _ p).symm
  simp only [contentPolynomialAction, RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [he, RingCon.lift_coe]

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
  rw [contentPolynomialAction_mapRingHom]
  exact polynomialModule_smul P Λ a n m h hb hab p x.val

/-- On underlying terms, a compressed scalar acts as the original polynomial scalar. -/
theorem contentPolynomialModule_mapRingHom_smul (p : FullScalars) (x : ContentTerm) :
    let _ := contentPolynomialModule P Λ a n m h β hb hab ν
    let _ := polynomialModule P Λ a n m h hb hab
    (Polynomial.mapRingHom
      (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op) p • x : ContentTerm).val =
      p • x.val := by
  simp only [Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe,
    contentPolynomialModule_map_smul, polynomialModule_smul]

/-- A map between fixed-content polynomial summands descends to the content-corner
coefficients without changing its underlying function. The two summands may have different
block positions, extra-dot positions, and complementary contents. -/
def contentPolynomialLinearMap
    {a' m' : ℕ} {h' : a' + n ≤ m'} {b' : ℕ} {hb' : b' + 1 ≤ m'}
    {hab' : a' + n ≤ b' ∨ b' + 1 ≤ a'} {ν' : I →₀ ℕ}
    (f : ContentTerm →ₗ[FullScalars]
      polynomialContentSummand P Λ a' n m' h' β hb' hab' ν') :
    letI := contentPolynomialModule P Λ a n m h β hb hab ν
    letI := contentPolynomialModule P Λ a' n m' h' β hb' hab' ν'
    ContentTerm →ₗ[Polynomial
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ]
      polynomialContentSummand P Λ a' n m' h' β hb' hab' ν' := by
  letI := contentPolynomialModule P Λ a n m h β hb hab ν
  letI := contentPolynomialModule P Λ a' n m' h' β hb' hab' ν'
  refine { toFun := f, map_add' := map_add f, map_smul' := ?_ }
  intro p x
  obtain ⟨p, rfl⟩ := map_compressAlgHom_op_surjective P Λ n β p
  have hx : Polynomial.mapRingHom
      (((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op) p • x = p • x := by
    apply Subtype.ext
    rw [contentPolynomialModule_mapRingHom_smul, Submodule.coe_smul]
  rw [RingHom.id_apply, hx, f.map_smul]
  apply Subtype.ext
  rw [contentPolynomialModule_mapRingHom_smul, Submodule.coe_smul]

/-- Descending a polynomial linear map to content-corner coefficients preserves evaluation. -/
@[simp]
theorem contentPolynomialLinearMap_apply
    {a' m' : ℕ} {h' : a' + n ≤ m'} {b' : ℕ} {hb' : b' + 1 ≤ m'}
    {hab' : a' + n ≤ b' ∨ b' + 1 ≤ a'} {ν' : I →₀ ℕ}
    (f : ContentTerm →ₗ[FullScalars]
      polynomialContentSummand P Λ a' n m' h' β hb' hab' ν') (x : ContentTerm) :
    contentPolynomialLinearMap P Λ a n m h β hb hab ν f x = f x := by
  rfl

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
        exact (contentPolynomialModule_mapRingHom_smul P Λ a n (n + 1) h β hb hab ν p x).symm }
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
      (b := n) (by omega) (.inl (by omega)) ν :=
  contentPolynomialLinearMap P Λ 1 n (n + 1) (by omega) β
    (b := 0) (by omega) (.inr (by omega)) ν (contentResolutionDifferential P Λ n β ν)

/-- Changing to content-corner coefficients preserves the underlying differential. -/
@[simp]
theorem coe_contentResolutionDifferentialCorner
    (x : polynomialContentSummand P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν) :
    (contentResolutionDifferentialCorner P Λ n β ν x :
      BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) =
      resolutionDifferential P Λ n x := by
  rw [contentResolutionDifferentialCorner, contentPolynomialLinearMap_apply]
  exact coe_contentResolutionDifferential P Λ n β ν x

/-- The corner-linear differential has image equal to the kernel of the cyclotomic
projection on its target content summand. -/
theorem mem_range_contentResolutionDifferentialCorner
    (x : polynomialContentSummand P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν) :
    let _ := contentPolynomialModule P Λ 1 n (n + 1) (by omega) β
      (b := 0) (by omega) (.inr (by omega)) ν
    let _ := contentPolynomialModule P Λ 0 n (n + 1) (by omega) β
      (b := n) (by omega) (.inl (by omega)) ν
    x ∈ LinearMap.range (contentResolutionDifferentialCorner P Λ n β ν) ↔
      toCyclotomic P Λ (by omega) x.val = 0 := by
  let _ := contentPolynomialModule P Λ 1 n (n + 1) (by omega) β
    (b := 0) (by omega) (.inr (by omega)) ν
  let _ := contentPolynomialModule P Λ 0 n (n + 1) (by omega) β
    (b := n) (by omega) (.inl (by omega)) ν
  rw [← mem_range_contentResolutionDifferential P Λ n β ν, LinearMap.mem_range,
    LinearMap.mem_range]
  constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, Subtype.ext ?_⟩
  · simpa only [coe_contentResolutionDifferentialCorner, coe_contentResolutionDifferential]
      using congrArg Subtype.val hy
  · simpa only [coe_contentResolutionDifferentialCorner, coe_contentResolutionDifferential]
      using congrArg Subtype.val hy

end Resolution

end TauCeti.KLR.BlockCyclotomicModule
