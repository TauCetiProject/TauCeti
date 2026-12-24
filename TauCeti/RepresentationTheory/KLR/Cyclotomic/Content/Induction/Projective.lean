/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Concatenation
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Projective
public import TauCeti.RingTheory.Morita.Corner.Induction

/-!
# Projectivity of fixed-content cyclotomic induction bimodules

Cyclotomic induction from content `β` to content `β + ν` tensors with the bimodule
`R^Λ(β + ν)e(β,ν)`, on which `R^Λ(β)` acts on the right through the initial strands
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.inductionFunctor`). This file proves that it is a
projective right `R^Λ(β)`-module
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_inductionBimodule`). For `ν = αᵢ` this is
Kang–Kashiwara's Theorem 4.5 in its fixed-content form: `R^Λ(β + αᵢ)e(β,i)` is projective over
`R^Λ(β)`. It is an instance, since it is the input for exactness of the functor `Fᵢ`: tensoring
with a projective right module is exact
(`TauCeti.BalancedTensorProduct.lTensor_exact_of_projective`).

The summed form, that `R^Λₘ` is projective as a right `R^Λₙ`-module for `n ≤ m`, is
`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_initialBlockModule_of_le`. The idempotent
`e(β,ν)` commutes with the initial-block image of `R^Λₙ`
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.commute_concatIdempotent_initialBlockMap`), so right
multiplication by it splits off `R^Λₙ₊ₘ e(β,ν)` as a right `R^Λₙ`-linear direct summand of
`R^Λₙ₊ₘ`. On this summand the right action factors through the compression `R^Λₙ → R^Λ(β)`, and
projectivity descends along that surjection.

Everything holds over every commutative coefficient ring and for all parameters, with finitely
many colours. For an arbitrary colour type the fixed-content algebras are those of the data
restricted to the finite support of `β + ν`, to which this result applies.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.5 and Corollary 4.6.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open MulOpposite QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n m : ℕ) (β ν : I →₀ ℕ)

/-- The block projection `e(β,ν)` commutes with every element placed on the initial strands. -/
theorem commute_concatIdempotent_initialBlockMap (w : CyclotomicQuiverHeckeAlgebra P n Λ) :
    Commute (concatIdempotent P Λ n m β ν) (initialBlockMap P Λ n (n + m) (by omega) w) := by
  rw [concatIdempotent_def]
  exact (((isMulCentral_mkAlgHom_contentIdempotent β).comm w).map _).mul_left
    (commute_initialBlockMap_finalBlockMap P Λ n m w _).symm

/-- The block projection `e(β,ν)` absorbs the initial-block image of the content projection
`e(β)`. -/
@[simp]
theorem concatIdempotent_mul_mkAlgHom_blockMap_contentIdempotent :
    concatIdempotent P Λ n m β ν *
        mkAlgHom (blockMap P 0 n (n + m) (by omega) (contentIdempotent β)) =
      concatIdempotent P Λ n m β ν := by
  rw [← initialBlockMap_mkAlgHom (by omega),
    (commute_concatIdempotent_initialBlockMap P Λ n m β ν _).eq, concatIdempotent_def,
    ← mul_assoc, ← map_mul, (isIdempotentElem_mkAlgHom_contentIdempotent β).eq]

variable {P Λ n m β ν}

/-- Elements of the induction bimodule `R^Λ(β + ν)e(β,ν)` are fixed by right multiplication by
`e(β,ν)` in `R^Λₙ₊ₘ`. -/
@[simp]
theorem val_val_inductionBimodule_mul_concatIdempotent
    (x : (isIdempotentElem_contentConcatIdempotent P Λ n m β ν).InductionBimodule
      (RingHomClass.toRingHom (contentInductionMap P Λ n m β ν))) :
    x.val.val * concatIdempotent P Λ n m β ν = x.val.val := by
  have h := congrArg Subtype.val (IsIdempotentElem.InductionBimodule.val_mul_self x)
  rwa [IsIdempotentElem.Corner.val_mul, val_contentConcatIdempotent] at h

/-- In the induction bimodule `R^Λ(β + ν)e(β,ν)`, an element `b` of `R^Λ(β)` acts on the right
by multiplication by its initial-block image in `R^Λₙ₊ₘ`. -/
theorem val_val_op_smul_inductionBimodule
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Corner)
    (x : (isIdempotentElem_contentConcatIdempotent P Λ n m β ν).InductionBimodule
      (RingHomClass.toRingHom (contentInductionMap P Λ n m β ν))) :
    (op b • x).val.val = x.val.val * initialBlockMap P Λ n (n + m) (by omega) b.val := by
  rw [IsIdempotentElem.InductionBimodule.val_op_smul, IsIdempotentElem.Corner.val_mul,
    RingHom.coe_coe, val_contentInductionMap_apply, IsIdempotentElem.val_compressAlgHom,
    mkAlgHom_contentIdempotent_mul_val_contentInitialBlockMap,
    ← (commute_concatIdempotent_initialBlockMap P Λ n m β ν _).eq, ← mul_assoc,
    val_val_inductionBimodule_mul_concatIdempotent]

/-- In the induction bimodule `R^Λ(β + ν)e(β,ν)`, the compression of `z ∈ R^Λₙ` to `R^Λ(β)` acts
on the right by multiplication by the initial-block image of `z` itself. -/
theorem val_val_op_compressAlgHom_smul_inductionBimodule (z : CyclotomicQuiverHeckeAlgebra P n Λ)
    (x : (isIdempotentElem_contentConcatIdempotent P Λ n m β ν).InductionBimodule
      (RingHomClass.toRingHom (contentInductionMap P Λ n m β ν))) :
    (op ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom ℕ
        (isMulCentral_mkAlgHom_contentIdempotent β) z) • x).val.val =
      x.val.val * initialBlockMap P Λ n (n + m) (by omega) z := by
  have hx : x.val.val * initialBlockMap P Λ n (n + m) (by omega)
      (mkAlgHom (contentIdempotent β)) = x.val.val := by
    conv_lhs => rw [← val_val_inductionBimodule_mul_concatIdempotent x, mul_assoc,
      initialBlockMap_mkAlgHom, concatIdempotent_mul_mkAlgHom_blockMap_contentIdempotent]
    exact val_val_inductionBimodule_mul_concatIdempotent x
  rw [val_val_op_smul_inductionBimodule, IsIdempotentElem.val_compressAlgHom, map_mul,
    ← mul_assoc, hx]

/-- The induction bimodule `R^Λ(β + ν)e(β,ν)` is projective as a right `R^Λₙ`-module through the
compression `R^Λₙ → R^Λ(β)`: right multiplication by `e(β,ν)` splits it off `R^Λₙ₊ₘ`. -/
private theorem projective_compHom_inductionBimodule :
    letI := Module.compHom
      ((isIdempotentElem_contentConcatIdempotent P Λ n m β ν).InductionBimodule
        (RingHomClass.toRingHom (contentInductionMap P Λ n m β ν)))
      ((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).compressAlgHom ℕ
        (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op
    Module.Projective (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      ((isIdempotentElem_contentConcatIdempotent P Λ n m β ν).InductionBimodule
        (RingHomClass.toRingHom (contentInductionMap P Λ n m β ν))) := by
  let hf := isIdempotentElem_contentConcatIdempotent P Λ n m β ν
  let φ := RingHomClass.toRingHom (contentInductionMap P Λ n m β ν)
  let hB := isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n + m) (Λ := Λ) (β + ν)
  let hcB := isMulCentral_mkAlgHom_contentIdempotent (P := P) (n := n + m) (Λ := Λ) (β + ν)
  let _ : Module (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ (hf.InductionBimodule φ) :=
    Module.compHom _ ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom ℕ
        (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op
  let _ := initialBlockModule P Λ n (n + m) (by omega)
  have := projective_initialBlockModule_of_le P Λ (Nat.le_add_right n m)
  have hsmul (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) (x : hf.InductionBimodule φ) :
      (z • x).val.val = x.val.val * initialBlockMap P Λ n (n + m) (by omega) z.unop := by
    rw [MulAction.compHom_smul_def]
    exact val_val_op_compressAlgHom_smul_inductionBimodule z.unop x
  have hext {x y : hf.InductionBimodule φ} (h : x.val.val = y.val.val) : x = y :=
    IsIdempotentElem.InductionBimodule.ext (Subtype.ext h)
  have hval (y : CyclotomicQuiverHeckeAlgebra P (n + m) Λ) :
      (IsIdempotentElem.InductionBimodule.mk (hB.compressAlgHom k hcB y) :
        hf.InductionBimodule φ).val.val =
        mkAlgHom (contentIdempotent (β + ν)) * y * concatIdempotent P Λ n m β ν := by
    rw [IsIdempotentElem.InductionBimodule.val_mk, IsIdempotentElem.Corner.val_mul,
      IsIdempotentElem.val_compressAlgHom, val_contentConcatIdempotent]
  -- The inclusion into `R^Λₙ₊ₘ` and its retraction `y ↦ e(β + ν) y e(β,ν)`.
  let i : hf.InductionBimodule φ →ₗ[(CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
      CyclotomicQuiverHeckeAlgebra P (n + m) Λ :=
    { toFun x := x.val.val
      map_add' x y := by
        rw [IsIdempotentElem.InductionBimodule.val_add, IsIdempotentElem.Corner.val_add]
      map_smul' z x := by rw [hsmul, RingHom.id_apply, initialBlockModule_smul] }
  let p : CyclotomicQuiverHeckeAlgebra P (n + m) Λ →ₗ[(CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
      hf.InductionBimodule φ :=
    { toFun y := .mk (hB.compressAlgHom k hcB y)
      map_add' y y' := by rw [map_add, IsIdempotentElem.InductionBimodule.mk_add]
      map_smul' z y := hext (by
        rw [hsmul, hval, hval, RingHom.id_apply, initialBlockModule_smul]
        simp only [mul_assoc, (commute_concatIdempotent_initialBlockMap P Λ n m β ν _).eq]) }
  refine .of_split i p (LinearMap.ext fun x => hext ?_)
  rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, AddHom.coe_mk, hval, hB.mul_corner_val,
    val_val_inductionBimodule_mul_concatIdempotent]

/-- **Kang–Kashiwara, Theorem 4.5, fixed-content form.** With finitely many colours, the
induction bimodule `R^Λ(β + ν)e(β,ν)` is projective as a right `R^Λ(β)`-module, the smaller
algebra acting through the initial strands. For `ν = αᵢ` this is the projectivity of
`R^Λ(β + αᵢ)e(β,i)` over `R^Λ(β)`. It holds over every commutative ring and for all
parameters. -/
instance projective_inductionBimodule :
    Module.Projective
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) β).Cornerᵐᵒᵖ
      ((isIdempotentElem_contentConcatIdempotent P Λ n m β ν).InductionBimodule
        (RingHomClass.toRingHom (contentInductionMap P Λ n m β ν))) :=
  IsIdempotentElem.projective_op_corner_of_projective_compHom _
    (isMulCentral_mkAlgHom_contentIdempotent β) _ projective_compHom_inductionBimodule

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
