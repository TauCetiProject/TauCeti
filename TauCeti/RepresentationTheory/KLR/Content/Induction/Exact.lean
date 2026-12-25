/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Central.TensorProduct
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basis
public import TauCeti.RepresentationTheory.KLR.Content.Induction
public import TauCeti.RingTheory.Morita.Corner.Induction.Exact
public import TauCeti.RingTheory.Idempotents.Corner.TensorProduct

/-!
# Induction of fixed-content quiver Hecke modules is exact

For contents `β` and `ν`, induction `Ind_{β,ν} N = R(β + ν) e(β, ν) ⊗_{R(β) ⊗ R(ν)} N`
(`TauCeti.KLR.QuiverHeckeAlgebra.inductionFunctor`) is formed with the left ideal
`R(β + ν) e(β, ν)`, a right `R(β) ⊗ R(ν)`-module through concatenation. This file proves that
this right module is free with basis the shuffle crossings `ψ_û e(β, ν)`, `u` running over the
minimal left coset representatives of `Sₙ × Sₘ` in `Sₙ₊ₘ` and `û` any reduced expression of `u`
(`TauCeti.KLR.QuiverHeckeAlgebra.inductionBimoduleShuffleBasis`). Consequently induction is exact
(`TauCeti.KLR.QuiverHeckeAlgebra.inductionFunctor_map_exact`): it preserves exact sequences and
injections. Through the `Module.Free` instance on `R(β + ν) e(β, ν)`, the general instance
for induction into a corner shows that it preserves finite limits.

The basis is the fixed-content form of the freeness of `Rₙ₊ₘ` over `Rₙ ⊗ Rₘ`
(`TauCeti.KLR.QuiverHeckeAlgebra.shuffleConcatEquiv`). An element `z` of `R(β + ν) e(β, ν)` has
shuffle coordinates `x_u ∈ Rₙ ⊗ Rₘ` with `x_u (e(β) ⊗ e(ν)) = x_u`. Since content idempotents
are central, `e(β) ⊗ e(ν)` is central, so `x_u` lies in the corner
`(e(β) ⊗ e(ν)) (Rₙ ⊗ Rₘ) (e(β) ⊗ e(ν))`, the image of `R(β) ⊗ R(ν)`. That image is a copy of
`R(β) ⊗ R(ν)`, because the compressions `Rₙ → R(β)` and `Rₘ → R(ν)` retract the inclusions.

Everything holds over every commutative coefficient ring and for all parameters; the colour set
is finite, as for the concatenation maps.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.inductionBimoduleShuffleBasis`: the basis `ψ_û e(β, ν)` of
  `R(β + ν) e(β, ν)` as a right `R(β) ⊗ R(ν)`-module.
* `TauCeti.KLR.QuiverHeckeAlgebra.inductionFunctor_map_exact`: induction sends exact sequences to
  exact sequences.
* `TauCeti.KLR.QuiverHeckeAlgebra.inductionFunctor_map_injective`: induction preserves injections.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.16 and §2.6.
* R. Rouquier, *2-Kac–Moody algebras*, Proposition 3.12.
-/

public section

noncomputable section

open CategoryTheory MulOpposite
open scoped TensorProduct

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u₁ u₂ w

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n m : ℕ} {β ν : I →₀ ℕ}

/-! ### The shuffle basis of `R(β + ν) e(β, ν)` -/

variable (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))

/-- The shuffle crossing `ψ_(ω u) e(β, ν)`, as an element of the induction bimodule
`R(β + ν) e(β, ν)`. -/
private def shuffleVector
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    (isIdempotentElem_contentConcatIdempotent P n m β ν).InductionBimodule
      (A := (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)
      (contentConcat P n m β ν) :=
  IsIdempotentElem.InductionBimodule.mk
    ((isIdempotentElem_contentIdempotent (β + ν)).compress ((ω u).map psi).prod)

private theorem val_val_shuffleVector
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    (shuffleVector (P := P) (β := β) (ν := ν) ω u).val.val =
      ((ω u).map psi).prod * concatIdempotent P n m β ν := by
  rw [shuffleVector, IsIdempotentElem.InductionBimodule.val_mk,
    IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress_of_commute
      _ ((isMulCentral_contentIdempotent (β + ν)).comm _),
    val_contentConcatIdempotent, (isMulCentral_contentIdempotent (β + ν)).comm, mul_assoc,
    contentIdempotent_add_mul_concatIdempotent]

open scoped Classical in
/-- A right linear combination of the shuffle crossings, read in `Rₙ₊ₘ`, is the shuffle expansion
of the images of its coefficients in `Rₙ ⊗ Rₘ`. -/
private theorem val_val_sum_smul_shuffleVector
    (g : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)ᵐᵒᵖ) :
    (∑ u, g u • shuffleVector (P := P) (β := β) (ν := ν) ω u).val.val =
      shuffleConcatMap P ω fun u ↦ TensorProduct.map
        (isIdempotentElem_contentIdempotent β).cornerValLinearMap
        (isIdempotentElem_contentIdempotent ν).cornerValLinearMap (g u).unop := by
  rw [shuffleConcatMap_apply, ← IsIdempotentElem.InductionBimodule.coe_toIdeal, map_sum,
    Submodule.coe_sum, IsIdempotentElem.Corner.val_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [IsIdempotentElem.InductionBimodule.coe_toIdeal, ← op_unop (g u),
    IsIdempotentElem.InductionBimodule.val_op_smul, IsIdempotentElem.Corner.val_mul,
    val_val_shuffleVector, unop_op, AlgHom.coe_toRingHom]
  rw [mul_assoc, concatIdempotent_mul_corner_val, val_val_contentConcat]

variable (P β ν)
variable (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u)

/-- **`R(β + ν) e(β, ν)` is free as a right `R(β) ⊗ R(ν)`-module on the shuffle crossings.** For
any choice of reduced expressions `ω u` of the `(n, m)`-shuffles `u`, the elements
`ψ_(ω u) e(β, ν)` form a basis of the induction bimodule over `(R(β) ⊗ R(ν))ᵐᵒᵖ`, acting on the
right through concatenation. -/
def inductionBimoduleShuffleBasis :
    Module.Basis {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
      ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)ᵐᵒᵖ
      ((isIdempotentElem_contentConcatIdempotent P n m β ν).InductionBimodule
        (A := (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
          (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)
        (contentConcat P n m β ν)) :=
  Module.Basis.mk (v := shuffleVector (P := P) (β := β) (ν := ν) ω)
    (by
      classical
      rw [Fintype.linearIndependent_iffₛ]
      intro f g hfg u
      have h := congrArg (fun x ↦ x.val.val) hfg
      simp only [val_val_sum_smul_shuffleVector] at h
      have hu := congrFun ((shuffleConcatMap_bijective (P := P) ω hω hprod).injective h) u
      exact unop_injective (IsIdempotentElem.map_cornerValLinearMap_injective _ _ hu))
    (fun b _ ↦ by
      classical
      set x := (shuffleConcatEquiv P ω hω hprod).symm b.val.val
      have hb : b.val.val * concat P n m (contentIdempotent β ⊗ₜ[k] contentIdempotent ν) =
          b.val.val := by
        rw [← concatIdempotent_def, ← val_contentConcatIdempotent,
          ← IsIdempotentElem.Corner.val_mul, IsIdempotentElem.InductionBimodule.val_mul_self]
      have hx : ∀ u, x u * (contentIdempotent β ⊗ₜ[k] contentIdempotent ν) = x u := fun u ↦
        (congrFun (shuffleConcatEquiv_symm_mul_concat ω hω hprod _ _) u).symm.trans
          (by rw [hb])
      refine (Submodule.mem_span_range_iff_exists_fun _).mpr
        ⟨fun u ↦ op (TensorProduct.map (isIdempotentElem_contentIdempotent β).compressLinearMap
          (isIdempotentElem_contentIdempotent ν).compressLinearMap (x u)), ?_⟩
      refine IsIdempotentElem.InductionBimodule.ext (Subtype.ext ?_)
      rw [val_val_sum_smul_shuffleVector]
      simp only [unop_op, IsIdempotentElem.map_cornerValLinearMap_map_compressLinearMap,
        (Subalgebra.mem_center_iff.mp (Algebra.TensorProduct.tmul_mem_center
          (contentIdempotent_mem_center β) (contentIdempotent_mem_center ν)) _).symm, hx]
      rw [← shuffleConcatEquiv_apply ω hω hprod, LinearEquiv.apply_symm_apply])

/-- The basis vector of `inductionBimoduleShuffleBasis` at `u` is `ψ_(ω u) e(β, ν)`. -/
@[simp]
theorem val_val_inductionBimoduleShuffleBasis
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    (inductionBimoduleShuffleBasis P β ν ω hω hprod u).val.val =
      ((ω u).map psi).prod * concatIdempotent P n m β ν := by
  rw [inductionBimoduleShuffleBasis, Module.Basis.mk_apply, val_val_shuffleVector]

/-- Right multiplication of a shuffle basis vector is crossing multiplication by the
concatenated coefficient in `Rₙ₊ₘ`. -/
theorem val_val_smul_inductionBimoduleShuffleBasis
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (t : ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)ᵐᵒᵖ) :
    (t • inductionBimoduleShuffleBasis P β ν ω hω hprod u).val.val =
      ((ω u).map psi).prod * (contentConcat P n m β ν t.unop).val.val := by
  rw [← op_unop t, IsIdempotentElem.InductionBimodule.val_op_smul,
    IsIdempotentElem.Corner.val_mul, val_val_inductionBimoduleShuffleBasis, mul_assoc,
    concatIdempotent_mul_corner_val, unop_op, AlgHom.coe_toRingHom]

open scoped Classical in
/-- A linear combination of the shuffle basis vectors, read in `Rₙ₊ₘ`, is the sum of the
shuffle crossings times the concatenated coefficients. -/
theorem val_val_sum_smul_inductionBimoduleShuffleBasis
    (g : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
      ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)ᵐᵒᵖ) :
    (∑ u, g u • inductionBimoduleShuffleBasis P β ν ω hω hprod u).val.val =
      ∑ u, ((ω u.val).map psi).prod * (contentConcat P n m β ν (g u).unop).val.val := by
  rw [← IsIdempotentElem.InductionBimodule.coe_toIdeal, map_sum, Submodule.coe_sum,
    IsIdempotentElem.Corner.val_sum]
  simp only [IsIdempotentElem.InductionBimodule.coe_toIdeal,
    val_val_smul_inductionBimoduleShuffleBasis]

/-- The shuffle-basis coordinates, included into the all-content tensor product, are the
coordinates of `shuffleConcatEquiv`. -/
theorem inductionBimoduleShuffleBasis_repr
    (z : (isIdempotentElem_contentConcatIdempotent P n m β ν).InductionBimodule
      (A := (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)
      (contentConcat P n m β ν))
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    TensorProduct.map (isIdempotentElem_contentIdempotent β).cornerValLinearMap
      (isIdempotentElem_contentIdempotent ν).cornerValLinearMap
      ((inductionBimoduleShuffleBasis P β ν ω hω hprod).repr z u).unop =
        (shuffleConcatEquiv P ω hω hprod).symm z.val.val u := by
  classical
  have h := congrArg (fun x ↦ x.val.val)
    ((inductionBimoduleShuffleBasis P β ν ω hω hprod).sum_repr z)
  simp only [inductionBimoduleShuffleBasis, Module.Basis.mk_apply,
    val_val_sum_smul_shuffleVector] at h
  rw [← shuffleConcatEquiv_apply ω hω hprod] at h
  exact congrFun ((shuffleConcatEquiv P ω hω hprod).injective
    (h.trans ((shuffleConcatEquiv P ω hω hprod).apply_symm_apply z.val.val).symm)) u

instance : Module.Free
    ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)ᵐᵒᵖ
    ((isIdempotentElem_contentConcatIdempotent P n m β ν).InductionBimodule
      (A := (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)
      (contentConcat P n m β ν)) :=
  .of_basis (inductionBimoduleShuffleBasis P β ν (permCoxeterSystem (n + m)).reducedWord
    (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u))

/-! ### Exactness of induction -/

variable {P β ν}

/-- **Induction is exact.** `Ind_{β,ν}` sends exact sequences of `R(β) ⊗ R(ν)`-modules to exact
sequences of `R(β + ν)`-modules. -/
theorem inductionFunctor_map_exact
    (S : ShortComplex (ModuleCat.{w} ((isIdempotentElem_contentIdempotent (P := P) (n := n)
      β).Corner ⊗[k] (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)))
    (hS : S.Exact) : (S.map (inductionFunctor.{u₁, u₂, w} P n m β ν)).Exact :=
  IsIdempotentElem.Induction.functor_map_exact S hS

/-- Induction `Ind_{β,ν}` preserves injections. -/
theorem inductionFunctor_map_injective
    {N N' : ModuleCat.{w} ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)}
    {g : N ⟶ N'} (hg : Function.Injective g) :
    Function.Injective ((inductionFunctor.{u₁, u₂, w} P n m β ν).map g) :=
  IsIdempotentElem.Induction.map_injective hg

end TauCeti.KLR.QuiverHeckeAlgebra
