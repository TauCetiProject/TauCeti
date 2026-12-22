/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Content.Scalars

/-!
# Polynomial scalars in `R(ν)` for arbitrary colour sets

For an arbitrary, possibly infinite, colour type `I` and a content `ν`, the fixed-content quiver
Hecke algebra `R(ν) = TauCeti.KLR.ContentQuiverHeckeAlgebra P ν` is the fixed-content corner of
the parameters restricted to the finite set `supp ν`. This file evaluates fixed-content
polynomial families, indexed by the colour sequences of content `ν` in `I`, at the dots of
`R(ν)`: a family `f` goes to `∑ᵢ fᵢ(y) e(i)`, where a sequence `i` of content `ν` is read as a
sequence with values in `supp ν` (`TauCeti.KLR.Seq.toSupport`). The evaluation is a unital
algebra homomorphism characterized by its projections to the sequence idempotents.

Invariant families `Z(ν) = TauCeti.KLR.contentPolynomialInvariants ν k` evaluate to central
elements, so `R(ν)` is a `Z(ν)`-algebra. For finitely many colours the evaluation agrees, along
`TauCeti.KLR.ContentQuiverHeckeAlgebra.algEquivCorner`, with the evaluation
`TauCeti.KLR.QuiverHeckeAlgebra.contentPolynomialFamilyMap` in the corner `e(ν) Rₙ e(ν)`, so
the comparison is linear over `Z(ν)`.

This file adapts the finite-colour development of
`TauCeti.RepresentationTheory.KLR.Content.Scalars` (`contentPolynomialFamilyMap` and its
lemmas) to arbitrary colour sets.

## Main definitions

* `TauCeti.KLR.ContentQuiverHeckeAlgebra.polynomialFamilyMap`: evaluation of fixed-content
  polynomial families at the dots of `R(ν)`.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.algebraContentPolynomialInvariants`: the central
  `Z(ν)`-algebra structure of `R(ν)`.
* `TauCeti.KLR.ContentQuiverHeckeAlgebra.linearEquivCorner`: for finitely many colours, the
  `Z(ν)`-linear comparison of `R(ν)` with the corner `e(ν) Rₙ e(ν)`.

## References

* R. Rouquier, *2-Kac–Moody algebras*, §3.2, for quiver Hecke algebras on arbitrary colour sets.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra

section Sequences

variable {I k : Type*} [CommRing k] {ν : I →₀ ℕ}

variable (ν) in
/-- Extension by zero of a fixed-content family to all support-valued sequences. -/
private def supportFamily (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    (Fin ν.degree → ν.support) → MvPolynomial (Fin ν.degree) k :=
  Function.extend Seq.toSupport f 0

private theorem supportFamily_toSupport (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    (i : Seq ν) : supportFamily ν f i.toSupport = f i :=
  Seq.toSupport_injective.extend_apply _ _ _

/-- Extending an invariant family by zero gives an invariant family on all support-valued
sequences. -/
private theorem supportFamily_mem_invariantPolynomialFamilies
    {f : Seq ν → MvPolynomial (Fin ν.degree) k} (hf : f ∈ contentPolynomialInvariants ν k) :
    supportFamily ν f ∈ invariantPolynomialFamilies ν.support (Fin ν.degree) k := by
  classical
  rw [mem_invariantPolynomialFamilies]
  intro w j
  by_cases hj : ∃ i : Seq ν, i.toSupport = j
  · obtain ⟨i, rfl⟩ := hj
    rw [← Seq.toSupport_smul, supportFamily_toSupport, supportFamily_toSupport,
      mem_contentPolynomialInvariants.mp hf w i]
  · have hj' : ¬∃ i : Seq ν, i.toSupport = j ∘ ⇑w⁻¹ := by
      rw [Seq.exists_toSupport_eq_iff, content_comp_perm, ← Seq.exists_toSupport_eq_iff]
      exact hj
    rw [supportFamily, Function.extend_apply' _ _ _ hj,
      Function.extend_apply' _ _ _ hj', Pi.zero_apply, Pi.zero_apply, map_zero]

end Sequences

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}
  (P : Parameters A k) (ν : I →₀ ℕ)

/-- The underlying function of `polynomialFamilyMap`: compress the evaluation of the extension
by zero. -/
private def polynomialFamilyMapFun (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    ContentQuiverHeckeAlgebra P ν :=
  (isIdempotentElem_contentIdempotent _).compressAlgHom k (isMulCentral_contentIdempotent _)
    (QuiverHeckeAlgebra.polynomialFamilyMap _ ν.degree (supportFamily ν f))

variable {P ν} in
private theorem polynomialFamilyMapFun_mul_e (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    (i : Seq ν) :
    (polynomialFamilyMapFun P ν f).val * e i.toSupport =
      orderedProdEval y (f i) * e i.toSupport := by
  rw [polynomialFamilyMapFun, val_compress_contentIdempotent_mul_e,
    ite_eq_left (Seq.content_toSupport i), QuiverHeckeAlgebra.polynomialFamilyMap_mul_e,
    supportFamily_toSupport]

/-- **Evaluation of fixed-content polynomial families in `R(ν)`** for an arbitrary colour type:
a family `f` of polynomials indexed by the sequences of content `ν` goes to `∑ᵢ fᵢ(y) e(i)`. -/
def polynomialFamilyMap :
    (Seq ν → MvPolynomial (Fin ν.degree) k) →ₐ[k] ContentQuiverHeckeAlgebra P ν where
  toFun := polynomialFamilyMapFun P ν
  map_one' := eq_of_forall_mul_e_eq fun i => by
    rw [polynomialFamilyMapFun_mul_e, IsIdempotentElem.Corner.val_one, contentIdempotent_mul_e,
      ite_eq_left (Seq.content_toSupport i), Pi.one_apply, orderedProdEval_one, one_mul]
  map_mul' f g := by
    rw [polynomialFamilyMapFun, polynomialFamilyMapFun, polynomialFamilyMapFun, ← map_mul,
      ← map_mul]
    congr 2
    simpa only [supportFamily, mul_zero] using Function.extend_mul Seq.toSupport f g 0 0
  map_zero' := by
    rw [polynomialFamilyMapFun, supportFamily, Function.extend_zero, map_zero, map_zero]
  map_add' f g := by
    rw [polynomialFamilyMapFun, polynomialFamilyMapFun, polynomialFamilyMapFun, ← map_add,
      ← map_add]
    congr 2
    simpa only [supportFamily, add_zero] using Function.extend_add Seq.toSupport f g 0 0
  commutes' c := eq_of_forall_mul_e_eq fun i => by
    rw [polynomialFamilyMapFun_mul_e, IsIdempotentElem.Corner.val_algebraMap, smul_mul_assoc,
      contentIdempotent_mul_e, ite_eq_left (Seq.content_toSupport i), Pi.algebraMap_apply,
      MvPolynomial.algebraMap_eq, orderedProdEval_C, Algebra.smul_def]

/-- The projection of the evaluation of a family to a sequence of content `ν` is the
corresponding polynomial evaluated at the dots. -/
@[simp]
theorem polynomialFamilyMap_mul_e (f : Seq ν → MvPolynomial (Fin ν.degree) k) (i : Seq ν) :
    (polynomialFamilyMap P ν f).val * e i.toSupport = orderedProdEval y (f i) * e i.toSupport :=
  polynomialFamilyMapFun_mul_e f i

/-- A constant family evaluates to its dot polynomial compressed to `R(ν)`. -/
@[simp]
theorem polynomialFamilyMap_const (p : MvPolynomial (Fin ν.degree) k) :
    polynomialFamilyMap P ν (fun _ => p) =
      (isIdempotentElem_contentIdempotent _).compressAlgHom k (isMulCentral_contentIdempotent _)
        (orderedProdEval y p) := by
  refine eq_of_forall_mul_e_eq fun i => ?_
  rw [polynomialFamilyMap_mul_e, IsIdempotentElem.val_compressAlgHom,
    ((isMulCentral_contentIdempotent _).comm _).eq, mul_assoc, contentIdempotent_mul_e,
    ite_eq_left (Seq.content_toSupport i)]

/-- A family supported on one sequence evaluates to the corresponding polynomial times its
sequence idempotent, compressed to `R(ν)`. -/
@[simp]
theorem polynomialFamilyMap_single (i : Seq ν) (p : MvPolynomial (Fin ν.degree) k) :
    polynomialFamilyMap P ν (Pi.single i p) =
      (isIdempotentElem_contentIdempotent _).compressAlgHom k (isMulCentral_contentIdempotent _)
        (orderedProdEval y p * e i.toSupport) := by
  classical
  refine eq_of_forall_mul_e_eq fun j => ?_
  rw [polynomialFamilyMap_mul_e, val_compress_contentIdempotent_mul_e,
    ite_eq_left (Seq.content_toSupport j), mul_assoc, e_mul_e]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.toSupport ≠ j.toSupport := Seq.toSupport_injective.ne hij
    simp [Pi.single_eq_of_ne' hij, hne]

/-- Invariant fixed-content families evaluate to central elements of `R(ν)`. -/
theorem polynomialFamilyMap_mem_center (f : contentPolynomialInvariants ν k) :
    polynomialFamilyMap P ν f.val ∈ Subalgebra.center k (ContentQuiverHeckeAlgebra P ν) :=
  Subalgebra.map_center_le_center
    ((isIdempotentElem_contentIdempotent _).compressAlgHom_surjective k
      (isMulCentral_contentIdempotent _))
    ⟨_, QuiverHeckeAlgebra.polynomialFamilyMap_mem_center
      (supportFamily_mem_invariantPolynomialFamilies f.property), rfl⟩

/-- The central scalar structure of `R(ν)` over the invariant fixed-content polynomial
families. -/
instance algebraContentPolynomialInvariants :
    Algebra (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) :=
  ((polynomialFamilyMap P ν).comp (contentPolynomialInvariants ν k).val).toRingHom.toAlgebra'
    fun f a => (Subalgebra.mem_center_iff.mp (polynomialFamilyMap_mem_center P ν f) a).symm

/-- Invariant scalars act on `R(ν)` by evaluating their polynomial families. -/
@[simp]
theorem algebraMap_contentPolynomialInvariants_apply (f : contentPolynomialInvariants ν k) :
    algebraMap (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) f =
      polynomialFamilyMap P ν f.val := (rfl)

/-- The invariant-family scalar structure extends the coefficient-ring structure. -/
instance : IsScalarTower k (contentPolynomialInvariants ν k) (ContentQuiverHeckeAlgebra P ν) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [algebraMap_contentPolynomialInvariants_apply, Subalgebra.coe_algebraMap, AlgHom.commutes]

/-- For finitely many colours, the comparison `R(ν) ≃ e(ν) Rₙ e(ν)` intertwines the two
evaluations of fixed-content polynomial families. -/
@[simp]
theorem algEquivCorner_polynomialFamilyMap [Fintype I]
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    algEquivCorner P ν (polynomialFamilyMap P ν f) = contentPolynomialFamilyMap P ν f := by
  classical
  -- Both sides are additive in `f`, so it suffices to compare single-sequence families.
  rw [← Finset.univ_sum_single f, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g := (algEquivCorner P ν).toAlgHom.comp
    ((isIdempotentElem_contentIdempotent _).compressAlgHom k (isMulCentral_contentIdempotent _))
  have hy : g ∘ y = (isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν) ∘ y := funext fun r => by
    simp only [g, Function.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      IsIdempotentElem.compressAlgHom_apply, algEquivCorner_compress_y]
  have he : g (e i.toSupport) = (isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν) (e i) := by
    simp only [g, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, IsIdempotentElem.compressAlgHom_apply,
      algEquivCorner_compress_e]
    exact congrArg _ (congrArg e (funext (Seq.coe_toSupport_apply i)))
  have hg : ∀ x, algEquivCorner P ν ((isIdempotentElem_contentIdempotent _).compressAlgHom k
      (isMulCentral_contentIdempotent _) x) = g x := fun x => by
    simp only [g, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  rw [polynomialFamilyMap_single, contentPolynomialFamilyMap_single, hg, map_mul, he,
    g.map_orderedProdEval, hy, ← AlgHom.map_orderedProdEval, ← map_mul]


variable [Fintype I]

/-- For finitely many colours, the comparison `R(ν) ≃ e(ν) Rₙ e(ν)` is linear over the invariant
fixed-content polynomial families. -/
def linearEquivCorner :
    ContentQuiverHeckeAlgebra P ν ≃ₗ[contentPolynomialInvariants ν k]
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  { (algEquivCorner P ν).toLinearEquiv with
    map_smul' f a := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
        AlgEquiv.toLinearEquiv_apply, RingHom.id_apply]
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        algebraMap_contentPolynomialInvariants_apply, algEquivCorner_polynomialFamilyMap,
        QuiverHeckeAlgebra.algebraMap_contentPolynomialInvariants_apply] }

/-- The linear comparison `R(ν) ≃ e(ν) Rₙ e(ν)` is the algebra comparison. -/
@[simp]
theorem linearEquivCorner_apply (a : ContentQuiverHeckeAlgebra P ν) :
    linearEquivCorner P ν a = algEquivCorner P ν a := (rfl)

end TauCeti.KLR.ContentQuiverHeckeAlgebra
