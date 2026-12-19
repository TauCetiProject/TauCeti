/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Noetherian
public import TauCeti.RepresentationTheory.KLR.Polynomial.Content

/-!
# Polynomial scalars in fixed-content quiver Hecke algebras

Evaluate a polynomial family on sequences of content `ν` in the corner algebra `R(ν)`.
The evaluation is a unital algebra homomorphism, characterized by its projections to
sequence idempotents. It is compatible with compression of the all-sequence polynomial map.

Invariant families evaluate to central elements. They therefore act as scalars on `R(ν)`,
and `R(ν)` is finite over this invariant algebra. These constructions use only the
presentation and spanning theorem, over arbitrary commutative coefficient rings and for
all parameters. Identifying this scalar algebra with the entire centre requires
faithfulness of the polynomial representation.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

open _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)

private def sequenceOfContent (i : Fin ν.degree → I) (h : content i = ν) : Seq ν :=
  Seq.ofCounts i fun c => by rw [← content_apply, h]

omit [Fintype I] in
@[simp]
private theorem coe_sequenceOfContent (i : Fin ν.degree → I) (h : content i = ν) :
    (sequenceOfContent ν i h : Fin ν.degree → I) = i :=
  funext fun r => Seq.ofCounts_apply _ _ r

private def extendContentFamily (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k :=
  fun i => if h : content i = ν then f (sequenceOfContent ν i h) else 0

omit [Fintype I] in
private theorem extendContentFamily_apply (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    (i : Seq ν) : extendContentFamily ν f i = f i := by
  have hi : content (i : Fin ν.degree → I) = ν := by
    ext c
    rw [content_apply, i.card_filter_apply_eq]
  simp only [extendContentFamily, hi, dite_eq_left]
  exact congrArg f (Seq.ext fun r => by simp [sequenceOfContent])

private theorem polynomialFamilyMap_extend_one :
    polynomialFamilyMap P ν.degree (extendContentFamily ν 1) = contentIdempotent ν := by
  apply eq_of_forall_mul_e_eq
  intro i
  rw [polynomialFamilyMap_mul_e, contentIdempotent_mul_e]
  by_cases hi : content i = ν <;> simp [extendContentFamily, hi]

/-- Evaluate a fixed-content polynomial family at the dots in the content corner. -/
def contentPolynomialFamilyMap : (Seq ν → MvPolynomial (Fin ν.degree) k) →ₐ[k]
    (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner where
  toFun f := (isIdempotentElem_contentIdempotent ν).compressAlgHom k
    (isMulCentral_contentIdempotent ν) (polynomialFamilyMap P ν.degree (extendContentFamily ν f))
  map_one' := by rw [polynomialFamilyMap_extend_one, IsIdempotentElem.compressAlgHom_self]
  map_mul' f g := by
    rw [← map_mul, ← map_mul]
    congr 2
    funext i
    by_cases hi : content i = ν <;> simp [extendContentFamily, hi]
  map_zero' := by
    have h : extendContentFamily ν (0 : Seq ν → MvPolynomial (Fin ν.degree) k) = 0 := by
      funext i
      simp [extendContentFamily]
    rw [h, map_zero, map_zero]
  map_add' f g := by
    rw [← map_add, ← map_add]
    congr 2
    funext i
    by_cases hi : content i = ν <;> simp [extendContentFamily, hi]
  commutes' c := by
    apply Subtype.ext
    rw [IsIdempotentElem.val_compressAlgHom, IsIdempotentElem.Corner.val_algebraMap]
    apply eq_of_forall_mul_e_eq
    intro i
    rw [mul_assoc, polynomialFamilyMap_mul_e]
    have hc := (isMulCentral_contentIdempotent (P := P) ν).comm
      (orderedProdEval y
        (extendContentFamily ν (algebraMap k (Seq ν → MvPolynomial (Fin ν.degree) k) c) i))
    rw [← mul_assoc, hc.eq, mul_assoc, contentIdempotent_mul_e]
    by_cases hi : content i = ν <;>
      simp [extendContentFamily, hi, Algebra.algebraMap_eq_smul_one]

private theorem contentPolynomialFamilyMap_apply
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialFamilyMap P ν f =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν)
          (polynomialFamilyMap P ν.degree (extendContentFamily ν f)) := (rfl)

/-- The sequence projection of a fixed-content polynomial family is its corresponding
polynomial evaluated at the dots. -/
@[simp]
theorem contentPolynomialFamilyMap_mul_e (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    (i : Seq ν) :
    (contentPolynomialFamilyMap P ν f).val * e i = orderedProdEval y (f i) * e i := by
  rw [contentPolynomialFamilyMap_apply, IsIdempotentElem.val_compressAlgHom, mul_assoc,
    polynomialFamilyMap_mul_e, extendContentFamily_apply]
  rw [← mul_assoc, (isMulCentral_contentIdempotent (P := P) ν).comm
    (orderedProdEval y (f i)) |>.eq, mul_assoc, contentIdempotent_mul_e,
    show content (i : Fin ν.degree → I) = ν by
      ext c
      rw [content_apply, i.card_filter_apply_eq], ite_eq_left rfl]

/-- Evaluating the restriction of an all-sequence family agrees with compressing its
ambient evaluation. -/
theorem contentPolynomialFamilyMap_restrict
    (f : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialFamilyMap P ν (fun i => f i) =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) (polynomialFamilyMap P ν.degree f) := by
  apply Subtype.ext
  rw [contentPolynomialFamilyMap_apply, IsIdempotentElem.val_compressAlgHom,
    IsIdempotentElem.val_compressAlgHom]
  apply eq_of_forall_mul_e_eq
  intro i
  rw [(isMulCentral_contentIdempotent (P := P) ν).comm _ |>.eq,
    (isMulCentral_contentIdempotent (P := P) ν).comm (polynomialFamilyMap P ν.degree f) |>.eq,
    mul_assoc, mul_assoc, contentIdempotent_mul_e]
  by_cases hi : content i = ν <;>
    simp [hi, polynomialFamilyMap_mul_e, extendContentFamily]

/-- A constant family evaluates to its dot polynomial compressed to the content corner. -/
@[simp]
theorem contentPolynomialFamilyMap_const (p : MvPolynomial (Fin ν.degree) k) :
    contentPolynomialFamilyMap P ν (fun _ => p) =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) (orderedProdEval y p) := by
  rw [contentPolynomialFamilyMap_restrict P ν (fun _ => p), polynomialFamilyMap_const]

/-- A family supported on one sequence evaluates to the corresponding polynomial times
its sequence idempotent, compressed to the content corner. -/
@[simp]
theorem contentPolynomialFamilyMap_single (i : Seq ν) (p : MvPolynomial (Fin ν.degree) k) :
    contentPolynomialFamilyMap P ν (Pi.single i p) =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) (orderedProdEval y p * e i) := by
  classical
  have h : (fun j : Seq ν =>
      (Pi.single (i : Fin ν.degree → I) p :
        (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) (j : Fin ν.degree → I)) =
      (Pi.single i p : Seq ν → MvPolynomial (Fin ν.degree) k) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp
    · have hij' : (j : Fin ν.degree → I) ≠ i := fun h => hij (Seq.ext (congrFun h))
      simp [hij, hij']
  rw [← h, contentPolynomialFamilyMap_restrict, polynomialFamilyMap_single]

/-- Invariant fixed-content polynomial families evaluate to central elements of `R(ν)`. -/
theorem contentPolynomialFamilyMap_mem_center (f : contentPolynomialInvariants ν k) :
    contentPolynomialFamilyMap P ν f.val ∈ Subalgebra.center k
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner := by
  obtain ⟨g, rfl⟩ := restrictInvariantPolynomialFamilies_surjective f
  rw [show (restrictInvariantPolynomialFamilies g).val =
    (fun i : Seq ν => g.val i) from funext (restrictInvariantPolynomialFamilies_apply g),
    contentPolynomialFamilyMap_restrict]
  exact Subalgebra.mem_center_iff.mpr fun x => by
    obtain ⟨a, rfl⟩ := (isIdempotentElem_contentIdempotent (P := P) ν).compressAlgHom_surjective
      k (isMulCentral_contentIdempotent ν) x
    rw [← map_mul, ← map_mul,
      (Subalgebra.mem_center_iff.mp (polynomialFamilyMap_mem_center g.property) a)]

/-- The central scalar structure of a fixed-content quiver Hecke algebra over its invariant
polynomial families. -/
instance algebraContentPolynomialInvariants : Algebra (contentPolynomialInvariants ν k)
    (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  ((contentPolynomialFamilyMap P ν).comp (contentPolynomialInvariants ν k).val).toRingHom.toAlgebra'
    fun f a => (Subalgebra.mem_center_iff.mp (contentPolynomialFamilyMap_mem_center P ν f) a).symm

/-- Invariant scalars act by evaluating their polynomial families. -/
@[simp]
theorem algebraMap_contentPolynomialInvariants_apply (f : contentPolynomialInvariants ν k) :
    algebraMap (contentPolynomialInvariants ν k)
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner f =
        contentPolynomialFamilyMap P ν f.val := (rfl)

/-- The invariant-family scalar structure extends the coefficient-ring structure. -/
instance : IsScalarTower k (contentPolynomialInvariants ν k)
    (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [algebraMap_contentPolynomialInvariants_apply, Subalgebra.coe_algebraMap, AlgHom.commutes]

/-- Compression is linear with respect to restriction of the central invariant families. -/
def contentCompression : QuiverHeckeAlgebra P ν.degree →ₛₗ[
    (restrictInvariantPolynomialFamilies (ν := ν) (k := k)).toRingHom]
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner where
  toFun := (isIdempotentElem_contentIdempotent ν).compressAlgHom k
    (isMulCentral_contentIdempotent ν)
  map_add' := map_add _
  map_smul' f a := by
    simp only [Algebra.smul_def, algebraMap_invariantPolynomialFamilies_apply,
      algebraMap_contentPolynomialInvariants_apply, map_mul]
    congr 1
    rw [show (restrictInvariantPolynomialFamilies.toRingHom f).val =
      (fun i : Seq ν => f.val i) from funext (restrictInvariantPolynomialFamilies_apply f)]
    exact (contentPolynomialFamilyMap_restrict P ν f.val).symm

/-- The semilinear compression map is the usual content compression. -/
@[simp]
theorem contentCompression_apply (a : QuiverHeckeAlgebra P ν.degree) :
    contentCompression P ν a = (isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν) a := (rfl)

/-- Compression to the fixed-content algebra is surjective. -/
theorem contentCompression_surjective : Function.Surjective (contentCompression P ν) :=
  (isIdempotentElem_contentIdempotent ν).compressAlgHom_surjective k
    (isMulCentral_contentIdempotent ν)

/-- The fixed-content algebra is finite over the invariant polynomial families. -/
instance instFiniteContentPolynomialInvariants :
    Module.Finite (contentPolynomialInvariants ν k)
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  Module.Finite.of_surjective (contentCompression P ν) (contentCompression_surjective P ν)

end QuiverHeckeAlgebra
end TauCeti.KLR
