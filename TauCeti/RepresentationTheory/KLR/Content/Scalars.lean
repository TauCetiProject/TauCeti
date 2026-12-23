/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Noetherian
public import TauCeti.RepresentationTheory.KLR.Polynomial.Content.Basic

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

section

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommSemiring k] (ν : I →₀ ℕ)

/-- Extend a fixed-content polynomial family by zero to all sequences of the same length. -/
def extendContentFamily (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k :=
  Function.extend (fun i : Seq ν => (i : Fin ν.degree → I)) f 0

omit [Fintype I] [DecidableEq I] in
/-- The underlying function of extension by zero on a fixed-content polynomial family. -/
theorem extendContentFamily_def (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    extendContentFamily ν f =
      Function.extend (fun i : Seq ν => (i : Fin ν.degree → I)) f 0 := (rfl)

omit [Fintype I] [DecidableEq I] in
/-- Extension by zero agrees with the original family on sequences of its content. -/
@[simp]
theorem extendContentFamily_coe (f : Seq ν → MvPolynomial (Fin ν.degree) k) (i : Seq ν) :
    extendContentFamily ν f i = f i := by
  rw [extendContentFamily_def, Seq.coe_injective.extend_apply]

omit [Fintype I] in
/-- Extension by zero evaluates to the given family on its content and to zero elsewhere. -/
theorem extendContentFamily_eq (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    (i : Fin ν.degree → I) :
    extendContentFamily ν f i = if h : content i = ν then f (Seq.ofContent i h) else 0 := by
  by_cases hi : content i = ν
  · rw [dite_eq_left hi]
    simpa only [extendContentFamily, Seq.coe_ofContent] using
      (Function.Injective.extend_apply
        (f := fun i : Seq ν => (i : Fin ν.degree → I))
        Seq.coe_injective f 0
        (Seq.ofContent i hi))
  · rw [dite_eq_right hi]
    apply Function.extend_apply'
    rintro ⟨j, rfl⟩
    exact hi (Seq.content_coe j)

end

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)

/-- Evaluate polynomial families indexed by any presentation of the sequences of content `ν`,
with strand count independent of the degree of `ν`. -/
def contentPolynomialFamilyMapOfEquiv {n : ℕ} {S : Type*}
    (E : S ≃ {i : Fin n → I // content i = ν}) :
    (S → MvPolynomial (Fin n) k) →ₐ[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner where
  toFun f := (isIdempotentElem_contentIdempotent ν).compressAlgHom k
    (isMulCentral_contentIdempotent ν)
      (polynomialFamilyMap P n (Function.extend (fun s => (E s).val) f 0))
  map_one' := by
    apply contentCorner_ext
    intro i hi
    obtain ⟨s, hs⟩ := E.surjective ⟨i, hi⟩
    have hi' : (E s).val = i := congrArg Subtype.val hs
    subst i
    rw [val_compress_contentIdempotent_mul_e, ite_eq_left (E s).property,
      polynomialFamilyMap_mul_e, IsIdempotentElem.Corner.val_one, contentIdempotent_mul_e,
      ite_eq_left (E s).property]
    rw [(show Function.Injective (fun s => (E s).val) from
      Subtype.val_injective.comp E.injective).extend_apply]
    simp
  map_mul' f g := by
    rw [← map_mul, ← map_mul]
    congr 2
    simpa only [mul_zero] using Function.extend_mul (fun s => (E s).val) f g 0 0
  map_zero' := by rw [Function.extend_zero, map_zero, map_zero]
  map_add' f g := by
    rw [← map_add, ← map_add]
    congr 2
    simpa only [add_zero] using Function.extend_add (fun s => (E s).val) f g 0 0
  commutes' c := by
    apply contentCorner_ext
    intro i hi
    obtain ⟨s, hs⟩ := E.surjective ⟨i, hi⟩
    have hi' : (E s).val = i := congrArg Subtype.val hs
    subst i
    rw [val_compress_contentIdempotent_mul_e, ite_eq_left (E s).property,
      polynomialFamilyMap_mul_e, IsIdempotentElem.Corner.val_algebraMap,
      smul_mul_assoc, contentIdempotent_mul_e, ite_eq_left (E s).property]
    rw [(show Function.Injective (fun s => (E s).val) from
      Subtype.val_injective.comp E.injective).extend_apply]
    simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluation along a presentation is compression of the extension by zero to all sequences. -/
theorem contentPolynomialFamilyMapOfEquiv_apply {n : ℕ} {S : Type*}
    (E : S ≃ {i : Fin n → I // content i = ν}) (f : S → MvPolynomial (Fin n) k) :
    contentPolynomialFamilyMapOfEquiv P ν E f =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν)
          (polynomialFamilyMap P n (Function.extend (fun s => (E s).val) f 0)) := by
  simp only [contentPolynomialFamilyMapOfEquiv, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]

/-- Projection of evaluation along a presentation of the content subtype recovers the
polynomial at that index. -/
@[simp]
theorem contentPolynomialFamilyMapOfEquiv_mul_e {n : ℕ} {S : Type*}
    (E : S ≃ {i : Fin n → I // content i = ν}) (f : S → MvPolynomial (Fin n) k) (s : S) :
    (contentPolynomialFamilyMapOfEquiv P ν E f).val * e (E s).val =
      orderedProdEval y (f s) * e (E s).val := by
  rw [contentPolynomialFamilyMapOfEquiv_apply, val_compress_contentIdempotent_mul_e,
    ite_eq_left (E s).property, polynomialFamilyMap_mul_e,
    (show Function.Injective (fun s => (E s).val) from
      Subtype.val_injective.comp E.injective).extend_apply]

/-- A constant family in any presentation evaluates to its compressed dot polynomial. -/
@[simp]
theorem contentPolynomialFamilyMapOfEquiv_const {n : ℕ} {S : Type*}
    (E : S ≃ {i : Fin n → I // content i = ν}) (p : MvPolynomial (Fin n) k) :
    contentPolynomialFamilyMapOfEquiv P ν E (fun _ => p) =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) (orderedProdEval y p) := by
  apply contentCorner_ext
  intro i hi
  obtain ⟨s, hs⟩ := E.surjective ⟨i, hi⟩
  have hi' : (E s).val = i := congrArg Subtype.val hs
  subst i
  rw [contentPolynomialFamilyMapOfEquiv_mul_e, val_compress_contentIdempotent_mul_e,
    ite_eq_left (E s).property]

/-- A family supported at one index evaluates to its polynomial times the corresponding
sequence idempotent, compressed to the content corner. -/
@[simp]
theorem contentPolynomialFamilyMapOfEquiv_single {n : ℕ} {S : Type*} [DecidableEq S]
    (E : S ≃ {i : Fin n → I // content i = ν}) (s : S) (p : MvPolynomial (Fin n) k) :
    contentPolynomialFamilyMapOfEquiv P ν E (Pi.single s p) =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) (orderedProdEval y p * e (E s).val) := by
  classical
  rw [contentPolynomialFamilyMapOfEquiv_apply,
    (show Function.Injective (fun s => (E s).val) from
      Subtype.val_injective.comp E.injective).extend_single, polynomialFamilyMap_single]

/-- A family equivariant under strand permutations in any presentation of the content
subtype evaluates to a central element of the content corner. -/
theorem contentPolynomialFamilyMapOfEquiv_mem_center {n : ℕ} {S : Type*}
    (E : S ≃ {i : Fin n → I // content i = ν}) {f : S → MvPolynomial (Fin n) k}
    (hf : ∀ (w : Equiv.Perm (Fin n)) s t,
      (E t).val = (E s).val ∘ ⇑w⁻¹ → f t = MvPolynomial.rename w (f s)) :
    contentPolynomialFamilyMapOfEquiv P ν E f ∈ Subalgebra.center k
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner := by
  classical
  have hinj : Function.Injective (fun s => (E s).val) :=
    Subtype.val_injective.comp E.injective
  have hfamily : Function.extend (fun s => (E s).val) f 0 ∈
      invariantPolynomialFamilies I (Fin n) k := by
    rw [mem_invariantPolynomialFamilies]
    intro w j
    by_cases hj : content j = ν
    · obtain ⟨s, hs⟩ := E.surjective ⟨j, hj⟩
      obtain ⟨t, ht⟩ := E.surjective ⟨j ∘ ⇑w⁻¹, by rwa [content_comp_perm]⟩
      have hs' : (E s).val = j := congrArg Subtype.val hs
      have ht' : (E t).val = j ∘ ⇑w⁻¹ := congrArg Subtype.val ht
      have hjs : Function.extend (fun s => (E s).val) f 0 j = f s := by
        rw [← hs', hinj.extend_apply]
      rw [← ht', hinj.extend_apply, hjs]
      apply hf w s t
      rw [hs', ht']
    · have hout : ∀ j, content j ≠ ν → ¬∃ s, (E s).val = j := by
        rintro j hj ⟨s, rfl⟩
        exact hj (E s).property
      rw [Function.extend_apply' _ _ _ (hout j hj),
        Function.extend_apply' _ _ _ (hout _ (by rwa [content_comp_perm])),
        Pi.zero_apply, Pi.zero_apply, map_zero]
  rw [contentPolynomialFamilyMapOfEquiv_apply]
  exact Subalgebra.map_center_le_center
    ((isIdempotentElem_contentIdempotent ν).compressAlgHom_surjective k
      (isMulCentral_contentIdempotent ν))
    ⟨_, polynomialFamilyMap_mem_center hfamily, rfl⟩

/-- Evaluate a fixed-content polynomial family at the dots in the content corner. -/
def contentPolynomialFamilyMap : (Seq ν → MvPolynomial (Fin ν.degree) k) →ₐ[k]
    (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner :=
  contentPolynomialFamilyMapOfEquiv P ν Seq.equivSubtypeContent

/-- Fixed-content evaluation uses the canonical presentation of sequences as a content
subtype. -/
theorem contentPolynomialFamilyMap_def :
    contentPolynomialFamilyMap P ν =
      contentPolynomialFamilyMapOfEquiv P ν Seq.equivSubtypeContent := (rfl)

/-- The sequence projection of a fixed-content polynomial family is its corresponding
polynomial evaluated at the dots. -/
@[simp]
theorem contentPolynomialFamilyMap_mul_e (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    (i : Seq ν) :
    (contentPolynomialFamilyMap P ν f).val * e i = orderedProdEval y (f i) * e i := by
  simpa only [contentPolynomialFamilyMap, Seq.coe_equivSubtypeContent_apply] using
    contentPolynomialFamilyMapOfEquiv_mul_e P ν Seq.equivSubtypeContent f i

/-- The sequence projections uniquely determine evaluation of a fixed-content family. -/
theorem eq_contentPolynomialFamilyMap_of_forall_mul_e_eq
    (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    {a : (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner}
    (h : ∀ i : Seq ν, a.val * e i = orderedProdEval y (f i) * e i) :
    a = contentPolynomialFamilyMap P ν f :=
  contentCorner_ext_seq fun i => (h i).trans (contentPolynomialFamilyMap_mul_e P ν f i).symm

/-- Evaluating the restriction of an all-sequence family agrees with compressing its
ambient evaluation. -/
theorem contentPolynomialFamilyMap_restrict
    (f : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialFamilyMap P ν (fun i => f i) =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) (polynomialFamilyMap P ν.degree f) := by
  apply contentCorner_ext_seq
  intro i
  rw [contentPolynomialFamilyMap_mul_e, val_compress_contentIdempotent_mul_e,
    i.content_coe, ite_eq_left rfl, polynomialFamilyMap_mul_e]

/-- A constant family evaluates to its dot polynomial compressed to the content corner. -/
@[simp]
theorem contentPolynomialFamilyMap_const (p : MvPolynomial (Fin ν.degree) k) :
    contentPolynomialFamilyMap P ν (fun _ => p) =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) (orderedProdEval y p) :=
  contentPolynomialFamilyMapOfEquiv_const P ν Seq.equivSubtypeContent p

/-- A family supported on one sequence evaluates to the corresponding polynomial times
its sequence idempotent, compressed to the content corner. -/
@[simp]
theorem contentPolynomialFamilyMap_single (i : Seq ν) (p : MvPolynomial (Fin ν.degree) k) :
    contentPolynomialFamilyMap P ν (Pi.single i p) =
      (isIdempotentElem_contentIdempotent ν).compressAlgHom k
        (isMulCentral_contentIdempotent ν) (orderedProdEval y p * e i) := by
  simpa only [contentPolynomialFamilyMap, Seq.coe_equivSubtypeContent_apply] using
    contentPolynomialFamilyMapOfEquiv_single P ν Seq.equivSubtypeContent i p

/-- Invariant fixed-content polynomial families evaluate to central elements of `R(ν)`. -/
theorem contentPolynomialFamilyMap_mem_center (f : contentPolynomialInvariants ν k) :
    contentPolynomialFamilyMap P ν f.val ∈ Subalgebra.center k
      (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner := by
  apply contentPolynomialFamilyMapOfEquiv_mem_center
  intro w s t h
  have ht : t = w • s := Seq.ext fun r => by
    simpa only [Seq.coe_equivSubtypeContent_apply, Function.comp_apply, Seq.smul_apply,
      Equiv.Perm.inv_def] using congrFun h r
  rw [ht, mem_contentPolynomialInvariants.mp f.property w s]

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
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, val_restrictInvariantPolynomialFamilies]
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
