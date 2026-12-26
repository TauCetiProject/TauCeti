/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Scalars
public import TauCeti.RepresentationTheory.KLR.Polynomial.Representation
public import TauCeti.RingTheory.Idempotents.Corner.Retract
import TauCeti.RepresentationTheory.KLR.Basis

/-!
# The polynomial action of a fixed-content quiver Hecke algebra

The corner algebra `R(ν)` acts on polynomial families indexed by `Seq ν`. Its sequence
idempotents project onto individual summands, its dots multiply by variables, and its
crossings exchange summands by the coloured polynomial crossing operators. The action
is unital: the content idempotent acts as the identity on summands of content `ν`
and as zero on all others.

We restrict the all-sequence polynomial representation using the corner of an
endomorphism ring associated to a retract. This avoids checking the defining relations
again. Arbitrary crossing factors and commutative coefficient rings are allowed.
The colour type in this construction is finite.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

open Sym (content)

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)
  (F : I → I → MvPolynomial (Fin 2) k)
  (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)

/-- The content idempotent acts as the identity on its content and as zero elsewhere. -/
@[simp]
theorem polynomialRepresentation_contentIdempotent_apply {n : ℕ}
    (f : (Fin n → I) → MvPolynomial (Fin n) k) (i : Fin n → I) :
    polynomialRepresentation P n F hF (contentIdempotent ν) f i =
      if content i = ν then f i else 0 := by
  simp [contentIdempotent_def, map_sum, LinearMap.sum_apply, Pi.single_apply,
    Finset.sum_apply]

private def includeContentPolynomials :
    (Seq ν → MvPolynomial (Fin ν.degree) k) →ₗ[k]
      ((Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) :=
  Function.ExtendByZero.linearMap k _ (fun i : Seq ν => (i : Fin ν.degree → I))

private def restrictContentPolynomials :
    ((Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) →ₗ[k]
      (Seq ν → MvPolynomial (Fin ν.degree) k) :=
  LinearMap.funLeft k _ (fun i : Seq ν => (i : Fin ν.degree → I))

omit [Fintype I] [DecidableEq I] in
private theorem restrict_include_contentPolynomials :
    restrictContentPolynomials (k := k) ν ∘ₗ includeContentPolynomials ν = LinearMap.id := by
  exact LinearMap.ext (fun f => Function.extend_comp Seq.coe_injective f 0)

private theorem polynomialRepresentation_contentIdempotent :
    polynomialRepresentation P ν.degree F hF (contentIdempotent ν) =
      includeContentPolynomials ν ∘ₗ restrictContentPolynomials (k := k) ν := by
  apply LinearMap.ext
  intro f
  funext i
  rw [polynomialRepresentation_contentIdempotent_apply]
  simp only [LinearMap.comp_apply, includeContentPolynomials, restrictContentPolynomials,
    Function.ExtendByZero.linearMap_apply]
  by_cases hi : content i = ν
  · obtain ⟨j, rfl⟩ : ∃ j : Seq ν, (j : Fin ν.degree → I) = i :=
      ⟨Seq.ofContent i hi, Seq.coe_ofContent i hi⟩
    rw [ite_eq_left hi, Seq.coe_injective.extend_apply, LinearMap.funLeft_apply]
  · rw [ite_eq_right hi, Function.extend_apply', Pi.zero_apply]
    rintro ⟨j, rfl⟩
    exact hi j.content_coe

/-- The polynomial representation of the fixed-content corner `R(ν)` on its polynomial
summands. The crossing factors are any factorization of the relation polynomials. -/
def contentPolynomialRepresentation :
    (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner →ₐ[k]
      Module.End k (Seq ν → MvPolynomial (Fin ν.degree) k) :=
  (cornerEndRetractAlgEquiv k (restrict_include_contentPolynomials (k := k) ν)).toAlgHom.comp
    ((isIdempotentElem_contentIdempotent ν).cornerAlgHom _
      (polynomialRepresentation P ν.degree F hF)
      (polynomialRepresentation_contentIdempotent P ν F hF))

/-- The fixed-content corner action is faithful for every factorization of the parameters. -/
theorem contentPolynomialRepresentation_injective :
    Function.Injective (contentPolynomialRepresentation P ν F hF) :=
  (cornerEndRetractAlgEquiv k (restrict_include_contentPolynomials (k := k) ν)).injective.comp
    ((isIdempotentElem_contentIdempotent ν).cornerAlgHom_injective _
      (polynomialRepresentation_contentIdempotent P ν F hF)
      (polynomialRepresentation_injective P ν.degree F hF))

/-- The corner action extends the input by zero, applies the ambient action, and restricts
back to sequences of the chosen content. -/
theorem contentPolynomialRepresentation_apply
    (a : (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) (i : Seq ν) :
    contentPolynomialRepresentation P ν F hF a f i =
      polynomialRepresentation P ν.degree F hF a.val
        (Function.extend (fun j : Seq ν => (j : Fin ν.degree → I)) f 0) i := by
  -- The corner ring instances on the source and target are definitionally equal;
  -- rewriting through their bundled homomorphisms requires instance transparency.
  unfold contentPolynomialRepresentation
  erw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, cornerEndRetractAlgEquiv_apply,
    IsIdempotentElem.val_cornerAlgHom_apply]
  simp only [LinearMap.comp_apply, restrictContentPolynomials, LinearMap.funLeft_apply,
    includeContentPolynomials]
  congr 2

/-- Compressing an ambient element restricts its action to the fixed-content summands. -/
theorem contentPolynomialRepresentation_compress_apply (x : QuiverHeckeAlgebra P ν.degree)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) (i : Seq ν) :
    contentPolynomialRepresentation P ν F hF
        ((isIdempotentElem_contentIdempotent ν).compress x) f i =
      polynomialRepresentation P ν.degree F hF x
        (Function.extend (fun j : Seq ν => (j : Fin ν.degree → I)) f 0) i := by
  rw [contentPolynomialRepresentation_apply,
    (isIdempotentElem_contentIdempotent ν).val_compress_of_commute
      ((isMulCentral_contentIdempotent ν).comm x), map_mul, mul_apply_eq_comp,
    polynomialRepresentation_contentIdempotent_apply, i.content_coe, ite_eq_left rfl]

/-- A compressed sequence idempotent projects onto its fixed-content summand. -/
@[simp]
theorem contentPolynomialRepresentation_e_apply (j : Seq ν)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialRepresentation P ν F hF
        ((isIdempotentElem_contentIdempotent ν).compress (e j)) f = Pi.single j (f j) := by
  funext i
  rw [contentPolynomialRepresentation_compress_apply, polynomialRepresentation_e_apply,
    Seq.coe_injective.extend_apply]
  simp [Pi.single_apply, Seq.coe_inj]

/-- A compressed dot multiplies each fixed-content summand by its strand variable. -/
@[simp]
theorem contentPolynomialRepresentation_y_apply (r : Fin ν.degree)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialRepresentation P ν F hF
        ((isIdempotentElem_contentIdempotent ν).compress (y r)) f =
      fun i => X r * f i := by
  funext i
  rw [contentPolynomialRepresentation_compress_apply, polynomialRepresentation_y_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Seq.coe_injective.extend_apply]

/-- A compressed crossing reads the exchanged source summand and applies the coloured
polynomial crossing there. In particular, equal-colour crossings act by minus Demazure. -/
@[simp]
theorem contentPolynomialRepresentation_psi_apply (r : Fin (ν.degree - 1))
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) (j : Seq ν) :
    contentPolynomialRepresentation P ν F hF
        ((isIdempotentElem_contentIdempotent ν).compress (psi r)) f j =
      polynomialCrossing F (j (strandSucc r)) (j (strand r)) (strand_ne_strandSucc r)
        (f (Seq.swap (strand r) (strandSucc r) j)) := by
  rw [contentPolynomialRepresentation_compress_apply, polynomialRepresentation_psi_apply]
  have hj : (j : Fin ν.degree → I) ∘ transposition r =
      (Seq.swap (strand r) (strandSucc r) j : Fin ν.degree → I) := by
    funext a
    simp [Seq.swap_apply, transposition_eq_swap]
  rw [hj, Seq.coe_injective.extend_apply]

/-- Evaluating a fixed-content polynomial family in the algebra acts by pointwise
multiplication on the polynomial representation. -/
@[simp]
theorem contentPolynomialRepresentation_polynomialFamilyMap_apply
    (p f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialRepresentation P ν F hF (contentPolynomialFamilyMap P ν p) f = p * f := by
  obtain ⟨g, rfl⟩ := Seq.coe_injective.surjective_comp_right p
  dsimp only [Function.comp_def]
  funext i
  rw [contentPolynomialFamilyMap_restrict, IsIdempotentElem.compressAlgHom_apply,
    contentPolynomialRepresentation_compress_apply,
    polynomialRepresentation_polynomialFamilyMap_apply]
  simp only [Pi.mul_apply, Seq.coe_injective.extend_apply]

/-- Evaluation embeds polynomial families indexed by any presentation of the sequences
of a fixed content, even over a coefficient ring with zero divisors. -/
theorem contentPolynomialFamilyMapOfEquiv_injective {n : ℕ} {S : Type*}
    (E : S ≃ {i : Fin n → I // content i = ν}) :
    Function.Injective (contentPolynomialFamilyMapOfEquiv P ν E) := by
  intro f g h
  funext s
  apply orderedProdEval_y_mul_e_injective P n (E s).val
  simpa only [contentPolynomialFamilyMapOfEquiv_mul_e] using
    congrArg (fun a => a.val * e (E s).val) h

/-- Polynomial families embed in the fixed-content algebra, even over a coefficient ring
with zero divisors. -/
theorem contentPolynomialFamilyMap_injective :
    Function.Injective (contentPolynomialFamilyMap P ν) := by
  simpa only [contentPolynomialFamilyMap_def] using
    contentPolynomialFamilyMapOfEquiv_injective P ν Seq.equivSubtypeContent

end TauCeti.KLR.QuiverHeckeAlgebra
