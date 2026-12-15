/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Induction
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction
public import TauCeti.RingTheory.Morita.Corner.Induction.Decomposition

/-!
# The divided-power decomposition of cyclotomic induction

Induction from content `β` with a final block of `m` strands of colour `i` is a direct sum of
`m!` copies of divided-power induction. This is an equivalence of modules over the full target
content algebra, over every commutative coefficient ring and for arbitrary parameters.
It follows by tensoring the matrix-unit splitting of the nilHecke idempotent on the final block;
no flatness of cyclotomic induction is needed.

For homogeneous parameters the decomposition is graded once the copies are shifted: graded
induction with a final block of `m` strands of colour `i` is the direct sum, over the Artin
monomials `a` on `m` variables, of the normalized divided-power induction `Fᵢ^(m)` shifted by
`dᵢ(choose(m, 2) - 2|a|)`. These shifts are the exponents of the quantum factorial `[m]ᵢ!`, which
replaces `m!` on classes. The matrix units are homogeneous of opposite degrees, so the splitting
of the induced module detects degrees componentwise
(`IsIdempotentElem.mem_gradedInductionObj_piece_iff_forall_piEquiv_mem`). Identifying the
`m`-fold composite of the functors `Fᵢ` with induction along `mαᵢ` is not done here.

## Main results

In the namespace `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra`:

* `exists_linearEquiv_pi_dividedPowerInductionFunctor`: the ungraded decomposition into `m!`
  copies of divided-power induction.
* `exists_iso_directSumObj_gradedDividedPowerInductionFunctor`: the graded decomposition into
  shifted copies of `Fᵢ^(m)`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke divided-power decomposition.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for cyclotomic divided-power functors.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open scoped TensorProduct

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ)

/-- The matrix units `ι(e(β) ⊗ gₐ)`, `ι(e(β) ⊗ tₐ)` of
`exists_concat_mul_eq_ite_and_sum_mul_eq_concatIdempotent`, compressed to the fixed-content
corner, in the form used by `IsIdempotentElem.Induction.piEquiv`: they split the concatenation
idempotent into the divided-power idempotent, the `tₐ` intertwine the two induction maps, and
`gₐ`, `tₐ` have opposite degrees `±dᵢ(2|a| - m(m-1))`. -/
private theorem exists_corner_mul_eq_ite_and_sum_mul_eq_contentConcatIdempotent :
    ∃ g t : ArtinExponent (Finsupp.single i m).degree →
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner,
      (∀ a b, t a * g b =
        if a = b then contentDividedPowerConcatIdempotent P Λ β i m else 0) ∧
      ∑ a, g a * t a =
        contentConcatIdempotent P Λ β.degree (Finsupp.single i m).degree β
          (Finsupp.single i m) ∧
      (∀ a x, t a * (RingHomClass.toRingHom (contentInductionMap P Λ β.degree
          (Finsupp.single i m).degree β (Finsupp.single i m)) x).val =
        (RingHomClass.toRingHom (contentDividedPowerInductionMap P Λ β i m) x).val * t a) ∧
      (∀ a, g a ∈ contentGradedPiece P Λ (β + Finsupp.single i m) ((A.symmetrizer i : ℤ) *
        (2 * ∑ r, (a r : ℤ) - 2 * (Finsupp.single i m).degree.choose 2))) ∧
      ∀ a, t a ∈ contentGradedPiece P Λ (β + Finsupp.single i m) (-((A.symmetrizer i : ℤ) *
        (2 * ∑ r, (a r : ℤ) - 2 * (Finsupp.single i m).degree.choose 2))) := by
  classical
  obtain ⟨g, t, -, -, htg, hgt, hcomm, hgdeg, htdeg⟩ :=
    exists_concat_mul_eq_ite_and_sum_mul_eq_concatIdempotent P Λ β i m
  let C := (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
    (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
  let G a := concat P Λ β.degree (Finsupp.single i m).degree
    (mkAlgHom (QuiverHeckeAlgebra.contentIdempotent β) ⊗ₜ[k] g a)
  let T a := concat P Λ β.degree (Finsupp.single i m).degree
    (mkAlgHom (QuiverHeckeAlgebra.contentIdempotent β) ⊗ₜ[k] t a)
  refine ⟨fun a ↦ C (G a), fun a ↦ C (T a), fun a b ↦ ?_, ?_, fun a x ↦ ?_,
    fun a ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ (hgdeg a),
    fun a ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ (htdeg a)⟩
  · simpa only [map_mul, apply_ite, map_zero, C, G, T,
      compressAlgHom_dividedPowerConcatIdempotent] using congrArg C (htg a b)
  · simpa only [map_sum, map_mul, C, G, T, ← contentConcatIdempotent_def] using congrArg C hgt
  · -- Expose the algebra hom applications hidden by conversion to ring homomorphisms;
    -- their characteristic value lemmas then apply without unfolding the corner maps.
    change C (T a) * (contentInductionMap P Λ β.degree (Finsupp.single i m).degree β
      (Finsupp.single i m) x).val = (contentDividedPowerInductionMap P Λ β i m x).val * C (T a)
    rw [val_contentInductionMap_apply, val_contentDividedPowerInductionMap_apply]
    exact (map_mul C _ _).symm.trans ((congrArg C (hcomm a x)).trans (map_mul C _ _))

/-- **The ungraded divided-power decomposition of cyclotomic induction.** Inducing with a
final block of `m` strands of colour `i` gives `m!` copies of divided-power induction, indexed
by the Artin monomials on `m` variables. The equivalences are natural in the induced module. -/
theorem exists_linearEquiv_pi_dividedPowerInductionFunctor :
    ∃ E : ∀ N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner,
      (inductionFunctor P Λ β (Finsupp.single i m)).obj N ≃ₗ[
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner]
        (ArtinExponent (Finsupp.single i m).degree →
          (dividedPowerInductionFunctor P Λ β i m).obj N),
      ∀ (N N' : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := β.degree) (Λ := Λ) β).Corner) (u : N ⟶ N') x a,
        E N' ((inductionFunctor P Λ β (Finsupp.single i m)).map u x) a =
          (dividedPowerInductionFunctor P Λ β i m).map u (E N x a) := by
  obtain ⟨g, t, htg', hgt', hcomm', -, -⟩ :=
    exists_corner_mul_eq_ite_and_sum_mul_eq_contentConcatIdempotent P Λ β i m
  exact ⟨fun N ↦ IsIdempotentElem.Induction.piEquiv htg' hgt' hcomm' (N := N),
    fun N N' u x a ↦ IsIdempotentElem.Induction.piEquiv_map htg' hgt' hcomm' u.hom x a⟩

/-! ### The graded decomposition -/

section Graded

open CategoryTheory GradedModuleCat

variable [Fact P.IsHomogeneous]

/-- **The graded divided-power decomposition of cyclotomic induction.** For homogeneous
parameters, graded induction with a final block of `m` strands of colour `i` is a direct sum of
shifted copies of the normalized divided-power induction `Fᵢ^(m)`, one for each Artin monomial
`a` on `m` variables, shifted by `dᵢ(choose(m, 2) - 2|a|)`. Since
`∑ₐ q^(2|a| - choose(m, 2)) = [m]!` (`TauCeti.NilHeckeAlgebra.sum_T_artinExponent_degree`) and the
quantum factorial is invariant under `q ↦ q⁻¹`, these shifts are the exponents of `[m]ᵢ!`. The
isomorphisms are natural in the induced module. -/
theorem exists_iso_directSumObj_gradedDividedPowerInductionFunctor :
    ∃ E : ∀ N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β),
      (gradedInductionFunctor P Λ β (Finsupp.single i m)).obj N ≅
        directSumObj fun a : ArtinExponent (Finsupp.single i m).degree ↦
          ((gradedDividedPowerInductionFunctor P Λ β i m).obj N).shiftObj
            ((A.symmetrizer i : ℤ) * (m.choose 2 - 2 * ∑ r, (a r : ℤ))),
      ∀ (N N' : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) (u : N ⟶ N') x a,
        (E N').hom.hom (((gradedInductionFunctor P Λ β (Finsupp.single i m)).map u).hom x) a =
          ((gradedDividedPowerInductionFunctor P Λ β i m).map u).hom ((E N).hom.hom x a) := by
  obtain ⟨g, t, htg', hgt', hcomm', hG, hT⟩ :=
    exists_corner_mul_eq_ite_and_sum_mul_eq_contentConcatIdempotent P Λ β i m
  refine ⟨fun N ↦ isoMk ((IsIdempotentElem.Induction.piEquiv htg' hgt' hcomm' (N := N)).trans
    (DirectSum.linearEquivFunOnFintype _ _ _).symm)
    fun p (x : (isIdempotentElem_contentConcatIdempotent P Λ β.degree (Finsupp.single i m).degree β
      (Finsupp.single i m)).Induction (RingHomClass.toRingHom (contentInductionMap P Λ β.degree
        (Finsupp.single i m).degree β (Finsupp.single i m))) N) ↦ ?_,
    fun N N' u x a ↦ ?_⟩
  · refine (IsIdempotentElem.mem_gradedInductionObj_piece_iff_forall_piEquiv_mem _ _ _ _ _
      (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m) _
      (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) N hG hT htg' hgt'
      hcomm' x).trans ?_
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
    refine forall_congr' fun a ↦ ?_
    -- `Fᵢ^(m)` is unshifted divided-power induction followed by the shift `dᵢ choose(m, 2)`, so
    -- the summand `a` is unshifted divided-power induction shifted twice.
    refine Iff.trans ?_
      ((mem_shiftObj_piece_iff _ _ _ _).trans (mem_shiftObj_piece_iff _ _ _ _)).symm
    have hdeg : p + (A.symmetrizer i : ℤ) *
          (2 * ∑ r, (a r : ℤ) - 2 * ((Finsupp.single i m).degree.choose 2 : ℕ)) =
        p - (A.symmetrizer i : ℤ) * (m.choose 2 - 2 * ∑ r, (a r : ℤ)) -
          (A.symmetrizer i : ℤ) * m.choose 2 := by
      have hC : (((Finsupp.single i m).degree.choose 2 : ℕ) : ℤ) = m.choose 2 := by
        rw [Finsupp.degree_single]
      rw [hC]
      ring
    rw [hdeg]
    -- The `a`-th component of the composite equivalence is the `a`-th coordinate of the
    -- matrix-unit splitting (`DirectSum.linearEquivFunOnFintype_symm_apply`), and the shifts
    -- do not change carriers.
    exact Iff.rfl
  · -- As above, components of the equivalence are the coordinates of the splitting.
    exact IsIdempotentElem.Induction.piEquiv_map htg' hgt' hcomm' u.hom x a

end Graded

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
