/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Induction
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Basic
public import TauCeti.RingTheory.Morita.Corner.Induction.Decomposition

/-!
# The divided-power decomposition of cyclotomic induction

Induction from content `β` with a final block of `m` strands of colour `i` is a direct sum of
`m!` copies of divided-power induction. This is an equivalence of modules over the full target
content algebra, over every commutative coefficient ring and for arbitrary parameters.
It follows by tensoring the matrix-unit splitting of the nilHecke idempotent on the final block;
no flatness of cyclotomic induction is needed.

The result here forgets gradings. For homogeneous parameters, the graded version has the
quantum factorial `[m]ᵢ!` in place of `m!`.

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
  classical
  obtain ⟨g, t, -, -, htg, hgt, hcomm, _, _⟩ :=
    exists_concat_mul_eq_ite_and_sum_mul_eq_concatIdempotent P Λ β i m
  let C := (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
    (β + Finsupp.single i m)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + Finsupp.single i m))
  let G a := concat P Λ β.degree (Finsupp.single i m).degree
    (mkAlgHom (QuiverHeckeAlgebra.contentIdempotent β) ⊗ₜ[k] g a)
  let T a := concat P Λ β.degree (Finsupp.single i m).degree
    (mkAlgHom (QuiverHeckeAlgebra.contentIdempotent β) ⊗ₜ[k] t a)
  have hcomm' : ∀ a x, C (T a) *
      (RingHomClass.toRingHom (contentInductionMap P Λ β.degree
        (Finsupp.single i m).degree β (Finsupp.single i m)) x).val =
      (RingHomClass.toRingHom (contentDividedPowerInductionMap P Λ β i m) x).val * C (T a) :=
    fun a x ↦ by
    -- Expose the algebra hom applications hidden by conversion to ring homomorphisms;
    -- their characteristic value lemmas then apply without unfolding the corner maps.
    change C (T a) * (contentInductionMap P Λ β.degree (Finsupp.single i m).degree β
      (Finsupp.single i m) x).val = (contentDividedPowerInductionMap P Λ β i m x).val * C (T a)
    rw [val_contentInductionMap_apply, val_contentDividedPowerInductionMap_apply]
    exact (map_mul C _ _).symm.trans ((congrArg C (hcomm a x)).trans (map_mul C _ _))
  have htg' : ∀ a b, C (T a) * C (G b) =
      if a = b then contentDividedPowerConcatIdempotent P Λ β i m else 0 := fun a b ↦ by
    simpa only [map_mul, apply_ite, map_zero, C, G, T,
      compressAlgHom_dividedPowerConcatIdempotent] using congrArg C (htg a b)
  have hgt' : ∑ a, C (G a) * C (T a) =
      contentConcatIdempotent P Λ β.degree (Finsupp.single i m).degree β (Finsupp.single i m) := by
    simpa only [map_sum, map_mul, C, G, T, ← contentConcatIdempotent_def] using congrArg C hgt
  exact ⟨fun N ↦ IsIdempotentElem.Induction.piEquiv htg' hgt' hcomm' (N := N),
    fun N N' u x a ↦ IsIdempotentElem.Induction.piEquiv_map htg' hgt' hcomm' u.hom x a⟩

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
