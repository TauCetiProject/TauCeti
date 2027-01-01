/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Bezout.Lines
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.RingTheory.MvPolynomial.Map
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# Lines over a subfield in the zero set of a polynomial that is not defined over it

Let `K` be an extension of an infinite field `k`, for instance an algebraic closure of `k`, and
let `R ∈ K[x₁, x₂, x₃]` be irreducible. If `R` is not a scalar multiple of a polynomial with
coefficients in `k`, then at most `(deg R)²` lines of `k³` lie in the zero set of `R`, that is,
consist of points `x ∈ k³` with `R(x) = 0`. For `R` of degree `1` this is at most one line, and for
`R` of degree `2` at most four.

Indeed there is a polynomial `f` over `k` of degree at most `deg R`, whose image over `K` is not
divisible by `R`, that vanishes at every point of `k³` where `R` does
(`MvPolynomial.exists_totalDegree_le_not_dvd_map`); as `R` is irreducible, it is coprime to the
image of `f`. A line of `k³` through `p` in the direction `v` spans the line of `K³` through `p` in
the direction `v`, which contains no further points of `k³`
(`AffineSubspace.algebraMap_comp_mem_mk'_span_singleton_iff`), so distinct lines of `k³` span
distinct lines of `K³`. As `k` is infinite, the spanned line lies in the zero sets of `R` and of
`f` over `K` (`MvPolynomial.mk'_algebraMap_comp_subset_zeroLocus_iff`). The Bézout bound for lines
`MvPolynomial.card_lines_subset_inter_le` over `K` bounds their number by `deg R · deg f`.

## Main results

* `MvPolynomial.card_lines_le_totalDegree_sq_of_forall_ne_C_mul_map`: at most `(deg R)²` lines of
  `k³` lie in the zero set of an irreducible polynomial over `K` that is not a scalar multiple of a
  polynomial over `k`.

## References

* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), Lemma 3.1, for the Bézout bound for lines.
-/

public section

open Module Finset

namespace MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Let `K` be an extension of an infinite field `k` and `R ∈ K[x₁, x₂, x₃]` an
irreducible polynomial that is not a scalar multiple of a polynomial with coefficients in `k`. Then
at most `(deg R)²` lines of `k³` lie in the zero set of `R`: for `R` of degree `1` at most one, and
for `R` of degree `2` at most four. -/
theorem card_lines_le_totalDegree_sq_of_forall_ne_C_mul_map [Infinite k]
    {R : MvPolynomial (Fin 3) K} (hR : Irreducible R)
    (hdesc : ∀ (c : K) (f : MvPolynomial (Fin 3) k), R ≠ C c * map (algebraMap k K) f)
    {S : Finset (AffineSubspace k (Fin 3 → k))} (hS : ∀ ℓ ∈ S, finrank k ℓ.direction = 1)
    (hSR : ∀ ℓ ∈ S, ∀ x ∈ ℓ, eval (algebraMap k K ∘ x) R = 0) :
    #S ≤ R.totalDegree ^ 2 := by
  classical
  have : Infinite K := .of_injective _ (algebraMap k K).injective
  obtain ⟨f, hdeg, hdvd, hvan⟩ := exists_totalDegree_le_not_dvd_map hdesc
  have hRf : IsRelPrime R (map (algebraMap k K) f) := hR.isRelPrime_iff_not_dvd.mpr hdvd
  -- Write each line of `S` as `mk' (p ℓ) (k ∙ v ℓ)` and let `L ℓ` be the line of `K³` it spans.
  choose! p v hv hpv using fun ℓ (hℓ : ℓ ∈ S) ↦
    AffineSubspace.exists_eq_mk'_span_singleton (hS ℓ hℓ)
  let L (ℓ : AffineSubspace k (Fin 3 → k)) : AffineSubspace K (Fin 3 → K) :=
    .mk' (algebraMap k K ∘ p ℓ) (K ∙ (algebraMap k K ∘ v ℓ))
  have hL (ℓ : AffineSubspace k (Fin 3 → k)) (hℓ : ℓ ∈ S) (x : Fin 3 → k) :
      algebraMap k K ∘ x ∈ L ℓ ↔ x ∈ ℓ := by
    conv_rhs => rw [hpv ℓ hℓ]
    exact AffineSubspace.algebraMap_comp_mem_mk'_span_singleton_iff
  have hinj : Set.InjOn L S := fun ℓ₁ h₁ ℓ₂ h₂ he ↦
    SetLike.ext fun x ↦ by rw [← hL ℓ₁ h₁, he, hL ℓ₂ h₂]
  have hsub (ℓ : AffineSubspace k (Fin 3 → k)) (hℓ : ℓ ∈ S) (P : MvPolynomial (Fin 3) K)
      (hP : ∀ x ∈ ℓ, eval (algebraMap k K ∘ x) P = 0) :
      (L ℓ : Set (Fin 3 → K)) ⊆ zeroLocus K (Ideal.span {P}) :=
    (mk'_algebraMap_comp_subset_zeroLocus_iff P (p ℓ) (v ℓ)).mpr (hpv ℓ hℓ ▸ hP)
  calc #S = #(S.image L) := (card_image_of_injOn hinj).symm
    _ ≤ R.totalDegree * (map (algebraMap k K) f).totalDegree := by
      refine card_lines_subset_inter_le R _ hRf (fun ℓ' hℓ' ↦ ?_) fun ℓ' hℓ' ↦ ?_
      · obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
        rw [AffineSubspace.direction_mk', finrank_span_singleton]
        exact fun h ↦ hv ℓ hℓ ((algebraMap k K).injective.comp_left (h.trans (by simp)))
      · obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hℓ'
        refine Set.subset_inter (hsub ℓ hℓ R (hSR ℓ hℓ)) (hsub ℓ hℓ _ fun x hx ↦ ?_)
        rw [← map_eval, hvan x (hSR ℓ hℓ x hx), map_zero]
    _ ≤ R.totalDegree ^ 2 := by
      rw [totalDegree_map_of_injective _ (algebraMap k K).injective, sq]
      exact Nat.mul_le_mul_left _ hdeg

end MvPolynomial
