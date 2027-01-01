/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-!
# Étale coordinates in a prescribed set

Let `B` be a smooth `A`-algebra and `s ⊆ B` a set whose differentials generate `Ω[B⁄A]`. Near every
prime of `B` one can choose étale coordinates in `s`: for every prime `q` of `B` there are finitely
many `xᵢ ∈ s` and an `f ∉ q` such that `B[1/f]` is étale over the polynomial ring `A[X₁, …, Xₙ]`,
acting through `Xᵢ ↦ xᵢ` (`Algebra.exists_etale_aeval_away_of_span_D_image_eq_top`). By the Jacobian
criterion at a prime, `Ideal.exists_etale_comp_aeval_of_linearIndependent_residueField`, it is
enough to choose the `xᵢ` so that their differentials form a basis of the fibre of `Ω[B⁄A]` at `q`.

If `B` is unramified over `A ⊗[R] C`, the hypothesis holds for the image `s` of `C`, by
`TauCeti.KaehlerDifferential.span_range_D_algebraMap_one_tmul_eq_top_of_formallyUnramified`. So for
a morphism `(t, s) : R ⟶ U × V` of schemes which is unramified and whose first component is smooth,
the coordinates of `R` over `U` near a point may be taken to be functions on an affine open of `V`.

## Main results

* `Algebra.exists_etale_aeval_away_of_span_D_image_eq_top`: étale coordinates in `s` on a basic open
  neighbourhood `D(f)` of a prime.

## References

* G. Laumon, L. Moret-Bailly, *Champs algébriques*, Théorème 8.1, and M. Olsson, *Algebraic Spaces
  and Stacks*, Theorem 8.3.3: the choice of étale coordinates among functions whose differentials
  generate is a step in the proof that an algebraic stack with unramified diagonal is
  Deligne-Mumford.
-/

public section

open KaehlerDifferential Module Submodule IsLocalRing TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

namespace Algebra

/-- **Étale coordinates in a prescribed set.** Let `B` be a smooth `A`-algebra and `s ⊆ B` a set
whose differentials generate `Ω[B⁄A]`. For every prime `q` of `B` there are finitely many `xᵢ ∈ s`
and an `f ∉ q` such that `B[1/f]` is étale over the polynomial ring `A[X₁, …, Xₙ]` acting through
`Xᵢ ↦ xᵢ`. -/
theorem exists_etale_aeval_away_of_span_D_image_eq_top [Smooth A B] {s : Set B}
    (hs : span B (D A B '' s) = ⊤) (q : Ideal B) [q.IsPrime] :
    ∃ (n : ℕ) (x : Fin n → B) (f : B), (∀ i, x i ∈ s) ∧ f ∉ q ∧
      (MvPolynomial.aeval (R := A) (algebraMap B (Localization.Away f) ∘ x)).toRingHom.Etale := by
  let T := Localization.AtPrime q
  let κ := ResidueField T
  have : FormallySmooth A T := .comp A B T
  -- The differentials of `s` generate the fibre `κ ⊗ Ω[T⁄A]`, so they contain a basis of it.
  have hs' : span κ ((fun b ↦ (1 : κ) ⊗ₜ[T] D A T (algebraMap B T b)) '' s) = ⊤ := by
    have h := (TauCeti.subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top A B T).1
      inferInstance
    rw [TauCeti.range_mapBaseChange_eq_span_image A B T hs] at h
    have h' := Submodule.baseChange_span (R := T) (A := κ) (map A A B T '' (D A B '' s))
    rw [h, Submodule.baseChange_top] at h'
    simpa only [Set.image_image, map_D, TensorProduct.mk_apply] using h'.symm
  obtain ⟨v, hv, hspan, hli⟩ := exists_fun_fin_finrank_span_eq κ
    ((fun b ↦ (1 : κ) ⊗ₜ[T] D A T (algebraMap B T b)) '' s)
  choose x hx hxv using hv
  obtain rfl : (fun i ↦ (1 : κ) ⊗ₜ[T] D A T (algebraMap B T (x i))) = v := funext hxv
  obtain ⟨f, hf, h⟩ := q.exists_etale_comp_aeval_of_linearIndependent_residueField x hli
    (hspan.trans hs')
  refine ⟨_, x, f, hx, hf, ?_⟩
  have : IsLocalization.Away (f * 1) (Localization.Away f) := by
    rw [mul_one]
    infer_instance
  convert h 1 (Localization.Away f)
  exact MvPolynomial.ringHom_ext (by simp [← IsScalarTower.algebraMap_apply]) (by simp)

end Algebra
