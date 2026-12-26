/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Elements fixed by the partial Frobenius of `Ω ⊗ V`

Let `K` be a finite field with `q` elements, `V` a vector space over `K`, `Ω` a `K`-algebra with
connected spectrum, for instance a field, and `W = Ω ⊗[K] V`. The *partial Frobenius* of `W` is the
endomorphism with `c ⊗ v ↦ c ^ q ⊗ v`, semilinear over the `q`-power map of `Ω`. Its fixed vectors
are those of `V`: in coordinates for a basis of `V` they are the vectors whose coordinates `c`
satisfy `c ^ q = c`, and these elements of `Ω` are those of `K`.

If `V = A` is a `K`-algebra, the partial Frobenius of `Ω ⊗[K] A` is an endomorphism of `A`-algebras.

## Main results

* `TauCeti.PartialFrobenius.apply_eq_self_iff_mem_range_of_isBaseChange`: the vectors of `Ω ⊗[K] V`
  fixed by the partial Frobenius are those of `V`.
* `TauCeti.PartialFrobenius.apply_eq_self_iff_mem_range`: the elements of `Ω ⊗[K] A` fixed by the
  partial Frobenius are those of `A`.
-/

public section

namespace TauCeti.PartialFrobenius

variable {K Ω : Type*} [Field K] [CommRing Ω] [PreconnectedSpace (PrimeSpectrum Ω)] [Algebra K Ω]

/-- **Fixed vectors of the partial Frobenius.** Let `W = Ω ⊗[K] V` for a vector space `V` over a
field `K` with `q` elements and a `K`-algebra `Ω` with connected spectrum. The vectors of `W` fixed
by the partial Frobenius, the endomorphism semilinear over `c ↦ c ^ q` that fixes `V`, are those of
`V`. -/
theorem apply_eq_self_iff_mem_range_of_isBaseChange {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module Ω W] [IsScalarTower K Ω W] {i : V →ₗ[K] W}
    (hi : IsBaseChange Ω i) {σ : Ω →+* Ω} (hσ : ∀ c, σ c = c ^ Nat.card K) (F : W →ₛₗ[σ] W)
    (hFi : ∀ v, F (i v) = i v) (w : W) : F w = w ↔ w ∈ Set.range i := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · cases finite_or_infinite K with
    | inr hK =>
      -- For `K` infinite, `hσ` reads `σ c = 1` for all `c`, so that `Ω` is zero.
      have : Subsingleton Ω := subsingleton_of_zero_eq_one (by simpa using hσ 0)
      have : Subsingleton W := Module.subsingleton Ω W
      exact ⟨0, Subsingleton.elim _ _⟩
    | inl hK =>
    let b := hi.basis (Module.Basis.ofVectorSpace K V)
    have hb (j) : b j = i (Module.Basis.ofVectorSpace K V j) := hi.basis_apply _ j
    -- `F` acts on coordinates by `σ`, so the coordinates of `w` are fixed by `σ`.
    have hrepr : (b.repr w).mapRange σ (map_zero σ) = b.repr w := by
      apply b.repr.symm.injective
      conv_rhs => rw [b.repr.symm_apply_apply, ← hw, ← b.linearCombination_repr w]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum, hb, hFi]
    choose c hc using fun j ↦
      (FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := K) (b.repr w j)).1
        ((hσ _).symm.trans congr($hrepr j))
    rw [← LinearMap.coe_range, SetLike.mem_coe, ← b.linearCombination_repr w,
      Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    dsimp only
    rw [← hc, algebraMap_smul, hb, ← map_smul]
    exact LinearMap.mem_range_self i _
  · rintro ⟨v, rfl⟩
    exact hFi v

/-- **Fixed elements of the partial Frobenius.** Let `R = Ω ⊗[K] A` for a field `K` with `q`
elements and a `K`-algebra `Ω` with connected spectrum. The elements of `R` fixed by the partial
Frobenius, the `A`-algebra endomorphism with `c ↦ c ^ q` on `Ω`, are those of `A`. -/
theorem apply_eq_self_iff_mem_range {A R : Type*} [CommRing A] [Algebra K A] [CommRing R]
    [Algebra K R] [Algebra Ω R] [Algebra A R] [IsScalarTower K Ω R] [IsScalarTower K A R]
    [Algebra.IsPushout K Ω A R] (φ : R →ₐ[A] R)
    (hφ : ∀ c : Ω, φ (algebraMap Ω R c) = algebraMap Ω R (c ^ Nat.card K)) (r : R) :
    φ r = r ↔ r ∈ Set.range (algebraMap A R) := by
  cases finite_or_infinite K with
  | inr hK =>
    -- For `K` infinite, `hφ` reads `φ c = 1` for all `c`, so that `R` is zero.
    have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hφ 0)
    exact iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩
  | inl hK =>
  have := Fintype.ofFinite K
  let F : R →ₛₗ[(FiniteField.frobeniusAlgHom K Ω).toRingHom] R :=
    { φ with map_smul' c r := by simp [Algebra.smul_def, hφ] }
  exact apply_eq_self_iff_mem_range_of_isBaseChange
    (i := (IsScalarTower.toAlgHom K A R).toLinearMap) (Algebra.IsPushout.out (R := K) (S := Ω))
    (fun c ↦ by simp) F φ.commutes r

end TauCeti.PartialFrobenius
