/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Properties of elementary-symmetric coordinates in the fundamental theorem

Mathlib's fundamental theorem of symmetric polynomials (`MvPolynomial.esymmAlgHom_injective`,
`MvPolynomial.esymmAlgEquiv`) says that substituting the elementary symmetric polynomials
`e₁, …, eₙ` of the variables of `σ` into polynomials in `n` variables is injective when
`n ≤ card σ`, and an algebra isomorphism onto `MvPolynomial.symmetricSubalgebra σ R` when
`card σ = n`.

This file records basic properties of this elementary-symmetric coordinate correspondence:

1. Writing the elementary symmetric polynomials as `Multiset.esymm` of the multiset of variables
   gives `MvPolynomial.aeval_multiset_esymm_X_injective`, so an identity between polynomials in
   `e₁, …, eₙ` follows from the corresponding identity evaluated at the elementary symmetric
   functions of a multiset of roots specialized to the variables.
2. Restating `MvPolynomial.esymmAlgHom_injective` via `algebraicIndependent_iff_injective_aeval`
   shows that `e₁, …, eₙ` are algebraically independent when `n ≤ card σ`
   (`MvPolynomial.algebraicIndependent_esymm`), the form in which it combines with other
   algebraically independent families.
3. Because `MvPolynomial.map f` sends each elementary symmetric polynomial over `R` to the
   corresponding elementary symmetric polynomial over `S`, the inverse equivalence
   `(esymmAlgEquiv σ R hn).symm` commutes with changing coefficients along any ring homomorphism
   `f : R →+* S` (`MvPolynomial.map_esymmAlgEquiv_symm`).
4. A symmetric polynomial homogeneous of degree `m` corresponds under `(esymmAlgEquiv σ R hn).symm`
   to a polynomial in `e₁, …, eₙ` that is weighted homogeneous of weight `m` for the weights
   `i ↦ i + 1` (`MvPolynomial.isWeightedHomogeneous_esymmAlgEquiv_symm`).
5. When `card σ = n + 1`, the last variable corresponds to the top elementary symmetric
   polynomial, so `esymmAlgEquiv` maps the powers of `X (Fin.last n)` onto those of `e_{n+1}`
   (`MvPolynomial.map_esymmAlgEquiv_powers_X_last`), as needed to localize both sides.

Over an infinite integral domain a polynomial is moreover determined by its values, so a
polynomial `P` in variables `X 1, …, X n` vanishes as soon as it vanishes at the elementary
symmetric functions `e₁(p), …, eₙ(p)` of every family `p : Fin n → K`.

## Main results

* `MvPolynomial.aeval_multiset_esymm_X_injective`: substituting the elementary symmetric
  functions of the multiset of variables is injective.
* `MvPolynomial.eq_zero_of_aeval_esymm_eq_zero`: a polynomial in the variables `X 1, …, X n` that
  vanishes at the elementary symmetric functions of every `n`-tuple is zero.
* `MvPolynomial.algebraicIndependent_esymm`: the elementary symmetric polynomials `e₁, …, eₙ` are
  algebraically independent when `n ≤ card σ`.
* `MvPolynomial.adjoin_range_esymm_eq_symmetricSubalgebra`: the elementary symmetric polynomials
  generate the symmetric polynomials.
* `MvPolynomial.symmetricSubalgebra_algHom_ext`: algebra homomorphisms out of the symmetric
  polynomials in `d` variables are determined by their values on `e₁, …, e_d`.
* `MvPolynomial.map_esymmAlgEquiv_symm`: `(esymmAlgEquiv σ R hn).symm` commutes with
  `MvPolynomial.map`.
* `MvPolynomial.isWeightedHomogeneous_esymmAlgEquiv_symm`: the expression of a degree-`m`
  homogeneous symmetric polynomial in `e₁, …, eₙ` is weighted homogeneous of weight `m` for weights
  `i ↦ i + 1`.
* `MvPolynomial.map_esymmAlgEquiv_powers_X_last`: `esymmAlgEquiv` maps the powers of the last
  variable onto the powers of the top elementary symmetric polynomial.
* `MvPolynomial.isNoetherianRing_symmetricSubalgebra`: in finitely many variables over a
  Noetherian ring, the symmetric polynomials form a Noetherian ring, being a polynomial ring in
  `e₁, …, eₙ`.
-/

public section

open Finset

namespace MvPolynomial

/-- **Fundamental theorem of symmetric polynomials**, root form: if `n ≤ card σ`, a polynomial in
`n` variables is determined by its value at the elementary symmetric functions
`e₁, …, eₙ` of the multiset of variables of `σ`. -/
theorem aeval_multiset_esymm_X_injective (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    {n : ℕ} (hn : n ≤ Fintype.card σ) :
    Function.Injective
      (aeval (R := R) fun j : Fin n => (univ.val.map (X (R := R) (σ := σ))).esymm (j + 1)) := by
  intro p q h
  refine esymmAlgHom_injective R hn (Subtype.ext ?_)
  simpa [esymmAlgHom_apply, esymm_eq_multiset_esymm] using h

/-- A polynomial in the variables `X 1, …, X n` over an infinite domain vanishes as soon as it
vanishes after substituting, for every `p : Fin n → K`, the elementary symmetric functions of the
`p i` for the variables. -/
theorem eq_zero_of_aeval_esymm_eq_zero {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {n : ℕ} {P : MvPolynomial ℕ K} (hP : P ∈ supported K (Set.Icc 1 n))
    (h : ∀ p : Fin n → K, aeval (fun k ↦ (univ.val.map p).esymm k) P = 0) : P = 0 := by
  obtain ⟨P', rfl⟩ := exists_rename_eq_of_vars_subset_range P (fun i : Fin n ↦ (i : ℕ) + 1)
    (fun i j hij ↦ Fin.ext (by simpa using hij)) fun k hk ↦ by
      obtain ⟨hk₁, hk₂⟩ := mem_supported.mp hP hk
      exact ⟨⟨k - 1, by omega⟩, by simp only; omega⟩
  -- Substituting the elementary symmetric polynomials gives the zero polynomial.
  have hzero : (esymmAlgHom (Fin n) K n P' : MvPolynomial (Fin n) K) = 0 := by
    rw [esymmAlgHom_apply]
    refine MvPolynomial.funext fun p ↦ ?_
    rw [map_zero, ← h p, aeval_rename, ← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    simp [Function.comp_def, aeval_esymm_eq_multiset_esymm]
  rw [(map_eq_zero_iff _ (esymmAlgHom_fin_injective K le_rfl)).mp
    (ZeroMemClass.coe_eq_zero.mp hzero), map_zero]

/-- **The elementary symmetric polynomials are algebraically independent**: if `n ≤ card σ`, the
elementary symmetric polynomials `e₁, …, eₙ` of the variables of `σ` are algebraically independent
over the coefficient ring. -/
theorem algebraicIndependent_esymm (R : Type*) [CommRing R] {σ : Type*} [Fintype σ] {n : ℕ}
    (hn : n ≤ Fintype.card σ) :
    AlgebraicIndependent R fun i : Fin n => esymm σ R ((i : ℕ) + 1) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have h : (aeval fun i : Fin n => esymm σ R ((i : ℕ) + 1) :
      MvPolynomial (Fin n) R → MvPolynomial σ R) = Subtype.val ∘ esymmAlgHom σ R n :=
    _root_.funext fun p => (esymmAlgHom_apply p).symm
  rw [h]
  exact Subtype.val_injective.comp (esymmAlgHom_injective R hn)

/-- **The elementary symmetric polynomials generate the symmetric polynomials** as an algebra. -/
theorem adjoin_range_esymm_eq_symmetricSubalgebra (σ R : Type*) [Fintype σ] [CommRing R] :
    Algebra.adjoin R (Set.range (esymm σ R)) = symmetricSubalgebra σ R := by
  refine le_antisymm (Algebra.adjoin_le ?_) fun p hp ↦ ?_
  · rintro _ ⟨k, rfl⟩
    exact esymm_isSymmetric σ R k
  · obtain ⟨q, hq⟩ := esymmAlgHom_surjective R (le_refl (Fintype.card σ)) ⟨p, hp⟩
    replace hq := congrArg Subtype.val hq
    rw [esymmAlgHom_apply] at hq
    refine Algebra.adjoin_mono (Set.range_comp_subset_range
      (fun i : Fin (Fintype.card σ) ↦ (i + 1 : ℕ)) (esymm σ R)) ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q, hq⟩

/-- `esymmAlgHom σ R n` sends the variable `i` to `e_{i+1}`. -/
@[simp]
theorem esymmAlgHom_X {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ} (i : Fin n) :
    esymmAlgHom σ R n (X i) = TauCeti.symmetricEsymm σ R (i + 1) :=
  Subtype.ext (by simp [esymmAlgHom_apply])

/-- `(esymmAlgEquiv σ R hn).symm` sends `e_{i+1}` to the variable `i`. -/
@[simp]
theorem esymmAlgEquiv_symm_symmetricEsymm {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    (hn : Fintype.card σ = n) (i : Fin n) :
    (esymmAlgEquiv σ R hn).symm (TauCeti.symmetricEsymm σ R (i + 1)) = X i := by
  rw [AlgEquiv.symm_apply_eq, esymmAlgEquiv_apply, esymmAlgHom_X]

/-- **Algebra homomorphisms out of the symmetric polynomials in `d` variables are determined by
their values on the elementary symmetric polynomials** `e₁, …, e_d`. -/
theorem symmetricSubalgebra_algHom_ext {σ R A : Type*} [Fintype σ] [CommRing R] [Semiring A]
    [Algebra R A] {f g : symmetricSubalgebra σ R →ₐ[R] A}
    (h : ∀ r < Fintype.card σ,
      f (TauCeti.symmetricEsymm σ R (r + 1)) = g (TauCeti.symmetricEsymm σ R (r + 1))) : f = g := by
  refine (AlgHom.cancel_right (esymmAlgHom_surjective R le_rfl)).mp (algHom_ext fun i => ?_)
  simpa using h i i.isLt

/-- Expressing a symmetric polynomial in the elementary symmetric polynomials commutes with
changing coefficients along a ring homomorphism `f : R →+* S`. -/
theorem map_esymmAlgEquiv_symm {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S] {n : ℕ}
    (hn : Fintype.card σ = n) (f : R →+* S) (p : symmetricSubalgebra σ R) :
    map f ((esymmAlgEquiv σ R hn).symm p) =
      (esymmAlgEquiv σ S hn).symm ⟨map f p, p.property.map f⟩ := by
  apply (esymmAlgEquiv σ S hn).injective
  apply Subtype.ext
  rw [(esymmAlgEquiv σ S hn).apply_symm_apply]
  have hR : aeval (fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1))
      ((esymmAlgEquiv σ R hn).symm p) = p := by
    rw [← esymmAlgHom_apply, ← esymmAlgEquiv_apply σ R hn, AlgEquiv.apply_symm_apply]
  calc
    (esymmAlgEquiv σ S hn (map f ((esymmAlgEquiv σ R hn).symm p)) : MvPolynomial σ S)
      = eval₂ C (fun i : Fin n ↦ map f (esymm σ R ((i : ℕ) + 1)))
          (map f ((esymmAlgEquiv σ R hn).symm p)) := by
        simp [esymmAlgEquiv_apply, esymmAlgHom_apply, aeval_def, map_esymm]
    _ = map f (aeval (fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1))
          ((esymmAlgEquiv σ R hn).symm p)) := by
        rw [eval₂_map, aeval_def, hom_eval₂]
        exact congrFun (congrArg₂ eval₂ (RingHom.ext fun _ ↦ by simp) rfl) _
    _ = map f p := congrArg (map f) hR

/-- If `p ∈ symmetricSubalgebra σ R` is homogeneous of degree `m`, then its unique expression in the
elementary symmetric polynomials `e₁, …, eₙ` (`n = Fintype.card σ`) is weighted homogeneous of
weight `m` for the weights `i ↦ i + 1`. -/
theorem isWeightedHomogeneous_esymmAlgEquiv_symm {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    (hn : Fintype.card σ = n) {p : symmetricSubalgebra σ R} {m : ℕ}
    (hp : (p : MvPolynomial σ R).IsHomogeneous m) :
    ((esymmAlgEquiv σ R hn).symm p).IsWeightedHomogeneous (fun i : Fin n ↦ (i : ℕ) + 1) m := by
  refine isWeightedHomogeneous_of_isHomogeneous_aeval
    (fun i : Fin n ↦ isHomogeneous_esymm (σ := σ) (R := R) ((i : ℕ) + 1))
    (algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_esymm R hn.ge)) ?_
  have happly : aeval (fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1))
      ((esymmAlgEquiv σ R hn).symm p) = (p : MvPolynomial σ R) := by
    rw [← esymmAlgHom_apply, ← esymmAlgEquiv_apply σ R hn, AlgEquiv.apply_symm_apply]
  rwa [happly]

/-- Under the fundamental theorem of symmetric polynomials, the last variable of
`R[X_0, …, X_n]` corresponds to the top elementary symmetric polynomial, so the powers of the one
are mapped onto the powers of the other. -/
theorem map_esymmAlgEquiv_powers_X_last {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    (hn : Fintype.card σ = n + 1) :
    (Submonoid.powers (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R)).map
        (esymmAlgEquiv σ R hn) =
      Submonoid.powers (TauCeti.symmetricEsymm σ R (Fintype.card σ)) := by
  rw [Submonoid.map_powers]
  congr 1
  rw [esymmAlgEquiv_apply, esymmAlgHom_X, Fin.val_last, hn]

/-- Symmetric polynomials in finitely many variables over a Noetherian ring form a Noetherian
ring: by the fundamental theorem they are a polynomial ring in the elementary symmetric
polynomials. -/
instance isNoetherianRing_symmetricSubalgebra {σ R : Type*} [Finite σ] [CommRing R]
    [IsNoetherianRing R] : IsNoetherianRing (symmetricSubalgebra σ R) :=
  have := Fintype.ofFinite σ
  isNoetherianRing_of_ringEquiv _ (esymmAlgEquiv σ R rfl).toRingEquiv

end MvPolynomial
