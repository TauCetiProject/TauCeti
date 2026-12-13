/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Data.Finsupp.Weight

/-!
# Dimension of homogeneous and bounded-degree polynomials

The monomial basis of a homogeneous component is indexed by exponent vectors of its degree.
In degree one, `TauCeti.homogeneousSubmoduleOneBasis` indexes the basis by the variables.
For two variables this gives dimension `w + 1`, used for the scalar-matrix trace on binary forms.
Changing the coefficients along a ring homomorphism, `TauCeti.mapHomogeneousSubmodule`, is
semilinear and sends this basis to the monomial basis over the new ring.
Summing over the degrees, there are `(m + d choose d)` exponent vectors of degree at most `m` in
`d` variables, so the polynomials of total degree at most `m` have dimension `(m + d choose d)`,
the number of rows of an interpolation matrix built from them.
-/

public section

namespace TauCeti

open MvPolynomial

/-- A homogeneous component in finitely many variables is a finite module. -/
instance homogeneousSubmodule_moduleFinite {σ R : Type*} [CommSemiring R] [Finite σ]
    (n : ℕ) : Module.Finite R (homogeneousSubmodule σ R n) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg σ R n)

/-- A homogeneous component is a free module, with the monomials of its degree as basis. -/
instance homogeneousSubmodule_moduleFree {σ R : Type*} [CommSemiring R]
    (n : ℕ) : Module.Free R (homogeneousSubmodule σ R n) := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  exact Module.Free.of_basis (basisRestrictSupport R {d : σ →₀ ℕ | d.degree = n})

/-- The monomial basis of a homogeneous component, indexed by exponent vectors of its degree. -/
noncomputable def homogeneousMonomialBasis {σ R : Type*} [CommSemiring R] (n : ℕ) :
    Module.Basis {s : σ →₀ ℕ // s.degree = n} R (homogeneousSubmodule σ R n) :=
  (basisRestrictSupport R {s : σ →₀ ℕ | s.degree = n}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported σ R n).symm)

/-- A homogeneous monomial basis vector is the corresponding monomial. -/
@[simp]
theorem coe_homogeneousMonomialBasis {σ R : Type*} [CommSemiring R] (n : ℕ)
    (s : {s : σ →₀ ℕ // s.degree = n}) :
    ((homogeneousMonomialBasis (R := R) n s : homogeneousSubmodule σ R n) :
      MvPolynomial σ R) = monomial s.val 1 := by
  simp only [homogeneousMonomialBasis, Module.Basis.map_apply]
  exact basisRestrictSupport_apply_coe (s := {d : σ →₀ ℕ | d.degree = n}) s

/-- The coordinate of a homogeneous polynomial in the monomial basis is its corresponding
coefficient. -/
@[simp]
theorem homogeneousMonomialBasis_repr_apply {σ R : Type*} [CommSemiring R] (n : ℕ)
    (p : homogeneousSubmodule σ R n) (s : {s : σ →₀ ℕ // s.degree = n}) :
    (homogeneousMonomialBasis n).repr p s = p.val.coeff s.val := by
  rfl

/-- Mapping the coefficients of the homogeneous polynomials of degree `n` along a ring
homomorphism `f : R →+* S`, as an `f`-semilinear map. -/
noncomputable def mapHomogeneousSubmodule {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (n : ℕ) : homogeneousSubmodule σ R n →ₛₗ[f] homogeneousSubmodule σ S n where
  toFun p := ⟨map f p, p.property.map f⟩
  map_add' p q := Subtype.ext (map_add (map f) (p : MvPolynomial σ R) q)
  map_smul' a p := Subtype.ext <| by simp [smul_eq_C_mul]

@[simp]
theorem coe_mapHomogeneousSubmodule_apply {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {n : ℕ} (p : homogeneousSubmodule σ R n) :
    (mapHomogeneousSubmodule f n p : MvPolynomial σ S) = map f p :=
  (rfl)

/-- Changing coefficients sends the monomial basis to the monomial basis. -/
@[simp]
theorem mapHomogeneousSubmodule_homogeneousMonomialBasis {σ R S : Type*} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (n : ℕ) (s : {s : σ →₀ ℕ // s.degree = n}) :
    mapHomogeneousSubmodule f n (homogeneousMonomialBasis n s) = homogeneousMonomialBasis n s :=
  Subtype.ext <| by simp

/-- Changing coefficients along `f` and then along `g` is changing them along `g.comp f`. -/
@[simp]
theorem mapHomogeneousSubmodule_mapHomogeneousSubmodule {σ R S T : Type*} [CommSemiring R]
    [CommSemiring S] [CommSemiring T] (f : R →+* S) (g : S →+* T) {n : ℕ}
    (p : homogeneousSubmodule σ R n) :
    mapHomogeneousSubmodule g n (mapHomogeneousSubmodule f n p) =
      mapHomogeneousSubmodule (g.comp f) n p :=
  Subtype.ext <| by simp [map_map]

/-- Changing coefficients along the identity does nothing. -/
@[simp]
theorem mapHomogeneousSubmodule_id_apply {σ R : Type*} [CommSemiring R] {n : ℕ}
    (p : homogeneousSubmodule σ R n) : mapHomogeneousSubmodule (RingHom.id R) n p = p :=
  Subtype.ext <| by simp [map_id]

/-- Exponent vectors of degree `w` in two variables are determined by their value at `0`. -/
noncomputable def finsuppDegreeFinTwoEquiv (w : ℕ) :
    {s : Fin 2 →₀ ℕ // s.degree = w} ≃ Fin (w + 1) where
  toFun s := ⟨s.val 0, by
    have h := s.property
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
    omega⟩
  invFun j := ⟨Finsupp.single (0 : Fin 2) (j : ℕ) + Finsupp.single 1 (w - j), by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    simp
    omega⟩
  left_inv s := by
    have h := s.property
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
    ext i
    fin_cases i
    · simp
    · simp; omega
  right_inv j := by ext; simp

/-- The equivalence sends an exponent vector of degree `w` to its value at `0`. -/
@[simp]
theorem coe_finsuppDegreeFinTwoEquiv_apply (w : ℕ) (s : {s : Fin 2 →₀ ℕ // s.degree = w}) :
    (finsuppDegreeFinTwoEquiv w s : ℕ) = s.val 0 :=
  (rfl)

@[simp]
theorem coe_finsuppDegreeFinTwoEquiv_symm (w : ℕ) (j : Fin (w + 1)) :
    ((finsuppDegreeFinTwoEquiv w).symm j).val =
      Finsupp.single (0 : Fin 2) (j : ℕ) + Finsupp.single 1 (w - j) :=
  (rfl)

/-- The dimension of a homogeneous component is the number of exponent vectors of its degree. -/
theorem finrank_homogeneousSubmodule (σ R : Type*) [CommSemiring R]
    [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (homogeneousSubmodule σ R n) =
      Nat.card (↥{d : σ →₀ ℕ | d.degree = n}) := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  exact Module.finrank_eq_nat_card_basis
    (basisRestrictSupport R {d : σ →₀ ℕ | d.degree = n})

/-- The dimension of a homogeneous component is a multichoose number. -/
@[simp]
theorem finrank_homogeneousSubmodule_eq_multichoose (σ R : Type*) [Fintype σ]
    [CommSemiring R] [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (homogeneousSubmodule σ R n) = (Fintype.card σ).multichoose n := by
  rw [finrank_homogeneousSubmodule, Nat.card_coe_set_eq, Finsupp.ncard_setOf_degree_eq]

/-- The polynomials of total degree at most `m` in `d = card σ` variables have dimension
`(m + d choose d)`. -/
theorem finrank_restrictTotalDegree (σ R : Type*) [Fintype σ] [CommSemiring R]
    [StrongRankCondition R] (m : ℕ) :
    Module.finrank R (restrictTotalDegree σ R m) =
      (m + Fintype.card σ).choose (Fintype.card σ) := by
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport R _)]
  simp only [Finsupp.sum, ← Finsupp.degree_apply, Set.coe_ofPred]
  exact Finsupp.card_degree_le_eq_choose σ m

/-- The degree-`w` homogeneous polynomials in two variables have dimension `w + 1`. -/
theorem finrank_homogeneousSubmodule_fin_two (R : Type*) [CommSemiring R]
    [StrongRankCondition R] (w : ℕ) :
    Module.finrank R (homogeneousSubmodule (Fin 2) R w) = w + 1 := by
  rw [finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_two]

/-- The basis of degree-one homogeneous polynomials consisting of the variables. -/
noncomputable def homogeneousSubmoduleOneBasis {σ R : Type*} [CommSemiring R] :
    Module.Basis σ R (homogeneousSubmodule σ R 1) :=
  (homogeneousMonomialBasis 1).reindex
    (Equiv.ofBijective (fun i : σ ↦ ⟨Finsupp.single i 1, Finsupp.degree_single i 1⟩) (by
      constructor
      · intro i j h
        exact Finsupp.single_left_injective Nat.one_ne_zero (congrArg Subtype.val h)
      · intro ⟨d, hd⟩
        have h : d ∈ Set.range (fun i : σ ↦ Finsupp.single i 1) := Finsupp.range_single_one ▸ hd
        obtain ⟨i, hi⟩ := h
        exact ⟨i, Subtype.ext hi⟩)).symm

/-- The degree-one basis vector indexed by a variable is that variable. -/
@[simp]
theorem homogeneousSubmoduleOneBasis_apply {σ R : Type*} [CommSemiring R] (i : σ) :
    homogeneousSubmoduleOneBasis i =
      (⟨X i, (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)⟩ :
        homogeneousSubmodule σ R 1) := by
  apply Subtype.ext
  simp only [homogeneousSubmoduleOneBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    coe_homogeneousMonomialBasis]
  -- The forward reindexing sends `i` to the unit exponent vector defining `X i`.
  rfl

end TauCeti
