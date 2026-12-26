/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Homogeneous certificates for forms without common projective zeros

If a family of forms of degree `d` has no common projective zero on a homogeneous algebraic
set, a common power of each coordinate is a combination of the forms modulo its equations.
The coefficients are homogeneous of degree equal to the exponent minus `d`.

`TauCeti.exists_pow_eq_mulVec` evaluates this certificate at the points of the algebraic set: the
powers of the coordinates are the product of a matrix over the coefficient field with a vector of
products of monomials and values of the forms.

The proof of the certificate adapts the linear-form case from AxiomMath/Mordell at revision
`5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/Height/Weil/LinearMapLower.lean`, lines 44–123 (Apache 2.0).
-/

public section

open Finset MvPolynomial

namespace TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If the simultaneous zero set of the homogeneous equations `S` and the forms `F` over an
algebraically closed extension is contained in the origin, the forms express a common power of
each variable modulo the equations. The certificate is already defined over the coefficient
field. -/
theorem exists_homogeneous_coordinate_certificate {k L σ ι : Type*} [Field k] [Field L]
    [Algebra k L] [IsAlgClosed L] [Finite σ] [Fintype ι]
    (S : Set (MvPolynomial σ k)) (hS : ∀ P ∈ S, ∃ e, P.IsHomogeneous e)
    {d : ℕ} (F : ι → MvPolynomial σ k) (hF : ∀ j, (F j).IsHomogeneous d)
    (hzero : zeroLocus L (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ n ≥ d, ∃ G : ι → σ → MvPolynomial σ k, (∀ j i, (G j i).IsHomogeneous (n - d)) ∧
      ∀ i, X i ^ n - ∑ j, G j i * F j ∈ Ideal.span S := by
  classical
  let := Fintype.ofFinite σ
  set I : Ideal (MvPolynomial σ k) := Ideal.span S ⊔ Ideal.span (Set.range F)
  have hrad (i : σ) : (X i : MvPolynomial σ k) ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L), mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := hzero hx
    simp [hx0]
  choose m hm using hrad
  let n := (∑ i, m i) + d
  have hdn : d ≤ n := Nat.le_add_left _ _
  have hx (i : σ) : (X i : MvPolynomial σ k) ^ n ∈ I := by
    have hi : m i ≤ n :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_right _ _)
    rw [← Nat.sub_add_cancel hi, pow_add]
    exact I.mul_mem_left _ (hm i)
  have hdec (i : σ) : ∃ q ∈ Ideal.span S, ∃ g : ι → MvPolynomial σ k,
      q + ∑ j, g j * F j = X i ^ n := by
    obtain ⟨q, hq, z, hz, he⟩ := Submodule.mem_sup.mp (hx i)
    obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    exact ⟨q, hq, g, he⟩
  choose q hq g hg using hdec
  refine ⟨n, hdn, fun j i => homogeneousComponent (n - d) (g i j),
    fun _ _ => homogeneousComponent_isHomogeneous _ _, fun i => ?_⟩
  have he := congrArg (homogeneousComponent n) (hg i)
  rw [map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow i n)] at he
  simp_rw [fun j => (hF j).homogeneousComponent_mul_right (g i j) n, ite_eq_left hdn] at he
  rw [← he, add_sub_cancel_right]
  exact homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ S hS) (hq i) n

/-- **The homogeneous certificate in matrix form.** If forms `F j` of degree `d` over `k` have no
common nonzero zero on the zero set of the homogeneous equations `S` over an algebraically closed
extension, then for some `n ≥ d` the powers `x i ^ n` of the coordinates of a point `x` of the zero
set of `S` in any `k`-algebra are linear, with matrix over `k`, in the products of monomials of
degree `n - d` in `x` and values `F j x`. -/
theorem exists_pow_eq_mulVec {k L A σ ι : Type*} [Field k] [Field L] [Algebra k L]
    [IsAlgClosed L] [CommRing A] [Algebra k A] [Finite σ] [Fintype ι]
    (S : Set (MvPolynomial σ k)) (hS : ∀ P ∈ S, ∃ e, P.IsHomogeneous e)
    {d : ℕ} (F : ι → MvPolynomial σ k) (hF : ∀ j, (F j).IsHomogeneous d)
    (hzero : zeroLocus L (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ (n : ℕ) (T : Finset (σ →₀ ℕ)) (B : Matrix σ (T × ι) k), d ≤ n ∧
      (∀ t : T, t.val.degree = n - d) ∧ ∀ x : σ → A, (∀ P ∈ S, aeval x P = 0) →
        x ^ n = (B.map (algebraMap k A)).mulVec
          fun p : T × ι ↦ (p.1.val.prod fun i e ↦ x i ^ e) * aeval x (F p.2) := by
  -- `X i ^ n ≡ ∑ j, G j i * F j` modulo the equations, with `G j i` a form of degree `n - d`.
  obtain ⟨n, hn, G, hG, hcert⟩ := exists_homogeneous_coordinate_certificate S hS F hF hzero
  obtain ⟨T, C, hT, hC⟩ :=
    exists_aeval_eq_mulVec (A := A) (fun p : σ × ι ↦ G p.2 p.1) fun p ↦ hG p.2 p.1
  refine ⟨n, T, Matrix.of fun i p ↦ C (i, p.2) p.1, hn, hT, fun x hx ↦ funext fun i ↦ ?_⟩
  let M (t : T) : A := t.val.prod fun i e ↦ x i ^ e
  let φ : MvPolynomial σ k →+* A := (aeval x : MvPolynomial σ k →ₐ[k] A)
  have hker : Ideal.span S ≤ RingHom.ker φ :=
    Ideal.span_le.mpr fun P hP ↦ RingHom.mem_ker.mpr (hx P hP)
  have hi : aeval x (X i ^ n - ∑ j, G j i * F j) = 0 := RingHom.mem_ker.mp (hker (hcert i))
  rw [map_sub, map_pow, aeval_X, map_sum, sub_eq_zero] at hi
  have hGi (j : ι) : aeval x (G j i) = ∑ t : T, algebraMap k A (C (i, j) t) * M t := by
    simpa only [M, Matrix.mulVec, dotProduct, Matrix.map_apply] using congrFun (hC x) (i, j)
  calc (x ^ n) i
      = ∑ j, aeval x (G j i * F j) := hi
    _ = ∑ j, ∑ t : T, algebraMap k A (C (i, j) t) * (M t * aeval x (F j)) := by
        simp only [map_mul, hGi, Finset.sum_mul, mul_assoc]
    _ = ∑ p : T × ι, algebraMap k A (C (i, p.2) p.1) * (M p.1 * aeval x (F p.2)) := by
        rw [Fintype.sum_prod_type_right]
    _ = _ := by simp only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]

end TauCeti
