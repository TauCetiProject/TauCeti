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

The proof adapts the linear-form case from AxiomMath/Mordell at revision
`5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/Height/Weil/LinearMapLower.lean`, lines 44–123 (Apache 2.0).
-/

public section

open Finset MvPolynomial

namespace TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem homogeneousComponent_mem_span {k σ : Type*} [CommSemiring k]
    {S : Set (MvPolynomial σ k)} (hS : ∀ F ∈ S, ∃ d, F.IsHomogeneous d)
    {f : MvPolynomial σ k} (hf : f ∈ Ideal.span S) (n : ℕ) :
    homogeneousComponent n f ∈ Ideal.span S := by
  have h := Ideal.homogeneous_span (homogeneousSubmodule σ k) S fun F hF => by
    obtain ⟨d, hd⟩ := hS F hF
    exact ⟨d, hd⟩
  have he : (DirectSum.decompose (homogeneousSubmodule σ k) f n : MvPolynomial σ k) =
      homogeneousComponent n f := decomposition.decompose'_apply f n
  exact he ▸ h n hf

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
  exact homogeneousComponent_mem_span hS (hq i) n

end TauCeti
