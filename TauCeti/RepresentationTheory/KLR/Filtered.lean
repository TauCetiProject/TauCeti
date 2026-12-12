/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BraidPolynomial

/-!
# Filtered quiver Hecke parameters

A parameter family is filtered when every nonzero lower coefficient has weight at most
the weight of the leading terms. Equivalently, each quadratic relation polynomial lies
in the prescribed step of the polynomial weight filtration. These bounds are the polynomial
input to the degree filtration of a quiver Hecke algebra.

Every parameter family in finite Cartan type is filtered, even when its lower terms are
not homogeneous. The results hold over every commutative coefficient ring.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §1.
-/

public section

namespace TauCeti.KLR.Parameters

open _root_.MvPolynomial

variable {I k k' : Type*} [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Filtered parameters have no lower coefficient above the line joining the two leading
exponents. We use half the polynomial degrees, so the variables have weights `dᵢ,dⱼ`. -/
def IsFiltered : Prop :=
  ∀ i j (h : i ≠ j) (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)),
    A.symmetrizer i * (p : ℕ) + A.symmetrizer j * (q : ℕ) >
      A.symmetrizer i * edgeDegree A i j → P.s i j h p q = 0

/-- The coefficient criterion for filtered parameters. -/
theorem isFiltered_iff : P.IsFiltered ↔
    ∀ i j (h : i ≠ j) (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)),
      P.s i j h p q ≠ 0 →
        A.symmetrizer i * (p : ℕ) + A.symmetrizer j * (q : ℕ) ≤
          A.symmetrizer i * edgeDegree A i j := by
  constructor
  · intro hP i j h p q hs
    by_contra hn
    exact hs (hP i j h p q (by omega))
  · intro hP i j h p q hpq
    by_contra hs
    have := hP i j h p q hs
    omega

/-- Filteredness is preserved by any change of coefficient ring. -/
theorem IsFiltered.map {P : Parameters A k} (hP : P.IsFiltered) (f : k →+* k') :
    (P.map f).IsFiltered := by
  intro i j h p q hpq
  simp [hP i j h p q hpq]

/-- An injective coefficient map reflects filteredness. -/
@[simp]
theorem isFiltered_map_iff (f : k →+* k') (hf : Function.Injective f) :
    (P.map f).IsFiltered ↔ P.IsFiltered := by
  refine ⟨fun hP i j h p q hpq ↦ hf ?_, fun hP ↦ hP.map f⟩
  simpa using hP i j h p q hpq

/-- Homogeneous parameters are filtered: their lower coefficients of weight above the leading
weight vanish, since every coefficient of the wrong weight does. -/
theorem IsHomogeneous.isFiltered {P : Parameters A k} (hP : P.IsHomogeneous) : P.IsFiltered :=
  fun i j h p q hw => hP.s_eq_zero i j h p q (by
    rw [mul_comm (p : ℕ), mul_comm (q : ℕ)]
    exact hw.ne')

/-- Parameters with no lower terms are filtered. -/
@[simp]
theorem isFiltered_ofUnits (t : ∀ i j : I, i ≠ j → kˣ) (ht) :
    (ofUnits t ht : Parameters A k).IsFiltered := by
  intro i j h p q _
  simp

/-- Filtered parameters give quadratic relation polynomials of at most their leading degree,
with variable degrees `2dᵢ,2dⱼ`. -/
theorem IsFiltered.Q_mem_weightFiltration {P : Parameters A k} (hP : P.IsFiltered)
    (i j : I) :
    P.Q i j ∈ MvPolynomial.weightFiltration k ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
      (2 * A.symmetrizer i * edgeDegree A i j) := by
  classical
  by_cases h : i = j
  · subst j
    simp
  by_cases hz : A.cartan i j = 0
  · rw [P.Q_of_cartan_eq_zero h hz]
    exact MvPolynomial.C_mem_weightFiltration _ _
  have hs : A.symmetrizer i * edgeDegree A i j =
      A.symmetrizer j * edgeDegree A j i := by
    have := A.symmetrizes i j
    have := natCast_edgeDegree A h
    have := natCast_edgeDegree A (Ne.symm h)
    exact_mod_cast (by nlinarith : (A.symmetrizer i : ℤ) * edgeDegree A i j =
      A.symmetrizer j * edgeDegree A j i)
  rw [P.Q_of_cartan_ne_zero h hz]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · rw [C_mul_X_pow_eq_monomial]
      simp [Finsupp.weight_single, mul_comm]
    · apply Submodule.sum_mem
      intro p _
      apply Submodule.sum_mem
      intro q _
      by_cases hs : P.s i j h p q = 0
      · simp [hs]
      · have hpq := (P.isFiltered_iff.mp hP) i j h p q hs
        rw [C_mul_X_pow_eq_monomial, ← monomial_add_single]
        simp only [MvPolynomial.monomial_mem_weightFiltration_iff, map_add,
          Finsupp.weight_single, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        exact Or.inl (by nlinarith)
  · rw [C_mul_X_pow_eq_monomial]
    simp only [MvPolynomial.monomial_mem_weightFiltration_iff,
      Finsupp.weight_single, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
    exact Or.inl (by nlinarith)

/-- The coefficient condition is equivalent to the weighted degree bound on all quadratic
relation polynomials. No domain or nonzero-ring hypothesis is needed. -/
theorem isFiltered_iff_Q_mem_weightFiltration : P.IsFiltered ↔
    ∀ i j, P.Q i j ∈ MvPolynomial.weightFiltration k
      ![2 * A.symmetrizer i, 2 * A.symmetrizer j] (2 * A.symmetrizer i * edgeDegree A i j) := by
  classical
  refine ⟨fun hP ↦ hP.Q_mem_weightFiltration, ?_⟩
  intro hQ i j h p q hpq
  have hz : A.cartan i j ≠ 0 := by
    intro hz
    have he := (edgeDegree_eq_zero_iff A h).mpr hz
    have := p.isLt
    omega
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 (p : ℕ) + Finsupp.single 1 (q : ℕ)
  have hm : m ∉ (P.Q i j).support := by
    intro hm
    have hb := MvPolynomial.mem_weightFiltration_iff.mp (hQ i j) m hm
    simp only [m, map_add, Finsupp.weight_single, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at hb
    nlinarith
  have hleft : Finsupp.single (0 : Fin 2) (edgeDegree A i j) ≠ m := by
    simp [m, Finsupp.ext_iff, Fin.forall_fin_two, p.isLt.ne']
  have hright : Finsupp.single (1 : Fin 2) (edgeDegree A j i) ≠ m := by
    simp [m, Finsupp.ext_iff, Fin.forall_fin_two, q.isLt.ne']
  have heq (p' : Fin (edgeDegree A i j)) (q' : Fin (edgeDegree A j i)) :
      Finsupp.single (0 : Fin 2) (p' : ℕ) + Finsupp.single 1 (q' : ℕ) = m ↔
        p' = p ∧ q' = q := by
    simp [m, Finsupp.ext_iff, Fin.forall_fin_two, Fin.val_inj]
  have hc := notMem_support_iff.mp hm
  rw [P.Q_of_cartan_ne_zero h hz] at hc
  simpa [C_mul_X_pow_eq_monomial, ← monomial_add_single, coeff_monomial,
    hleft, hright, heq, ite_and] using hc

/-- The braid defect has weight at most the leading quadratic weight minus the weight of
one first-colour variable. Equal or disconnected colours have zero defect. -/
theorem IsFiltered.braidPolynomial_mem_weightFiltration {P : Parameters A k}
    (hP : P.IsFiltered) (i j : I) :
    P.braidPolynomial i j ∈ MvPolynomial.weightFiltration k
      ![2 * A.symmetrizer i, 2 * A.symmetrizer i, 2 * A.symmetrizer j]
        (2 * A.symmetrizer i * (edgeDegree A i j - 1)) := by
  by_cases h : i = j
  · subst j
    simp
  by_cases hz : A.cartan i j = 0
  · simp [P.braidPolynomial_of_cartan_eq_zero h hz]
  have hm : 0 < edgeDegree A i j :=
    Nat.pos_of_ne_zero (fun he ↦ hz ((edgeDegree_eq_zero_iff A h).mp he))
  have he : 2 * A.symmetrizer i * (edgeDegree A i j - 1) + 2 * A.symmetrizer i =
      2 * A.symmetrizer i * edgeDegree A i j := by
    nlinarith [Nat.sub_add_cancel hm]
  rw [braidPolynomial_def]
  apply firstDividedDifference_mem_weightFiltration
  simpa only [he] using hP.Q_mem_weightFiltration i j

/-- If one Cartan entry at every edge is `-1`, all parameter choices are filtered. This
includes finite type and also applies without a finite colour set. -/
theorem isFiltered_of_cartan_eq_neg_one
    (hA : ∀ i j, i ≠ j → A.cartan i j = 0 ∨ A.cartan i j = -1 ∨ A.cartan j i = -1) :
    P.IsFiltered := by
  intro i j h p q hpq
  have hp : (p : ℤ) < -A.cartan i j := by
    have := natCast_edgeDegree A h
    have : (p : ℤ) < edgeDegree A i j := by exact_mod_cast p.isLt
    omega
  have hq : (q : ℤ) < -A.cartan j i := by
    have := natCast_edgeDegree A (Ne.symm h)
    have : (q : ℤ) < edgeDegree A j i := by exact_mod_cast q.isLt
    omega
  have hgt : (A.symmetrizer i : ℤ) * p + A.symmetrizer j * q >
      -(A.symmetrizer i : ℤ) * A.cartan i j := by
    have he := natCast_edgeDegree A h
    have : (A.symmetrizer i : ℤ) * p + A.symmetrizer j * q >
        (A.symmetrizer i : ℤ) * edgeDegree A i j := by exact_mod_cast hpq
    nlinarith
  rcases hA i j h with hz | hi | hj
  · omega
  · have : (p : ℤ) = 0 := by omega
    have hs := A.symmetrizes i j
    have hb := mul_le_mul_of_nonneg_left (le_of_lt hq)
      (Int.natCast_nonneg (A.symmetrizer j))
    nlinarith
  · have : (q : ℤ) = 0 := by omega
    have hb := mul_le_mul_of_nonneg_left (le_of_lt hp)
      (Int.natCast_nonneg (A.symmetrizer i))
    nlinarith

/-- Every parameter family for a finite-type Cartan matrix is filtered. -/
theorem isFiltered_of_isFiniteCartan [Fintype I] [DecidableEq I]
    (hA : A.cartan.IsFiniteCartan) : P.IsFiltered := by
  apply P.isFiltered_of_cartan_eq_neg_one
  intro i j h
  have hp := hA.pair_apply_apply_mem_set h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  aesop

end TauCeti.KLR.Parameters
