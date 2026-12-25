/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.Fin.VecNotation

/-!
# Homogeneous quiver Hecke parameters

A parameter family is homogeneous when each nonzero lower coefficient has the same weight
as the leading terms. This is equivalent to weighted homogeneity of its parameter polynomials,
with variable weights twice the symmetrizer. These are the degrees in the quadratic relations
of the graded quiver Hecke algebra.

When each pair of distinct colours has a Cartan entry at least `-1`, as in finite type or for a
simply laced datum, a homogeneous family has no lower coefficients at all.

Deleting coefficients of the wrong weight gives a homogeneous parameter family. Its parameter
polynomial is exactly the component of the original polynomial at the prescribed leading weight;
this construction commutes with coefficient change.

Over a `ℤ`-graded coefficient ring, a family is homogeneous over the grading
(`TauCeti.KLR.Parameters.IsHomogeneousOver`) when each lower coefficient has the degree missing
from its monomial; over a ring concentrated in degree `0` this is ordinary homogeneity.

## Main results

* `TauCeti.KLR.Parameters.IsHomogeneous.eq_ofUnits`: when each pair of colours has a Cartan entry
  at least `-1`, homogeneous families have no lower coefficients.
* `TauCeti.KLR.Parameters.IsHomogeneous.eq_ofUnits_of_isSimplyLaced`: the same for a simply laced
  datum.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §1.
-/

public section

namespace TauCeti.KLR

open MvPolynomial

variable {I k k' : Type*} [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I}


namespace Parameters

variable (P : Parameters A k)

/-- A family is homogeneous if every lower coefficient of the wrong weight vanishes. -/
def IsHomogeneous : Prop :=
  ∀ i j (h : i ≠ j) (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)),
    (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j ≠
      A.symmetrizer i * edgeDegree A i j → P.s i j h p q = 0

/-- Homogeneity is exactly the vanishing of lower coefficients of the wrong weight. -/
theorem isHomogeneous_iff : P.IsHomogeneous ↔
    ∀ i j (h : i ≠ j) (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)),
      (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j ≠
        A.symmetrizer i * edgeDegree A i j → P.s i j h p q = 0 := Iff.rfl

/-- A homogeneous family's lower coefficients vanish away from the leading weight. -/
theorem IsHomogeneous.s_eq_zero {P : Parameters A k} (hP : P.IsHomogeneous)
    (i j : I) (h : i ≠ j) (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i))
    (hw : (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j ≠
      A.symmetrizer i * edgeDegree A i j) : P.s i j h p q = 0 :=
  hP i j h p q hw

/-- Homogeneity is preserved by every change of coefficient ring. -/
theorem IsHomogeneous.map {P : Parameters A k} (hP : P.IsHomogeneous) (f : k →+* k') :
    (P.map f).IsHomogeneous := by
  intro i j hij p q hw
  simp [hP i j hij p q hw]

section GradedCoefficients

variable {σ : Type*} [SetLike σ k] (𝓑 : ℤ → σ)

/-- Parameters over a `ℤ`-graded coefficient ring are *homogeneous over* the grading `𝓑` when
every leading unit `tᵢⱼ` has degree `0` and the coefficient `sᵢⱼ^(pq)` of `u^p v^q` has the
missing degree `2(dᵢ(-aᵢⱼ) - p dᵢ - q dⱼ)`. Then every quadratic relation polynomial `Qᵢⱼ` is
homogeneous of degree `2dᵢ(-aᵢⱼ)` when the variables have degrees `2dᵢ` and `2dⱼ`. -/
structure IsHomogeneousOver : Prop where
  /-- Leading units have degree zero. -/
  t_mem (i j : I) (h : i ≠ j) : (P.t i j h : k) ∈ 𝓑 0
  /-- Lower coefficients have their missing degree. -/
  s_mem (i j : I) (h : i ≠ j) (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    P.s i j h p q ∈ 𝓑 (2 * ((A.symmetrizer i * edgeDegree A i j : ℕ) -
      (A.symmetrizer i * p + A.symmetrizer j * q : ℕ) : ℤ))

variable {𝓑} in
/-- Over a coefficient ring concentrated in degree `0`, homogeneity over the grading is ordinary
homogeneity. -/
theorem isHomogeneousOver_iff_isHomogeneous (h𝓑 : ∀ a (b : k), b ∈ 𝓑 a ↔ a = 0 ∨ b = 0) :
    P.IsHomogeneousOver 𝓑 ↔ P.IsHomogeneous := by
  have hw (i j : I) (p q : ℕ) :
      2 * (((A.symmetrizer i * edgeDegree A i j : ℕ) : ℤ) -
        ((A.symmetrizer i * p + A.symmetrizer j * q : ℕ) : ℤ)) = 0 ↔
        p * A.symmetrizer i + q * A.symmetrizer j = A.symmetrizer i * edgeDegree A i j := by
    rw [mul_comm p, mul_comm q]
    omega
  refine ⟨fun hP i j h p q hne => ((h𝓑 _ _).mp (hP.s_mem i j h p q)).resolve_left
    fun h0 => hne ((hw i j p q).mp h0), fun hP => ⟨fun i j h => (h𝓑 _ _).mpr (.inl rfl),
    fun i j h p q => (h𝓑 _ _).mpr ?_⟩⟩
  by_cases hne : (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j =
    A.symmetrizer i * edgeDegree A i j
  · exact .inl ((hw i j p q).mpr hne)
  · exact .inr (hP i j h p q hne)

end GradedCoefficients

/-- Vanishing lower coefficients always give homogeneous parameters. -/
@[simp]
theorem isHomogeneous_ofUnits (t : ∀ i j : I, i ≠ j → kˣ) (ht) :
    (ofUnits t ht : Parameters A k).IsHomogeneous := by
  intro i j hij p q _
  simp

/-- **Homogeneous families have no lower coefficients when each pair of distinct colours has a
Cartan entry at least `-1`**, as in finite type: a lower monomial then involves only one of the
two variables, below its leading exponent, so its weight is smaller than the leading weight. -/
theorem IsHomogeneous.eq_ofUnits
    (hA : ∀ i j : I, i ≠ j → -1 ≤ A.cartan i j ∨ -1 ≤ A.cartan j i)
    {P : Parameters A k} (hP : P.IsHomogeneous) : P = ofUnits P.t P.t_symm := by
  refine Parameters.ext (funext fun i ↦ funext fun j ↦ funext fun h ↦ (ofUnits_t _ _ i j h).symm)
    (funext fun i ↦ funext fun j ↦ funext fun h ↦ funext fun p ↦ funext fun q ↦ ?_)
  rw [ofUnits_s]
  refine hP.s_eq_zero i j h p q ?_
  have hdi := A.symmetrizer_pos i
  have hdj := A.symmetrizer_pos j
  have hsym := symmetrizer_mul_edgeDegree A i j
  have hp := p.isLt
  have hq := q.isLt
  rcases hA i j h with hij | hji
  · -- The first leading exponent is at most one, so the lower monomial is a power of `v`.
    have he : edgeDegree A i j ≤ 1 := by have := natCast_edgeDegree A h; omega
    have hp0 : (p : ℕ) = 0 := by omega
    rw [hp0, zero_mul, zero_add, hsym, mul_comm (q : ℕ)]
    exact (Nat.mul_lt_mul_of_pos_left hq hdj).ne
  · -- The second leading exponent is at most one, so the lower monomial is a power of `u`.
    have he : edgeDegree A j i ≤ 1 := by have := natCast_edgeDegree A (Ne.symm h); omega
    have hq0 : (q : ℕ) = 0 := by omega
    rw [hq0, zero_mul, add_zero, mul_comm]
    exact (Nat.mul_lt_mul_of_pos_left hp hdi).ne

/-- For a simply laced datum, homogeneous families have no lower coefficients. -/
theorem IsHomogeneous.eq_ofUnits_of_isSimplyLaced (hA : A.cartan.IsSimplyLaced)
    {P : Parameters A k} (hP : P.IsHomogeneous) : P = ofUnits P.t P.t_symm :=
  hP.eq_ofUnits fun i j h ↦ Or.inl (by rcases hA h with hz | hz <;> omega)

/-- Delete all lower coefficients whose weight differs from the leading weight. -/
noncomputable def homogeneousPart : Parameters A k where
  t := P.t
  t_symm := P.t_symm
  s i j h p q := if (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j =
    A.symmetrizer i * edgeDegree A i j then P.s i j h p q else 0
  s_symm i j h p q := by
    rw [P.s_symm i j h p q, symmetrizer_mul_edgeDegree A i j]
    simp only [add_comm]

@[simp]
theorem homogeneousPart_t (i j : I) (h : i ≠ j) :
    P.homogeneousPart.t i j h = P.t i j h := (rfl)

/-- The lower coefficient of the homogeneous part is selected by its weight. -/
@[simp]
theorem homogeneousPart_s (i j : I) (h : i ≠ j) (p q) :
    P.homogeneousPart.s i j h p q =
      if (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j =
        A.symmetrizer i * edgeDegree A i j then P.s i j h p q else 0 := (rfl)

/-- The coefficient-deletion construction always gives homogeneous parameters. -/
@[simp]
theorem isHomogeneous_homogeneousPart : P.homogeneousPart.IsHomogeneous := by
  intro i j h p q hw
  simp [hw]

/-- The parameter family obtained by deleting coefficients of the wrong weight is homogeneous, so
instances requiring homogeneous parameters, such as the grading of its quiver Hecke algebra, apply
to it. -/
instance : Fact P.homogeneousPart.IsHomogeneous :=
  ⟨P.isHomogeneous_homogeneousPart⟩

/-- A family is unchanged by coefficient deletion exactly when it is homogeneous. -/
@[simp]
theorem homogeneousPart_eq_self_iff : P.homogeneousPart = P ↔ P.IsHomogeneous := by
  refine ⟨fun h => h ▸ P.isHomogeneous_homogeneousPart, fun h => ?_⟩
  ext i j hij p q
  · rfl
  · simp only [homogeneousPart_s]
    split_ifs with hw
    · rfl
    · exact (h i j hij p q hw).symm

/-- Taking the homogeneous part twice has the same effect as taking it once. -/
@[simp]
theorem homogeneousPart_homogeneousPart : P.homogeneousPart.homogeneousPart =
    P.homogeneousPart :=
  (P.homogeneousPart.homogeneousPart_eq_self_iff).mpr P.isHomogeneous_homogeneousPart

/-- Taking the homogeneous part commutes with every coefficient specialization. -/
@[simp]
theorem homogeneousPart_map (f : k →+* k') :
    (P.map f).homogeneousPart = P.homogeneousPart.map f := by
  ext i j h p q
  · simp
  · simp only [homogeneousPart_s, map_s]
    split_ifs <;> simp_all

private theorem lowerTerm_degree_eq_iff (i j : I) (p q : ℕ) :
    p * (2 * A.symmetrizer i) + q * (2 * A.symmetrizer j) =
        2 * (A.symmetrizer i * edgeDegree A i j) ↔
      p * A.symmetrizer i + q * A.symmetrizer j = A.symmetrizer i * edgeDegree A i j := by
  rw [mul_left_comm p 2, mul_left_comm q 2, ← mul_add,
    Nat.mul_left_cancel_iff (by decide : 0 < 2)]

private theorem homogeneousPart_lowerTerm (i j : I) (hij : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    weightedHomogeneousComponent ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
        (2 * (A.symmetrizer i * edgeDegree A i j))
        (C (P.s i j hij p q) * X 0 ^ (p : ℕ) * X 1 ^ (q : ℕ)) =
      C (P.homogeneousPart.s i j hij p q) * X 0 ^ (p : ℕ) * X 1 ^ (q : ℕ) := by
  let w : Fin 2 → ℕ := ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
  have hm := ((isWeightedHomogeneous_X k w 0).pow (p : ℕ)).mul
    ((isWeightedHomogeneous_X k w 1).pow (q : ℕ))
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    nsmul_eq_mul, Nat.cast_id] at hm
  by_cases hw : (p : ℕ) * A.symmetrizer i + (q : ℕ) * A.symmetrizer j =
      A.symmetrizer i * edgeDegree A i j
  · have hd : (p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j) =
        2 * (A.symmetrizer i * edgeDegree A i j) := by
      exact (lowerTerm_degree_eq_iff i j p q).mpr hw
    rw [hd] at hm
    simp only [mul_assoc, weightedHomogeneousComponent_C_mul, homogeneousPart_s,
      ite_eq_left hw, hm.weightedHomogeneousComponent_same]
  · have hd : 2 * (A.symmetrizer i * edgeDegree A i j) ≠
        (p : ℕ) * (2 * A.symmetrizer i) + (q : ℕ) * (2 * A.symmetrizer j) := by
      exact Ne.symm ((lowerTerm_degree_eq_iff i j p q).not.mpr hw)
    simp only [mul_assoc, weightedHomogeneousComponent_C_mul, homogeneousPart_s,
      ite_eq_right hw, map_zero, zero_mul, hm.weightedHomogeneousComponent_ne _ hd, mul_zero]

/-- Deleting coefficients of the wrong weight selects exactly the component at the
prescribed leading weight, with no bound on the weights of the lower coefficients. -/
@[simp]
theorem Q_homogeneousPart (i j : I) :
    P.homogeneousPart.Q i j =
      weightedHomogeneousComponent ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
        (2 * (A.symmetrizer i * edgeDegree A i j)) (P.Q i j) := by
  classical
  by_cases hij : i = j
  · subst j; simp
  by_cases hz : A.cartan i j = 0
  · simp only [Q_of_cartan_eq_zero _ hij hz, homogeneousPart_t,
      (edgeDegree_eq_zero_iff A hij).mpr hz, mul_zero]
    exact (isWeightedHomogeneous_C _ _).weightedHomogeneousComponent_same.symm
  rw [Q_of_cartan_ne_zero _ hij hz, Q_of_cartan_ne_zero _ hij hz]
  let w : Fin 2 → ℕ := ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
  have hx₀ := (isWeightedHomogeneous_X k w 0).pow (edgeDegree A i j)
  have hx₁ := (isWeightedHomogeneous_X k w 1).pow (edgeDegree A j i)
  have h₀ : edgeDegree A i j • w 0 = 2 * (A.symmetrizer i * edgeDegree A i j) := by
    simp [w, Nat.mul_comm, Nat.mul_left_comm]
  have h₁ : edgeDegree A j i • w 1 = 2 * (A.symmetrizer i * edgeDegree A i j) := by
    simp only [w, Matrix.cons_val_one, Matrix.cons_val_fin_one, nsmul_eq_mul, Nat.cast_id]
    rw [mul_left_comm, mul_comm (edgeDegree A j i), ← symmetrizer_mul_edgeDegree A i j]
  rw [h₀] at hx₀
  rw [h₁] at hx₁
  dsimp only [w] at hx₀ hx₁
  simp only [map_add, map_sum]
  simp_rw [homogeneousPart_lowerTerm]
  simp only [weightedHomogeneousComponent_C_mul, hx₀.weightedHomogeneousComponent_same,
    hx₁.weightedHomogeneousComponent_same, homogeneousPart_t]

/-- Homogeneous parameters give weighted homogeneous quadratic-relation polynomials.
The variable weights are the dot degrees `2dᵢ,2dⱼ`. -/
theorem IsHomogeneous.Q {P : Parameters A k} (hP : P.IsHomogeneous) (i j : I) :
    (P.Q i j).IsWeightedHomogeneous ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
      (2 * (A.symmetrizer i * edgeDegree A i j)) := by
  rw [← (P.homogeneousPart_eq_self_iff).mpr hP, Q_homogeneousPart]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- The polynomial homogeneity criterion is exact, including over rings with zero divisors. -/
theorem isHomogeneous_iff_isWeightedHomogeneous_Q : P.IsHomogeneous ↔ ∀ i j,
    (P.Q i j).IsWeightedHomogeneous ![2 * A.symmetrizer i, 2 * A.symmetrizer j]
      (2 * (A.symmetrizer i * edgeDegree A i j)) := by
  refine ⟨fun h => h.Q, fun h i j hij p q hpq => ?_⟩
  have he := (h i j).coeff_eq_zero
    (Finsupp.single 0 (p : ℕ) + Finsupp.single 1 (q : ℕ))
  rw [P.coeff_Q_lower hij p q] at he
  apply he
  simp only [map_add, Finsupp.weight_single, Matrix.cons_val_zero, Matrix.cons_val_one,
    nsmul_eq_mul, Nat.cast_id]
  exact (lowerTerm_degree_eq_iff i j p q).not.mpr hpq

/-- A bijection of colours matching the Cartan matrix, symmetrizer and relation polynomials
preserves and reflects homogeneity of parameters. -/
theorem isHomogeneous_iff_of_relabel {J : Type*} {A' : SymmetrizableDatum J}
    {P' : Parameters A' k} (σ : I ≃ J)
    (hA : ∀ i j, A'.cartan (σ i) (σ j) = A.cartan i j)
    (hd : ∀ i, A'.symmetrizer (σ i) = A.symmetrizer i)
    (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j) :
    P.IsHomogeneous ↔ P'.IsHomogeneous := by
  rw [isHomogeneous_iff_isWeightedHomogeneous_Q,
    isHomogeneous_iff_isWeightedHomogeneous_Q]
  constructor
  · intro h i j
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    simpa only [hQ, hd, edgeDegree_def, hA] using h i j
  · intro h i j
    simpa only [hQ, hd, edgeDegree_def, hA] using h (σ i) (σ j)

end Parameters

end TauCeti.KLR
