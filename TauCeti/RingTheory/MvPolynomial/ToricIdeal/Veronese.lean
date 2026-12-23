/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Veronese
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.Algebra.MvPolynomial.Monomial.Quadratic
import TauCeti.Data.Fin.Tuple.NatAntidiagonal
import TauCeti.Data.Finsupp.Multiset

/-!
# The ideal of the Veronese image

The quadrics in `TauCeti.veroneseRelation` generate all polynomial relations between the
monomials of a fixed positive degree, over any commutative ring
(`TauCeti.ker_aeval_veroneseMonomials`). Over an infinite field, with at least one
source coordinate, they generate the vanishing ideal of the union of the lines
in the projective image (`Projectivization.vanishingIdeal_iUnion_veronese`).
This gives the ideal counterpart of `Projectivization.range_veronese`.

We use the binomial presentation `TauCeti.toricIdeal_eq_span`. Think of a product of
Veronese variables as a table of exponents, with one row of sum `d` for each factor.
A quadratic relation redistributes two rows while preserving their column sums.
To compare tables with the same column sums, extract the last row of one from the
other, then repeat on the remaining rows.

## References

* J. Harris, *Algebraic Geometry: A First Course*, Lecture 2, Example 2.4,
  for the Veronese map and its quadratic equations.
-/

public section

open Finset MvPolynomial Finsupp
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {N d : ℕ}

/-- The total degree in the original variables is `d` times the number of factors. -/
@[simp]
theorem _root_.Finsupp.sum_linearCombination_veroneseExponent (u : Fin (veroneseDim N d) →₀ ℕ) :
    ∑ i, linearCombination ℕ (veroneseExponent N d) u i = u.degree * d := by
  induction u using Finsupp.induction_add_single_one with
  | zero => simp
  | add_single_one b u ih => simp [sum_add_distrib, ih, add_mul]

-- Choose a row between a prescribed lower bound and the available column sums.
private theorem exists_veroneseExponent_between {x y : Fin N → ℕ} (h : x ≤ y)
    (hx : ∑ i, x i ≤ d) (hy : d ≤ ∑ i, y i) :
    ∃ c, x ≤ veroneseExponent N d c ∧ veroneseExponent N d c ≤ y := by
  obtain ⟨z, hz, hzy⟩ := Nat.exists_mem_antidiagonalTuple_le (y - x)
    (k := d - ∑ i, x i) (by
      simp only [Pi.sub_apply, sum_tsub_distrib _ (fun i _ ↦ h i)]
      omega)
  have hsum : ∑ i, (z + x) i = d := by
    simp only [Pi.add_apply, sum_add_distrib, Nat.mem_antidiagonalTuple.mp hz,
      Nat.sub_add_cancel hx]
  refine ⟨(veroneseExponentEquiv N d).symm ⟨z + x, hsum⟩, ?_⟩
  rw [veroneseExponent_veroneseExponentEquiv_symm]
  exact ⟨le_add_self, (add_le_add_left hzy x).trans_eq (tsub_add_cancel_of_le h)⟩

-- The last row b already supplies part of a. Take the missing entries from a row c
-- extracted from the rest of the table, and put the surplus back as a row e.
private theorem exists_veronese_exchange (a b : Fin (veroneseDim N d)) {y : Fin N → ℕ}
    (hy : d ≤ ∑ i, y i) (ha : veroneseExponent N d a ≤ y + veroneseExponent N d b) :
    ∃ c e, veroneseExponent N d c ≤ y ∧
      veroneseExponent N d c + veroneseExponent N d b =
        veroneseExponent N d e + veroneseExponent N d a := by
  have hle := tsub_le_iff_right.mpr ha
  obtain ⟨c, hc, hcy⟩ := exists_veroneseExponent_between hle
    ((Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _).trans_eq (sum_veroneseExponent d a)) hy
  have h := tsub_le_iff_right.mp hc
  let z := veroneseExponent N d c + veroneseExponent N d b
  have hz : ∑ i, (z - veroneseExponent N d a) i = d := by
    simp only [Pi.sub_apply]
    rw [sum_tsub_distrib _ (fun i _ ↦ h i)]
    simp [sum_add_distrib]
  refine ⟨c, (veroneseExponentEquiv N d).symm ⟨_, hz⟩, hcy, ?_⟩
  rw [veroneseExponent_veroneseExponentEquiv_symm]
  exact (tsub_add_cancel_of_le h).symm

section Relations

variable {R S : Type*} [CommRing R] [Ring S]
  (f : MvPolynomial (Fin (veroneseDim N d)) R →+* S)
  (hf : ∀ q, f (veroneseRelation R N d q) = 0)

include hf

-- In any quotient satisfying the quadrics we can extract any row bounded by
-- the column sums. Keep track of the column sums of the remaining product.
private theorem exists_veronese_factor (hd : d ≠ 0) (u : Fin (veroneseDim N d) →₀ ℕ)
    (a : Fin (veroneseDim N d))
    (ha : veroneseExponent N d a ≤ linearCombination ℕ (veroneseExponent N d) u) :
    ∃ w, linearCombination ℕ (veroneseExponent N d) u =
        linearCombination ℕ (veroneseExponent N d) w + veroneseExponent N d a ∧
      f (monomial u 1) = f (monomial w 1) * f (X a) := by
  induction u using Finsupp.induction_add_single_one generalizing a with
  | zero =>
    have := Finset.sum_le_sum (s := univ) fun i _ ↦ ha i
    simp [hd] at this
  | add_single_one b u ih =>
    simp only [map_add, linearCombination_single, one_smul] at ha ⊢
    by_cases hu : u = 0
    · subst u
      rw [map_zero, zero_add] at ha
      have hab : a = b := veroneseExponent_injective d (funext fun i ↦
        (sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ ha j)).mp (by simp) i (mem_univ _))
      exact ⟨0, by rw [hab], by rw [hab, monomial_add_single, pow_one, map_mul]⟩
    have hy : d ≤ ∑ i, linearCombination ℕ (veroneseExponent N d) u i := by
      rw [sum_linearCombination_veroneseExponent]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mt (degree_eq_zero_iff u).mp hu))
    obtain ⟨c, e, hc, he⟩ := exists_veronese_exchange a b hy ha
    obtain ⟨v, hv, hv'⟩ := ih c hc
    have hswap : f (X c) * f (X b) = f (X e) * f (X a) := by
      simpa only [veroneseRelation_def, map_sub, map_mul, sub_eq_zero] using
        hf ⟨((c, b), (e, a)), he⟩
    refine ⟨v + single e 1, ?_, ?_⟩
    · simp only [map_add, linearCombination_single, one_smul, hv, add_assoc, he]
    · simp only [monomial_add_single, pow_one, map_mul, hv', mul_assoc, hswap]

private theorem map_monomial_eq_of_veronese (hd : d ≠ 0)
    {u v : Fin (veroneseDim N d) →₀ ℕ}
    (h : linearCombination ℕ (veroneseExponent N d) u =
      linearCombination ℕ (veroneseExponent N d) v) :
    f (monomial u 1) = f (monomial v 1) := by
  induction v using Finsupp.induction_add_single_one generalizing u with
  | zero =>
    have hu := sum_linearCombination_veroneseExponent u
    rw [h, map_zero] at hu
    have : u = 0 := by simpa [hd, degree_eq_zero_iff] using hu.symm
    rw [this]
  | add_single_one a v ih =>
    rw [map_add, linearCombination_single, one_smul] at h
    obtain ⟨w, hw, hw'⟩ := exists_veronese_factor f hf hd u a (h.symm ▸ le_add_self)
    simp only [hw', ih (add_right_cancel (hw.symm.trans h)), monomial_add_single, pow_one, map_mul]

end Relations

variable (R : Type*) [CommRing R]

/-- The toric ideal of all degree-`d` exponent vectors for positive `d` is generated by
the quadratic binomials exchanging pairs of vectors with the same sum. -/
theorem toricIdeal_veroneseExponent (N : ℕ) (hd : d ≠ 0) :
    toricIdeal R (veroneseExponent N d) = Ideal.span (Set.range (veroneseRelation R N d)) := by
  apply le_antisymm
  · rw [toricIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    apply Ideal.Quotient.eq.mp
    refine map_monomial_eq_of_veronese (Ideal.Quotient.mk _) (fun q ↦ ?_) hd huv
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self q))
  · rw [Ideal.span_le]
    rintro _ ⟨q, rfl⟩
    rw [veroneseRelation_def, X_mul_X_eq_monomial, X_mul_X_eq_monomial]
    apply monomial_sub_monomial_mem_toricIdeal
    simpa using q.property

/-- Substituting the degree-`d` monomials for the projective coordinates has kernel
generated by the Veronese quadrics. This is a polynomial identity over any base ring. -/
theorem ker_aeval_veroneseMonomials (N : ℕ) (hd : d ≠ 0) :
    RingHom.ker (aeval (R := R) (veroneseMonomials d (X : Fin N → MvPolynomial (Fin N) R)) :
      MvPolynomial (Fin (veroneseDim N d)) R →+* MvPolynomial (Fin N) R) =
      Ideal.span (Set.range (veroneseRelation R N d)) := by
  let e : (Fin N → ℕ) ≃+ (Fin N →₀ ℕ) := Finsupp.addEquivFunOnFinite.symm
  have h : veroneseMonomials d (X : Fin N → MvPolynomial (Fin N) R) =
      fun i ↦ monomial ((e.toAddMonoidHom ∘ veroneseExponent N d) i) (1 : R) := by
    funext i
    rw [veroneseMonomials_apply, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    -- The additive equivalence has the same inverse function as equivFunOnFinite.
    exact Finset.prod_congr rfl fun j _ ↦ congrArg (X j ^ ·)
      (congrFun (Finsupp.coe_equivFunOnFinite_symm (veroneseExponent N d i)).symm j)
  rw [h, ← toricIdeal_eq_ker_aeval_monomial,
    toricIdeal_comp_of_injective R _ (g := e.toAddMonoidHom) e.injective,
    toricIdeal_veroneseExponent R N hd]

end TauCeti

namespace Projectivization

open TauCeti

/-- Over an infinite field, the ideal of polynomials vanishing on every vector of every
line in the Veronese image is generated by the quadratic binomials. The source has at
least one coordinate so the union of the lines contains the origin. -/
theorem vanishingIdeal_iUnion_veronese (K : Type*) [Field K] [Infinite K] (N : ℕ) [NeZero N]
    {d : ℕ} (hd : d ≠ 0) :
    vanishingIdeal (K := K) K (⋃ L : ℙ K (Fin N → K), ↑(veronese K d L).submodule) =
      Ideal.span (Set.range (veroneseRelation K N d)) := by
  apply le_antisymm
  · rw [← ker_aeval_veroneseMonomials K N hd]
    intro p hp
    rw [RingHom.mem_ker, RingHom.coe_coe]
    -- A polynomial identity can be tested on the torus, which avoids the zero vector.
    refine MvPolynomial.funext_set (fun _ ↦ {0}ᶜ)
      (fun _ ↦ (Set.finite_singleton 0).infinite_compl) fun v hv ↦ ?_
    have hv0 : v ≠ 0 := fun h ↦ hv 0 (Set.mem_univ _) (congrFun h 0)
    have hmem : veroneseMonomials d v ∈ (veronese K d (mk K v hv0)).submodule := by
      rw [veronese_mk, submodule_mk]
      exact Submodule.mem_span_singleton_self _
    have he := mem_vanishingIdeal_iff.mp hp _ (Set.mem_iUnion.mpr ⟨mk K v hv0, hmem⟩)
    rw [map_zero, ← aeval_eq_eval, comp_aeval_apply]
    refine Eq.trans ?_ he
    congr 2
    funext i
    simp
  · rw [Ideal.span_le]
    rintro _ ⟨q, rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    obtain ⟨L, hL⟩ := Set.mem_iUnion.mp hy
    induction L using Projectivization.ind with | h v hv => ?_
    rw [veronese_mk, submodule_mk] at hL
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hL
    rw [aeval_eq_eval, (isHomogeneous_veroneseRelation K N d q).eval_smul,
      eval_veroneseMonomials_veroneseRelation, mul_zero]

end Projectivization
