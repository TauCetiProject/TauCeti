/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.LinearAlgebra.GradedDimension.Series
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.GroupTheory.Perm.Poincare
import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase

/-!
# The graded rank of polynomials over symmetric polynomials

Give every variable of `R[X₀, …, Xₙ₋₁]` the same integer degree `c`. The Artin monomials
`∏ Xᵢ^(aᵢ)` with `aᵢ < n - i` form a basis over the symmetric polynomials `Λₙ`
(`TauCeti.artinMonomialBasis`), and the Artin monomial of exponent `a` is homogeneous of degree
`c |a|`, where `|a| = ∑ aᵢ`. So the Artin coordinates of a homogeneous polynomial of degree `d`
are symmetric polynomials homogeneous of the complementary degrees `d - c |a|`, and the
polynomials of degree `d` are the direct sum, over the Artin exponents `a`, of the symmetric
polynomials of degree `d - c |a|` (`TauCeti.artinWeightedHomogeneousEquiv`).

The Artin exponents have the same degree generating function as the lengths of permutations,
`∑_a x^|a| = ∑_(w ∈ Sₙ) x^ℓ(w)`. Hence, for `c > 0`, the Laurent-series graded dimension of the
polynomial ring is `∑_(w ∈ Sₙ) q^(c ℓ(w))` times that of `Λₙ`: this factor is the graded rank of
polynomials over symmetric polynomials. With variables of degree two it is
`q^(n(n-1)/2) [n]_q!`, where the Laurent quantum factorial `[n]_q!` is the version of this
factor that is invariant under `q ↦ q⁻¹` (for `n = 2`, `1 + q² = q [2]_q`).

The polynomial representation `Polₙ` is free of rank `n!` over `Λₙ`. Its graded rank feeds the
graded dimensions of nilHecke and quiver Hecke algebras.

## Main results

* `TauCeti.artinWeightedHomogeneousEquiv`: the degree-`d` polynomials are the product, over the
  Artin exponents `a`, of the symmetric polynomials of degree `d - c |a|`.
* `TauCeti.sum_pow_sum_artinExponent`: `∑_a x^|a| = ∑_(w ∈ Sₙ) x^ℓ(w)`.
* `TauCeti.sum_T_artinExponent_degree`: `∑_a q^(2|a| - n(n-1)/2) = [n]_q!`.
* `TauCeti.sum_T_two_mul_permCoxeterSystem_length`: `∑_(w ∈ Sₙ) q^(2ℓ(w)) = q^(n(n-1)/2) [n]_q!`.
* `TauCeti.gradedDimensionSeries_weightedHomogeneousSubmodule`: the graded dimension of
  polynomials is `∑_(w ∈ Sₙ) q^(c ℓ(w))` times that of symmetric polynomials.
* `TauCeti.gradedDimensionSeries_weightedHomogeneousSubmodule_two`: for variables of degree two
  the factor is `q^(n(n-1)/2) [n]_q!`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2.
* E. Artin, *Galois Theory*, Notre Dame Mathematical Lectures 2 (1942), §II.G, for the monomial
  basis over symmetric polynomials.
-/

public section

noncomputable section

open MvPolynomial Module Finset LaurentPolynomial

namespace TauCeti

/-! ### Finite free pieces -/

section LaurentSeriesSupport

variable {σ : Type*} [Finite σ] (R : Type*) [CommRing R] {c : ℤ}

/-- For a common positive degree of finitely many variables, the polynomials of each degree form
a finite free module, and there are none in negative degree. -/
theorem hasLaurentSeriesSupport_weightedHomogeneousSubmodule (hc : 0 < c) :
    HasLaurentSeriesSupport R fun d ↦ weightedHomogeneousSubmodule R (fun _ : σ ↦ c) d :=
  HasLaurentSeriesSupport.of_const_mul (R := R) hc _
    (weightedHomogeneousSubmodule_const_mul hc.ne')
    fun _ ↦ weightedHomogeneousSubmodule_const_eq_bot

/-- For a common positive degree of finitely many variables, the symmetric polynomials of each
degree form a finite free module, and there are none in negative degree. -/
theorem hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule (hc : 0 < c) :
    HasLaurentSeriesSupport R fun d ↦ symmetricWeightedHomogeneousSubmodule σ R c d :=
  HasLaurentSeriesSupport.of_const_mul (R := R) hc _
    (symmetricWeightedHomogeneousSubmodule_const_mul hc.ne')
    fun _ ↦ symmetricWeightedHomogeneousSubmodule_const_eq_bot

end LaurentSeriesSupport

/-! ### The degree generating function of the Artin exponents -/

/-- The Artin exponents `a` (with `aᵢ < n - i`) have the same degree generating function as the
lengths of permutations: `∑_a x^(∑ aᵢ) = ∑_(w ∈ Sₙ) x^ℓ(w)`. -/
theorem sum_pow_sum_artinExponent {S : Type*} [CommSemiring S] (x : S) (n : ℕ) :
    ∑ a : ArtinExponent n, x ^ ∑ i, (a i : ℕ) =
      ∑ w : Equiv.Perm (Fin n), x ^ (permCoxeterSystem n).length w := by
  rw [sum_pow_permCoxeterSystem_length]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin (n - i)) ↦ x ^ (j : ℕ))]
  simp_rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j)]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ ∑ j ∈ range (n - i), x ^ j)]
  refine Finset.prod_nbij' (fun i ↦ n - i) (fun d ↦ n - d) ?_ ?_ ?_ ?_ fun i _ ↦ ?_ <;>
    simp +contextual only [mem_range, mem_Icc] <;> omega

/-- The quantum factorial enumerates the normalized degrees of the Artin monomials, when the
variables have degree two. -/
theorem sum_T_artinExponent_degree (n : ℕ) :
    (∑ a : ArtinExponent n, T (2 * (∑ i : Fin n, (a i : ℤ)) - n.choose 2)) =
      laurentQuantumFactorial n := by
  have hdegree (a : ArtinExponent n) :
      2 * (∑ i : Fin n, (a i : ℤ)) - n.choose 2 =
        ∑ i : Fin n, (2 * (a i : ℤ) + 1 - (n - i.val : ℕ)) := by
    have hbound : ∑ i : Fin n, (n - i.val - 1) = n.choose 2 := by
      simpa [Nat.sub_sub, Nat.choose_two_right, Finset.sum_range_id] using
        (sum_staircase (n := n))
    have h := congrArg (Nat.cast : ℕ → ℤ) hbound
    push_cast at h
    rw [← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    rw [Nat.cast_sub (by omega : 1 ≤ n - i.val)]
    ring
  simp_rw [hdegree, T_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin (n - i.val)) ↦
    (T (2 * (j : ℤ) + 1 - (n - i.val : ℕ)) : ℤ[T;T⁻¹]))]
  have hfactor (i : Fin n) :
      (∑ j : Fin (n - i.val), (T (2 * (j : ℤ) + 1 - (n - i.val : ℕ)) : ℤ[T;T⁻¹])) =
        laurentQuantumInteger (n - i.val : ℕ) := by
    rw [laurentQuantumInteger_natCast_eq_sum, ← Fin.sum_univ_eq_sum_range]
  simp_rw [hfactor]
  calc
    _ = ∏ i : Fin n, laurentQuantumInteger (i.val + 1) := by
      rw [← Equiv.prod_comp (Fin.revPerm (n := n))]
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    _ = laurentQuantumFactorial n := by
      rw [laurentQuantumFactorial_def, ← Fin.prod_univ_eq_prod_range]

/-- **The Poincaré polynomial of `Sₙ` at `q²`**: the length generating function of the symmetric
group in `ℤ[q, q⁻¹]` is `∑_(w ∈ Sₙ) q^(2ℓ(w)) = q^(n(n-1)/2) [n]_q!`. -/
theorem sum_T_two_mul_permCoxeterSystem_length (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (T (2 * ((permCoxeterSystem n).length w : ℤ)) : ℤ[T;T⁻¹]) =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
  rw [← sum_T_artinExponent_degree, Finset.mul_sum]
  simp_rw [← T_add, add_sub_cancel]
  simpa [T_pow, Finset.mul_sum, mul_comm _ (2 : ℤ)] using
    (sum_pow_sum_artinExponent (T 2 : ℤ[T;T⁻¹]) n).symm

/-! ### Polynomials as a graded module over symmetric polynomials -/

section Artin

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The Artin monomial of exponent `a` is homogeneous of degree `c ∑ aᵢ` when every variable has
degree `c`. -/
theorem isWeightedHomogeneous_artinMonomialBasis (c : ℤ) (a : ArtinExponent n) :
    (artinMonomialBasis R n a).IsWeightedHomogeneous (fun _ ↦ c) (c * ∑ i, (a i : ℕ)) := by
  rw [artinMonomialBasis_apply]
  convert IsWeightedHomogeneous.prod univ (fun i ↦ (X i : MvPolynomial (Fin n) R) ^ (a i : ℕ))
    (fun i ↦ (a i : ℕ) • c) (fun i _ ↦ (isWeightedHomogeneous_X R _ i).pow _) using 1
  simp [Finset.mul_sum, mul_comm]

/-- A combination of Artin monomials whose coefficient of the exponent `a` is homogeneous of the
complementary degree `d - c ∑ aᵢ` is homogeneous of degree `d`. -/
private theorem isWeightedHomogeneous_sum_mul_artinMonomialBasis {c d : ℤ}
    (g : ArtinExponent n → MvPolynomial (Fin n) R)
    (hg : ∀ a, (g a).IsWeightedHomogeneous (fun _ ↦ c) (d - c * ∑ i, (a i : ℕ))) :
    (∑ a, g a * artinMonomialBasis R n a).IsWeightedHomogeneous (fun _ ↦ c) d :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ ↦ by
    simpa using (hg a).mul (isWeightedHomogeneous_artinMonomialBasis c a)

/-- Taking a weighted homogeneous component commutes with the Artin coordinates, up to the degree
of the Artin monomial: the coordinate of exponent `a` of the component of degree `d` is the
component of degree `d - c ∑ aᵢ` of the coordinate. -/
theorem coe_artinMonomialBasis_repr_weightedHomogeneousComponent (c d : ℤ)
    (p : MvPolynomial (Fin n) R) (a : ArtinExponent n) :
    ((artinMonomialBasis R n).repr (weightedHomogeneousComponent (fun _ ↦ c) d p) a :
        MvPolynomial (Fin n) R) =
      weightedHomogeneousComponent (fun _ ↦ c) (d - c * ∑ i, (a i : ℕ))
        ((artinMonomialBasis R n).repr p a) := by
  set b := artinMonomialBasis R n
  -- The component of degree `d` of `r • b a` is the component of degree `d - c |a|` of `r`,
  -- times `b a`; these components are again symmetric.
  let s : ArtinExponent n → symmetricSubalgebra (Fin n) R := fun a ↦
    ⟨weightedHomogeneousComponent (fun _ ↦ c) (d - c * ∑ i, (a i : ℕ)) (b.repr p a),
      (mem_symmetricSubalgebra _).mpr
        (((mem_symmetricSubalgebra _).mp (b.repr p a).property).weightedHomogeneousComponent c _)⟩
  have hp : weightedHomogeneousComponent (fun _ ↦ c) d p = ∑ a, s a • b a := by
    conv_lhs => rw [← b.sum_repr p]
    rw [map_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Subalgebra.smul_def, smul_eq_mul, s]
    have h :=
      (isWeightedHomogeneous_artinMonomialBasis c a).weightedHomogeneousComponent_add_mul_right
        (p := (b.repr p a : MvPolynomial (Fin n) R)) (d - c * ∑ i, (a i : ℕ))
    rwa [sub_add_cancel] at h
  rw [hp, b.repr_sum_self]

/-- A polynomial is homogeneous of degree `d` exactly when its Artin coordinate of each exponent
`a` is homogeneous of degree `d - c ∑ aᵢ`. -/
theorem isWeightedHomogeneous_iff_forall_artinMonomialBasis_repr {c d : ℤ}
    {p : MvPolynomial (Fin n) R} :
    p.IsWeightedHomogeneous (fun _ ↦ c) d ↔
      ∀ a, ((artinMonomialBasis R n).repr p a : MvPolynomial (Fin n) R).IsWeightedHomogeneous
        (fun _ ↦ c) (d - c * ∑ i, (a i : ℕ)) := by
  refine ⟨fun hp a ↦ ?_, fun h ↦ ?_⟩
  · rw [← hp.weightedHomogeneousComponent_same,
      coe_artinMonomialBasis_repr_weightedHomogeneousComponent]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · rw [← (artinMonomialBasis R n).sum_repr p]
    simpa only [Subalgebra.smul_def, smul_eq_mul] using
      isWeightedHomogeneous_sum_mul_artinMonomialBasis _ h

variable (R n) in
/-- **Polynomials as a graded module over symmetric polynomials.** If every variable has degree
`c`, the polynomials of degree `d` are the product, over the Artin exponents `a`, of the symmetric
polynomials of degree `d - c ∑ aᵢ`: a polynomial corresponds to its coordinates in the Artin
monomial basis over the symmetric polynomials. -/
def artinWeightedHomogeneousEquiv (c d : ℤ) :
    weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) d ≃ₗ[R]
      ((a : ArtinExponent n) →
        symmetricWeightedHomogeneousSubmodule (Fin n) R c (d - c * ∑ i, (a i : ℕ))) where
  toFun p a := ⟨(artinMonomialBasis R n).repr p a,
    mem_symmetricWeightedHomogeneousSubmodule.mpr ⟨(mem_symmetricSubalgebra _).mp
      ((artinMonomialBasis R n).repr p a).property,
      isWeightedHomogeneous_iff_forall_artinMonomialBasis_repr.mp
        ((mem_weightedHomogeneousSubmodule _ _ _ _).mp p.property) a⟩⟩
  map_add' p q := by
    ext a
    simp
  map_smul' r p := by
    funext a
    apply Subtype.ext
    have h := (artinMonomialBasis R n).repr.toLinearMap.map_smul_of_tower r
      (p : MvPolynomial (Fin n) R)
    simp only [LinearEquiv.coe_toLinearMap] at h
    simp [h]
  invFun g := ⟨∑ a, (g a : MvPolynomial (Fin n) R) * artinMonomialBasis R n a,
    (mem_weightedHomogeneousSubmodule _ _ _ _).mpr <|
      isWeightedHomogeneous_sum_mul_artinMonomialBasis _ fun a ↦
      (mem_symmetricWeightedHomogeneousSubmodule.mp (g a).property).2⟩
  left_inv p := by
    ext1
    simpa only [Subalgebra.smul_def, smul_eq_mul] using
      (artinMonomialBasis R n).sum_repr (p : MvPolynomial (Fin n) R)
  right_inv g := by
    funext a
    ext1
    have h : ∑ a, (g a : MvPolynomial (Fin n) R) * artinMonomialBasis R n a =
        ∑ a, (⟨g a, (mem_symmetricSubalgebra _).mpr
          (mem_symmetricWeightedHomogeneousSubmodule.mp (g a).property).1⟩ :
          symmetricSubalgebra (Fin n) R) • artinMonomialBasis R n a := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
    simp only [h, Basis.repr_sum_self]

/-- The Artin coordinates of a homogeneous polynomial. -/
@[simp]
theorem coe_artinWeightedHomogeneousEquiv_apply (c d : ℤ)
    (p : weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) d) (a : ArtinExponent n) :
    (artinWeightedHomogeneousEquiv R n c d p a : MvPolynomial (Fin n) R) =
      (artinMonomialBasis R n).repr p a :=
  (rfl)

/-- A family of homogeneous symmetric coordinates recombines to `∑_a gₐ ∏ Xᵢ^(aᵢ)`. -/
@[simp]
theorem coe_artinWeightedHomogeneousEquiv_symm_apply (c d : ℤ)
    (g : (a : ArtinExponent n) →
      symmetricWeightedHomogeneousSubmodule (Fin n) R c (d - c * ∑ i, (a i : ℕ))) :
    ((artinWeightedHomogeneousEquiv R n c d).symm g : MvPolynomial (Fin n) R) =
      ∑ a, (g a : MvPolynomial (Fin n) R) * artinMonomialBasis R n a :=
  (rfl)

end Artin

/-! ### The graded rank -/

section GradedRank

variable (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ)

/-- **The graded rank of polynomials over symmetric polynomials.** If every variable has degree
`c > 0`, the graded dimension of the polynomials is `∑_(w ∈ Sₙ) q^(c ℓ(w))` times the graded
dimension of the symmetric polynomials. -/
theorem gradedDimensionSeries_weightedHomogeneousSubmodule {c : ℤ} (hc : 0 < c) :
    gradedDimensionSeries R (fun d ↦ weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) d)
        (hasLaurentSeriesSupport_weightedHomogeneousSubmodule R hc) =
      (∑ w : Equiv.Perm (Fin n),
          HahnSeries.single (c * (permCoxeterSystem n).length w) (1 : ℤ)) *
        gradedDimensionSeries R (fun d ↦ symmetricWeightedHomogeneousSubmodule (Fin n) R c d)
          (hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule R hc) := by
  have hΛ := hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule (σ := Fin n) R hc
  let _ := hΛ.free
  let _ := hΛ.finite
  have hsum : ∑ w : Equiv.Perm (Fin n),
      HahnSeries.single (c * (permCoxeterSystem n).length w) (1 : ℤ) =
        ∑ a : ArtinExponent n, HahnSeries.single (c * ∑ i, (a i : ℕ)) (1 : ℤ) := by
    simpa [HahnSeries.single_pow, mul_comm c] using
      (sum_pow_sum_artinExponent (HahnSeries.single c (1 : ℤ)) n).symm
  rw [hsum]
  ext d
  rw [coeff_gradedDimensionSeries, (artinWeightedHomogeneousEquiv R n c d).finrank_eq,
    Module.finrank_pi_fintype, Nat.cast_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  simp [HahnSeries.coeff_single_mul, -Nat.cast_sum]

/-- **The graded rank for variables of degree two.** The graded dimension of the polynomials is
`q^(n(n-1)/2) [n]_q!` times the graded dimension of the symmetric polynomials. -/
theorem gradedDimensionSeries_weightedHomogeneousSubmodule_two :
    gradedDimensionSeries R (fun d ↦ weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)) d)
        (hasLaurentSeriesSupport_weightedHomogeneousSubmodule R two_pos) =
      toLaurentSeries (T (n.choose 2 : ℤ) * laurentQuantumFactorial n) *
        gradedDimensionSeries R (fun d ↦ symmetricWeightedHomogeneousSubmodule (Fin n) R 2 d)
          (hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule R two_pos) := by
  rw [gradedDimensionSeries_weightedHomogeneousSubmodule R n two_pos,
    ← sum_T_two_mul_permCoxeterSystem_length, map_sum]
  simp

end GradedRank

end TauCeti
