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
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Poincare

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
`q^(n(n-1)/2) [n]_q!`, the Laurent quantum factorial shifted to be invariant under `q ↦ q⁻¹`
(for `n = 2`, `1 + q² = q [2]_q`).

This is the graded count behind the graded dimensions of nilHecke and quiver Hecke algebras,
which are free of rank `n!` over symmetric polynomials in each block of equally coloured strands.

## Main results

* `TauCeti.symmetricWeightedHomogeneousSubmodule`: the symmetric polynomials of a fixed degree
  for a common integer degree of the variables.
* `TauCeti.artinWeightedHomogeneousEquiv`: the degree-`d` polynomials are the product, over the
  Artin exponents `a`, of the symmetric polynomials of degree `d - c |a|`.
* `TauCeti.sum_pow_sum_artinExponent`: `∑_a x^|a| = ∑_(w ∈ Sₙ) x^ℓ(w)`.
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

/-! ### Symmetric polynomials of a fixed degree -/

section Symmetric

variable {σ R : Type*} [CommSemiring R]

/-- For a common weight of all the variables, the weighted homogeneous components of a symmetric
polynomial are symmetric. -/
theorem _root_.MvPolynomial.IsSymmetric.weightedHomogeneousComponent {M : Type*}
    [AddCommMonoid M] {p : MvPolynomial σ R} (hp : p.IsSymmetric) (c d : M) :
    (weightedHomogeneousComponent (fun _ : σ ↦ c) d p).IsSymmetric := by
  intro e
  have hr : ∀ q : MvPolynomial σ R, rename e q = aeval (fun i ↦ X (e i)) q := fun q ↦ by
    rw [rename_eq_aeval]
    rfl
  rw [hr, ← weightedHomogeneousComponent_aeval
    (fun i ↦ isWeightedHomogeneous_X R (fun _ : σ ↦ c) (e i)), ← hr, hp e]

variable (σ R) in
/-- The symmetric polynomials that are weighted homogeneous of degree `d` when every variable has
degree `c`. -/
def symmetricWeightedHomogeneousSubmodule (c d : ℤ) : Submodule R (MvPolynomial σ R) :=
  (symmetricSubalgebra σ R).toSubmodule ⊓ weightedHomogeneousSubmodule R (fun _ : σ ↦ c) d

/-- Membership in `TauCeti.symmetricWeightedHomogeneousSubmodule` is the conjunction of the two
conditions defining it. -/
@[simp]
theorem mem_symmetricWeightedHomogeneousSubmodule {c d : ℤ} {p : MvPolynomial σ R} :
    p ∈ symmetricWeightedHomogeneousSubmodule σ R c d ↔
      p.IsSymmetric ∧ p.IsWeightedHomogeneous (fun _ ↦ c) d :=
  Iff.rfl

/-- For a nonzero common degree `c` of the variables, the symmetric polynomials of degree `c * m`
are the symmetric polynomials homogeneous of degree `m`. -/
theorem symmetricWeightedHomogeneousSubmodule_mul {c : ℤ} (hc : c ≠ 0) (m : ℕ) :
    symmetricWeightedHomogeneousSubmodule σ R c (c * m) = symmetricHomogeneousSubmodule σ R m := by
  ext p
  simp [isWeightedHomogeneous_const_mul_iff hc]

/-- If every variable has degree `c`, there are no nonzero symmetric polynomials of a degree
outside `c • ℕ`. -/
theorem symmetricWeightedHomogeneousSubmodule_eq_bot {c d : ℤ} (hd : ∀ m : ℕ, c * m ≠ d) :
    symmetricWeightedHomogeneousSubmodule σ R c d = ⊥ := by
  rw [symmetricWeightedHomogeneousSubmodule, weightedHomogeneousSubmodule_const_eq_bot hd,
    inf_bot_eq]

end Symmetric

/-! ### Finite free pieces -/

section LaurentSeriesSupport

variable {σ : Type*} [Finite σ] (R : Type*) [CommRing R] {c : ℤ}

/-- A family of submodules that is `T m` in degree `c * m` and zero in the degrees outside
`c • ℕ` is, in each degree, either some `T m` or zero. -/
private theorem exists_eq_or_eq_bot {M : Type*} [AddCommGroup M] [Module R M]
    (S : ℤ → Submodule R M) {T : ℕ → Submodule R M} (hmul : ∀ m : ℕ, S (c * m) = T m)
    (hbot : ∀ d, (∀ m : ℕ, c * m ≠ d) → S d = ⊥) (d : ℤ) : (∃ m, S d = T m) ∨ S d = ⊥ := by
  by_cases h : ∃ m : ℕ, c * m = d
  · obtain ⟨m, rfl⟩ := h
    exact Or.inl ⟨m, hmul m⟩
  · exact Or.inr (hbot d fun m hm ↦ h ⟨m, hm⟩)

/-- For a common positive degree of finitely many variables, the polynomials of each degree form
a finite free module, and there are none in negative degree. -/
theorem hasLaurentSeriesSupport_weightedHomogeneousSubmodule (hc : 0 < c) :
    HasLaurentSeriesSupport R fun d ↦ weightedHomogeneousSubmodule R (fun _ : σ ↦ c) d := by
  have key := exists_eq_or_eq_bot R (fun d ↦ weightedHomogeneousSubmodule R (fun _ : σ ↦ c) d)
    (weightedHomogeneousSubmodule_const_mul hc.ne')
    fun _ ↦ weightedHomogeneousSubmodule_const_eq_bot
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, ⟨0, fun d hd ↦ ?_⟩⟩
  · rcases key d with ⟨m, h⟩ | h <;> rw [h] <;> infer_instance
  · rcases key d with ⟨m, h⟩ | h <;> rw [h] <;> infer_instance
  · rw [weightedHomogeneousSubmodule_const_eq_bot fun m hm ↦ by nlinarith [hm]]
    infer_instance

/-- For a common positive degree of finitely many variables, the symmetric polynomials of each
degree form a finite free module, and there are none in negative degree. -/
theorem hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule (hc : 0 < c) :
    HasLaurentSeriesSupport R fun d ↦ symmetricWeightedHomogeneousSubmodule σ R c d := by
  have key := exists_eq_or_eq_bot R (fun d ↦ symmetricWeightedHomogeneousSubmodule σ R c d)
    (symmetricWeightedHomogeneousSubmodule_mul hc.ne')
    fun _ ↦ symmetricWeightedHomogeneousSubmodule_eq_bot
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, ⟨0, fun d hd ↦ ?_⟩⟩
  · rcases key d with ⟨m, h⟩ | h <;> rw [h] <;> infer_instance
  · rcases key d with ⟨m, h⟩ | h <;> rw [h] <;> infer_instance
  · rw [symmetricWeightedHomogeneousSubmodule_eq_bot fun m hm ↦ by nlinarith [hm]]
    infer_instance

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
      (b.repr p a).property.weightedHomogeneousComponent c _⟩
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
    ((artinMonomialBasis R n).repr p a).property,
    isWeightedHomogeneous_iff_forall_artinMonomialBasis_repr.mp p.property a⟩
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
    isWeightedHomogeneous_sum_mul_artinMonomialBasis _ fun a ↦ (g a).property.2⟩
  left_inv p := by
    ext1
    simpa only [Subalgebra.smul_def, smul_eq_mul] using
      (artinMonomialBasis R n).sum_repr (p : MvPolynomial (Fin n) R)
  right_inv g := by
    funext a
    ext1
    have h : ∑ a, (g a : MvPolynomial (Fin n) R) * artinMonomialBasis R n a =
        ∑ a, (⟨g a, (g a).property.1⟩ : symmetricSubalgebra (Fin n) R) •
          artinMonomialBasis R n a := by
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
