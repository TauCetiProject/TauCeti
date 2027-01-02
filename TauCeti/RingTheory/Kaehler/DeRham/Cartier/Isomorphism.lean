/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Derivation.Frobenius.MvPolynomial
import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Coordinates
import TauCeti.RingTheory.Kaehler.DeRham.Coordinates
import TauCeti.RingTheory.Kaehler.DeRham.Polynomial.Basic
import TauCeti.RingTheory.Kaehler.MvPolynomial

/-!
# The Cartier isomorphism for polynomial algebras

Let `A` be a commutative ring of prime characteristic `p` and `F = A[X_i : i ∈ σ]` a polynomial
algebra over `A`, with algebraic de Rham complex `Ω•_(F/A) = ⋀_F Ω[F⁄A]`. As an `A`-module,
`Ω•_(F/A)` is free on the monomial forms `X ^ b • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`, indexed by an exponent
`b : σ →₀ ℕ` and a finite set `s = {s₁ < ⋯ < sₖ}` of variables
(`TauCeti.KaehlerDeRham.mvPolynomialFormBasis`). The **Cartier isomorphism** says
that the inverse Cartier operator `C⁻¹` (`TauCeti.KaehlerDeRham.inverseCartier`) carries this
basis to an `A`-basis of the de Rham cohomology `H(Ω•_(F/A))`:

`C⁻¹ (X ^ b • dXₛ) = [X ^ (p • b) * ∏_{i ∈ s} X i ^ (p - 1) • dXₛ]`, where
`dXₛ = dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`.

The Frobenius twist `F^(1) = F ⊗_(A, Frob) A` is again the polynomial algebra on `σ`, and its de
Rham complex has the same monomial basis, so this is Cartier's theorem `Ω•_(F^(1)/A) ≃ H(Ω•_(F/A))`
for polynomial algebras, stated in coordinates.

## Main definitions

* `TauCeti.KaehlerDeRham.mvPolynomialCohomologyBasis p A σ`: the `A`-basis of
  `H(Ω•_(F/A))` indexed by `(σ →₀ ℕ) × Finset σ`.

## Main results

* `TauCeti.KaehlerDeRham.mvPolynomialCohomologyBasis_apply`: its basis vectors are the images of
  the monomial forms under the inverse Cartier operator.
* `TauCeti.KaehlerDeRham.mvPolynomialCohomologyBasis_eq_mk`: the basis vector of index `(b, s)` is
  the class of `X ^ (p • b) * ∏_{i ∈ s} X i ^ (p - 1) • dXₛ`.
* `TauCeti.KaehlerDeRham.monomial_smul_exteriorAlgebra_mem_cycles`: in characteristic `p`, the
  monomial form `X ^ a • dXₛ` is closed when `p ∣ a i` for every `i ∉ s`.
* `TauCeti.KaehlerDeRham.mvPolynomialCohomologyBasis_mem_cohomologyGrading`: the basis vector of
  index `(b, s)` has cohomological degree `s.card`.

## Implementation notes

This is the case `s = X` of the Cartier isomorphism in coordinates,
`TauCeti.KaehlerDeRham.cartierEquiv`, which describes `H(Ω•_(F/A))` as a free module over the
Frobenius image `A[F ^ p]` on the classes of the forms `∏_{i ∈ s} X i ^ (p - 1) • dXₛ`. The
Frobenius image of a polynomial algebra is the range of `MvPolynomial.expand p`
(`TauCeti.frobeniusImage_mvPolynomial_eq_range_expand`), so it has the `A`-basis `X ^ (p • b)`.

## References

* P. Cartier, *Une nouvelle opération sur les formes différentielles*, C. R. Acad. Sci. Paris
  **244** (1957), 426–428.
* N. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Theorem 7.2.
* B. Bhatt, *p-adic derived de Rham cohomology*, arXiv:1204.6560, Theorem 3.2.
-/

public section

open KaehlerDifferential CliffordAlgebra MvPolynomial

namespace TauCeti.KaehlerDeRham

variable (p : ℕ) {A σ : Type*} [CommRing A] [CharP A p] [LinearOrder σ]

/-- In characteristic `p`, the monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` is closed when `p`
divides the exponent `a i` of every variable `i ∉ s`. -/
theorem monomial_smul_exteriorAlgebra_mem_cycles {a : σ →₀ ℕ} {s : Finset σ}
    (h : ∀ i ∉ s, p ∣ a i) :
    monomial a (1 : A) • (mvPolynomialBasis A σ).ExteriorAlgebra s ∈
      (isDGAlgebra A (MvPolynomial σ A)).cycles := by
  rw [IsDGAlgebra.mem_cycles, extDeriv_smul_eq_sum_vars_of_extDeriv_eq_zero _
    (extDeriv_basis (b := X) (fun i ↦ (mvPolynomialBasis_apply A σ i).symm) s)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← mvPolynomialBasis_apply, TauCeti.ExteriorAlgebra.ι_mul_basis]
  split_ifs with hj
  · rw [smul_zero]
  · rw [pderiv_monomial, one_mul, (CharP.cast_eq_zero_iff A p _).mpr (h j hj), monomial_zero,
      zero_smul]

variable [hp : Fact p.Prime]

omit hp [CharP A p] [LinearOrder σ] in
variable (A σ) in
/-- The variables generate the polynomial algebra over its Frobenius image. -/
private theorem adjoin_frobeniusImage_range_X :
    Algebra.adjoin (frobeniusImage A (MvPolynomial σ A) p) (Set.range (X (R := A) (σ := σ))) = ⊤ :=
  aeval_surjective_iff_adjoin_range_eq_top.mp fun f ↦
    ⟨MvPolynomial.map (algebraMap A _) f, by rw [aeval_map_algebraMap, aeval_X_left_apply]⟩

omit [LinearOrder σ] in
variable (A σ) in
/-- The monomials `X ^ (p • a)` form a basis of the Frobenius image of a polynomial algebra. -/
private noncomputable def frobeniusImageBasis :
    Module.Basis (σ →₀ ℕ) A (frobeniusImage A (MvPolynomial σ A) p) :=
  (basisMonomials σ A).map <|
    ((AlgEquiv.ofInjective (expand p) (expand_injective hp.out.pos)).trans
      (Subalgebra.equivOfEq _ _ (frobeniusImage_mvPolynomial_eq_range_expand p).symm)).toLinearEquiv

omit [LinearOrder σ] in
private theorem coe_frobeniusImageBasis (a : σ →₀ ℕ) :
    (frobeniusImageBasis p A σ a : MvPolynomial σ A) = monomial (p • a) 1 := by
  simp [frobeniusImageBasis]

variable (A σ) in
/-- **The Cartier isomorphism for polynomial algebras.** For a ring `A` of prime characteristic
`p` and a linearly ordered set of variables `σ`, the de Rham cohomology of `MvPolynomial σ A` over
`A` is a free `A`-module, with basis the images under the inverse Cartier operator of the monomial
forms `X ^ b • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` (`s = {s₁ < ⋯ < sₖ}`), namely the classes
`[X ^ (p • b) * ∏_{i ∈ s} X i ^ (p - 1) • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}]`. -/
noncomputable def mvPolynomialCohomologyBasis :
    Module.Basis ((σ →₀ ℕ) × Finset σ) A (isDGAlgebra A (MvPolynomial σ A)).Cohomology :=
  ((Finsupp.basis fun _ : Finset σ ↦ frobeniusImageBasis p A σ).reindex
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _))).map
      (cartierEquiv (fun k ↦ (mvPolynomialBasis_apply A σ k).symm)
        (adjoin_frobeniusImage_range_X p A σ))

/-- The basis vector of `mvPolynomialCohomologyBasis` of index `(b, s)` is the class of the closed
monomial form `X ^ (p • b) * ∏_{i ∈ s} X i ^ (p - 1) • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`. -/
theorem mvPolynomialCohomologyBasis_eq_mk (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialCohomologyBasis p A σ x = Ideal.Quotient.mk _
      ⟨monomial (p • x.1 + ∑ i ∈ x.2, Finsupp.single i (p - 1)) (1 : A) •
          (mvPolynomialBasis A σ).ExteriorAlgebra x.2,
        monomial_smul_exteriorAlgebra_mem_cycles p fun i hi ↦ by
          simp [-Finsupp.single_tsub, Finsupp.single_apply, hi]⟩ := by
  rw [mvPolynomialCohomologyBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Finsupp.coe_basis]
  refine (cartierEquiv_single _ _ _ _).trans (congrArg _ (Subtype.ext ?_))
  simp [coe_frobeniusImageBasis, cartierForm_def, smul_smul, X_pow_eq_monomial,
    ← monomial_sum_one, monomial_mul_monomial, -Finsupp.single_tsub]

/-- The basis vector of `mvPolynomialCohomologyBasis` of index `(b, s)` is the image under the
inverse Cartier operator of the monomial form `X ^ b • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`. -/
theorem mvPolynomialCohomologyBasis_apply (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialCohomologyBasis p A σ x = inverseCartier p A (MvPolynomial σ A)
      (monomial x.1 (1 : A) • (mvPolynomialBasis A σ).ExteriorAlgebra x.2) := by
  rw [mvPolynomialCohomologyBasis_eq_mk, inverseCartier_smul,
    inverseCartier_basis (fun k ↦ (mvPolynomialBasis_apply A σ k).symm),
    inverseCartier_algebraMap, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  simp only [Subalgebra.coe_mul, cartierForm_def, ← Algebra.smul_def, smul_smul,
    monomial_pow, one_pow, X_pow_eq_monomial, ← monomial_sum_one, monomial_mul_monomial, mul_one]

/-- The basis vector of `mvPolynomialCohomologyBasis` of index `(b, s)` has cohomological degree
the cardinality of `s`. -/
theorem mvPolynomialCohomologyBasis_mem_cohomologyGrading (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialCohomologyBasis p A σ x ∈
      (isDGAlgebra A (MvPolynomial σ A)).cohomologyGrading x.2.card := by
  rw [mvPolynomialCohomologyBasis_apply]
  exact inverseCartier_mem_cohomologyGrading p A _
    (Submodule.smul_mem _ _ (ExteriorAlgebra.basis_mem_exteriorPower (mvPolynomialBasis A σ) x.2))

end TauCeti.KaehlerDeRham
