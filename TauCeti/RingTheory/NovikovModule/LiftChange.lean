/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.SMul
public import TauCeti.RingTheory.NovikovModule.NovikovComplex

/-!
# Matrices of Novikov complexes in reference bases and the change of reference lifts

Let the generators be a finite disjoint union `Σ i, P i` of torsors under a group `H` of periods,
with an equivariant potential, and let `Λ = NovikovSeries R H N` be the Novikov ring. A choice of
one reference lift `r i` in each orbit is a basis of the completed module over `Λ`
(`TauCeti.NovikovModule.basis`), and of each homogeneous piece of the Novikov complex of a Laurent
differential (`TauCeti.NovikovModule.novikovComplexBasis`). This file reads the maps of Laurent
kernels, the differential of a Novikov complex, its chain maps and its homotopies as matrices of
Novikov series in these bases, and computes how these matrices change with the reference lifts.

In the reference bases, the entry of the map of a Laurent kernel `m` in the column of the orbit `i`
and the row of the orbit `k` is the series `∑ₕ m(r i, h +ᵥ r k) e^h` of the coefficients of the
output of `m` at the reference generator of `i`
(`TauCeti.NovikovModule.IsLaurentKernel.toMatrix_novikovMap`).
The same holds for the differential of a Novikov complex between its terms of degrees `a` and
`a + 1` (`TauCeti.NovikovModule.toMatrix_novikovComplex_d`), for the components of the chain map
of a Laurent chain map (`TauCeti.NovikovModule.toMatrix_novikovComplexHom_f`) and for those of the
homotopy of a Laurent homotopy (`TauCeti.NovikovModule.toMatrix_novikovComplexHomotopy_hom`).

Moving the reference lifts from `r` to `r'` rescales the basis vector of the orbit `i` by the
monomial unit `e^(r' i -ᵥ r i)` (`TauCeti.NovikovModule.basis_eq_unitsSMul`,
`TauCeti.NovikovModule.novikovComplexBasis_eq_unitsSMul`). So it multiplies the matrix of every
Novikov-linear map on the left and on the right by diagonal matrices of monomials
(`TauCeti.NovikovModule.toMatrix_basis_basis_eq_diagonal_mul_mul_diagonal`, and
`TauCeti.NovikovModule.toMatrix_novikovComplexBasis_eq_diagonal_mul_mul_diagonal` between terms of
Novikov complexes), as the matrix of any linear map does when both bases are rescaled by units
(`LinearMap.toMatrix_unitsSMul_unitsSMul`). These diagonal monomial maps shift the potential
filtration by the periods of their exponents
(`TauCeti.NovikovModule.smul_mem_potentialFiltration_sub`).

In capped Floer theory the generators are capped periodic orbits, the reference lifts are
reference caps, and the entries of the matrices are the generating series of the counts of Floer
cylinders between reference capped orbits. A change of reference caps by classes `g i` multiplies
the `(i, k)` entry of the count matrix by `e^(g i - g k)`, which is the cap-change compatibility of
the completed Floer complex.

## Main results

* `TauCeti.NovikovModule.basis_eq_unitsSMul`,
  `TauCeti.NovikovModule.novikovComplexBasis_eq_unitsSMul`: changing the reference lifts rescales
  the bases by monomial units.
* `TauCeti.NovikovModule.toMatrix_basis_basis_eq_diagonal_mul_mul_diagonal`,
  `TauCeti.NovikovModule.toMatrix_novikovComplexBasis_eq_diagonal_mul_mul_diagonal`: the change of
  the matrix of a Novikov-linear map, between completed modules or between terms of Novikov
  complexes, under a change of reference lifts.
* `TauCeti.NovikovModule.IsLaurentKernel.toMatrix_novikovMap`: the matrix of the map of a Laurent
  kernel.
* `TauCeti.NovikovModule.toMatrix_novikovComplex_d`,
  `TauCeti.NovikovModule.toMatrix_novikovComplexHom_f`,
  `TauCeti.NovikovModule.toMatrix_novikovComplexHomotopy_hom`: the matrices of the differential,
  of a chain map and of a homotopy of Novikov complexes in reference bases.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace NovikovModule

section Basis

variable {R H ι : Type*} [Semiring R] [AddGroup H] {N : H →+ ℝ} [Finite ι] {P : ι → Type*}
  [∀ i, AddTorsor H (P i)] {F : (Σ i, P i) → ℝ}
  (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)

/-- **Change of reference lifts.** The basis of the reference lifts `r'` is the basis of the
reference lifts `r` with the vector of the orbit `i` rescaled by the monomial unit
`e^(r' i -ᵥ r i)`. -/
theorem basis_eq_unitsSMul (r r' : ∀ i, P i) :
    letI := module (R := R) hF
    basis (R := R) hF r' =
      (basis hF r).unitsSMul fun i ↦ NovikovSeries.unitsSingle (r' i -ᵥ r i) 1 := by
  let := module (R := R) hF
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, NovikovSeries.val_unitsSingle, Units.val_one]
  exact basis_eq_single_smul hF r r' i

end Basis

section LaurentMap

variable {R H A ι₁ ι₀ : Type*} [Semiring R] [AddGroup H] {N : H →+ ℝ}
  {P₁ : ι₁ → Type*} {P₀ : ι₀ → Type*} [∀ i, AddTorsor H (P₁ i)] [∀ k, AddTorsor H (P₀ k)]
  {F₁ : (Σ i, P₁ i) → ℝ} {F₀ : (Σ k, P₀ k) → ℝ}
  (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
  (hF₀ : ∀ k h (p : P₀ k), F₀ ⟨k, h +ᵥ p⟩ = F₀ ⟨k, p⟩ - N h)
  [Add A] {d₁ : (Σ i, P₁ i) → A} {d₀ : (Σ k, P₀ k) → A} {c : A}
  {m : (Σ i, P₁ i) → (Σ k, P₀ k) → R}

namespace IsLaurentKernel

/-- In the lift coordinates of `r₀`, the image under the map of a Laurent kernel `m` of the basis
vector of the reference lift `r₁ i` is the output of `m` at the reference generator `r₁ i`. -/
theorem coordinates_novikovMap_basis [Finite ι₁] [Finite ι₀] (hm : IsLaurentKernel d₁ d₀ c m)
    (r₁ : ∀ i, P₁ i) (r₀ : ∀ k, P₀ k) (i : ι₁) (k : ι₀) :
    letI := module (R := R) hF₁
    coordinates hF₀ r₀ (hm.novikovMap hF₁ hF₀ (basis hF₁ r₁ i)) k =
      coordinates hF₀ r₀ ⟨m ⟨i, r₁ i⟩, hm.mem_novikovModule _⟩ k := by
  classical
  let := module (R := R) hF₁
  have := Fintype.ofFinite ι₁
  obtain ⟨C, hC⟩ := hm.exists_potential_le hF₁ hF₀
  rw [hm.novikovMap_apply hF₁ hF₀ hC,
    coordinates_kernelMap hF₁ hF₀ hC hm.mem_novikovModule hm.apply_vadd_vadd r₁ r₀,
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [coordinates_basis, Pi.single_eq_of_ne hj, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h), coordinates_basis, Pi.single_eq_same, one_mul]

end IsLaurentKernel

end LaurentMap

section ModuleMatrix

variable {R H A ι₁ ι₀ : Type*} [CommSemiring R] [AddCommGroup H] {N : H →+ ℝ} [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀] {P₁ : ι₁ → Type*} {P₀ : ι₀ → Type*}
  [∀ i, AddTorsor H (P₁ i)] [∀ k, AddTorsor H (P₀ k)] {F₁ : (Σ i, P₁ i) → ℝ}
  {F₀ : (Σ k, P₀ k) → ℝ} (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
  (hF₀ : ∀ k h (p : P₀ k), F₀ ⟨k, h +ᵥ p⟩ = F₀ ⟨k, p⟩ - N h)
  [Add A] {d₁ : (Σ i, P₁ i) → A} {d₀ : (Σ k, P₀ k) → A} {c : A}
  {m : (Σ i, P₁ i) → (Σ k, P₀ k) → R}

/-- **Change of reference lifts for matrices.** Moving the reference lifts from `r₁` and `r₀` to
`r₁'` and `r₀'` multiplies the matrix of a Novikov-linear map on the left by the diagonal matrix
of the monomials `e^(r₀ k -ᵥ r₀' k)` and on the right by that of the monomials `e^(r₁' i -ᵥ r₁ i)`:
the entry in the column of `i` and the row of `k` is multiplied by `e^(r₁' i -ᵥ r₁ i)` and by
`e^(r₀ k -ᵥ r₀' k)`. -/
theorem toMatrix_basis_basis_eq_diagonal_mul_mul_diagonal (r₁ r₁' : ∀ i, P₁ i)
    (r₀ r₀' : ∀ k, P₀ k) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₀
    ∀ f : NovikovModule R F₁ →ₗ[NovikovSeries R H N] NovikovModule R F₀,
      LinearMap.toMatrix (basis hF₁ r₁') (basis hF₀ r₀') f =
        diagonal (fun k ↦ (NovikovSeries.single (r₀ k -ᵥ r₀' k) 1 : NovikovSeries R H N)) *
          LinearMap.toMatrix (basis hF₁ r₁) (basis hF₀ r₀) f *
          diagonal (fun i ↦ (NovikovSeries.single (r₁' i -ᵥ r₁ i) 1 : NovikovSeries R H N)) := by
  let := module (R := R) hF₁
  let := module (R := R) hF₀
  intro f
  rw [basis_eq_unitsSMul hF₁ r₁ r₁', basis_eq_unitsSMul hF₀ r₀ r₀',
    LinearMap.toMatrix_unitsSMul_unitsSMul]
  simp only [NovikovSeries.val_inv_unitsSingle, NovikovSeries.val_unitsSingle, inv_one,
    Units.val_one, neg_vsub_eq_vsub_rev]

omit [Fintype ι₀] [DecidableEq ι₀] in
/-- **The matrix of the map of a Laurent kernel.** In the bases of the reference lifts `r₁` and
`r₀`, the entry of the map of a Laurent kernel `m` in the column of the orbit `i` and the row of
the orbit `k` is the Novikov series `∑ₕ m(r₁ i, h +ᵥ r₀ k) e^h` of the coefficients, in the orbit
`k`, of the output of `m` at the reference generator `r₁ i`. -/
theorem IsLaurentKernel.toMatrix_novikovMap [Finite ι₀] (hm : IsLaurentKernel d₁ d₀ c m)
    (r₁ : ∀ i, P₁ i) (r₀ : ∀ k, P₀ k) (k : ι₀) (i : ι₁) :
    letI := module (R := R) hF₁
    letI := module (R := R) hF₀
    LinearMap.toMatrix (basis hF₁ r₁) (basis hF₀ r₀) (hm.novikovMap hF₁ hF₀) k i =
      coordinates hF₀ r₀ ⟨m ⟨i, r₁ i⟩, hm.mem_novikovModule _⟩ k := by
  let := module (R := R) hF₁
  let := module (R := R) hF₀
  rw [LinearMap.toMatrix_apply, basis_repr_apply]
  exact hm.coordinates_novikovMap_basis hF₁ hF₀ r₁ r₀ i k

end ModuleMatrix

section ComplexBasis

universe u v w

variable {R : Type u} [Ring R] {H A : Type*} [AddGroup H] {N : H →+ ℝ}
  [AddRightCancelSemigroup A] [One A] [DecidableEq A] {ι : Type v} [Finite ι]
  {P : ι → Type w} [∀ i, AddTorsor H (P i)] {F : (Σ i, P i) → ℝ}
  {hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h} {d : (Σ i, P i) → A}
  {hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = d ⟨i, p⟩} {δ : (Σ i, P i) → (Σ i, P i) → R}
  {hδ : IsLaurentKernel d d 1 δ} {hδδ : ∀ p q, kernelComp δ δ p q = 0}

/-- **Change of reference lifts in a Novikov complex.** The basis of the term of degree `a` given by
the reference lifts `r'` is the one given by `r` with the vector of the orbit `i` rescaled by the
monomial unit `e^(r' i -ᵥ r i)`. -/
theorem novikovComplexBasis_eq_unitsSMul (r r' : ∀ i, P i) (a : A) :
    novikovComplexBasis R hF d hd δ hδ hδδ r' a =
      (novikovComplexBasis R hF d hd δ hδ hδδ r a).unitsSMul
        fun i ↦ NovikovSeries.unitsSingle (r' i -ᵥ r i) 1 := by
  let := module (R := R) hF
  refine Module.Basis.eq_of_apply_eq fun i ↦
    (novikovComplexXEquiv R hF d hd δ hδ hδδ a).injective (Subtype.ext ?_)
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, Submodule.coe_smul,
    coe_novikovComplexXEquiv_novikovComplexBasis, coe_novikovComplexXEquiv_novikovComplexBasis,
    NovikovSeries.val_unitsSingle, Units.val_one]
  exact basis_eq_single_smul hF r r' i

end ComplexBasis

section ComplexMatrix

variable {R : Type*} [CommRing R] {H A : Type*} [AddCommGroup H] {N : H →+ ℝ}
  [AddRightCancelSemigroup A] [One A] [DecidableEq A] {ι₁ ι₀ : Type*} [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀] {P₁ : ι₁ → Type*} {P₀ : ι₀ → Type*}
  [∀ i, AddTorsor H (P₁ i)] [∀ k, AddTorsor H (P₀ k)] {F₁ : (Σ i, P₁ i) → ℝ}
  {F₀ : (Σ k, P₀ k) → ℝ} {hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h}
  {hF₀ : ∀ k h (p : P₀ k), F₀ ⟨k, h +ᵥ p⟩ = F₀ ⟨k, p⟩ - N h}
  {d₁ : (Σ i, P₁ i) → A} {hd₁ : ∀ i (g : H) (p : P₁ i), d₁ ⟨i, g +ᵥ p⟩ = d₁ ⟨i, p⟩}
  {δ₁ : (Σ i, P₁ i) → (Σ i, P₁ i) → R} {hδ₁ : IsLaurentKernel d₁ d₁ 1 δ₁}
  {hδδ₁ : ∀ p q, kernelComp δ₁ δ₁ p q = 0} {d₀ : (Σ k, P₀ k) → A}
  {hd₀ : ∀ k (g : H) (q : P₀ k), d₀ ⟨k, g +ᵥ q⟩ = d₀ ⟨k, q⟩}
  {δ₀ : (Σ k, P₀ k) → (Σ k, P₀ k) → R} {hδ₀ : IsLaurentKernel d₀ d₀ 1 δ₀}
  {hδδ₀ : ∀ p q, kernelComp δ₀ δ₀ p q = 0}

/-- **Change of reference lifts for matrices between Novikov complexes.** Moving the reference
lifts from `r₁` and `r₀` to `r₁'` and `r₀'` multiplies the matrix of a linear map from the term of
degree `a` of one Novikov complex to the term of degree `b` of another on the left by the diagonal
matrix of the monomials `e^(r₀ k -ᵥ r₀' k)` and on the right by that of the monomials
`e^(r₁' i -ᵥ r₁ i)`. -/
theorem toMatrix_novikovComplexBasis_eq_diagonal_mul_mul_diagonal (r₁ r₁' : ∀ i, P₁ i)
    (r₀ r₀' : ∀ k, P₀ k) (a b : A)
    (f : (novikovComplex R hF₁ d₁ hd₁ δ₁ hδ₁ hδδ₁).X a →ₗ[NovikovSeries R H N]
      (novikovComplex R hF₀ d₀ hd₀ δ₀ hδ₀ hδδ₀).X b) :
    LinearMap.toMatrix (novikovComplexBasis R hF₁ d₁ hd₁ δ₁ hδ₁ hδδ₁ r₁' a)
        (novikovComplexBasis R hF₀ d₀ hd₀ δ₀ hδ₀ hδδ₀ r₀' b) f =
      diagonal (fun k : {k // orbitDegree d₀ k = b} ↦
          (NovikovSeries.single (r₀ k -ᵥ r₀' k) 1 : NovikovSeries R H N)) *
        LinearMap.toMatrix (novikovComplexBasis R hF₁ d₁ hd₁ δ₁ hδ₁ hδδ₁ r₁ a)
          (novikovComplexBasis R hF₀ d₀ hd₀ δ₀ hδ₀ hδδ₀ r₀ b) f *
        diagonal (fun i : {i // orbitDegree d₁ i = a} ↦
          (NovikovSeries.single (r₁' i -ᵥ r₁ i) 1 : NovikovSeries R H N)) := by
  rw [novikovComplexBasis_eq_unitsSMul r₁ r₁', novikovComplexBasis_eq_unitsSMul r₀ r₀',
    LinearMap.toMatrix_unitsSMul_unitsSMul]
  simp only [NovikovSeries.val_inv_unitsSingle, NovikovSeries.val_unitsSingle, inv_one,
    Units.val_one, neg_vsub_eq_vsub_rev]

end ComplexMatrix

section Complex

universe u v w

variable {R : Type u} [CommRing R] {H A : Type*} [AddCommGroup H] {N : H →+ ℝ}
  [AddRightCancelSemigroup A] [One A] [DecidableEq A] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {P : ι → Type w} [∀ i, AddTorsor H (P i)] {F : (Σ i, P i) → ℝ}
  {hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h} {d : (Σ i, P i) → A}
  {hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = d ⟨i, p⟩} {δ : (Σ i, P i) → (Σ i, P i) → R}
  {hδ : IsLaurentKernel d d 1 δ} {hδδ : ∀ p q, kernelComp δ δ p q = 0}

/-- **The matrix of the differential of a Novikov complex.** In the bases of the reference lifts
`r`, the entry of the differential from degree `a` to degree `a + 1` in the column of the orbit
`i` and the row of the orbit `k` is the Novikov series of the coefficients, in the orbit `k`, of
the output of the Laurent differential `δ` at the reference generator `r i`. -/
theorem toMatrix_novikovComplex_d (r : ∀ i, P i) {a b : A} (h : a + 1 = b)
    (k : {i // orbitDegree d i = b}) (i : {i // orbitDegree d i = a}) :
    LinearMap.toMatrix (novikovComplexBasis R hF d hd δ hδ hδδ r a)
        (novikovComplexBasis R hF d hd δ hδ hδδ r b)
        ((novikovComplex R hF d hd δ hδ hδδ).d a b).hom k i =
      coordinates hF r ⟨δ ⟨i, r i⟩, hδ.mem_novikovModule _⟩ k := by
  rw [LinearMap.toMatrix_apply, novikovComplexBasis_repr_apply,
    coe_novikovComplexXEquiv_d_apply h, coe_novikovComplexXEquiv_novikovComplexBasis]
  exact hδ.coordinates_novikovMap_basis hF hF r r i k

end Complex

section HomotopyEquiv

universe u v w

variable {R : Type u} [CommRing R] {H A : Type*} [AddCommGroup H] {N : H →+ ℝ} [AddGroup A]
  [One A] [DecidableEq A] {ι₁ ι₀ : Type v} [Fintype ι₁] [DecidableEq ι₁] [Finite ι₀]
  {P₁ : ι₁ → Type w} {P₀ : ι₀ → Type w} [∀ i, AddTorsor H (P₁ i)]
  [∀ k, AddTorsor H (P₀ k)] {F₁ : (Σ i, P₁ i) → ℝ} {F₀ : (Σ k, P₀ k) → ℝ}
  {hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h}
  {hF₀ : ∀ k h (p : P₀ k), F₀ ⟨k, h +ᵥ p⟩ = F₀ ⟨k, p⟩ - N h}
  {d₁ : (Σ i, P₁ i) → A} {hd₁ : ∀ i (g : H) (p : P₁ i), d₁ ⟨i, g +ᵥ p⟩ = d₁ ⟨i, p⟩}
  {δ₁ : (Σ i, P₁ i) → (Σ i, P₁ i) → R} {hδ₁ : IsLaurentKernel d₁ d₁ 1 δ₁}
  {hδδ₁ : ∀ p q, kernelComp δ₁ δ₁ p q = 0} {d₀ : (Σ k, P₀ k) → A}
  {hd₀ : ∀ k (g : H) (q : P₀ k), d₀ ⟨k, g +ᵥ q⟩ = d₀ ⟨k, q⟩}
  {δ₀ : (Σ k, P₀ k) → (Σ k, P₀ k) → R} {hδ₀ : IsLaurentKernel d₀ d₀ 1 δ₀}
  {hδδ₀ : ∀ p q, kernelComp δ₀ δ₀ p q = 0}

/-- **The matrix of the chain map of a Laurent chain map.** In the bases of the reference lifts
`r₁` and `r₀`, the entry of the component of degree `a` of the chain map of `Φ` in the column of
the orbit `i` and the row of the orbit `k` is the Novikov series of the coefficients, in the orbit
`k`, of the output of `Φ` at the reference generator `r₁ i`. -/
theorem toMatrix_novikovComplexHom_f (Φ : (Σ i, P₁ i) → (Σ k, P₀ k) → R)
    (hΦ : IsLaurentKernel d₁ d₀ 0 Φ) (hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q)
    (r₁ : ∀ i, P₁ i) (r₀ : ∀ k, P₀ k) (a : A) (k : {k // orbitDegree d₀ k = a})
    (i : {i // orbitDegree d₁ i = a}) :
    LinearMap.toMatrix (novikovComplexBasis R hF₁ d₁ hd₁ δ₁ hδ₁ hδδ₁ r₁ a)
        (novikovComplexBasis R hF₀ d₀ hd₀ δ₀ hδ₀ hδδ₀ r₀ a)
        ((novikovComplexHom Φ hΦ hΦδ).f a).hom k i =
      coordinates hF₀ r₀ ⟨Φ ⟨i, r₁ i⟩, hΦ.mem_novikovModule _⟩ k := by
  rw [LinearMap.toMatrix_apply, novikovComplexBasis_repr_apply,
    coe_novikovComplexXEquiv_novikovComplexHom_f_apply,
    coe_novikovComplexXEquiv_novikovComplexBasis]
  exact hΦ.coordinates_novikovMap_basis hF₁ hF₀ r₁ r₀ i k

/-- **The matrix of the homotopy of a Laurent homotopy.** In the bases of the reference lifts
`r₁`, the entry of the component from degree `a` to degree `a - 1` of the homotopy given by a
Laurent homotopy `K` in the column of the orbit `i` and the row of the orbit `k` is the Novikov
series of the coefficients, in the orbit `k`, of the output of `K` at the reference generator
`r₁ i`. -/
theorem toMatrix_novikovComplexHomotopy_hom [DecidableEq (Σ i, P₁ i)]
    (Φ : (Σ i, P₁ i) → (Σ k, P₀ k) → R) (Ψ : (Σ k, P₀ k) → (Σ i, P₁ i) → R)
    (K : (Σ i, P₁ i) → (Σ i, P₁ i) → R) (hΦ : IsLaurentKernel d₁ d₀ 0 Φ)
    (hΨ : IsLaurentKernel d₀ d₁ 0 Ψ) (hK : IsLaurentKernel d₁ d₁ (-1) K)
    (hΦδ : ∀ p q, kernelComp δ₁ Φ p q = kernelComp Φ δ₀ p q)
    (hΨδ : ∀ p q, kernelComp δ₀ Ψ p q = kernelComp Ψ δ₁ p q)
    (hΦΨ : ∀ p q, kernelComp Φ Ψ p q - (if p = q then 1 else 0) =
      kernelComp K δ₁ p q + kernelComp δ₁ K p q) (r₁ : ∀ i, P₁ i) {a b : A} (h : a + -1 = b)
    (k : {k // orbitDegree d₁ k = b}) (i : {i // orbitDegree d₁ i = a}) :
    LinearMap.toMatrix (novikovComplexBasis R hF₁ d₁ hd₁ δ₁ hδ₁ hδδ₁ r₁ a)
        (novikovComplexBasis R hF₁ d₁ hd₁ δ₁ hδ₁ hδδ₁ r₁ b)
        ((novikovComplexHomotopy (hF₀ := hF₀) (hd₀ := hd₀) (hδ₀ := hδ₀) (hδδ₀ := hδδ₀) Φ Ψ K
          hΦ hΨ hK hΦδ hΨδ hΦΨ).hom a b).hom k i =
      coordinates hF₁ r₁ ⟨K ⟨i, r₁ i⟩, hK.mem_novikovModule _⟩ k := by
  rw [LinearMap.toMatrix_apply, novikovComplexBasis_repr_apply,
    coe_novikovComplexXEquiv_novikovComplexHomotopy_hom_apply _ _ _ _ _ _ _ _ _ h,
    coe_novikovComplexXEquiv_novikovComplexBasis]
  exact hK.coordinates_novikovMap_basis hF₁ hF₁ r₁ r₁ i k

end HomotopyEquiv

end NovikovModule

end TauCeti
