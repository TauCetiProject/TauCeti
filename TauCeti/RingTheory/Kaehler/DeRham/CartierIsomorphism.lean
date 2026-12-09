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
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import TauCeti.RingTheory.Kaehler.DeRham.Polynomial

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

The monomial form `X ^ a • dXₛ` has *weight* `a i + [i ∈ s]` in the variable `i`: this is its
eigenvalue for the Lie derivative `Lᵢ` along the Euler derivation `X i ∂ᵢ`. By the Cartan
formula `Lᵢ = d ιᵢ + ιᵢ d` (`Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add`), `Lᵢ`
maps closed forms to exact forms, and it commutes with `d`. By Fermat's little theorem,
`1 - Lᵢ ^ (p - 1)` is the projection onto the monomial forms of weight divisible by `p` in `i`.
Applying these projections in the finitely many variables occurring in a form shows that every
closed form is cohomologous to a combination of monomial forms whose weights are all divisible by
`p`, and that such a combination is exact only if it vanishes, because `d` kills it. The monomial
forms of weights all divisible by `p` are exactly the representatives
`X ^ (p • b) * ∏_{i ∈ s} X i ^ (p - 1) • dXₛ` above.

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

section Forms

variable {A σ : Type*} [CommRing A]

/-! ### Euler derivations -/

/-- The Euler derivation `X i ∂ᵢ` of `MvPolynomial σ A`. -/
private noncomputable abbrev euler (i : σ) : Derivation A (MvPolynomial σ A) (MvPolynomial σ A) :=
  (X i : MvPolynomial σ A) • pderiv i

private theorem euler_map_algebraMap (i : σ) (r : A) :
    D A (MvPolynomial σ A) (euler i (algebraMap A (MvPolynomial σ A) r)) = 0 := by
  rw [Derivation.map_algebraMap, map_zero]

/-- The Lie derivative `Lᵢ` along the Euler derivation `X i ∂ᵢ` on the de Rham complex. -/
private noncomputable abbrev eulerOp (i : σ) :
    Module.End A (ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]) :=
  (euler i).deRhamLieDeriv (euler_map_algebraMap i)

private theorem commute_extDeriv_eulerOp (i : σ) :
    Commute (extDeriv A (MvPolynomial σ A)) (eulerOp i) :=
  LinearMap.ext fun x ↦ (euler i).extDeriv_deRhamLieDeriv _ x

section DecidableEq

variable [DecidableEq σ]

private theorem eulerOp_ι_D_X (i j : σ) :
    eulerOp (A := A) i (ExteriorAlgebra.ι _ (D A (MvPolynomial σ A) (X j))) =
      (if j = i then 1 else 0 : A) • ExteriorAlgebra.ι _ (D A (MvPolynomial σ A) (X j)) := by
  rw [Derivation.deRhamLieDeriv_ι, Derivation.kaehlerLieDeriv_D, smul_apply, pderiv_X,
    smul_eq_mul]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- `Lᵢ` multiplies a product of coordinate differentials by the multiplicity of `dX i`. -/
private theorem eulerOp_prod (i : σ) (l : List σ) :
    eulerOp (A := A) i ((l.map fun j ↦ ExteriorAlgebra.ι _ (D A (MvPolynomial σ A) (X j))).prod) =
      (l.count i : A) •
        (l.map fun j ↦ ExteriorAlgebra.ι _ (D A (MvPolynomial σ A) (X j))).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Derivation.deRhamLieDeriv_mul, ih, eulerOp_ι_D_X,
      List.count_cons]
    simp only [smul_mul_assoc, mul_smul_comm, ← add_smul, beq_iff_eq]
    congr 1
    split_ifs <;> simp [add_comm]

end DecidableEq

/-! ### The monomial basis and weights -/

section Basis

variable [LinearOrder σ]

private theorem mvPolynomialFormBasis_eq_smul_prod (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialFormBasis A σ x = monomial x.1 (1 : A) •
      (x.2.sort.map fun j ↦ ExteriorAlgebra.ι _ (D A (MvPolynomial σ A) (X j))).prod := by
  rw [mvPolynomialFormBasis_apply, Module.Basis.exteriorAlgebra_eq_prod_map_sort, List.map_map]
  simp [Function.comp_def]

/-- The weight of the monomial form `X ^ a • dXₛ` in the variable `i`: its eigenvalue for the Lie
derivative along `X i ∂ᵢ`. -/
private def weight (x : (σ →₀ ℕ) × Finset σ) (i : σ) : ℕ :=
  x.1 i + if i ∈ x.2 then 1 else 0

private theorem eulerOp_formBasis (i : σ) (x : (σ →₀ ℕ) × Finset σ) :
    eulerOp i (mvPolynomialFormBasis A σ x) = (weight x i : A) • mvPolynomialFormBasis A σ x := by
  have hcount : x.2.sort.count i = if i ∈ x.2 then 1 else 0 := by
    split_ifs with h
    · exact List.count_eq_one_of_mem (Finset.sort_nodup _ _) ((Finset.mem_sort _).mpr h)
    · exact List.count_eq_zero_of_not_mem (by simpa using h)
  rw [mvPolynomialFormBasis_eq_smul_prod, Derivation.deRhamLieDeriv_smul, eulerOp_prod, smul_apply,
    smul_eq_mul, X_mul_pderiv_monomial, hcount]
  split_ifs <;> simp [weight, *, add_smul, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem eulerOp_pow_formBasis (i : σ) (n : ℕ) (x : (σ →₀ ℕ) × Finset σ) :
    (eulerOp i ^ n) (mvPolynomialFormBasis A σ x) =
      ((weight x i : A) ^ n) • mvPolynomialFormBasis A σ x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.map_smul, eulerOp_formBasis,
      smul_smul, pow_succ]

end Basis

/-! ### The weight projections in characteristic `p` -/

section CharP

variable (p : ℕ) [hp : Fact p.Prime]

/-- The projection `1 - Lᵢ ^ (p - 1)` onto the monomial forms of weight divisible by `p` in
`i`. -/
private noncomputable def proj (i : σ) :
    Module.End A (ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]) :=
  1 - eulerOp i ^ (p - 1)

omit hp in
private theorem extDeriv_eulerOp_pow_apply (i : σ) (n : ℕ)
    (z : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]) :
    extDeriv A (MvPolynomial σ A) ((eulerOp i ^ n) z) =
      (eulerOp i ^ n) (extDeriv A (MvPolynomial σ A) z) :=
  LinearMap.congr_fun ((commute_extDeriv_eulerOp i).pow_right n).eq z

omit hp in
private theorem extDeriv_proj (i : σ)
    (z : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]) :
    extDeriv A (MvPolynomial σ A) (proj p i z) = proj p i (extDeriv A (MvPolynomial σ A) z) := by
  simp [proj, extDeriv_eulerOp_pow_apply]

/-- On a closed form `z`, `z - proj p i z = Lᵢ ^ (p - 1) z` is exact, by the Cartan formula. -/
private theorem sub_proj_mem_range {z : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]}
    (hz : extDeriv A (MvPolynomial σ A) z = 0) (i : σ) :
    z - proj p i z ∈ LinearMap.range (extDeriv A (MvPolynomial σ A)) := by
  obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  have hsub : z - proj p i z = (eulerOp i ^ n) (eulerOp i z) := by
    simp [proj, hn, pow_succ]
  refine ⟨(eulerOp i ^ n) (contractLeft (euler i).liftKaehlerDifferential z), ?_⟩
  rw [extDeriv_eulerOp_pow_apply, hsub, Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add, hz,
    map_zero, add_zero]

variable [LinearOrder σ]

/-- The monomial forms of weight divisible by `p` in every variable. -/
private def dvdWeight : Set ((σ →₀ ℕ) × Finset σ) :=
  {x | ∀ i, p ∣ weight x i}

section Coefficients

variable [CharP A p]

private theorem proj_formBasis (i : σ) (x : (σ →₀ ℕ) × Finset σ) :
    proj p i (mvPolynomialFormBasis A σ x) =
      if p ∣ weight x i then mvPolynomialFormBasis A σ x else 0 := by
  -- Fermat's little theorem, transported from `ZMod p` to `A`.
  have hfermat : (weight x i : A) ^ (p - 1) = if p ∣ weight x i then 0 else 1 := by
    have h := congrArg (ZMod.castHom (dvd_refl p) A) (ZMod.pow_card_sub_one (weight x i : ZMod p))
    rw [map_pow, map_natCast] at h
    rw [h]
    by_cases hd : p ∣ weight x i <;> simp [hd, ZMod.natCast_eq_zero_iff]
  rw [proj, LinearMap.sub_apply, one_apply_eq_self, eulerOp_pow_formBasis, hfermat]
  split_ifs <;> simp

private theorem formBasis_repr_proj (i : σ)
    (z : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]) (x : (σ →₀ ℕ) × Finset σ) :
    (mvPolynomialFormBasis A σ).repr (proj p i z) x =
      if p ∣ weight x i then (mvPolynomialFormBasis A σ).repr z x else 0 := by
  have h : (Finsupp.lapply x ∘ₗ (mvPolynomialFormBasis A σ).repr.toLinearMap ∘ₗ proj p i) =
      if p ∣ weight x i then Finsupp.lapply x ∘ₗ (mvPolynomialFormBasis A σ).repr.toLinearMap
      else 0 := by
    refine (mvPolynomialFormBasis A σ).ext fun y ↦ ?_
    by_cases hy : y = x
    · subst hy
      split_ifs with h <;> simp [-mvPolynomialFormBasis_apply, proj_formBasis, h]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, proj_formBasis]
      split_ifs <;> simp [-mvPolynomialFormBasis_apply, hy]
  have := LinearMap.congr_fun h z
  split_ifs at this ⊢ <;> simpa using this

omit hp in
/-- In characteristic `p`, the monomial form `X ^ a • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` is closed when `p`
divides the exponent `a i` of every variable `i ∉ s`. -/
theorem monomial_smul_exteriorAlgebra_mem_cycles {a : σ →₀ ℕ} {s : Finset σ}
    (h : ∀ i ∉ s, p ∣ a i) :
    monomial a (1 : A) • (mvPolynomialBasis A σ).ExteriorAlgebra s ∈
      (isDGAlgebra A (MvPolynomial σ A)).cycles := by
  have he : (mvPolynomialBasis A σ).ExteriorAlgebra s ∈
      (isDGAlgebra A (MvPolynomial σ A)).cycles := by
    rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
    refine Subalgebra.list_prod_mem _ fun ω hω ↦ ?_
    simp only [List.mem_map] at hω
    obtain ⟨_, ⟨j, -, rfl⟩, rfl⟩ := hω
    simp
  rw [IsDGAlgebra.mem_cycles] at he ⊢
  rw [extDeriv_smul_eq_sum_vars_of_extDeriv_eq_zero _ he]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← mvPolynomialBasis_apply, TauCeti.ExteriorAlgebra.ι_mul_basis]
  split_ifs with hj
  · rw [smul_zero]
  · rw [pderiv_monomial, one_mul, (CharP.cast_eq_zero_iff A p _).mpr (h j hj), monomial_zero,
      zero_smul]

omit hp in
/-- A monomial form whose weights are all divisible by `p` is closed. -/
private theorem extDeriv_formBasis_of_dvd {x : (σ →₀ ℕ) × Finset σ} (hx : x ∈ dvdWeight p) :
    extDeriv A (MvPolynomial σ A) (mvPolynomialFormBasis A σ x) = 0 := by
  rw [mvPolynomialFormBasis_apply, ← IsDGAlgebra.mem_cycles (isDGAlgebra A (MvPolynomial σ A))]
  exact monomial_smul_exteriorAlgebra_mem_cycles p fun i hi ↦ by simpa [weight, hi] using hx i

omit hp in
private theorem extDeriv_eq_zero_of_mem_span
    {y : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]}
    (hy : y ∈ Submodule.span A (mvPolynomialFormBasis A σ '' dvdWeight p)) :
    extDeriv A (MvPolynomial σ A) y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact extDeriv_formBasis_of_dvd p hx
  | zero => exact map_zero _
  | add y₁ y₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | smul c y _ h => rw [LinearMap.map_smul, h, smul_zero]

/-- If the monomial forms in the support of `z'` lie in the support of `z` and have weights
divisible by `p` in the variables of `T`, then those in the support of `proj p k z'` also have
weight divisible by `p` in `k`. -/
private theorem mem_support_repr_proj_insert {k : σ} {T : Finset σ}
    {z z' : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]}
    (hsupp : ∀ x ∈ ((mvPolynomialFormBasis A σ).repr z').support,
      x ∈ ((mvPolynomialFormBasis A σ).repr z).support ∧ ∀ i ∈ T, p ∣ weight x i)
    {x : (σ →₀ ℕ) × Finset σ} (hx : x ∈ ((mvPolynomialFormBasis A σ).repr (proj p k z')).support) :
    x ∈ ((mvPolynomialFormBasis A σ).repr z).support ∧ ∀ i ∈ insert k T, p ∣ weight x i := by
  rw [Finsupp.mem_support_iff, formBasis_repr_proj] at hx
  split_ifs at hx with hdvd
  · obtain ⟨h₁, h₂⟩ := hsupp x (Finsupp.mem_support_iff.mpr hx)
    exact ⟨h₁, Finset.forall_mem_insert _ _ _ |>.mpr ⟨hdvd, h₂⟩⟩
  · exact absurd rfl hx

/-- Every closed form is cohomologous to a closed form supported on monomial forms of weight
divisible by `p` in every variable of `T`. -/
private theorem exists_sub_mem_range_of_extDeriv_eq_zero (T : Finset σ)
    {z : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]}
    (hz : extDeriv A (MvPolynomial σ A) z = 0) :
    ∃ z', extDeriv A (MvPolynomial σ A) z' = 0 ∧
      z - z' ∈ LinearMap.range (extDeriv A (MvPolynomial σ A)) ∧
      ∀ x ∈ ((mvPolynomialFormBasis A σ).repr z').support,
        x ∈ ((mvPolynomialFormBasis A σ).repr z).support ∧ ∀ i ∈ T, p ∣ weight x i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨z, hz, by simp, fun x hx ↦ ⟨hx, by simp⟩⟩
  | insert k T _ ih =>
    obtain ⟨z', hz', hzz', hsupp⟩ := ih
    refine ⟨proj p k z', by rw [extDeriv_proj, hz', map_zero], ?_,
      fun x ↦ mem_support_repr_proj_insert p hsupp⟩
    simpa using add_mem hzz' (sub_proj_mem_range p hz' k)

/-- An exact form supported on monomial forms of weight divisible by `p` in every variable is the
differential of a form supported on monomial forms of weight divisible by `p` in every variable
of `T`. -/
private theorem exists_extDeriv_eq_of_dvd (T : Finset σ)
    {y η : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]}
    (hy : ∀ x ∈ ((mvPolynomialFormBasis A σ).repr y).support, x ∈ dvdWeight p)
    (hη : extDeriv A (MvPolynomial σ A) η = y) :
    ∃ η', extDeriv A (MvPolynomial σ A) η' = y ∧
      ∀ x ∈ ((mvPolynomialFormBasis A σ).repr η').support,
        x ∈ ((mvPolynomialFormBasis A σ).repr η).support ∧ ∀ i ∈ T, p ∣ weight x i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨η, hη, fun x hx ↦ ⟨hx, by simp⟩⟩
  | insert k T _ ih =>
    obtain ⟨η', hη', hsupp⟩ := ih
    have hproj : proj p k y = y := (mvPolynomialFormBasis A σ).ext_elem fun x ↦ by
      rw [formBasis_repr_proj]
      split_ifs with hdvd
      · rfl
      · by_contra hne
        exact hdvd (hy x (Finsupp.mem_support_iff.mpr (Ne.symm hne)) k)
    exact ⟨proj p k η', by rw [extDeriv_proj, hη', hproj],
      fun x ↦ mem_support_repr_proj_insert p hsupp⟩

end Coefficients

omit hp in
/-- A monomial form in the support of `z` lies in `dvdWeight p` once its weights are divisible by
`p` in the variables occurring in the support of `z`; outside them its weights vanish. -/
private theorem mem_dvdWeight_of_mem_support
    {z : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]}
    {x : (σ →₀ ℕ) × Finset σ} (hx : x ∈ ((mvPolynomialFormBasis A σ).repr z).support)
    (hdvd : ∀ i ∈ ((mvPolynomialFormBasis A σ).repr z).support.biUnion (fun y ↦ y.1.support ∪ y.2),
      p ∣ weight x i) :
    x ∈ dvdWeight p := by
  intro i
  by_cases hi : i ∈ ((mvPolynomialFormBasis A σ).repr z).support.biUnion fun y ↦ y.1.support ∪ y.2
  · exact hdvd i hi
  · simp only [Finset.mem_biUnion, Finset.mem_union, Finsupp.mem_support_iff, not_exists,
      not_and, not_or, not_not] at hi
    obtain ⟨h₁, h₂⟩ := hi x (Finsupp.mem_support_iff.mp hx)
    simp [weight, h₁, h₂]

variable [CharP A p]

/-- Every closed form is cohomologous to a form in the span of the monomial forms of weight
divisible by `p` in every variable. -/
private theorem exists_sub_mem_range_mem_span
    {z : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]}
    (hz : extDeriv A (MvPolynomial σ A) z = 0) :
    ∃ z' ∈ Submodule.span A (mvPolynomialFormBasis A σ '' dvdWeight p),
      z - z' ∈ LinearMap.range (extDeriv A (MvPolynomial σ A)) := by
  obtain ⟨z', -, hzz', hsupp⟩ := exists_sub_mem_range_of_extDeriv_eq_zero p
    (((mvPolynomialFormBasis A σ).repr z).support.biUnion fun y ↦ y.1.support ∪ y.2) hz
  refine ⟨z', (mvPolynomialFormBasis A σ).mem_span_image.mpr fun x hx ↦ ?_, hzz'⟩
  exact mem_dvdWeight_of_mem_support p (hsupp x hx).1 (hsupp x hx).2

/-- A form in the span of the monomial forms of weight divisible by `p` in every variable is exact
only if it vanishes. -/
private theorem eq_zero_of_mem_span_of_mem_range
    {y : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]}
    (hy : y ∈ Submodule.span A (mvPolynomialFormBasis A σ '' dvdWeight p))
    (hy' : y ∈ LinearMap.range (extDeriv A (MvPolynomial σ A))) : y = 0 := by
  obtain ⟨η, hη⟩ := hy'
  obtain ⟨η', rfl, hsupp⟩ := exists_extDeriv_eq_of_dvd p
    (((mvPolynomialFormBasis A σ).repr η).support.biUnion fun y ↦ y.1.support ∪ y.2)
    (fun x hx ↦ (mvPolynomialFormBasis A σ).mem_span_image.mp hy hx) hη
  refine extDeriv_eq_zero_of_mem_span p
    ((mvPolynomialFormBasis A σ).mem_span_image.mpr fun x hx ↦ ?_)
  exact mem_dvdWeight_of_mem_support p (hsupp x hx).1 (hsupp x hx).2

end CharP

end Forms

/-! ### The image of the inverse Cartier operator -/

section Index

variable {σ : Type*} [LinearOrder σ] (p : ℕ) [hp : Fact p.Prime]

/-- The index `(p • b + ∑_{i ∈ s} (p - 1) eᵢ, s)` of the representative
`X ^ (p • b) * ∏_{i ∈ s} X i ^ (p - 1) • dXₛ` of the image of `X ^ b • dXₛ` under the inverse
Cartier operator. -/
private noncomputable def cartierIndex (x : (σ →₀ ℕ) × Finset σ) : (σ →₀ ℕ) × Finset σ :=
  (p • x.1 + ∑ i ∈ x.2, Finsupp.single i (p - 1), x.2)

private theorem cartierIndex_mem_dvdWeight (x : (σ →₀ ℕ) × Finset σ) :
    cartierIndex p x ∈ dvdWeight p := fun i ↦ by
  have := hp.out.one_le
  refine ⟨weight x i, ?_⟩
  simp only [cartierIndex, weight, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs <;> grind

omit [LinearOrder σ] in
private theorem cartierIndex_injective : Function.Injective (cartierIndex (σ := σ) p) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  simp only [cartierIndex, Prod.mk.injEq] at h
  obtain ⟨h₁, rfl⟩ := h
  refine Prod.ext (Finsupp.ext fun i ↦ ?_) rfl
  simpa [hp.out.ne_zero] using congrArg (· i) (add_right_cancel h₁)

private theorem exists_cartierIndex_eq {x : (σ →₀ ℕ) × Finset σ} (hx : x ∈ dvdWeight p) :
    ∃ y, cartierIndex p y = x := by
  refine ⟨(Finsupp.mapRange (· / p) (Nat.zero_div p) (x.1 + ∑ i ∈ x.2, Finsupp.single i 1) -
    ∑ i ∈ x.2, Finsupp.single i 1, x.2), Prod.ext (Finsupp.ext fun i ↦ ?_) rfl⟩
  obtain ⟨q, hq⟩ := hx i
  have := hp.out.two_le
  simp only [weight] at hq
  simp only [cartierIndex, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply,
    Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs at hq ⊢
  · rw [hq, Nat.mul_div_cancel_left _ hp.out.pos, Nat.mul_sub_one]
    have : p ≤ p * q := Nat.le_mul_of_pos_right p (by rcases q with _ | q <;> simp_all)
    omega
  · simp only [add_zero] at hq ⊢
    rw [hq, Nat.mul_div_cancel_left _ hp.out.pos, Nat.sub_zero]

end Index

section Cohomology

variable (p : ℕ) [hp : Fact p.Prime] {A σ : Type*} [CommRing A] [CharP A p]

/-- The inverse Cartier operator on a product of coordinate differentials. -/
private theorem inverseCartier_prod_ι_D_X (l : List σ) :
    inverseCartier p A (MvPolynomial σ A)
        (l.map fun j ↦ ExteriorAlgebra.ι _ (D A (MvPolynomial σ A) (X j))).prod =
      Ideal.Quotient.mk _ (l.map fun j ↦ (⟨_, pow_smul_ι_D_mem_cycles (R := A) (X j) (p - 1)⟩ :
        (isDGAlgebra A (MvPolynomial σ A)).cycles)).prod := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ ↦ inverseCartier_ι_D p A _ (X j)

omit hp [CharP A p] in
private theorem coe_list_prod_pow_smul_ι_D_X (l : List σ) :
    (((l.map fun j ↦ (⟨_, pow_smul_ι_D_mem_cycles (R := A) (X j) (p - 1)⟩ :
        (isDGAlgebra A (MvPolynomial σ A)).cycles)).prod :
          (isDGAlgebra A (MvPolynomial σ A)).cycles) :
        ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]) =
      (l.map fun j ↦ (X j : MvPolynomial σ A) ^ (p - 1)).prod •
        (l.map fun j ↦ ExteriorAlgebra.ι _ (D A (MvPolynomial σ A) (X j))).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, Subalgebra.coe_mul, ih, smul_mul_smul_comm]

variable [LinearOrder σ]

/-- The inverse Cartier operator sends the monomial form of index `x` to the class of the
monomial form of index `cartierIndex p x`. -/
private theorem inverseCartier_formBasis (x : (σ →₀ ℕ) × Finset σ) :
    inverseCartier p A (MvPolynomial σ A) (mvPolynomialFormBasis A σ x) =
      Ideal.Quotient.mk (isDGAlgebra A (MvPolynomial σ A)).boundaries.asIdeal
        ⟨mvPolynomialFormBasis A σ (cartierIndex p x), (IsDGAlgebra.mem_cycles _).mpr
          (extDeriv_formBasis_of_dvd p (cartierIndex_mem_dvdWeight p x))⟩ := by
  rw [mvPolynomialFormBasis_eq_smul_prod, Algebra.smul_def, map_mul, inverseCartier_algebraMap,
    inverseCartier_prod_ι_D_X, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  simp only [Subalgebra.coe_mul, coe_list_prod_pow_smul_ι_D_X]
  rw [mvPolynomialFormBasis_eq_smul_prod, ← Algebra.smul_def, smul_smul]
  congr 1
  have hprod : (x.2.sort.map fun j ↦ (X j : MvPolynomial σ A) ^ (p - 1)).prod =
      ∏ j ∈ x.2, X j ^ (p - 1) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq x.2 (· ≤ ·), Multiset.map_coe,
      Multiset.prod_coe]
  rw [hprod]
  simp only [cartierIndex, monomial_pow, one_pow, X_pow_eq_monomial, ← monomial_sum_one,
    monomial_mul_monomial, mul_one]

private theorem linearIndependent_inverseCartier_formBasis :
    LinearIndependent A
      fun x ↦ inverseCartier p A (MvPolynomial σ A) (mvPolynomialFormBasis A σ x) := by
  let w : (σ →₀ ℕ) × Finset σ → (isDGAlgebra A (MvPolynomial σ A)).cycles := fun x ↦
    ⟨mvPolynomialFormBasis A σ (cartierIndex p x), (IsDGAlgebra.mem_cycles _).mpr
      (extDeriv_formBasis_of_dvd p (cartierIndex_mem_dvdWeight p x))⟩
  have hw : LinearIndependent A w :=
    .of_comp (isDGAlgebra A (MvPolynomial σ A)).cycles.val.toLinearMap
      ((mvPolynomialFormBasis A σ).linearIndependent.comp _ (cartierIndex_injective p))
  have hv : (fun x ↦ inverseCartier p A (MvPolynomial σ A) (mvPolynomialFormBasis A σ x)) =
      (Ideal.Quotient.mkₐ A (isDGAlgebra A (MvPolynomial σ A)).boundaries.asIdeal).toLinearMap ∘
        w :=
    funext fun x ↦ inverseCartier_formBasis p x
  rw [hv]
  -- A combination of the representatives lies in the span of the monomial forms of weight
  -- divisible by `p`; if it is a boundary, it vanishes.
  refine hw.map (Submodule.disjoint_def.mpr fun c hc hker ↦ Subtype.ext ?_)
  refine eq_zero_of_mem_span_of_mem_range p ?_
    ((IsDGAlgebra.mem_boundaries _).mp ((IsDGAlgebra.quotientMk_eq_zero_iff _).mp hker))
  have hc' := Submodule.mem_map_of_mem
    (f := (isDGAlgebra A (MvPolynomial σ A)).cycles.val.toLinearMap) hc
  rw [Submodule.map_span, ← Set.range_comp] at hc'
  refine Submodule.span_mono ?_ hc'
  rintro _ ⟨x, rfl⟩
  exact ⟨cartierIndex p x, cartierIndex_mem_dvdWeight p x, rfl⟩

/-- The class of a cycle in the span of the monomial forms of weight divisible by `p` is a
combination of the images of monomial forms under the inverse Cartier operator. -/
private theorem quotientMk_mem_span_inverseCartier_formBasis
    {c : (isDGAlgebra A (MvPolynomial σ A)).cycles}
    (hc : (c : ExteriorAlgebra (MvPolynomial σ A) Ω[MvPolynomial σ A⁄A]) ∈
      Submodule.span A (mvPolynomialFormBasis A σ '' dvdWeight p)) :
    Ideal.Quotient.mk (isDGAlgebra A (MvPolynomial σ A)).boundaries.asIdeal c ∈
      Submodule.span A (Set.range fun x ↦
        inverseCartier p A (MvPolynomial σ A) (mvPolynomialFormBasis A σ x)) := by
  -- The span of these monomial forms lies in the image of the cycles whose classes lie in the
  -- span of the images under the inverse Cartier operator.
  have hle : Submodule.span A (mvPolynomialFormBasis A σ '' dvdWeight p) ≤
      ((Submodule.span A (Set.range fun x ↦
        inverseCartier p A (MvPolynomial σ A) (mvPolynomialFormBasis A σ x))).comap
          (Ideal.Quotient.mkₐ A
            (isDGAlgebra A (MvPolynomial σ A)).boundaries.asIdeal).toLinearMap).map
        (isDGAlgebra A (MvPolynomial σ A)).cycles.val.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := exists_cartierIndex_eq p hx
    exact ⟨_, Submodule.subset_span ⟨b, inverseCartier_formBasis p b⟩, rfl⟩
  obtain ⟨c', hc', h⟩ := hle hc
  rwa [Subtype.ext h] at hc'

private theorem top_le_span_inverseCartier_formBasis :
    ⊤ ≤ Submodule.span A
      (Set.range fun x ↦ inverseCartier p A (MvPolynomial σ A) (mvPolynomialFormBasis A σ x)) := by
  rintro c -
  obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨z', hz', hzz'⟩ := exists_sub_mem_range_mem_span p ((IsDGAlgebra.mem_cycles _).mp hz)
  have hcz' : z' ∈ (isDGAlgebra A (MvPolynomial σ A)).cycles :=
    (IsDGAlgebra.mem_cycles _).mpr (extDeriv_eq_zero_of_mem_span p hz')
  -- `z` and `z'` differ by a boundary, so they have the same class.
  have heq : Ideal.Quotient.mk (isDGAlgebra A (MvPolynomial σ A)).boundaries.asIdeal ⟨z, hz⟩ =
      Ideal.Quotient.mk _ ⟨z', hcz'⟩ := by
    rw [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal, IsDGAlgebra.mem_boundaries]
    exact hzz'
  rw [heq]
  exact quotientMk_mem_span_inverseCartier_formBasis p (c := ⟨z', hcz'⟩) hz'

variable (A σ) in
/-- **The Cartier isomorphism for polynomial algebras.** For a ring `A` of prime characteristic
`p` and a linearly ordered set of variables `σ`, the de Rham cohomology of `MvPolynomial σ A` over
`A` is a free `A`-module, with basis the images under the inverse Cartier operator of the monomial
forms `X ^ b • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}` (`s = {s₁ < ⋯ < sₖ}`), namely the classes
`[X ^ (p • b) * ∏_{i ∈ s} X i ^ (p - 1) • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}]`. -/
noncomputable def mvPolynomialCohomologyBasis :
    Module.Basis ((σ →₀ ℕ) × Finset σ) A (isDGAlgebra A (MvPolynomial σ A)).Cohomology :=
  .mk (linearIndependent_inverseCartier_formBasis p) (top_le_span_inverseCartier_formBasis p)

/-- The basis vector of `mvPolynomialCohomologyBasis` of index `(b, s)` is the image under the
inverse Cartier operator of the monomial form `X ^ b • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`. -/
@[simp]
theorem mvPolynomialCohomologyBasis_apply (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialCohomologyBasis p A σ x = inverseCartier p A (MvPolynomial σ A)
      (monomial x.1 (1 : A) • (mvPolynomialBasis A σ).ExteriorAlgebra x.2) := by
  rw [mvPolynomialCohomologyBasis, Module.Basis.mk_apply, mvPolynomialFormBasis_apply]

/-- The basis vector of `mvPolynomialCohomologyBasis` of index `(b, s)` is the class of the closed
monomial form `X ^ (p • b) * ∏_{i ∈ s} X i ^ (p - 1) • dX_{s₁} ∧ ⋯ ∧ dX_{sₖ}`. -/
theorem mvPolynomialCohomologyBasis_eq_mk (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialCohomologyBasis p A σ x = Ideal.Quotient.mk _
      ⟨monomial (p • x.1 + ∑ i ∈ x.2, Finsupp.single i (p - 1)) (1 : A) •
          (mvPolynomialBasis A σ).ExteriorAlgebra x.2,
        monomial_smul_exteriorAlgebra_mem_cycles p fun i hi ↦ by
          simp [-Finsupp.single_tsub, Finsupp.single_apply, hi]⟩ := by
  rw [mvPolynomialCohomologyBasis, Module.Basis.mk_apply, inverseCartier_formBasis]
  simp [cartierIndex]

/-- The basis vector of `mvPolynomialCohomologyBasis` of index `(b, s)` has cohomological degree
the cardinality of `s`. -/
theorem mvPolynomialCohomologyBasis_mem_cohomologyGrading (x : (σ →₀ ℕ) × Finset σ) :
    mvPolynomialCohomologyBasis p A σ x ∈
      (isDGAlgebra A (MvPolynomial σ A)).cohomologyGrading x.2.card := by
  rw [mvPolynomialCohomologyBasis_apply]
  refine inverseCartier_mem_cohomologyGrading p A _ (Submodule.smul_mem _ _ ?_)
  rw [ExteriorAlgebra.basis_eq_coe_basis _ (⟨x.2, rfl⟩ : Set.powersetCard σ x.2.card)]
  exact SetLike.coe_mem _

end Cohomology

end TauCeti.KaehlerDeRham
