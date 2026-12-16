/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.Exp
public import TauCeti.RingTheory.DividedPowerAlgebra.Grading
public import TauCeti.RingTheory.DividedPowerAlgebra.Representability
public import TauCeti.RingTheory.PolynomialLaw.Bilinear
import TauCeti.RingTheory.GradedAlgebra.DecomposeTensor

/-!
# Divided powers of a tensor product

For modules `M` and `N` over a commutative semiring `R` and `d : ℕ`, this file constructs Roby's
natural `R`-linear map
`Γ^d_R(M) ⊗[R] Γ^d_R(N) → Γ^d_R(M ⊗[R] N)`,
sending `dp R d m ⊗ dp R d n` to `dp R d (m ⊗ n)`. It is characterized by the polynomial law
`(m, n) ↦ γ_d(m ⊗ n)` on `M × N`, which is separately homogeneous of degree `d` in `m` and in `n`.
On products of divided powers it is given by the mixed coefficient formula: the image of
`(∏ᵢ dp R aᵢ mᵢ) ⊗ (∏ⱼ dp R bⱼ nⱼ)` is the coefficient of `∏ᵢ Xᵢ ^ aᵢ ∏ⱼ Yⱼ ^ bⱼ` in
`γ_d(∑ᵢ ∑ⱼ XᵢYⱼ ⊗ (mᵢ ⊗ nⱼ))`, computed over the polynomial ring `R[Xᵢ, Yⱼ]`. No factorial is
inverted, so the map is defined integrally: over `ℤ`, `dp 2 1 ⊗ dp 2 1` goes to `dp 2 (1 ⊗ 1)`,
with no factor `2` or `1/2`. No assertion that the map is an isomorphism is made.

In the other direction, and in all degrees at once, there is a natural `R`-algebra map
`Γ_R(M ⊗[R] N) → Γ_R(M) ⊗[R] Γ_R(N)` sending `dp R n (m ⊗ x)` to `n! • (dp R n m ⊗ dp R n x)`,
that is, to `(dp R 1 m) ^ n ⊗ dp R n x`. It sends degree `d` into bidegree `(d, d)`, so it
restricts to linear maps `Γ^d_R(M ⊗[R] N) → Γ^d_R(M) ⊗[R] Γ^d_R(N)`. Composed with the
antisymmetrization `⋀²M → M ⊗[R] M`, it gives the integral divided powers of the antisymmetric
tensor `x ⊗ y - y ⊗ x` used in the Clebsch–Gordan maps of Kings–Loeffler–Zerbes.

Followed by `Γ^d` of the multiplication `A ⊗[R] A → A` of an `R`-algebra `A`, the tensor map gives
the internal multiplication of the Roby algebra `Γ^d_R(A)`, whose algebra maps classify the
multiplicative homogeneous polynomial laws on `A`.

## Main declarations

* `DividedPowerAlgebra.homogeneousTensorMap R M N d`: the linear map
  `Γ^d_R(M) ⊗[R] Γ^d_R(N) → Γ^d_R(M ⊗[R] N)`.
* `DividedPowerAlgebra.homogeneousTensorMap_tmul_prod_dp`: the mixed coefficient formula.
* `DividedPowerAlgebra.homogeneousTensorMap_dp_tmul_dp`: `dp R d m ⊗ dp R d n ↦ dp R d (m ⊗ n)`.
* `DividedPowerAlgebra.homogeneousTensorMap_comp_map`: naturality, i.e. the map commutes with
  `Γ^d(f) ⊗ Γ^d(g)` and `Γ^d(f ⊗ g)`.
* `DividedPowerAlgebra.toTensorProduct R M N`: the algebra map
  `Γ_R(M ⊗[R] N) → Γ_R(M) ⊗[R] Γ_R(N)`, with `toTensorProduct_dp_tmul` and the naturality
  `toTensorProduct_comp_map`.
* `DividedPowerAlgebra.homogeneousToTensorProduct R M N d`: its restriction
  `Γ^d_R(M ⊗[R] N) → Γ^d_R(M) ⊗[R] Γ^d_R(N)`, characterized by
  `mapIncl_homogeneousToTensorProduct`.

## Implementation notes

The product `x ⊗ y ↦ Γ(inl)(x) Γ(inr)(y)` (`DividedPowerAlgebra.homogeneousProdMul`) maps
`Γ^d_R(M) ⊗[R] Γ^d_R(N)` to `Γ^{2d}_R(M × N)`.
The law `(m, n) ↦ γ_d(m ⊗ n)` is homogeneous of degree `2d` on `M × N`, so by Roby
representability (`DividedPowerAlgebra.homogeneousLawEquiv`) it is represented by a linear map
`Γ^{2d}_R(M × N) → Γ^d_R(M ⊗[R] N)`. The tensor map is the composite. Its values on products of
divided powers are coefficients of the law, and naturality follows from the naturality of
representability, since a representing linear map is unique.

The algebra map `toTensorProduct` is obtained from the universal property
`DividedPowerAlgebra.lift'`: the coefficients of the divided-power exponential of
`(dp R 1 ⊗ id) z` in `Γ_R(M) ⊗[R] N` satisfy the divided-power relations in `z`.

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules* (1963),
  IV §11, Proposition IV.9][Roby-1963]
* [G. Kings, D. Loeffler, S. L. Zerbes, *Rankin–Eisenstein classes for modular forms*,
  §5.1](https://arxiv.org/abs/1501.03289v2)
* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.1](https://arxiv.org/abs/0809.0415)
* The ambient `DividedPowerAlgebra` and the `PolynomialLaw`s are the Mathlib formalizations by
  Antoine Chambert-Loir and María Inés de Frutos-Fernández.
-/

public section

noncomputable section

universe u

open TensorProduct

namespace DividedPowerAlgebra

variable {R : Type u} [CommSemiring R]
variable {M N M' N' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

variable (R M N) in
/-- The law `(m, n) ↦ γ_d(m ⊗ n)` on `M × N`, homogeneous of degree `d + d`. -/
private def tensorLaw (d : ℕ) :
    PolynomialLaw.homogeneousSubmodule R (M × N)
      (homogeneousSubmodule (R := R) (M := M ⊗[R] N) d) (d + d) :=
  ⟨(gamma R (M ⊗[R] N) d).comp (TensorProduct.mk R M N).toPolynomialLaw₂, by
    simpa [two_mul] using (isHomogeneousOfDegree_gamma (R := R) (M := M ⊗[R] N) d).comp
      (TensorProduct.mk R M N).isHomogeneousOfDegree_toPolynomialLaw₂⟩

/-- The law `(m, n) ↦ γ_d(m ⊗ n)` is natural in both modules. -/
private theorem tensorLaw_comp (d : ℕ) (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    (tensorLaw R M' N' d : M' × N' →ₚₗ[R] _).comp (f.prodMap g).toPolynomialLaw =
      (mapHomogeneousSubmodule (TensorProduct.map f g) d).toPolynomialLaw.comp
        (tensorLaw R M N d) := by
  have hmk : (TensorProduct.mk R M' N').toPolynomialLaw₂.comp (f.prodMap g).toPolynomialLaw =
      (TensorProduct.map f g).toPolynomialLaw.comp (TensorProduct.mk R M N).toPolynomialLaw₂ := by
    have hbil : (TensorProduct.mk R M' N').compl₁₂ f g =
        (TensorProduct.mk R M N).compr₂ (TensorProduct.map f g) := by
      ext m n
      simp
    rw [← LinearMap.toPolynomialLaw₂_compl₁₂, ← LinearMap.toPolynomialLaw₂_compr₂, hbil]
  simp only [tensorLaw, ← PolynomialLaw.comp_assoc, hmk]
  simp only [PolynomialLaw.comp_assoc, gamma_comp_toPolynomialLaw]

variable (R M N) in
/-- Roby's tensor map `Γ^d_R(M) ⊗[R] Γ^d_R(N) → Γ^d_R(M ⊗[R] N)` of homogeneous divided powers,
sending `dp R d m ⊗ dp R d n` to `dp R d (m ⊗ n)` (`homogeneousTensorMap_dp_tmul_dp`). It is
characterized by the polynomial law `(m, n) ↦ γ_d(m ⊗ n)` on `M × N`, through the mixed
coefficient formula `homogeneousTensorMap_tmul_prod_dp`. -/
def homogeneousTensorMap (d : ℕ) :
    homogeneousSubmodule (R := R) (M := M) d ⊗[R] homogeneousSubmodule (R := R) (M := N) d →ₗ[R]
      homogeneousSubmodule (R := R) (M := M ⊗[R] N) d :=
  (homogeneousLawEquiv R (M × N) _ (d + d)).symm (tensorLaw R M N d) ∘ₗ homogeneousProdMul R M N d d

open MvPolynomial in
/-- The mixed coefficient formula for the tensor map: for families `m : ι → M`, `n : κ → N` and
exponents `a`, `b` of total degree `d`, the image of `(∏ᵢ dp R aᵢ mᵢ) ⊗ (∏ⱼ dp R bⱼ nⱼ)` is the
coefficient of `∏ᵢ Xᵢ ^ aᵢ ∏ⱼ Yⱼ ^ bⱼ` in `γ_d(∑ᵢ ∑ⱼ XᵢYⱼ ⊗ (mᵢ ⊗ nⱼ))`, computed over the
polynomial ring in the variables `Xᵢ = X (inl i)` and `Yⱼ = X (inr j)`. -/
theorem homogeneousTensorMap_tmul_prod_dp (d : ℕ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → M) (n : κ → N) (a : ι →₀ ℕ) (b : κ →₀ ℕ) (ha : ∑ i, a i = d)
    (hb : ∑ j, b j = d) :
    homogeneousTensorMap R M N d
        (⟨∏ i, dp R (a i) (m i), prod_dp_mem_homogeneousSubmodule_of_sum_eq m a ha⟩ ⊗ₜ
          ⟨∏ j, dp R (b j) (n j), prod_dp_mem_homogeneousSubmodule_of_sum_eq n b hb⟩) =
      TensorProduct.lid R _ ((lcoeff R (Finsupp.sumElim a b)).rTensor _
        ((gamma R (M ⊗[R] N) d).toFun (MvPolynomial (ι ⊕ κ) R)
          (∑ i, ∑ j, (X (Sum.inl i) * X (Sum.inr j)) ⊗ₜ[R] (m i ⊗ₜ[R] n j)))) := by
  let v : ι ⊕ κ → M × N := Sum.elim (fun i ↦ (m i, 0)) (fun j ↦ (0, n j))
  have hk : ∑ j, Finsupp.sumElim a b j = d + d := by
    simp [Fintype.sum_sum_type, ha, hb]
  have hprod : homogeneousProdMul R M N d d
      (⟨∏ i, dp R (a i) (m i), prod_dp_mem_homogeneousSubmodule_of_sum_eq m a ha⟩ ⊗ₜ
        ⟨∏ j, dp R (b j) (n j), prod_dp_mem_homogeneousSubmodule_of_sum_eq n b hb⟩) =
      ⟨∏ j, dp R (Finsupp.sumElim a b j) (v j),
        prod_dp_mem_homogeneousSubmodule_of_sum_eq v _ hk⟩ := by
    apply Subtype.ext
    simp [coe_homogeneousProdMul_tmul, Fintype.prod_sum_type, v, map_prod]
  rw [homogeneousTensorMap, LinearMap.comp_apply, hprod,
    homogeneousLawEquiv_symm_apply_prod_dp (d + d) _ v _ hk,
    PolynomialLaw.coeff_apply, tensorLaw, PolynomialLaw.toFun_comp_apply, Fintype.sum_sum_type]
  simp only [v, Sum.elim_inl, Sum.elim_inr, LinearMap.toPolynomialLaw₂_toFun_sum_add_sum,
    TensorProduct.mk_apply]

/-- The tensor map sends `dp R d m ⊗ dp R d n` to `dp R d (m ⊗ n)`. -/
@[simp]
theorem homogeneousTensorMap_dp_tmul_dp (d : ℕ) (m : M) (n : N) :
    homogeneousTensorMap R M N d
        (⟨dp R d m, dp_mem_homogeneousSubmodule d m⟩ ⊗ₜ
          ⟨dp R d n, dp_mem_homogeneousSubmodule d n⟩) =
      ⟨dp R d (m ⊗ₜ n), dp_mem_homogeneousSubmodule d (m ⊗ₜ n)⟩ := by
  classical
  have h := homogeneousTensorMap_tmul_prod_dp (R := R) d (fun _ : Unit ↦ m) (fun _ : Unit ↦ n)
    (Finsupp.single () d) (Finsupp.single () d) (by simp) (by simp)
  have hmon : (MvPolynomial.X (Sum.inl ()) * MvPolynomial.X (Sum.inr ()) :
      MvPolynomial (Unit ⊕ Unit) R) ^ d =
        MvPolynomial.monomial (Finsupp.sumElim (Finsupp.single () d) (Finsupp.single () d)) 1 := by
    rw [mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1
    ext j
    cases j
    simp
  simp only [Finset.univ_unique, Finset.prod_singleton, Finsupp.single_eq_same,
    Finset.sum_singleton, gamma_toFun_tmul, hmon, LinearMap.rTensor_tmul,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, ite_true,
    TensorProduct.lid_tmul, one_smul] at h
  exact h

/-- The tensor map is natural: it intertwines `Γ^d(f) ⊗ Γ^d(g)` with `Γ^d(f ⊗ g)`. -/
theorem homogeneousTensorMap_comp_map (d : ℕ) (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    homogeneousTensorMap R M' N' d ∘ₗ
        TensorProduct.map (mapHomogeneousSubmodule f d) (mapHomogeneousSubmodule g d) =
      mapHomogeneousSubmodule (TensorProduct.map f g) d ∘ₗ homogeneousTensorMap R M N d := by
  -- Both representing maps on `Γ^{2d}(M × N)` come from the same law, by `tensorLaw_comp`.
  have hrep := (homogeneousLawEquiv_symm_comp_mapHomogeneousSubmodule_eq_iff (d + d)
    (f.prodMap g) (mapHomogeneousSubmodule (TensorProduct.map f g) d) _ _).mpr
      (tensorLaw_comp d f g)
  simp only [homogeneousTensorMap, LinearMap.comp_assoc, homogeneousProdMul_comp_map]
  simp only [← LinearMap.comp_assoc, hrep]

section ToTensorProduct

open PowerSeries

variable (R M N) in
/-- The `R`-algebra map `Γ_R(M ⊗[R] N) → Γ_R(M) ⊗[R] Γ_R(N)` sending `dp R n (m ⊗ x)` to
`(dp R 1 m) ^ n ⊗ dp R n x = n! • (dp R n m ⊗ dp R n x)` (`toTensorProduct_dp_tmul`). -/
def toTensorProduct :
    DividedPowerAlgebra R (M ⊗[R] N) →ₐ[R] DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N :=
  lift' (f := fun nz ↦ coeff nz.1 (exp ((embed R M).rTensor N nz.2)))
    (fun z ↦ by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_exp])
    (fun n r z ↦ by
      dsimp only
      rw [LinearMap.map_smul,
        ← algebraMap_smul (DividedPowerAlgebra R M) r ((embed R M).rTensor N z), exp_smul,
        coeff_rescale (R := DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N)]
      simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply])
    (fun m n z ↦ coeff_exp_mul_coeff_exp _ m n)
    (fun n z z' ↦ by rw [map_add, exp_add, coeff_mul])

/-- The algebra map `toTensorProduct` on a divided power of a pure tensor. -/
theorem toTensorProduct_dp_tmul_eq_pow (n : ℕ) (m : M) (x : N) :
    toTensorProduct R M N (dp R n (m ⊗ₜ x)) = ((dp R 1 m) ^ n) ⊗ₜ[R] dp R n x := by
  simp only [toTensorProduct, lift'_apply_dp, LinearMap.rTensor_tmul, embed_def, coeff_exp_tmul]

/-- The algebra map `toTensorProduct` sends `dp R n (m ⊗ x)` to `n! • (dp R n m ⊗ dp R n x)`. -/
@[simp]
theorem toTensorProduct_dp_tmul (n : ℕ) (m : M) (x : N) :
    toTensorProduct R M N (dp R n (m ⊗ₜ x)) = n.factorial • (dp R n m ⊗ₜ[R] dp R n x) := by
  rw [toTensorProduct_dp_tmul_eq_pow, ← natFactorial_mul_dp_eq (R := R) n m, smul_tmul',
    nsmul_eq_mul]

/-- The algebra map `toTensorProduct` is natural in both modules. -/
theorem toTensorProduct_comp_map (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    (toTensorProduct R M' N').comp (DividedPowerAlgebra.map R (TensorProduct.map f g)) =
      (Algebra.TensorProduct.map (DividedPowerAlgebra.map R f)
        (DividedPowerAlgebra.map R g)).comp (toTensorProduct R M N) := by
  refine DividedPowerAlgebra.algHom_ext
    (A := DividedPowerAlgebra R M' ⊗[R] DividedPowerAlgebra R N') fun n z ↦ ?_
  induction z using TensorProduct.inductionOn generalizing n with
  | tmul m x => simp [map_apply_dp, Algebra.TensorProduct.map_tmul]
  | add z z' hz hz' =>
    simp only [AlgHom.comp_apply] at hz hz' ⊢
    simp only [dp_add, map_sum, map_mul, hz, hz']

/-- The algebra map `toTensorProduct` sends the degree-`d` piece into the image of
`Γ^d_R(M) ⊗[R] Γ^d_R(N)`. -/
theorem toTensorProduct_mem_range_mapIncl {d : ℕ} {z : DividedPowerAlgebra R (M ⊗[R] N)}
    (hz : z ∈ homogeneousSubmodule (R := R) (M := M ⊗[R] N) d) :
    toTensorProduct R M N z ∈ LinearMap.range (TensorProduct.mapIncl
      (homogeneousSubmodule (R := R) (M := M) d) (homogeneousSubmodule (R := R) (M := N) d)) := by
  -- A single divided power `dp R k z` lands in bidegree `(k, k)`, by induction on `z`.
  have hdp (k : ℕ) (z : M ⊗[R] N) : toTensorProduct R M N (dp R k z) ∈
      LinearMap.range (TensorProduct.mapIncl (homogeneousSubmodule (R := R) (M := M) k)
        (homogeneousSubmodule (R := R) (M := N) k)) := by
    induction z using TensorProduct.inductionOn generalizing k with
    | tmul m x =>
      exact ⟨k.factorial • (⟨dp R k m, dp_mem_homogeneousSubmodule k m⟩ ⊗ₜ
        ⟨dp R k x, dp_mem_homogeneousSubmodule k x⟩), by simp⟩
    | add z z' hz hz' =>
      rw [dp_add, map_sum]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hp, map_mul]
      exact TauCeti.DirectSum.mul_mem_range_mapIncl _ (hz p.1) (hz' p.2)
  induction hz using homogeneousSubmodule_induction with
  | prod_dp l hl =>
    subst hl
    induction l with
    | nil =>
      exact ⟨⟨1, one_mem_homogeneousSubmodule⟩ ⊗ₜ ⟨1, one_mem_homogeneousSubmodule⟩,
        by simp [Algebra.TensorProduct.one_def]⟩
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      exact TauCeti.DirectSum.mul_mem_range_mapIncl _ (hdp a.1 a.2) ih
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul r x _ hx => simpa only [map_smul] using Submodule.smul_mem _ r hx

variable (R M) in
/-- The projection of `Γ_R(M)` onto its degree-`d` piece. -/
private def homogeneousProj (d : ℕ) :
    DividedPowerAlgebra R M →ₗ[R] homogeneousSubmodule (R := R) (M := M) d :=
  DirectSum.component R ℕ _ d ∘ₗ
    (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (R := R) (M := M))).toLinearMap

private theorem homogeneousProj_apply (d : ℕ) (x : DividedPowerAlgebra R M) :
    homogeneousProj R M d x = DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) x d :=
  rfl

private theorem homogeneousProj_subtype (d : ℕ) :
    homogeneousProj R M d ∘ₗ (homogeneousSubmodule (R := R) (M := M) d).subtype =
      LinearMap.id := by
  ext x
  simp [homogeneousProj_apply]

private theorem homogeneousProj_map (d : ℕ) (f : M →ₗ[R] M') (x : DividedPowerAlgebra R M) :
    homogeneousProj R M' d (DividedPowerAlgebra.map R f x) =
      mapHomogeneousSubmodule f d (homogeneousProj R M d x) := by
  ext
  simp [homogeneousProj_apply, coe_decompose_map]

variable (R M N) in
/-- The restriction `Γ^d_R(M ⊗[R] N) → Γ^d_R(M) ⊗[R] Γ^d_R(N)` of `toTensorProduct`
(`mapIncl_homogeneousToTensorProduct`). -/
def homogeneousToTensorProduct (d : ℕ) :
    homogeneousSubmodule (R := R) (M := M ⊗[R] N) d →ₗ[R]
      homogeneousSubmodule (R := R) (M := M) d ⊗[R] homogeneousSubmodule (R := R) (M := N) d :=
  TensorProduct.map (homogeneousProj R M d) (homogeneousProj R N d) ∘ₗ
    (toTensorProduct R M N).toLinearMap ∘ₗ
      (homogeneousSubmodule (R := R) (M := M ⊗[R] N) d).subtype

/-- Including `Γ^d_R(M) ⊗[R] Γ^d_R(N)` into `Γ_R(M) ⊗[R] Γ_R(N)` recovers `toTensorProduct`. -/
@[simp]
theorem mapIncl_homogeneousToTensorProduct (d : ℕ)
    (z : homogeneousSubmodule (R := R) (M := M ⊗[R] N) d) :
    TensorProduct.mapIncl _ _ (homogeneousToTensorProduct R M N d z) =
      toTensorProduct R M N z := by
  obtain ⟨y, hy⟩ := toTensorProduct_mem_range_mapIncl z.property
  -- The projections are left inverse to the inclusions of the pieces.
  have hproj : TensorProduct.map (homogeneousProj R M d) (homogeneousProj R N d)
      (TensorProduct.mapIncl _ _ y) = y := by
    rw [TensorProduct.mapIncl, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      homogeneousProj_subtype, homogeneousProj_subtype, TensorProduct.map_id, LinearMap.id_apply]
  simp only [homogeneousToTensorProduct, LinearMap.comp_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, ← hy, hproj]

/-- The restriction `homogeneousToTensorProduct` on a divided power of a pure tensor. -/
@[simp]
theorem homogeneousToTensorProduct_dp_tmul (d : ℕ) (m : M) (x : N) :
    homogeneousToTensorProduct R M N d ⟨dp R d (m ⊗ₜ x), dp_mem_homogeneousSubmodule d _⟩ =
      d.factorial • (⟨dp R d m, dp_mem_homogeneousSubmodule d m⟩ ⊗ₜ[R]
        ⟨dp R d x, dp_mem_homogeneousSubmodule d x⟩) := by
  simp only [homogeneousToTensorProduct, LinearMap.comp_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, toTensorProduct_dp_tmul, map_nsmul, TensorProduct.map_tmul,
    homogeneousProj_apply, decompose_dp, DirectSum.of_eq_same]

/-- The restriction `homogeneousToTensorProduct` is natural in both modules. -/
theorem homogeneousToTensorProduct_comp_mapHomogeneousSubmodule (d : ℕ) (f : M →ₗ[R] M')
    (g : N →ₗ[R] N') :
    homogeneousToTensorProduct R M' N' d ∘ₗ
        mapHomogeneousSubmodule (TensorProduct.map f g) d =
      TensorProduct.map (mapHomogeneousSubmodule f d) (mapHomogeneousSubmodule g d) ∘ₗ
        homogeneousToTensorProduct R M N d := by
  ext z
  have h := congrArg (fun φ : _ →ₐ[R] _ ↦ φ (z : DividedPowerAlgebra R (M ⊗[R] N)))
    (toTensorProduct_comp_map f g)
  simp only [AlgHom.comp_apply] at h
  simp only [homogeneousToTensorProduct, LinearMap.comp_apply, Submodule.subtype_apply,
    coe_mapHomogeneousSubmodule_apply, AlgHom.toLinearMap_apply, h]
  induction toTensorProduct R M N z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, homogeneousProj_map]
  | add X Y hX hY => simp only [map_add, hX, hY]

end ToTensorProduct

end DividedPowerAlgebra
