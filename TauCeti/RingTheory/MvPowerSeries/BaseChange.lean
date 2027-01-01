/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite free base change of multivariate power series

For an `R`-algebra `S`, extending the coefficients of a power series along `algebraMap R S` and
multiplying by scalars of `S` gives the canonical `S`-algebra homomorphism
`MvPowerSeries.baseChange σ R S : S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧`, `s ⊗ₜ f ↦ s • map (algebraMap R S) f`.

A power series has infinitely many coefficients, so in general this map is not surjective:
for `R = ℤ` and `S = ℚ`, the coefficients of the series `∑ₙ Xⁿ / n!` have unbounded
denominators, so it is not a finite sum of rational multiples of series with integer
coefficients. When `S` is finite and free as an `R`-module,
however, a finite `R`-basis `(b_i)` of `S` splits each coefficient of a series over `S` into
finitely many coordinates in `R`, one series over `R` for each basis vector, and reassembling these
inverts `baseChange σ R S`. So `MvPowerSeries.baseChangeEquiv σ R S : S ⊗[R] R⟦σ⟧ ≃ₐ[S] S⟦σ⟧` is an
isomorphism of `S`-algebras, for any set `σ` of variables.

As a linear map, `baseChange σ R S` is Mathlib's `TensorProduct.piScalarRightHom` at the index type
`σ →₀ ℕ` of the monomials (`MvPowerSeries.toLinearMap_baseChange`), so its bijectivity is the case
`N = S`, `ι = σ →₀ ℕ` of `TensorProduct.piScalarRightHom_bijective`.

This is the step that carries a power-series description of an algebra over `R`, such as the
coordinate `ℤ_p⟦X₀,X₁⟧ ≅ ℤ_p[[ℤ_p²]]` of the two-variable Iwasawa algebra, to coefficients in the
ring of integers of a finite extension of `ℚ_p`, which is finite and free over `ℤ_p`.

## Main definitions

* `MvPowerSeries.baseChange σ R S`: the canonical `S`-algebra homomorphism
  `S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧`.
* `MvPowerSeries.baseChangeEquiv σ R S`: the `S`-algebra isomorphism `S ⊗[R] R⟦σ⟧ ≃ₐ[S] S⟦σ⟧`
  when `S` is finite and free over `R`.
* `MvPowerSeries.baseChangeRightEquiv σ R S` and `PowerSeries.baseChangeRightEquiv R S`: the
  `R⟦σ⟧`- and `R⟦X⟧`-algebra isomorphisms `R⟦σ⟧ ⊗[R] S ≃ₐ[R⟦σ⟧] S⟦σ⟧` and
  `R⟦X⟧ ⊗[R] S ≃ₐ[R⟦X⟧] S⟦X⟧` when `S` is finite and free over `R`, yielding `Module.Free`
  instances and rank preservation (`MvPowerSeries.finrank_eq`, `PowerSeries.finrank_eq`).
* `MvPowerSeries.baseChangeQuotientEquiv σ R S I`: the `S`-algebra isomorphism
  `S ⊗[R] (R⟦σ⟧ ⧸ I) ≃ₐ[S] S⟦σ⟧ ⧸ I S⟦σ⟧` when `S` is finite and free over `R`, which carries a
  presentation of a quotient of a power series ring to a finite free extension of the coefficients.
* `MvPowerSeries.mapLinearMap σ g`: an `R`-linear map `g` applied to every coefficient.

## Main results

* `MvPowerSeries.mapLinearMap_apply`, `MvPowerSeries.mapLinearMap_id`,
  `MvPowerSeries.mapLinearMap_zero`, `MvPowerSeries.mapLinearMap_add`,
  `MvPowerSeries.mapLinearMap_smul`, `MvPowerSeries.mapLinearMap_comp`: `mapLinearMap σ g` is linear
  and functorial in `g`.
* `PowerSeries.coeff_mapLinearMap`: the coefficients of `mapLinearMap Unit g F` for a power series
  `F` in one variable.
* `MvPowerSeries.zero_apply`, `MvPowerSeries.add_apply`, `MvPowerSeries.map_apply`,
  `PowerSeries.map_apply`, `PowerSeries.coeff_eq_apply_single` and `PowerSeries.mk_apply_single`:
  coefficients, and their images under a ring homomorphism, written as function values, the form
  shared with series whose coefficients lie in a module.
* `MvPowerSeries.eq_of_forall_map_eq` and `PowerSeries.eq_of_forall_map_eq`: series are
  determined by their coefficient extensions along a jointly injective family of maps.
* `MvPowerSeries.instModuleFinite` and `PowerSeries.instModuleFinite`: if `S` is finite over `R`,
  then `S⟦σ⟧` is finite over `R⟦σ⟧` and `S⟦X⟧` is finite over `R⟦X⟧`.
* `MvPowerSeries.toLinearMap_baseChange`: `baseChange σ R S` is `TensorProduct.piScalarRightHom`.
* `MvPowerSeries.baseChange_bijective`: `baseChange σ R S` is bijective when `S` is finite and
  free over `R`.
* `MvPowerSeries.baseChangeEquiv_symm_apply`: the inverse, along a finite basis of `S`.
* `MvPowerSeries.baseChangeEquiv_symm_map` and `MvPowerSeries.baseChangeEquiv_symm_X`: the inverse
  sends a series with coefficients from `R` to `1 ⊗ₜ` that series.
* `MvPowerSeries.baseChangeRightEquiv_symm_apply`, `MvPowerSeries.baseChangeRightEquiv_symm_X`,
  `PowerSeries.baseChangeRightEquiv_symm_apply`, and `PowerSeries.baseChangeRightEquiv_symm_X`:
  the analogous inverse formulas for `baseChangeRightEquiv`.
* `MvPowerSeries.rTensor_coeff_bijective` and `PowerSeries.rTensor_coeff_bijective`: for a finitely
  presented `R`-module `V`, the elements of `S⟦σ⟧ ⊗[R] V` and `S⟦X⟧ ⊗[R] V` are the families of
  coefficients in `S ⊗[R] V`.
* `PowerSeries.rTensor_coeff_X_pow_smul` and `PowerSeries.rTensor_coeff_derivative`: the
  coefficients of `X ^ k • v` and of the derivative of `v`, for `v` in `S⟦X⟧ ⊗[R] V`.
* `PowerSeries.exists_X_pow_smul_eq_iff`: divisibility by `X ^ n` in `S⟦X⟧ ⊗[R] V`, in terms of the
  coefficients.
-/

public noncomputable section

open scoped TensorProduct

namespace MvPowerSeries

variable (σ : Type*) (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]

/-- **Scalar extension of power series.** The canonical `S`-algebra homomorphism
`S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧` sending `s ⊗ₜ f` to `s • map (algebraMap R S) f`. -/
def baseChange : S ⊗[R] MvPowerSeries σ R →ₐ[S] MvPowerSeries σ S :=
  Algebra.TensorProduct.lift (Algebra.ofId S (MvPowerSeries σ S))
    (mapAlgHom (Algebra.ofId R S)) fun _ _ ↦ Commute.all _ _

variable {σ R S}

/-- `baseChange σ R S` sends a pure tensor `s ⊗ₜ f` to `s • map (algebraMap R S) f`. -/
@[simp]
theorem baseChange_tmul (s : S) (f : MvPowerSeries σ R) :
    baseChange σ R S (s ⊗ₜ[R] f) = s • map (algebraMap R S) f := by
  rw [baseChange, Algebra.TensorProduct.lift_tmul, Algebra.smul_def, Algebra.ofId_apply,
    mapAlgHom_apply]
  simp

/-- The coefficients of `baseChange σ R S (s ⊗ₜ f)` are those of `f`, mapped to `S` and multiplied
by `s`. -/
theorem coeff_baseChange_tmul (s : S) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (baseChange σ R S (s ⊗ₜ[R] f)) = s * algebraMap R S (coeff n f) := by
  rw [baseChange_tmul, coeff_smul, coeff_map]

/-- As an `S`-linear map, `baseChange σ R S` is Mathlib's `TensorProduct.piScalarRightHom` at the
index type `σ →₀ ℕ` of the monomials, `s ⊗ₜ f ↦ (f n • s)ₙ`. -/
theorem toLinearMap_baseChange :
    (baseChange σ R S).toLinearMap = TensorProduct.piScalarRightHom R S S (σ →₀ ℕ) :=
  TensorProduct.AlgebraTensorModule.ext fun s f ↦ ext fun n ↦ by
    -- `piScalarRightHom_tmul` is stated on functions `(σ →₀ ℕ) → R`; `MvPowerSeries` is a plain
    -- `def` for that type, so it is applied in term mode, at the coefficient `n`.
    rw [AlgHom.toLinearMap_apply, coeff_baseChange_tmul, mul_comm, ← Algebra.smul_def]
    exact (congrFun (TensorProduct.piScalarRightHom_tmul R S S (σ →₀ ℕ) s f) n).symm

variable (σ) in
/-- Applying an `R`-linear map `g : A →ₗ[R] B` to every coefficient, as an `R`-linear map
`A⟦σ⟧ →ₗ[R] B⟦σ⟧`. It is Mathlib's `LinearMap.compLeft g (σ →₀ ℕ)` with domain and codomain
ascribed as power series: `MvPowerSeries σ A` is a plain `def` for `(σ →₀ ℕ) → A`, so `compLeft`
itself does not apply to a series at the transparency `rw` and `simp` work at. -/
def mapLinearMap {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (g : A →ₗ[R] B) : MvPowerSeries σ A →ₗ[R] MvPowerSeries σ B :=
  LinearMap.compLeft g (σ →₀ ℕ)

/-- The coefficients of `mapLinearMap σ g F` are the images under `g` of those of `F`. -/
@[simp]
theorem coeff_mapLinearMap {A B : Type*} [Semiring A] [Module R A] [Semiring B] [Module R B]
    (g : A →ₗ[R] B) (F : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    coeff n (mapLinearMap σ g F) = g (coeff n F) :=
  (rfl)

section MapLinearMap

variable {A B D : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid D] [Module R D]

/-- The coefficient of `mapLinearMap σ g F` at `n` is the image under `g` of that of `F`. This
form applies to series with coefficients in a module, where `MvPowerSeries.coeff` is not
available. -/
@[simp]
theorem mapLinearMap_apply (g : A →ₗ[R] B) (F : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    mapLinearMap σ g F n = g (F n) :=
  (rfl)

/-- Applying the identity to every coefficient changes nothing. -/
@[simp]
theorem mapLinearMap_id : mapLinearMap σ (LinearMap.id : A →ₗ[R] A) = LinearMap.id :=
  (rfl)

/-- Applying the zero map to every coefficient gives the zero series. -/
@[simp]
theorem mapLinearMap_zero : mapLinearMap σ (0 : A →ₗ[R] B) = 0 :=
  (rfl)

/-- Applying a linear map to every coefficient is additive in the map. -/
@[simp]
theorem mapLinearMap_add (g h : A →ₗ[R] B) :
    mapLinearMap σ (g + h) = mapLinearMap σ g + mapLinearMap σ h :=
  (rfl)

/-- Applying a linear map to every coefficient commutes with scalar multiplication of the map. -/
@[simp]
theorem mapLinearMap_smul {T : Type*} [Semiring T] [Module T B] [SMulCommClass R T B] (c : T)
    (g : A →ₗ[R] B) (F : MvPowerSeries σ A) :
    mapLinearMap σ (c • g) F = c • mapLinearMap σ g F :=
  (rfl)

/-- Applying a composition of linear maps to every coefficient is applying one after the other. -/
theorem mapLinearMap_comp (h : B →ₗ[R] D) (g : A →ₗ[R] B) :
    mapLinearMap σ (h ∘ₗ g) = mapLinearMap σ h ∘ₗ mapLinearMap σ g :=
  (rfl)

end MapLinearMap

/-- Every coefficient of the zero series is zero, stated with function application, as for series
whose coefficients lie in a module. -/
@[simp]
theorem zero_apply {A : Type*} [Zero A] (n : σ →₀ ℕ) : (0 : MvPowerSeries σ A) n = 0 :=
  (rfl)

/-- The coefficients of a sum of series are the sums of the coefficients, stated with function
application, as for series whose coefficients lie in a module. -/
@[simp]
theorem add_apply {A : Type*} [AddMonoid A] (P Q : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    (P + Q) n = P n + Q n :=
  (rfl)

/-- `MvPowerSeries.coeff_map` stated with function application, the coefficient access shared
with series whose coefficients lie in a module, as in `MvPowerSeries.mapLinearMap_apply`. -/
theorem map_apply {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) (P : MvPowerSeries σ A)
    (n : σ →₀ ℕ) : map f P n = f (P n) :=
  coeff_map f n P

/-- Series over `A` are determined by their coefficient extensions along a jointly injective
family of maps. -/
theorem eq_of_forall_map_eq {ι A : Type*} [Semiring A] {B : ι → Type*} [∀ i, Semiring (B i)]
    {f : ∀ i, A →+* B i} (hf : Function.Injective (RingHom.pi f)) {P Q : MvPowerSeries σ A}
    (h : ∀ i, P.map (f i) = Q.map (f i)) : P = Q := by
  ext d
  exact hf (funext fun i ↦ by simpa using congrArg (coeff d) (h i))

/-- If `S` is finite over `R`, then `S⟦σ⟧` is finite over `R⟦σ⟧`. -/
instance instModuleFinite [Module.Finite R S] :
    Module.Finite (MvPowerSeries σ R) (MvPowerSeries σ S) := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite R S›
  refine ⟨⟨s.image C, eq_top_iff.mpr fun F _ ↦ ?_⟩⟩
  have hmem (n : σ →₀ ℕ) : coeff n F ∈ Submodule.span R (s : Set S) := hs.symm ▸ trivial
  simp_rw [Submodule.mem_span_finset] at hmem
  choose c hc using hmem
  let f (a : S) : MvPowerSeries σ R := fun n ↦ c n a
  have hF : F = ∑ a ∈ s, f a • C a := by
    refine MvPowerSeries.ext fun n ↦ ?_
    simp only [map_sum, Algebra.smul_def, algebraMap_apply'', coeff_mul_C, coeff_map,
      ← (hc n).2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coeff_apply]
  rw [hF]
  exact Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem C ha))

section FiniteFree

variable (σ R S) [Module.Free R S] [Module.Finite R S]

/-- **Finite free base change of power series.** When `S` is finite and free over `R`,
`baseChange σ R S : S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧` is bijective. -/
theorem baseChange_bijective : Function.Bijective (baseChange σ R S) := by
  rw [← AlgHom.coe_toLinearMap, toLinearMap_baseChange]
  exact TensorProduct.piScalarRightHom_bijective R S S (σ →₀ ℕ)

/-- **Finite free base-change equivalence for power series.** When `S` is finite and free as an
`R`-module, `S ⊗[R] R⟦σ⟧` is canonically isomorphic as an `S`-algebra to `S⟦σ⟧`. -/
def baseChangeEquiv : S ⊗[R] MvPowerSeries σ R ≃ₐ[S] MvPowerSeries σ S :=
  AlgEquiv.ofBijective (baseChange σ R S) (baseChange_bijective σ R S)

variable {σ R S}

/-- The forward map of `baseChangeEquiv σ R S` is `baseChange σ R S`. -/
@[simp]
theorem coe_baseChangeEquiv : ⇑(baseChangeEquiv σ R S) = baseChange σ R S :=
  (rfl)

/-- `baseChangeEquiv σ R S` sends `s ⊗ₜ f` to `s • map (algebraMap R S) f`. -/
theorem baseChangeEquiv_tmul (s : S) (f : MvPowerSeries σ R) :
    baseChangeEquiv σ R S (s ⊗ₜ[R] f) = s • map (algebraMap R S) f := by
  simp

/-- `(baseChangeEquiv σ R S).symm` sends a series with coefficients mapped from `R` to `1 ⊗ₜ` that
series. -/
@[simp]
theorem baseChangeEquiv_symm_map (f : MvPowerSeries σ R) :
    (baseChangeEquiv σ R S).symm (map (algebraMap R S) f) = 1 ⊗ₜ[R] f := by
  rw [AlgEquiv.symm_apply_eq, baseChangeEquiv_tmul, one_smul]

/-- `(baseChangeEquiv σ R S).symm` sends the variable `X i` to `1 ⊗ₜ X i`. -/
@[simp]
theorem baseChangeEquiv_symm_X (i : σ) :
    (baseChangeEquiv σ R S).symm (X i) = 1 ⊗ₜ[R] X i := by
  rw [← map_X (algebraMap R S) i, baseChangeEquiv_symm_map]

/-- **The inverse of the finite free base change.** Along a finite `R`-basis `b` of `S`,
`(baseChangeEquiv σ R S).symm` sends a series `F` over `S` to `∑ i, b i ⊗ₜ Fᵢ`, where `Fᵢ` is the
series of `i`-th coordinates of the coefficients of `F` (`MvPowerSeries.mapLinearMap`). -/
theorem baseChangeEquiv_symm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (F : MvPowerSeries σ S) :
    (baseChangeEquiv σ R S).symm F =
      ∑ i, b i ⊗ₜ[R] mapLinearMap σ (b.coord i) F := by
  rw [AlgEquiv.symm_apply_eq, coe_baseChangeEquiv, ← AlgHom.coe_toLinearMap,
    toLinearMap_baseChange]
  exact (TensorProduct.piScalarRightHom_sum_tmul_compLeft_coord b F).symm

variable (σ R S) in
/-- **Finite free base-change equivalence over `R⟦σ⟧`.** When `S` is finite and free as an
`R`-module, `R⟦σ⟧ ⊗[R] S` is canonically isomorphic as an `R⟦σ⟧`-algebra to `S⟦σ⟧`, sending
`f ⊗ₜ s` to `s • map (algebraMap R S) f`. -/
def baseChangeRightEquiv : MvPowerSeries σ R ⊗[R] S ≃ₐ[MvPowerSeries σ R] MvPowerSeries σ S :=
  AlgEquiv.ofCommutes
    ((Algebra.TensorProduct.comm R (MvPowerSeries σ R) S).toRingEquiv.trans
      (baseChangeEquiv σ R S).toRingEquiv)
    fun f ↦ by
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, algebraMap_apply'']

/-- `baseChangeRightEquiv σ R S` sends `f ⊗ₜ s` to `s • map (algebraMap R S) f`. -/
@[simp]
theorem baseChangeRightEquiv_tmul (f : MvPowerSeries σ R) (s : S) :
    baseChangeRightEquiv σ R S (f ⊗ₜ[R] s) = s • map (algebraMap R S) f := by
  simp [baseChangeRightEquiv]

/-- `baseChangeRightEquiv σ R S` sends `1 ⊗ₜ s` to `C s`. -/
theorem baseChangeRightEquiv_one_tmul (s : S) :
    baseChangeRightEquiv σ R S (1 ⊗ₜ[R] s) = C s := by
  simp [baseChangeRightEquiv_tmul, Algebra.smul_def, algebraMap_apply]

/-- `(baseChangeRightEquiv σ R S).symm` sends `C s` to `1 ⊗ₜ s`. -/
@[simp]
theorem baseChangeRightEquiv_symm_C (s : S) :
    (baseChangeRightEquiv σ R S).symm (C s) = 1 ⊗ₜ[R] s := by
  rw [AlgEquiv.symm_apply_eq, baseChangeRightEquiv_one_tmul]

/-- `(baseChangeRightEquiv σ R S).symm` sends a series with coefficients mapped from `R` to
that series `⊗ₜ 1`. -/
@[simp]
theorem baseChangeRightEquiv_symm_map (f : MvPowerSeries σ R) :
    (baseChangeRightEquiv σ R S).symm (map (algebraMap R S) f) = f ⊗ₜ[R] 1 := by
  rw [AlgEquiv.symm_apply_eq, baseChangeRightEquiv_tmul, one_smul]

/-- `(baseChangeRightEquiv σ R S).symm` sends the variable `X i` to `X i ⊗ₜ 1`. -/
@[simp]
theorem baseChangeRightEquiv_symm_X (i : σ) :
    (baseChangeRightEquiv σ R S).symm (X i) = X i ⊗ₜ[R] 1 := by
  rw [← map_X (algebraMap R S) i, baseChangeRightEquiv_symm_map]

/-- **The inverse of the finite free base change over `R⟦σ⟧`.** Along a finite `R`-basis `b` of
`S`, `(baseChangeRightEquiv σ R S).symm` sends a series `F` over `S` to `∑ i, Fᵢ ⊗ₜ b i`, where
`Fᵢ` is the series of `i`-th coordinates of the coefficients of `F`
(`MvPowerSeries.mapLinearMap`). -/
theorem baseChangeRightEquiv_symm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (F : MvPowerSeries σ S) :
    (baseChangeRightEquiv σ R S).symm F =
      ∑ i, mapLinearMap σ (b.coord i) F ⊗ₜ[R] b i := by
  rw [AlgEquiv.symm_apply_eq, map_sum]
  simp_rw [baseChangeRightEquiv_tmul, ← baseChangeEquiv_tmul, ← map_sum,
    ← baseChangeEquiv_symm_apply b F, AlgEquiv.apply_symm_apply]

/-- If `S` is finite and free over `R`, then `S⟦σ⟧` is free over `R⟦σ⟧`. -/
instance instModuleFree : Module.Free (MvPowerSeries σ R) (MvPowerSeries σ S) :=
  .of_equiv (baseChangeRightEquiv σ R S).toLinearEquiv

/-- The rank of `S⟦σ⟧` over `R⟦σ⟧` equals the rank of `S` over `R`. -/
@[simp]
theorem finrank_eq [StrongRankCondition R] [StrongRankCondition (MvPowerSeries σ R)] :
    Module.finrank (MvPowerSeries σ R) (MvPowerSeries σ S) = Module.finrank R S := by
  rw [← (baseChangeRightEquiv σ R S).toLinearEquiv.finrank_eq, Module.finrank_baseChange]

end FiniteFree

/-- **Power series with values in a finitely presented module.** For an `R`-algebra `S` and a
finitely presented `R`-module `V`, an element of `S⟦σ⟧ ⊗[R] V` is the same as the family of its
coefficients in `S ⊗[R] V`, which are arbitrary. -/
theorem rTensor_coeff_bijective (σ R S V : Type*) [CommRing R] [Ring S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module.FinitePresentation R V] :
    Function.Bijective fun (v : MvPowerSeries σ S ⊗[R] V) (n : σ →₀ ℕ) ↦
      ((coeff n).restrictScalars R).rTensor V v := by
  have h : Function.Bijective fun (v : ((σ →₀ ℕ) → S) ⊗[R] V) (n : σ →₀ ℕ) ↦
      (LinearMap.proj (φ := fun _ ↦ S) n : _ →ₗ[R] S).rTensor V v := by
    convert ((LinearEquiv.piCongrRight fun _ : σ →₀ ℕ ↦ TensorProduct.comm R V S).bijective.comp
      (TensorProduct.piRightHom_bijective_of_finitePresentation (M := fun _ : σ →₀ ℕ ↦ S) R)).comp
        (TensorProduct.comm R ((σ →₀ ℕ) → S) V).bijective using 1
    ext v n
    simp [TensorProduct.piRightHom_apply_eq_lTensor_proj, LinearMap.lTensor_comm]
  -- `MvPowerSeries σ S` is by definition `(σ →₀ ℕ) → S`, and the coefficients are the projections.
  exact h

end MvPowerSeries

namespace MvPowerSeries

section Quotient

variable (σ : Type*) (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  [Module.Free R S] [Module.Finite R S]

/-- **Finite free base change of a quotient of power series.** When `S` is finite and free as an
`R`-module, the scalar extension `S ⊗[R] (R⟦σ⟧ ⧸ I)` of a quotient of the power series ring is
the quotient of `S⟦σ⟧` by the ideal generated by the image of `I` under extension of the
coefficients. -/
def baseChangeQuotientEquiv (I : Ideal (MvPowerSeries σ R)) :
    S ⊗[R] (MvPowerSeries σ R ⧸ I) ≃ₐ[S]
      MvPowerSeries σ S ⧸ I.map (map (algebraMap R S) : MvPowerSeries σ R →+* MvPowerSeries σ S) :=
  (Algebra.TensorProduct.tensorQuotientEquiv S (MvPowerSeries σ R) S I).trans <|
    Ideal.quotientEquivAlg _ _ (baseChangeEquiv σ R S) <| by
      rw [Ideal.map_map]
      congr 1
      ext f : 1
      simp

variable {σ R S}

/-- `baseChangeQuotientEquiv σ R S I` sends `s ⊗ₜ [f]` to `[s • map (algebraMap R S) f]`. -/
@[simp]
theorem baseChangeQuotientEquiv_tmul (I : Ideal (MvPowerSeries σ R)) (s : S)
    (f : MvPowerSeries σ R) :
    baseChangeQuotientEquiv σ R S I (s ⊗ₜ[R] Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk _ (s • map (algebraMap R S) f) := by
  simp [baseChangeQuotientEquiv, baseChangeEquiv_tmul]

/-- `(baseChangeQuotientEquiv σ R S I).symm` sends the class of `map (algebraMap R S) f` to
`1 ⊗ₜ [f]`. -/
@[simp]
theorem baseChangeQuotientEquiv_symm_mk_map (I : Ideal (MvPowerSeries σ R))
    (f : MvPowerSeries σ R) :
    (baseChangeQuotientEquiv σ R S I).symm (Ideal.Quotient.mk _ (map (algebraMap R S) f)) =
      1 ⊗ₜ[R] Ideal.Quotient.mk I f := by
  rw [AlgEquiv.symm_apply_eq, baseChangeQuotientEquiv_tmul, one_smul]

end Quotient

end MvPowerSeries

namespace PowerSeries

open scoped TensorProduct

variable {R : Type*} [CommSemiring R] {S : Type*} [CommSemiring S] [Algebra R S]

/-- If `S` is finite over `R`, then `S⟦X⟧` is finite over `R⟦X⟧`. -/
instance instModuleFinite [Module.Finite R S] : Module.Finite R⟦X⟧ S⟦X⟧ :=
  MvPowerSeries.instModuleFinite (σ := Unit)

/-- The coefficients of `mapLinearMap Unit g F` are the images under `g` of those of the power
series `F` in one variable. -/
@[simp]
theorem coeff_mapLinearMap {A B : Type*} [Semiring A] [Module R A] [Semiring B] [Module R B]
    (g : A →ₗ[R] B) (F : A⟦X⟧) (n : ℕ) :
    coeff n (MvPowerSeries.mapLinearMap Unit g F) = g (coeff n F) := by
  have h : Finsupp.single () n () = n := Finsupp.single_eq_same
  rw [coeff_def h, coeff_def h, MvPowerSeries.coeff_mapLinearMap]

section FiniteFree

variable (R S) [Module.Free R S] [Module.Finite R S]

/-- **Finite free base-change equivalence over `R⟦X⟧`.** When `S` is finite and free as an
`R`-module, `R⟦X⟧ ⊗[R] S` is canonically isomorphic as an `R⟦X⟧`-algebra to `S⟦X⟧`. -/
def baseChangeRightEquiv : R⟦X⟧ ⊗[R] S ≃ₐ[R⟦X⟧] S⟦X⟧ :=
  MvPowerSeries.baseChangeRightEquiv Unit R S

variable {R S}

/-- `baseChangeRightEquiv R S` sends `f ⊗ₜ s` to `s • map (algebraMap R S) f`. -/
@[simp]
theorem baseChangeRightEquiv_tmul (f : R⟦X⟧) (s : S) :
    baseChangeRightEquiv R S (f ⊗ₜ[R] s) = s • map (algebraMap R S) f :=
  MvPowerSeries.baseChangeRightEquiv_tmul f s

/-- `baseChangeRightEquiv R S` sends `1 ⊗ₜ s` to `C s`. -/
theorem baseChangeRightEquiv_one_tmul (s : S) :
    baseChangeRightEquiv R S (1 ⊗ₜ[R] s) = C s :=
  MvPowerSeries.baseChangeRightEquiv_one_tmul s

/-- `(baseChangeRightEquiv R S).symm` sends `C s` to `1 ⊗ₜ s`. -/
@[simp]
theorem baseChangeRightEquiv_symm_C (s : S) :
    (baseChangeRightEquiv R S).symm (C s) = 1 ⊗ₜ[R] s :=
  MvPowerSeries.baseChangeRightEquiv_symm_C s

/-- `(baseChangeRightEquiv R S).symm` sends a series with coefficients mapped from `R` to
that series `⊗ₜ 1`. -/
@[simp]
theorem baseChangeRightEquiv_symm_map (f : R⟦X⟧) :
    (baseChangeRightEquiv R S).symm (map (algebraMap R S) f) = f ⊗ₜ[R] 1 :=
  MvPowerSeries.baseChangeRightEquiv_symm_map f

/-- `(baseChangeRightEquiv R S).symm` sends the variable `X` to `X ⊗ₜ 1`. -/
@[simp]
theorem baseChangeRightEquiv_symm_X :
    (baseChangeRightEquiv R S).symm X = X ⊗ₜ[R] 1 := by
  rw [← map_X (algebraMap R S), baseChangeRightEquiv_symm_map]

/-- **The inverse of the finite free base change over `R⟦X⟧`.** Along a finite `R`-basis `b` of
`S`, `(baseChangeRightEquiv R S).symm` sends a power series `F` over `S` to
`∑ i, (mk fun n ↦ b.coord i (coeff n F)) ⊗ₜ b i`. -/
theorem baseChangeRightEquiv_symm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (F : S⟦X⟧) :
    (baseChangeRightEquiv R S).symm F =
      ∑ i, mk (fun n ↦ b.coord i (coeff n F)) ⊗ₜ[R] b i := by
  rw [AlgEquiv.symm_apply_eq, map_sum]
  ext n
  simp only [baseChangeRightEquiv_tmul, map_sum, coeff_smul, coeff_map, coeff_mk, smul_eq_mul]
  simpa only [Algebra.smul_def, mul_comm, Module.Basis.coord_apply] using
    (b.sum_repr (coeff n F)).symm

/-- If `S` is finite and free over `R`, then `S⟦X⟧` is free over `R⟦X⟧`. -/
instance instModuleFree : Module.Free R⟦X⟧ S⟦X⟧ :=
  MvPowerSeries.instModuleFree (σ := Unit)

/-- The rank of `S⟦X⟧` over `R⟦X⟧` equals the rank of `S` over `R`. -/
@[simp]
theorem finrank_eq [StrongRankCondition R] [StrongRankCondition R⟦X⟧] :
    Module.finrank R⟦X⟧ S⟦X⟧ = Module.finrank R S :=
  MvPowerSeries.finrank_eq (σ := Unit)

end FiniteFree

section Module

section Semiring

variable {R S V : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid V] [Module R V]

/-- Multiplication by `X ^ k` shifts the coefficients of an element of `S⟦X⟧ ⊗[R] V`. -/
theorem rTensor_coeff_X_pow_smul (n k : ℕ) (v : S⟦X⟧ ⊗[R] V) :
    ((coeff n).restrictScalars R).rTensor V ((X ^ k : S⟦X⟧) • v) =
      if k ≤ n then ((coeff (n - k)).restrictScalars R).rTensor V v else 0 := by
  induction v using TensorProduct.inductionOn with
  | tmul f v => simp [TensorProduct.smul_tmul', coeff_X_pow_mul', TensorProduct.ite_tmul]
  | add v w hv hw => simp only [smul_add, map_add, hv, hw, ite_add_ite, add_zero]

/-- An element of `S⟦X⟧ ⊗[R] V` is a multiple of `X ^ n` if and only if its coefficients below `n`
vanish. This is `PowerSeries.X_pow_dvd_iff` with values in a module, and it holds for every `V`. -/
theorem exists_X_pow_smul_eq_iff {n : ℕ} {v : S⟦X⟧ ⊗[R] V} :
    (∃ w, (X ^ n : S⟦X⟧) • w = v) ↔ ∀ k < n, ((coeff k).restrictScalars R).rTensor V v = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨w, rfl⟩ k hk
    rw [rTensor_coeff_X_pow_smul, ite_eq_right (not_le.2 hk)]
  -- Split off the terms of degree below `n`, as in `PowerSeries.eq_X_pow_mul_shift_add_trunc`.
  have hsplit (v : S⟦X⟧ ⊗[R] V) : ∃ w, v = (X ^ n : S⟦X⟧) • w + ∑ k ∈ Finset.range n,
      ((monomial k).restrictScalars R).rTensor V (((coeff k).restrictScalars R).rTensor V v) := by
    induction v using TensorProduct.inductionOn with
    | tmul f v =>
      refine ⟨mk (fun i ↦ coeff (i + n) f) ⊗ₜ v, ?_⟩
      simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
        LinearMap.restrictScalars_apply, ← TensorProduct.sum_tmul, ← TensorProduct.add_tmul]
      congr 1
      ext j
      by_cases hj : j < n
      · simp [coeff_X_pow_mul', coeff_monomial, hj, not_le.2 hj]
      · simp [coeff_X_pow_mul', coeff_monomial, hj, not_lt.1 hj]
    | add v v' hv hv' =>
      obtain ⟨w, hw⟩ := hv
      obtain ⟨w', hw'⟩ := hv'
      refine ⟨w + w', ?_⟩
      nth_rw 1 [hw, hw']
      simp only [map_add, smul_add, Finset.sum_add_distrib]
      abel
  obtain ⟨w, hw⟩ := hsplit v
  rw [Finset.sum_eq_zero fun k hk ↦ by rw [h k (Finset.mem_range.1 hk), map_zero], add_zero] at hw
  exact ⟨w, hw.symm⟩

end Semiring

/-- The coefficients of the derivative of an element of `S⟦X⟧ ⊗[R] V`. This is
`PowerSeries.coeff_derivative` with values in a module. -/
theorem rTensor_coeff_derivative {R S V : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid V] [Module R V] (n : ℕ) (v : S⟦X⟧ ⊗[R] V) :
    ((coeff n).restrictScalars R).rTensor V
      ((derivative.restrictScalars R).toLinearMap.rTensor V v) =
        ((n + 1 : ℕ) : S) • ((coeff (n + 1)).restrictScalars R).rTensor V v := by
  induction v using TensorProduct.inductionOn with
  | tmul f v => simp [TensorProduct.smul_tmul', coeff_derivative, mul_comm]
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]

/-- **Power series with values in a finitely presented module.** For an `R`-algebra `S` and a
finitely presented `R`-module `V`, an element of `S⟦X⟧ ⊗[R] V` is the same as the sequence of its
coefficients in `S ⊗[R] V`, which are arbitrary. -/
theorem rTensor_coeff_bijective (R S V : Type*) [CommRing R] [Ring S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module.FinitePresentation R V] :
    Function.Bijective fun (v : S⟦X⟧ ⊗[R] V) (n : ℕ) ↦
      ((coeff n).restrictScalars R).rTensor V v :=
  -- `PowerSeries.coeff n` is by definition `MvPowerSeries.coeff (Finsupp.single () n)`.
  ((Finsupp.uniqueEquiv ()).symm.arrowCongr (.refl _)).symm.bijective.comp
    (MvPowerSeries.rTensor_coeff_bijective Unit R S V)

end Module

section Apply

/-- The coefficient of `X ^ n` in a one-variable series is its value at the exponent `n`, the
coefficient access shared with series whose coefficients lie in a module. -/
theorem coeff_eq_apply_single {A : Type*} [Semiring A] (P : PowerSeries A) (n : ℕ) :
    coeff n P = P (Finsupp.single () n) :=
  (rfl)

/-- `PowerSeries.coeff_map` stated with function application at an exponent, as for series whose
coefficients lie in a module. -/
theorem map_apply {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B) (P : PowerSeries A)
    (n : Unit →₀ ℕ) : map f P n = f (P n) :=
  MvPowerSeries.coeff_map f n P

/-- One-variable series over `A` are determined by their coefficient extensions along a jointly
injective family of maps. -/
theorem eq_of_forall_map_eq {ι A : Type*} [Semiring A] {B : ι → Type*} [∀ i, Semiring (B i)]
    {f : ∀ i, A →+* B i} (hf : Function.Injective (RingHom.pi f)) {P Q : PowerSeries A}
    (h : ∀ i, P.map (f i) = Q.map (f i)) : P = Q :=
  MvPowerSeries.eq_of_forall_map_eq hf h

/-- The value of `PowerSeries.mk f` at the exponent `n` is `f n`, for coefficients in any type. -/
theorem mk_apply_single {A : Type*} (f : ℕ → A) (n : ℕ) : mk f (Finsupp.single () n) = f n :=
  congrArg f Finsupp.single_eq_same

end Apply

end PowerSeries
