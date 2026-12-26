/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.ReesModule
public import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.Algebra.DirectSum.Internal

/-!
# The Rees module as a graded module over the Rees algebra

Let `I` be an ideal of a commutative ring `R` and `F` an `I`-filtration of an `R`-module `M`. Its
Rees module `⨁ₙ F.N n tⁿ` is Mathlib's `F.submodule`, the `R[It]`-submodule of the polynomial
module `M[t]` of the polynomials whose degree-`n` coefficient lies in `F.N n`. For the `I`-adic
filtration `Iⁿ M` (`I.stableFiltration ⊤`) this is the Rees module `⊕ₙ IⁿM tⁿ` of `M`, whose
sheaf on `Proj R[It]` is the blowing-up of `M` along `I`. Note that it is not `M ⊗_R R[It]`:
the natural map `M ⊗_R R[It] → M[t]` has image the Rees module but need not be injective. For
`R = ℤ`, `I = (2)` and `M = ℤ/2`, the degree-one part `ℤ/2 ⊗ 2ℤ` of the tensor product is nonzero,
whereas the degree-one part `2M` of the Rees module is zero.

This file makes the Rees module a graded module over the Rees algebra with its grading
`reesAlgebra.grade I`, and makes it functorial. The degree-`n` piece `F.submoduleGrade n` consists
of the monomials `m tⁿ` with `m ∈ F.N n`, and is identified with `F.N n`; the Rees module is the
direct sum of these pieces, and a scalar of degree `i` sends degree `j` to degree `i + j`. A linear
map `f : M → N` sending each `F.N n` into `G.N n` induces an `R[It]`-linear map of Rees modules,
applying `f` coefficientwise; for adic filtrations every map that sends `N₁` into `N₂` qualifies
(`Ideal.stableFiltration_N_le_comap`).

## Main definitions

* `Ideal.Filtration.submoduleGrade F n`: the degree-`n` piece of the Rees module.
* `Ideal.Filtration.submoduleGradeEquiv F n`: the degree-`n` piece is isomorphic to `F.N n`.
* `Ideal.Filtration.directSumEquiv F`: the Rees module is isomorphic to `⨁ₙ F.N n`.
* `Ideal.Filtration.submoduleMap F G f hf`: the `R[It]`-linear map of Rees modules induced by `f`.

## Main results

* `Ideal.Filtration.isInternal_submoduleGrade`: the Rees module is the internal direct sum of its
  graded pieces; the resulting `DirectSum.Decomposition` instance has components
  `Ideal.Filtration.coe_decompose_submoduleGrade`.
* The instance `SetLike.GradedSMul (reesAlgebra.grade I) F.submoduleGrade`: the Rees module is a
  graded module over the Rees algebra.
* `Ideal.Filtration.submoduleMap_id`, `Ideal.Filtration.submoduleMap_comp` and
  `Ideal.Filtration.submoduleMap_mem_submoduleGrade`: functoriality, compatibly with the grading.

## References

* K. Česnavičius, *Macaulayfication of Noetherian schemes*, Duke Math. J. 170 (2021), §3.13.
-/

public section

open Polynomial PolynomialModule DirectSum

namespace Ideal.Filtration

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

section Grading

variable (F : I.Filtration M)

/-- The degree-`n` piece of the Rees module of `F`: the Rees polynomials whose coefficients
vanish outside degree `n`. It is identified with `F.N n` by `submoduleGradeEquiv`. -/
noncomputable def submoduleGrade (n : ℕ) : Submodule R F.submodule where
  carrier := {x | ∀ k ≠ n, (x : PolynomialModule R M).coeff k = 0}
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' k _ := by simp
  smul_mem' r x hx k hk := by simp [coeff_smul, hx k hk]

variable {F}

/-- An element of the Rees module has degree `n` when its coefficients outside degree `n`
vanish. -/
theorem mem_submoduleGrade_iff {n : ℕ} {x : F.submodule} :
    x ∈ F.submoduleGrade n ↔ ∀ k ≠ n, (x : PolynomialModule R M).coeff k = 0 :=
  Iff.rfl

/-- An element of the Rees module has degree `n` exactly when it is the monomial formed by its
coefficient of degree `n`. -/
theorem mem_submoduleGrade_iff_submoduleSingle {n : ℕ} {x : F.submodule} :
    x ∈ F.submoduleGrade n ↔ F.submoduleSingle n (F.submoduleCoeff n x) = x := by
  refine ⟨fun hx ↦ submodule_ext fun k ↦ ?_, fun hx k hk ↦ ?_⟩
  · obtain rfl | hk := eq_or_ne n k
    · rw [submoduleCoeff_submoduleSingle_self]
    · rw [submoduleCoeff_submoduleSingle_of_ne _ hk]
      exact Subtype.ext (by rw [coe_submoduleCoeff, hx k hk.symm, ZeroMemClass.coe_zero])
  · rw [← hx, coe_submoduleSingle, coeff_single, Finsupp.single_eq_of_ne hk]

/-- The monomial `m tⁿ` has degree `n`. -/
theorem submoduleSingle_mem_submoduleGrade (n : ℕ) (m : F.N n) :
    F.submoduleSingle n m ∈ F.submoduleGrade n :=
  fun k hk ↦ by rw [coe_submoduleSingle, coeff_single, Finsupp.single_eq_of_ne hk]

variable (F)

/-- The degree-`n` piece of the Rees module consists of the monomials `m tⁿ` with
`m ∈ F.N n`. -/
theorem range_submoduleSingle (n : ℕ) :
    LinearMap.range (F.submoduleSingle n) = F.submoduleGrade n := by
  refine le_antisymm ?_ fun x hx ↦ ⟨_, mem_submoduleGrade_iff_submoduleSingle.mp hx⟩
  rintro _ ⟨m, rfl⟩
  exact submoduleSingle_mem_submoduleGrade n m

/-- The monomial map `m ↦ m tⁿ` is injective. -/
theorem submoduleSingle_injective (n : ℕ) : Function.Injective (F.submoduleSingle n) :=
  fun m m' h ↦ by simpa using congrArg (F.submoduleCoeff n) h

/-- The degree-`n` piece of the Rees module of `F` is `F.N n`, through the monomial map
`m ↦ m tⁿ`. -/
noncomputable def submoduleGradeEquiv (n : ℕ) : F.N n ≃ₗ[R] F.submoduleGrade n :=
  (LinearEquiv.ofInjective _ (F.submoduleSingle_injective n)).trans
    (LinearEquiv.ofEq _ _ (F.range_submoduleSingle n))

/-- The identification of `F.N n` with the degree-`n` piece is the monomial map. -/
@[simp]
theorem coe_submoduleGradeEquiv (n : ℕ) (m : F.N n) :
    (F.submoduleGradeEquiv n m : F.submodule) = F.submoduleSingle n m := by
  rw [submoduleGradeEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

/-- The inverse identification of the degree-`n` piece with `F.N n` takes the coefficient of
degree `n`. -/
@[simp]
theorem submoduleGradeEquiv_symm_apply (n : ℕ) (x : F.submoduleGrade n) :
    (F.submoduleGradeEquiv n).symm x = F.submoduleCoeff n x := by
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (mem_submoduleGrade_iff_submoduleSingle.mp x.property).symm

/-- The degree-`n` coefficient of `∑ₖ mₖ tᵏ` is `mₙ`. -/
private theorem submoduleCoeff_comp_toModule (n : ℕ) :
    F.submoduleCoeff n ∘ₗ toModule R ℕ F.submodule F.submoduleSingle =
      component R ℕ (fun n ↦ F.N n) n := by
  refine linearMap_ext R fun k ↦ LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.comp_apply, toModule_lof, component.of]
  obtain rfl | hk := eq_or_ne k n
  · simp
  · simp [hk]

/-- A Rees polynomial is uniquely the sum `∑ mₙ tⁿ` of a family `(mₙ)` with `mₙ ∈ F.N n`. -/
private theorem bijective_toModule_submoduleSingle :
    Function.Bijective (toModule R ℕ F.submodule F.submoduleSingle) := by
  refine ⟨fun y y' h ↦ ext_component R fun n ↦ ?_, fun x ↦ ?_⟩
  · rw [← submoduleCoeff_comp_toModule, LinearMap.comp_apply, LinearMap.comp_apply, h]
  · refine ⟨∑ n ∈ (x : PolynomialModule R M).coeff.support,
      lof R ℕ (fun n ↦ F.N n) n (F.submoduleCoeff n x), ?_⟩
    simp_rw [map_sum, toModule_lof]
    exact sum_single_coeff x

/-- The Rees module of `F` is the direct sum of the steps of `F`: a family `(mₙ)` with
`mₙ ∈ F.N n` corresponds to the Rees polynomial `∑ mₙ tⁿ`. -/
noncomputable def directSumEquiv : (⨁ n, F.N n) ≃ₗ[R] F.submodule :=
  LinearEquiv.ofBijective _ F.bijective_toModule_submoduleSingle

/-- The identification of `⨁ₙ F.N n` with the Rees module sends the summand `m ∈ F.N n` to the
monomial `m tⁿ`. -/
@[simp]
theorem directSumEquiv_lof (n : ℕ) (m : F.N n) :
    F.directSumEquiv (lof R ℕ (fun n ↦ F.N n) n m) = F.submoduleSingle n m := by
  rw [directSumEquiv, LinearEquiv.ofBijective_apply, toModule_lof]

/-- The degree-`n` coefficient of the Rees polynomial `∑ₖ yₖ tᵏ` is `yₙ`. -/
@[simp]
theorem submoduleCoeff_directSumEquiv (n : ℕ) (y : ⨁ n, F.N n) :
    F.submoduleCoeff n (F.directSumEquiv y) = y n := by
  rw [directSumEquiv, LinearEquiv.ofBijective_apply, ← LinearMap.comp_apply,
    submoduleCoeff_comp_toModule, ← apply_eq_component]

/-- The inverse identification of the Rees module with `⨁ₙ F.N n` takes the coefficients. -/
@[simp]
theorem directSumEquiv_symm_apply (x : F.submodule) (n : ℕ) :
    F.directSumEquiv.symm x n = F.submoduleCoeff n x := by
  rw [← submoduleCoeff_directSumEquiv, LinearEquiv.apply_symm_apply]

/-- The Rees module of `F` is the internal direct sum of its graded pieces. -/
theorem isInternal_submoduleGrade : DirectSum.IsInternal F.submoduleGrade :=
  TauCeti.DirectSum.isInternal_of_lof F.submoduleGradeEquiv F.directSumEquiv fun n m ↦ by
    rw [directSumEquiv_lof, coe_submoduleGradeEquiv]

/-- The grading of the Rees module of `F` by the power of `t`. -/
noncomputable instance : DirectSum.Decomposition F.submoduleGrade :=
  (F.isInternal_submoduleGrade).chooseDecomposition

/-- The degree-`n` component of an element of the Rees module is the monomial formed by its
coefficient of degree `n`. -/
@[simp]
theorem coe_decompose_submoduleGrade (x : F.submodule) (n : ℕ) :
    (decompose F.submoduleGrade x n : F.submodule) =
      F.submoduleSingle n (F.submoduleCoeff n x) := by
  conv_lhs => rw [← sum_single_coeff x]
  rw [coe_decompose_sum]
  refine (Finset.sum_eq_single n (fun k _ hk ↦ ?_) fun hn ↦ ?_).trans
    (decompose_of_mem_same _ (submoduleSingle_mem_submoduleGrade n _))
  · exact decompose_of_mem_ne _ (submoduleSingle_mem_submoduleGrade k _) hk
  · have h0 : F.submoduleCoeff n x = 0 := Subtype.ext <| by
      rw [coe_submoduleCoeff, Finsupp.notMem_support_iff.mp hn, ZeroMemClass.coe_zero]
    rw [h0, map_zero, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- The Rees module of `F` is a graded module over the Rees algebra with its grading by the
power of `t`: a scalar of degree `i` sends degree `j` to degree `i + j`. -/
instance : SetLike.GradedSMul (reesAlgebra.grade I) F.submoduleGrade where
  smul_mem {i j} a x ha hx := by
    obtain ⟨r, hr, hra⟩ := reesAlgebra.mem_grade_iff.mp ha
    obtain rfl : reesAlgebra.monomialLinear I i ⟨r, hr⟩ = a :=
      Subtype.ext ((reesAlgebra.coe_monomialLinear i _).trans hra)
    rw [← mem_submoduleGrade_iff_submoduleSingle.mp hx, monomialLinear_smul_submoduleSingle]
    exact submoduleSingle_mem_submoduleGrade (i + j) _

end Grading

section Map

variable {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable {F : I.Filtration M} {G : I.Filtration N} {H : I.Filtration P}

variable (F G) in
/-- **Functoriality of the Rees module.** An `R`-linear map `f : M → N` sending each step
`F.N n` into `G.N n` induces the `R[It]`-linear map between the Rees modules applying `f` to
every coefficient. -/
noncomputable def submoduleMap (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f) :
    F.submodule →ₗ[reesAlgebra I] G.submodule :=
  ((PolynomialModule.mapLinear f).restrictScalars (reesAlgebra I)).restrict fun x hx ↦
    (G.mem_submodule _).mpr fun n ↦ by simpa using hf n ((F.mem_submodule _).mp hx n)

/-- The induced map of Rees modules applies `f` to every coefficient. -/
@[simp]
theorem coe_submoduleMap (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f) (x : F.submodule) :
    (F.submoduleMap G f hf x : PolynomialModule R N) = PolynomialModule.map R f x := by
  rw [submoduleMap, LinearMap.coe_restrict_apply, LinearMap.restrictScalars_apply,
    PolynomialModule.mapLinear_apply]

/-- The degree-`n` coefficient of the image of `x` is the image of the degree-`n` coefficient
of `x`. -/
@[simp]
theorem submoduleCoeff_submoduleMap (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f)
    (n : ℕ) (x : F.submodule) :
    G.submoduleCoeff n (F.submoduleMap G f hf x) =
      ⟨f (F.submoduleCoeff n x), hf n (F.submoduleCoeff n x).property⟩ :=
  Subtype.ext (by simp)

/-- The induced map of Rees modules sends the monomial `m tⁿ` to `f m tⁿ`. -/
@[simp]
theorem submoduleMap_submoduleSingle (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f)
    (n : ℕ) (m : F.N n) :
    F.submoduleMap G f hf (F.submoduleSingle n m) =
      G.submoduleSingle n ⟨f m, hf n m.property⟩ :=
  Subtype.ext (by simp [map_single])

variable (F) in
/-- The identity induces the identity of the Rees module. -/
@[simp]
theorem submoduleMap_id : F.submoduleMap F LinearMap.id (fun _ _ ↦ id) = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [coe_submoduleMap, ← PolynomialModule.mapLinear_apply, PolynomialModule.mapLinear_id,
      LinearMap.id_apply, LinearMap.id_apply]

/-- The map of Rees modules induced by a composite is the composite of the induced maps. -/
theorem submoduleMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) (hg : ∀ n, G.N n ≤ (H.N n).comap g)
    (hf : ∀ n, F.N n ≤ (G.N n).comap f) :
    F.submoduleMap H (g ∘ₗ f) (fun n _ hm ↦ hg n (hf n hm)) =
      G.submoduleMap H g hg ∘ₗ F.submoduleMap G f hf :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, coe_submoduleMap, ← PolynomialModule.mapLinear_apply,
      PolynomialModule.mapLinear_comp]

/-- The map between Rees modules preserves the grading. -/
theorem submoduleMap_mem_submoduleGrade (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f)
    {n : ℕ} {x : F.submodule} (hx : x ∈ F.submoduleGrade n) :
    F.submoduleMap G f hf x ∈ G.submoduleGrade n := fun k hk ↦ by
  rw [coe_submoduleMap, PolynomialModule.coeff_map, Finsupp.mapRange_apply, hx k hk, map_zero]

end Map

end Ideal.Filtration
