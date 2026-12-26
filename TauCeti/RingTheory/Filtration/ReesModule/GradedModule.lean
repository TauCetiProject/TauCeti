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
sheaf on `Proj R[It]` is the blowing-up of `M` along `I`. Note that it is not `M ⊗_R R[It]`,
which can have `t`-torsion: for `R = ℤ`, `I = (2)` and `M = ℤ/2`, the monomial `1·t` is not in
the Rees module, since `2M = 0`.

This file makes the Rees module a graded module over the Rees algebra with its grading
`reesAlgebra.grade I`, and makes it functorial. The degree-`n` piece `F.submoduleGrade n` consists
of the monomials `m tⁿ` with `m ∈ F.N n`, and is identified with `F.N n`; the Rees module is the
direct sum of these pieces, and a scalar of degree `i` sends degree `j` to degree `i + j`. A linear
map `f : M → N` sending each `F.N n` into `G.N n` induces an `R[It]`-linear map of Rees modules,
applying `f` coefficientwise; for adic filtrations every map that sends `N₁` into `N₂` qualifies.
Finally the Rees modules of the adic filtrations for the unit and the zero ideal are computed.

## Main definitions

* `Ideal.Filtration.submoduleCoeff F n` and `Ideal.Filtration.submoduleSingle F n`: the degree-`n`
  coefficient `R_F(M) → F.N n` and the monomial map `F.N n → R_F(M)`, `m ↦ m tⁿ`.
* `Ideal.Filtration.submoduleGrade F n`: the degree-`n` piece of the Rees module.
* `Ideal.Filtration.submoduleGradeEquiv F n`: the degree-`n` piece is isomorphic to `F.N n`.
* `Ideal.Filtration.directSumEquiv F`: the Rees module is isomorphic to `⨁ₙ F.N n`.
* `Ideal.Filtration.submoduleMap F G f hf`: the `R[It]`-linear map of Rees modules induced by `f`.

## Main results

* `Ideal.Filtration.submodule_ext`: elements of the Rees module are determined by their
  coefficients.
* `Ideal.Filtration.isInternal_submoduleGrade`: the Rees module is the internal direct sum of its
  graded pieces; the resulting `DirectSum.Decomposition` instance has components
  `Ideal.Filtration.coe_decompose_submoduleGrade`.
* The instance `SetLike.GradedSMul (reesAlgebra.grade I) F.submoduleGrade`: the Rees module is a
  graded module over the Rees algebra.
* `Ideal.Filtration.submoduleMap_id`, `Ideal.Filtration.submoduleMap_comp` and
  `Ideal.Filtration.submoduleMap_mem_submoduleGrade`: functoriality, compatibly with the grading.
* `Ideal.stableFiltration_N_le_comap`: linear maps are compatible with adic filtrations.
* `Ideal.submodule_stableFiltration_top_top` and `Ideal.mem_submodule_stableFiltration_bot_iff`:
  for `I = R` the Rees module of `M` is `M[t]`, and for `I = 0` it is concentrated in degree zero.

## References

* K. Česnavičius, *Macaulayfication of Noetherian schemes*, Duke Math. J. 170 (2021), §3.13.
* The Stacks project, Algebra, Section 10.58 (the Rees module of a filtration).
-/

public section

open Polynomial PolynomialModule DirectSum

namespace Ideal.Filtration

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

section Grading

variable (F : I.Filtration M)

/-- The degree-`n` coefficient of an element of the Rees module of `F`, as an `R`-linear map to
`F.N n`. -/
noncomputable def submoduleCoeff (n : ℕ) : F.submodule →ₗ[R] F.N n where
  toFun x := ⟨(x : PolynomialModule R M).coeff n, (F.mem_submodule _).mp x.property n⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by simp [coeff_smul])

variable {F} in
/-- The degree-`n` coefficient map takes the actual coefficient of degree `n`. -/
@[simp]
theorem coe_submoduleCoeff (n : ℕ) (x : F.submodule) :
    (F.submoduleCoeff n x : M) = (x : PolynomialModule R M).coeff n :=
  (rfl)

/-- The monomial `m tⁿ` of the Rees module of `F`, as an `R`-linear map of `m ∈ F.N n`. -/
noncomputable def submoduleSingle (n : ℕ) : F.N n →ₗ[R] F.submodule where
  toFun m := ⟨single R n m, single_mem_submodule m.property⟩
  map_add' m m' := Subtype.ext (single_add n (m : M) m')
  map_smul' r m := Subtype.ext (single_smul n r (m : M))

variable {F} in
/-- The monomial map sends `m` to the polynomial `m tⁿ`. -/
@[simp]
theorem coe_submoduleSingle (n : ℕ) (m : F.N n) :
    (F.submoduleSingle n m : PolynomialModule R M) = single R n (m : M) :=
  (rfl)

variable {F} in
/-- Two elements of the Rees module of `F` are equal when all their coefficients are. -/
theorem submodule_ext {x y : F.submodule} (h : ∀ n, F.submoduleCoeff n x = F.submoduleCoeff n y) :
    x = y :=
  Subtype.ext <| coeff_injective <| Finsupp.ext fun n ↦ congrArg Subtype.val (h n)

/-- The degree-`n` coefficient of `m tⁿ` is `m`. -/
@[simp]
theorem submoduleCoeff_submoduleSingle_self (n : ℕ) (m : F.N n) :
    F.submoduleCoeff n (F.submoduleSingle n m) = m :=
  Subtype.ext (by simp [coeff_single])

/-- The coefficients of `m tᵏ` away from degree `k` vanish. -/
theorem submoduleCoeff_submoduleSingle_of_ne {k n : ℕ} (h : k ≠ n) (m : F.N k) :
    F.submoduleCoeff n (F.submoduleSingle k m) = 0 :=
  Subtype.ext (by simp [coeff_single, h])

/-- Every element of the Rees module of `F` is the sum of its monomials. -/
theorem sum_submoduleSingle_submoduleCoeff (x : F.submodule) :
    ∑ n ∈ (x : PolynomialModule R M).coeff.support, F.submoduleSingle n (F.submoduleCoeff n x) =
      x :=
  Subtype.ext (congrArg Subtype.val (sum_single_coeff (F := F) ⟨x, x.property⟩))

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
      exact Subtype.ext (hx k hk.symm).symm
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
    (F.submoduleGradeEquiv n m : F.submodule) = F.submoduleSingle n m :=
  (rfl)

/-- The degree-`n` coefficient of `∑ₖ mₖ tᵏ` is `mₙ`. -/
private theorem submoduleCoeff_comp_toModule (n : ℕ) :
    F.submoduleCoeff n ∘ₗ toModule R ℕ F.submodule F.submoduleSingle =
      component R ℕ (fun n ↦ F.N n) n := by
  refine linearMap_ext R fun k ↦ LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.comp_apply, toModule_lof, component.of]
  obtain rfl | hk := eq_or_ne k n
  · simp
  · simp [submoduleCoeff_submoduleSingle_of_ne _ hk, hk]

/-- A Rees polynomial is uniquely the sum `∑ mₙ tⁿ` of a family `(mₙ)` with `mₙ ∈ F.N n`. -/
private theorem bijective_toModule_submoduleSingle :
    Function.Bijective (toModule R ℕ F.submodule F.submoduleSingle) := by
  refine ⟨fun y y' h ↦ ext_component R fun n ↦ ?_, fun x ↦ ?_⟩
  · rw [← submoduleCoeff_comp_toModule, LinearMap.comp_apply, LinearMap.comp_apply, h]
  · refine ⟨∑ n ∈ (x : PolynomialModule R M).coeff.support,
      lof R ℕ (fun n ↦ F.N n) n (F.submoduleCoeff n x), ?_⟩
    simp_rw [map_sum, toModule_lof]
    exact F.sum_submoduleSingle_submoduleCoeff x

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
  conv_lhs => rw [← F.sum_submoduleSingle_submoduleCoeff x]
  rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine (Finset.sum_eq_single n (fun k _ hk ↦ ?_) fun hn ↦ ?_).trans
    (decompose_of_mem_same _ (submoduleSingle_mem_submoduleGrade n _))
  · exact decompose_of_mem_ne _ (submoduleSingle_mem_submoduleGrade k _) hk
  · have h0 : F.submoduleCoeff n x = 0 := Subtype.ext (Finsupp.notMem_support_iff.mp hn)
    rw [h0, map_zero, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- The Rees module of `F` is a graded module over the Rees algebra with its grading by the
power of `t`: a scalar of degree `i` sends degree `j` to degree `i + j`. -/
instance : SetLike.GradedSMul (reesAlgebra.grade I) F.submoduleGrade where
  smul_mem {i j} a x ha hx := by
    obtain ⟨r, hr, hra⟩ := reesAlgebra.mem_grade_iff.mp ha
    rw [mem_submoduleGrade_iff_submoduleSingle] at hx
    intro k hk
    rw [vadd_eq_add] at hk
    rw [← hx, Submodule.coe_smul, Subalgebra.smul_def, ← hra, coe_submoduleSingle,
      monomial_smul_single, coeff_single, Finsupp.single_eq_of_ne hk]

end Grading

section Map

variable {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable {F : I.Filtration M} {G : I.Filtration N} {H : I.Filtration P}

variable (F G) in
/-- **Functoriality of the Rees module.** An `R`-linear map `f : M → N` sending each step
`F.N n` into `G.N n` induces the `R[It]`-linear map between the Rees modules applying `f` to
every coefficient. -/
noncomputable def submoduleMap (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f) :
    F.submodule →ₗ[reesAlgebra I] G.submodule where
  toFun x := ⟨PolynomialModule.map R f x, (G.mem_submodule _).mpr fun n ↦ by
    rw [PolynomialModule.coeff_map, Finsupp.mapRange_apply]
    exact hf n ((F.mem_submodule _).mp x.property n)⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext <| by
    simp only [Submodule.coe_smul, Subalgebra.smul_def, RingHom.id_apply]
    simpa using PolynomialModule.map_smul R f (a : R[X]) (x : PolynomialModule R M)

/-- The induced map of Rees modules applies `f` to every coefficient. -/
@[simp]
theorem coe_submoduleMap (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f) (x : F.submodule) :
    (F.submoduleMap G f hf x : PolynomialModule R N) = PolynomialModule.map R f x :=
  (rfl)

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
  LinearMap.ext fun x ↦ submodule_ext fun n ↦ Subtype.ext (by simp)

/-- The map of Rees modules induced by a composite is the composite of the induced maps. -/
theorem submoduleMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) (hg : ∀ n, G.N n ≤ (H.N n).comap g)
    (hf : ∀ n, F.N n ≤ (G.N n).comap f) :
    F.submoduleMap H (g ∘ₗ f) (fun n _ hm ↦ hg n (hf n hm)) =
      G.submoduleMap H g hg ∘ₗ F.submoduleMap G f hf :=
  LinearMap.ext fun x ↦ submodule_ext fun n ↦ Subtype.ext (by simp)

/-- The map between Rees modules preserves the grading. -/
theorem submoduleMap_mem_submoduleGrade (f : M →ₗ[R] N) (hf : ∀ n, F.N n ≤ (G.N n).comap f)
    {n : ℕ} {x : F.submodule} (hx : x ∈ F.submoduleGrade n) :
    F.submoduleMap G f hf x ∈ G.submoduleGrade n := fun k hk ↦ by
  rw [coe_submoduleMap, PolynomialModule.coeff_map, Finsupp.mapRange_apply, hx k hk, map_zero]

end Map

end Ideal.Filtration

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- An `R`-linear map sending `N₁` into `N₂` sends `Iⁿ N₁` into `Iⁿ N₂`, so it induces a map
between the Rees modules of the `I`-adic filtrations (`Ideal.Filtration.submoduleMap`). -/
theorem stableFiltration_N_le_comap {N₁ : Submodule R M} {N₂ : Submodule R N} (f : M →ₗ[R] N)
    (h : N₁ ≤ N₂.comap f) (n : ℕ) :
    (I.stableFiltration N₁).N n ≤ ((I.stableFiltration N₂).N n).comap f :=
  Submodule.map_le_iff_le_comap.mp <| (Submodule.map_smul'' _ _ f).trans_le <|
    smul_mono_right _ (Submodule.map_le_iff_le_comap.mpr h)

variable {I}

/-- A polynomial lies in the Rees module of the `I`-adic filtration of `N` exactly when its
degree-`n` coefficient lies in `Iⁿ N` for every `n`. -/
theorem mem_submodule_stableFiltration_iff {N : Submodule R M} {x : PolynomialModule R M} :
    x ∈ (I.stableFiltration N).submodule ↔ ∀ n, x.coeff n ∈ I ^ n • N :=
  Iff.rfl

/-- For the unit ideal, the Rees module of the adic filtration of `N` consists of the
polynomials with all coefficients in `N`. -/
theorem mem_submodule_stableFiltration_top_iff {N : Submodule R M} {x : PolynomialModule R M} :
    x ∈ ((⊤ : Ideal R).stableFiltration N).submodule ↔ ∀ n, x.coeff n ∈ N := by
  simp only [mem_submodule_stableFiltration_iff, Ideal.top_pow, Submodule.top_smul]

variable (R M) in
/-- For the unit ideal, the Rees module of `M` is the whole polynomial module `M[t]`. -/
@[simp]
theorem submodule_stableFiltration_top_top :
    ((⊤ : Ideal R).stableFiltration (⊤ : Submodule R M)).submodule = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_submodule_stableFiltration_top_iff.mpr fun _ ↦ trivial

/-- For the zero ideal, a polynomial lies in the Rees module of the adic filtration of `N`
exactly when its constant coefficient lies in `N` and its coefficients of positive degree
vanish. -/
theorem mem_submodule_stableFiltration_bot_iff {N : Submodule R M} {x : PolynomialModule R M} :
    x ∈ ((⊥ : Ideal R).stableFiltration N).submodule ↔ x.coeff 0 ∈ N ∧ ∀ n ≠ 0, x.coeff n = 0 := by
  have h (n : ℕ) (hn : n ≠ 0) : (⊥ : Ideal R) ^ n • N = ⊥ := by
    rw [Ideal.bot_pow hn, Submodule.bot_smul]
  rw [mem_submodule_stableFiltration_iff]
  refine ⟨fun hx ↦ ⟨by simpa using hx 0, fun n hn ↦ by simpa [h n hn] using hx n⟩,
    fun ⟨h0, hpos⟩ n ↦ ?_⟩
  obtain rfl | hn := eq_or_ne n 0
  · simpa using h0
  · simp [h n hn, hpos n hn]

end Ideal
