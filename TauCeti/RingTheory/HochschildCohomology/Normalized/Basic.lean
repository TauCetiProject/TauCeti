/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.Cosimplicial.Normalized
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Quotient

/-!
# Normalized Hochschild cochains with coefficients in a bimodule

Let `A` be a unital algebra over a commutative ring `R` and `M` an `A`-bimodule. A Hochschild
cochain `ψ : Aⁿ → M` is **normalized** when it vanishes as soon as one of its arguments is `1`;
by multilinearity it then vanishes as soon as one of its arguments is a scalar
(`TauCeti.apply_eq_zero_of_mem_hochschildBimoduleNormalizedCochains_of_eq_algebraMap`), so the
normalized cochains are the multilinear maps `(A / R·1)ⁿ → M`
(`TauCeti.hochschildBimoduleNormalizedCochainsEquiv`).

The Hochschild coboundary of a normalized cochain is normalized
(`TauCeti.hochschildBimoduleCoboundary_mem_hochschildBimoduleNormalizedCochains`). On a tuple
`(a₀, …, aₙ)` with `aⱼ = 1`, every coface `∂ᵢψ` other than `∂ⱼψ` and `∂ⱼ₊₁ψ` evaluates `ψ` on a
tuple that still contains the entry `1`, and `∂ⱼψ` and `∂ⱼ₊₁ψ` both evaluate `ψ` on the tuple with
`aⱼ` removed; they enter `δψ` with opposite signs. So the normalized cochains form a subcomplex
`TauCeti.hochschildBimoduleNormalizedCochainComplex` of the Hochschild cochain complex, with
inclusion `TauCeti.hochschildBimoduleNormalizedCochainComplexι`.

**The normalization theorem** says that this inclusion is a homotopy equivalence, for every
commutative ring `R`, every algebra `A` and every bimodule `M`
(`TauCeti.homotopyEquivHochschildBimoduleNormalizedCochainComplex`). The normalized cochains are the
cochains of the Hochschild cosimplicial module `TauCeti.hochschildBimoduleCosimplicial` killed by
every codegeneracy, and the theorem is the one for cosimplicial modules in
`TauCeti.AlgebraicTopology.DoldKan.Cosimplicial.Normalized`, whose homotopy inverse is the Dold–Kan
projector. Hence every class in `HHⁿ(A, M)` is the class of a normalized cocycle, and two
normalized cocycles have the same class exactly when they differ by the coboundary of a normalized
cochain.

In low degrees more is true. Every cochain of degree zero is normalized, and so is every cocycle
of degree one: a derivation `D` has `D 1 = D (1 * 1) = 2 D 1`. The cocycle identity for a
`2`-cocycle `ψ` gives `ψ(1, b) = ψ(1, 1) b` and `ψ(a, 1) = a ψ(1, 1)`, and a `1`-cochain whose
coboundary is normalized is normalized, since `(δφ)(1, 1) = φ 1`.

## Main definitions

* `TauCeti.hochschildBimoduleNormalizedCochains`: the normalized `n`-cochains.
* `TauCeti.hochschildBimoduleNormalizedCoboundary`: the Hochschild coboundary restricted to
  normalized cochains.
* `TauCeti.hochschildBimoduleNormalizedCochainComplex`: the normalized Hochschild cochain complex.
* `TauCeti.hochschildBimoduleNormalizedCochainComplexXIso`: its degree-`n` term is the module of
  normalized `n`-cochains.
* `TauCeti.hochschildBimoduleNormalizedCochainComplexι`: its inclusion into the Hochschild cochain
  complex, a monomorphism.
* `TauCeti.hochschildBimoduleNormalizedCochainsEquiv`: the normalized `n`-cochains are the
  multilinear maps `(A / R·1)ⁿ → M`.
* `TauCeti.homotopyEquivHochschildBimoduleNormalizedCochainComplex`: the homotopy equivalence
  between the normalized and the full Hochschild cochain complex whose underlying map is the
  inclusion.

## Main results

* `TauCeti.hochschildBimoduleCoboundary_mem_hochschildBimoduleNormalizedCochains`: the coboundary
  of a normalized cochain is normalized.
* `TauCeti.hochschildBimoduleNormalizedCochains_zero`: every `0`-cochain is normalized.
* `TauCeti.hochschildBimoduleNormalizedCochains_succ_eq_iInf_ker`: in positive degree the
  normalized cochains are the intersection of the kernels of the codegeneracies
  `TauCeti.hochschildBimoduleCodegeneracy`.
* `TauCeti.hochschildBimoduleCocycles_one_le_hochschildBimoduleNormalizedCochains`: every
  `1`-cocycle is normalized.
* `TauCeti.apply_one_left_eq_op_smul_of_mem_hochschildBimoduleCocycles_two`,
  `TauCeti.apply_one_right_eq_smul_of_mem_hochschildBimoduleCocycles_two`: a `2`-cocycle satisfies
  `ψ(1, b) = ψ(1, 1) b` and `ψ(a, 1) = a ψ(1, 1)`.
* `TauCeti.mem_hochschildBimoduleNormalizedCochains_one_of_hochschildBimoduleCoboundary_mem`: a
  `1`-cochain with normalized coboundary is normalized.
* `TauCeti.mem_normalizedCochains_hochschildBimoduleCosimplicial_iff`: the normalized cochains are
  the normalized cochains of the Hochschild cosimplicial module.
* `TauCeti.quasiIso_hochschildBimoduleNormalizedCochainComplexι`: the inclusion of the normalized
  cochains is a quasi-isomorphism.
* `TauCeti.exists_sub_hochschildBimoduleCoboundary_mem_hochschildBimoduleNormalizedCochains`,
  `TauCeti.exists_mem_hochschildBimoduleNormalizedCochains_hochschildBimoduleCoboundary_eq`: every
  cocycle is cohomologous to a normalized one, and a normalized coboundary is the coboundary of a
  normalized cochain.
* `TauCeti.hochschildBimoduleCohomology.exists_mem_hochschildBimoduleNormalizedCochains_mk_eq`:
  every class in `HHⁿ(A, M)` is the class of a normalized cocycle.
* `TauCeti.hochschildBimoduleCohomology.mk_eq_mk_iff_of_mem_hochschildBimoduleNormalizedCochains`:
  two normalized cocycles of positive degree have the same class exactly when they differ by the
  coboundary of a normalized cochain.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.1 and 1.5.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

section Cochains

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Module R A] [AddCommMonoid M]
  [Module R M]

/-- The **normalized** Hochschild `n`-cochains with coefficients in the bimodule `M`: the
cochains `ψ : Aⁿ → M` that vanish whenever one of their arguments is `1`. -/
def hochschildBimoduleNormalizedCochains (n : ℕ) : Submodule R ((Fin n → A) →ₘₗ[R] M) where
  carrier := {ψ | ∀ (a : Fin n → A) (i : Fin n), a i = 1 → ψ a = 0}
  add_mem' hψ hφ a i hi := by simp [hψ a i hi, hφ a i hi]
  zero_mem' _ _ _ := rfl
  smul_mem' c ψ hψ a i hi := by simp [hψ a i hi]

variable {R A M}

@[simp]
theorem mem_hochschildBimoduleNormalizedCochains {n : ℕ} {ψ : (Fin n → A) →ₘₗ[R] M} :
    ψ ∈ hochschildBimoduleNormalizedCochains R A M n ↔
      ∀ (a : Fin n → A) (i : Fin n), a i = 1 → ψ a = 0 :=
  Iff.rfl

variable (R A M) in
/-- **Every `0`-cochain is normalized**: a `0`-cochain has no arguments. -/
@[simp]
theorem hochschildBimoduleNormalizedCochains_zero :
    hochschildBimoduleNormalizedCochains R A M 0 = ⊤ :=
  eq_top_iff.2 fun _ _ _ i ↦ i.elim0

variable (R A M) in
/-- The normalized cochains of positive degree are the intersection of the kernels of the
codegeneracies: a cochain vanishes whenever one of its arguments is `1` exactly when inserting the
unit at any position gives the zero cochain. -/
theorem hochschildBimoduleNormalizedCochains_succ_eq_iInf_ker (n : ℕ) :
    hochschildBimoduleNormalizedCochains R A M (n + 1) =
      ⨅ j, LinearMap.ker (hochschildBimoduleCodegeneracy R A M n j) := by
  ext ψ
  simp only [mem_hochschildBimoduleNormalizedCochains, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun hψ j ↦ MultilinearMap.ext fun a ↦ ?_, fun hψ a i hi ↦ ?_⟩
  · rw [hochschildBimoduleCodegeneracy_apply, zero_apply]
    exact hψ _ j (Fin.insertNth_apply_same _ _ _)
  · rw [← Fin.insertNth_self_removeNth i a, hi, ← hochschildBimoduleCodegeneracy_apply, hψ i,
      zero_apply]

end Cochains

/-! ### Normalized cochains as multilinear maps on the quotient by the scalars -/

section Quotient

variable (R A M : Type*) [CommRing R] [Ring A] [Module R A] [AddCommMonoid M] [Module R M]

/-- **The normalized cochains are the multilinear maps on `A / R·1`**: a cochain vanishes whenever
one of its arguments is `1` exactly when it factors through the quotient `A / R·1` in every
argument. -/
def hochschildBimoduleNormalizedCochainsEquiv (n : ℕ) :
    ((Fin n → A ⧸ Submodule.span R {(1 : A)}) →ₘₗ[R] M) ≃ₗ[R]
      hochschildBimoduleNormalizedCochains R A M n where
  toFun φ := ⟨φ.compLinearMap fun _ ↦ (Submodule.span R {(1 : A)}).mkQ, fun a i hi ↦ by
    refine φ.map_coord_zero i ?_
    rw [hi, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ψ.val.liftQ (fun _ ↦ Submodule.span R {(1 : A)}) fun a i x hx ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [ψ.val.map_update_smul, ψ.property _ i (Function.update_self i 1 a), smul_zero]
  left_inv φ := MultilinearMap.compLinearMap_injective
    (fun _ ↦ (Submodule.span R {(1 : A)}).mkQ) (fun _ ↦ Submodule.mkQ_surjective _) <|
      MultilinearMap.ext fun a ↦ MultilinearMap.liftQ_apply _ _ _ a
  right_inv ψ := Subtype.ext <| MultilinearMap.ext fun a ↦ MultilinearMap.liftQ_apply _ _ _ a

variable {R A M}

/-- The normalized cochain of a multilinear map on `A / R·1` evaluates it on quotient classes. -/
@[simp]
theorem coe_hochschildBimoduleNormalizedCochainsEquiv_apply {n : ℕ}
    (φ : (Fin n → A ⧸ Submodule.span R {(1 : A)}) →ₘₗ[R] M) (a : Fin n → A) :
    (hochschildBimoduleNormalizedCochainsEquiv R A M n φ : (Fin n → A) →ₘₗ[R] M) a =
      φ fun i ↦ Submodule.Quotient.mk (a i) :=
  (rfl)

/-- The multilinear map on `A / R·1` of a normalized cochain is evaluated on representatives. -/
@[simp]
theorem hochschildBimoduleNormalizedCochainsEquiv_symm_apply_mk {n : ℕ}
    (ψ : hochschildBimoduleNormalizedCochains R A M n) (a : Fin n → A) :
    (hochschildBimoduleNormalizedCochainsEquiv R A M n).symm ψ
      (fun i ↦ Submodule.Quotient.mk (a i)) = (ψ : (Fin n → A) →ₘₗ[R] M) a := by
  rw [← coe_hochschildBimoduleNormalizedCochainsEquiv_apply, LinearEquiv.apply_symm_apply]

end Quotient

/-! ### Scalar arguments -/

section Scalars

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M]

/-- **A normalized cochain vanishes when one of its arguments is a scalar.** -/
theorem apply_eq_zero_of_mem_hochschildBimoduleNormalizedCochains_of_eq_algebraMap {n : ℕ}
    {ψ : (Fin n → A) →ₘₗ[R] M} (hψ : ψ ∈ hochschildBimoduleNormalizedCochains R A M n)
    (a : Fin n → A) (i : Fin n) (r : R) (hi : a i = algebraMap R A r) : ψ a = 0 := by
  have ha : a = Function.update a i (r • 1) := by
    rw [eq_comm, Function.update_eq_self_iff, hi, Algebra.algebraMap_eq_smul_one]
  rw [ha, MultilinearMap.map_update_smul, hψ _ i (Function.update_self i 1 a), smul_zero]

/-- When every element of `A` is a scalar, as for `A = R`, there are no nonzero normalized cochains
of positive degree. -/
theorem hochschildBimoduleNormalizedCochains_succ_eq_bot
    (h : Function.Surjective (algebraMap R A)) (n : ℕ) :
    hochschildBimoduleNormalizedCochains R A M (n + 1) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hψ ↦ MultilinearMap.ext fun a ↦
    let ⟨r, hr⟩ := h (a 0)
    apply_eq_zero_of_mem_hochschildBimoduleNormalizedCochains_of_eq_algebraMap hψ a 0 r hr.symm

end Scalars

/-! ### The coboundary of a normalized cochain -/

section Coboundary

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- On a tuple with `aⱼ = 1`, a coface of a normalized cochain other than `∂ⱼ` and `∂ⱼ₊₁`
vanishes: it evaluates the cochain on a tuple that still contains `1`. -/
private theorem hochschildBimoduleCoface_apply_eq_zero {n : ℕ} {ψ : (Fin n → A) →ₘₗ[R] M}
    (hψ : ψ ∈ hochschildBimoduleNormalizedCochains R A M n) {a : Fin (n + 1) → A}
    {j : Fin (n + 1)} (hj : a j = 1) (i : Fin (n + 2)) (hi₁ : i ≠ j.castSucc)
    (hi₂ : i ≠ j.succ) : hochschildBimoduleCoface R A M i ψ a = 0 := by
  induction i using Fin.cases with
  | zero =>
    obtain ⟨k, rfl⟩ :=
      Fin.exists_succ_eq.2 (show j ≠ 0 from fun h ↦ hi₁ (by rw [h, Fin.castSucc_zero]))
    rw [hochschildBimoduleCoface_zero_apply, hψ (Fin.tail a) k hj, smul_zero]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2
        (show j ≠ Fin.last n from fun h ↦ hi₂ (by rw [h, Fin.succ_last]))
      rw [Fin.succ_last, hochschildBimoduleCoface_last_apply, hψ (Fin.init a) k hj, smul_zero]
    | cast k =>
      rw [hochschildBimoduleCoface_castSucc_succ_apply]
      have h₁ : (j : ℕ) ≠ k + 1 := fun h ↦ hi₁ (Fin.ext (by simp [h]))
      have h₂ : (j : ℕ) ≠ k := fun h ↦ hi₂ (Fin.ext (by simp [h]))
      rcases lt_or_gt_of_ne h₂ with h | h
      · refine hψ _ ⟨j, by omega⟩ ?_
        rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
        exact hj
      · refine hψ _ ⟨j - 1, by omega⟩ ?_
        rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)]
        convert hj using 2
        ext
        simp only [Fin.val_succ]
        omega

/-- **The coboundary of a normalized cochain is normalized.** -/
theorem hochschildBimoduleCoboundary_mem_hochschildBimoduleNormalizedCochains {n : ℕ}
    {ψ : (Fin n → A) →ₘₗ[R] M} (hψ : ψ ∈ hochschildBimoduleNormalizedCochains R A M n) :
    hochschildBimoduleCoboundary R A M n ψ ∈
      hochschildBimoduleNormalizedCochains R A M (n + 1) := by
  intro a j hj
  rw [hochschildBimoduleCoboundary_apply,
    Fintype.sum_eq_add j.castSucc j.succ (Fin.castSucc_lt_succ (i := j)).ne fun i hi ↦ by
      rw [hochschildBimoduleCoface_apply_eq_zero hψ hj i hi.1 hi.2, smul_zero],
    hochschildBimoduleCoface_castSucc_apply_eq_succ_apply_of_apply_eq_one ψ hj, Fin.val_castSucc,
    Fin.val_succ, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

end Coboundary

/-! ### The normalized cochain complex -/

section Complex

variable (R A M : Type*) [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The Hochschild coboundary restricted to normalized cochains. -/
def hochschildBimoduleNormalizedCoboundary (n : ℕ) :
    hochschildBimoduleNormalizedCochains R A M n →ₗ[R]
      hochschildBimoduleNormalizedCochains R A M (n + 1) :=
  (hochschildBimoduleCoboundary R A M n).restrict fun _ ↦
    hochschildBimoduleCoboundary_mem_hochschildBimoduleNormalizedCochains

variable {R A M} in
@[simp]
theorem coe_hochschildBimoduleNormalizedCoboundary (n : ℕ)
    (ψ : hochschildBimoduleNormalizedCochains R A M n) :
    (hochschildBimoduleNormalizedCoboundary R A M n ψ : (Fin (n + 1) → A) →ₘₗ[R] M) =
      hochschildBimoduleCoboundary R A M n ψ :=
  (rfl)

variable [SMulCommClass A Aᵐᵒᵖ M]

/-- The **normalized Hochschild cochain complex** with coefficients in the bimodule `M`: in degree
`n` the normalized `n`-cochains, with the Hochschild coboundary as differential. -/
def hochschildBimoduleNormalizedCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (hochschildBimoduleNormalizedCochains R A M n))
    (fun n ↦ ModuleCat.ofHom (hochschildBimoduleNormalizedCoboundary R A M n))
    fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext <| by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        coe_hochschildBimoduleNormalizedCoboundary,
        hochschildBimoduleCoboundary_hochschildBimoduleCoboundary, ModuleCat.hom_zero,
        LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- The degree-`n` term of the normalized Hochschild cochain complex is the module of normalized
`n`-cochains. -/
def hochschildBimoduleNormalizedCochainComplexXIso (n : ℕ) :
    (hochschildBimoduleNormalizedCochainComplex R A M).X n ≅
      ModuleCat.of R (hochschildBimoduleNormalizedCochains R A M n) :=
  Iso.refl _

variable {R A M} in
/-- Two elements of the normalized Hochschild cochain complex are equal exactly when their
underlying normalized cochains are. -/
theorem hochschildBimoduleNormalizedCochainComplex_X_ext_iff {n : ℕ}
    {x y : (hochschildBimoduleNormalizedCochainComplex R A M).X n} :
    x = y ↔ (hochschildBimoduleNormalizedCochainComplexXIso R A M n).hom x =
      (hochschildBimoduleNormalizedCochainComplexXIso R A M n).hom y :=
  (hochschildBimoduleNormalizedCochainComplexXIso R A M n).toLinearEquiv.injective.eq_iff.symm

/-- Under the identifications `hochschildBimoduleNormalizedCochainComplexXIso`, the differential of
the normalized Hochschild cochain complex is the restricted Hochschild coboundary. -/
@[reassoc, elementwise]
theorem hochschildBimoduleNormalizedCochainComplex_d (n : ℕ) :
    (hochschildBimoduleNormalizedCochainComplex R A M).d n (n + 1) ≫
        (hochschildBimoduleNormalizedCochainComplexXIso R A M (n + 1)).hom =
      (hochschildBimoduleNormalizedCochainComplexXIso R A M n).hom ≫
        ModuleCat.ofHom (hochschildBimoduleNormalizedCoboundary R A M n) := by
  simp [hochschildBimoduleNormalizedCochainComplex, hochschildBimoduleNormalizedCochainComplexXIso]

variable {R A M} in
/-- An element of the normalized Hochschild cochain complex is killed by the differential exactly
when its underlying cochain is a Hochschild cocycle. -/
theorem hochschildBimoduleNormalizedCochainComplex_d_eq_zero_iff {n : ℕ}
    (x : (hochschildBimoduleNormalizedCochainComplex R A M).X n) :
    (hochschildBimoduleNormalizedCochainComplex R A M).d n (n + 1) x = 0 ↔
      ((hochschildBimoduleNormalizedCochainComplexXIso R A M n).hom x :
        (Fin n → A) →ₘₗ[R] M) ∈ hochschildBimoduleCocycles R A M n := by
  simp [hochschildBimoduleNormalizedCochainComplex_X_ext_iff,
    hochschildBimoduleNormalizedCochainComplex_d_apply, Subtype.ext_iff,
    mem_hochschildBimoduleCocycles_iff]

/-- The inclusion of the normalized Hochschild cochain complex into the Hochschild cochain
complex. -/
def hochschildBimoduleNormalizedCochainComplexι :
    hochschildBimoduleNormalizedCochainComplex R A M ⟶ hochschildBimoduleCochainComplex R A M where
  f n := (hochschildBimoduleNormalizedCochainComplexXIso R A M n).hom ≫
    ModuleCat.ofHom (hochschildBimoduleNormalizedCochains R A M n).subtype ≫
      (hochschildBimoduleCochainComplexXIso R A M n).inv
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A M (i + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hochschildBimoduleCochainComplex_d, Iso.inv_hom_id_assoc,
      hochschildBimoduleNormalizedCochainComplex_d_assoc]
    refine whisker_eq _ (ModuleCat.hom_ext <| LinearMap.ext fun ψ ↦ ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      Submodule.subtype_apply, coe_hochschildBimoduleNormalizedCoboundary]

/-- Under the identifications `hochschildBimoduleNormalizedCochainComplexXIso` and
`hochschildBimoduleCochainComplexXIso`, the inclusion of normalized cochains is the inclusion of
the submodule of normalized cochains. -/
@[reassoc, elementwise]
theorem hochschildBimoduleNormalizedCochainComplexι_f (n : ℕ) :
    (hochschildBimoduleNormalizedCochainComplexι R A M).f n ≫
        (hochschildBimoduleCochainComplexXIso R A M n).hom =
      (hochschildBimoduleNormalizedCochainComplexXIso R A M n).hom ≫
        ModuleCat.ofHom (hochschildBimoduleNormalizedCochains R A M n).subtype := by
  simp [hochschildBimoduleNormalizedCochainComplexι]

instance mono_hochschildBimoduleNormalizedCochainComplexι :
    Mono (hochschildBimoduleNormalizedCochainComplexι R A M) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n ↦ ?_
  have : Mono (ModuleCat.ofHom (hochschildBimoduleNormalizedCochains R A M n).subtype) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  dsimp only [hochschildBimoduleNormalizedCochainComplexι]
  infer_instance

/-! ### The normalization theorem -/

variable {R A M} in
/-- The normalized cochains are the normalized cochains of the Hochschild cosimplicial module,
those killed by every codegeneracy. -/
theorem mem_normalizedCochains_hochschildBimoduleCosimplicial_iff {n : ℕ}
    (ψ : (Fin n → A) →ₘₗ[R] M) :
    ψ ∈ (hochschildBimoduleCosimplicial R A M).normalizedCochains n ↔
      ψ ∈ hochschildBimoduleNormalizedCochains R A M n := by
  cases n with
  | zero =>
    have h := (hochschildBimoduleCosimplicial R A M).normalizedCochains_zero
    exact iff_of_true (h.ge (Submodule.mem_top : _ ∈ (⊤ : Submodule R
      ((hochschildBimoduleCosimplicial R A M).obj _)))) fun _ i ↦ i.elim0
  | succ n =>
    rw [hochschildBimoduleNormalizedCochains_succ_eq_iInf_ker, Submodule.mem_iInf]
    refine (CosimplicialObject.mem_normalizedCochains_succ _).trans (forall_congr' fun j ↦ ?_)
    exact Eq.congr_left (ConcreteCategory.congr_hom (hochschildBimoduleCosimplicial_σ R A M j) ψ)

/-- The normalized Hochschild cochains and the normalized cochains of the Hochschild cosimplicial
module, as isomorphic modules. -/
private def hochschildBimoduleNormalizedCochainsIso (n : ℕ) :
    ModuleCat.of R (hochschildBimoduleNormalizedCochains R A M n) ≅
      (hochschildBimoduleCosimplicial R A M).normalizedCochainComplex.X n :=
  LinearEquiv.toModuleIso
    { toFun ψ := ⟨ψ.val, (mem_normalizedCochains_hochschildBimoduleCosimplicial_iff ψ.val).2
        ψ.property⟩
      invFun ψ := ⟨ψ.val, (mem_normalizedCochains_hochschildBimoduleCosimplicial_iff ψ.val).1
        ψ.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- The identification of the normalized cochains does not change the underlying cochain. -/
private theorem coe_hochschildBimoduleNormalizedCochainsIso_hom_apply {n : ℕ}
    (ψ : hochschildBimoduleNormalizedCochains R A M n) :
    Subtype.val ((hochschildBimoduleNormalizedCochainsIso R A M n).hom ψ :
      (hochschildBimoduleCosimplicial R A M).normalizedCochains n) = ψ.val :=
  rfl

/-- The identification of the normalized cochains intertwines the differentials. -/
private theorem hochschildBimoduleNormalizedCochainsIso_hom_d (n : ℕ) :
    (hochschildBimoduleNormalizedCochainsIso R A M n).hom ≫
        (hochschildBimoduleCosimplicial R A M).normalizedCochainComplex.d n (n + 1) =
      ModuleCat.ofHom (hochschildBimoduleNormalizedCoboundary R A M n) ≫
        (hochschildBimoduleNormalizedCochainsIso R A M (n + 1)).hom := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun ψ ↦ Subtype.ext ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.congr_hom
    ((hochschildBimoduleCosimplicial R A M).normalizedCochainComplex_d n),
    coe_hochschildBimoduleNormalizedCochainsIso_hom_apply]
  -- `CosimplicialObject.normalizedCochainComplex_d` types the restricted coface sum between the
  -- modules of normalized cochains, which are the terms of the complex only definitionally, so
  -- `ModuleCat.hom_ofHom` and `LinearMap.restrict_apply` cannot rewrite it; it is applied directly.
  exact (objD_hochschildBimoduleCosimplicial_apply ψ.val).trans
    (coe_hochschildBimoduleNormalizedCoboundary n ψ).symm

/-- The normalized Hochschild cochain complex is the normalized cochain complex of the Hochschild
cosimplicial module. -/
private def hochschildBimoduleNormalizedCochainComplexIso :
    hochschildBimoduleNormalizedCochainComplex R A M ≅
      (hochschildBimoduleCosimplicial R A M).normalizedCochainComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ hochschildBimoduleNormalizedCochainComplexXIso R A M n ≪≫
      hochschildBimoduleNormalizedCochainsIso R A M n)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [Iso.trans_hom, Iso.trans_hom, Category.assoc,
        hochschildBimoduleNormalizedCochainsIso_hom_d,
        hochschildBimoduleNormalizedCochainComplex_d_assoc]

/-- The two identifications carry the inclusion of the normalized cochains of the Hochschild
cosimplicial module to the inclusion of the normalized Hochschild cochains. -/
private theorem iso_comp_inclusionOfNormalizedCochainComplex_comp_iso :
    ((hochschildBimoduleNormalizedCochainComplexIso R A M).hom ≫
        (hochschildBimoduleCosimplicial R A M).inclusionOfNormalizedCochainComplex) ≫
      (hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex R A M).inv =
    hochschildBimoduleNormalizedCochainComplexι R A M := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    CosimplicialObject.inclusionOfNormalizedCochainComplex_f,
    hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex_inv_f]
  -- Both sides are the inclusion of the normalized cochains, between the same identifications.
  -- No further rewrite applies: `CosimplicialObject.inclusionOfNormalizedCochainComplex_f` types
  -- the inclusion from `ModuleCat.of` of the normalized cochains, which is the term of
  -- `CosimplicialObject.normalizedCochainComplex` only definitionally, so the composite is not
  -- type-correct at instance transparency and `Category.assoc`, `Iso.inv_hom_id` and
  -- `ModuleCat.hom_comp` do not match it.
  rfl

/-- **The normalization theorem for Hochschild cochains**: the inclusion of the normalized
cochains into the Hochschild cochain complex is a homotopy equivalence, over every commutative
ring. -/
def homotopyEquivHochschildBimoduleNormalizedCochainComplex :
    HomotopyEquiv (hochschildBimoduleNormalizedCochainComplex R A M)
      (hochschildBimoduleCochainComplex R A M) :=
  ((HomotopyEquiv.ofIso (hochschildBimoduleNormalizedCochainComplexIso R A M)).trans
    (hochschildBimoduleCosimplicial R A M).homotopyEquivNormalizedCochainComplex).trans
    (HomotopyEquiv.ofIso
      (hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex R A M).symm)

/-- The homotopy equivalence of the normalization theorem is the inclusion. -/
@[simp]
theorem homotopyEquivHochschildBimoduleNormalizedCochainComplex_hom :
    (homotopyEquivHochschildBimoduleNormalizedCochainComplex R A M).hom =
      hochschildBimoduleNormalizedCochainComplexι R A M := by
  rw [homotopyEquivHochschildBimoduleNormalizedCochainComplex, HomotopyEquiv.trans_hom,
    HomotopyEquiv.trans_hom, CosimplicialObject.homotopyEquivNormalizedCochainComplex_hom]
  dsimp only [HomotopyEquiv.ofIso, Iso.symm_hom]
  exact iso_comp_inclusionOfNormalizedCochainComplex_comp_iso R A M

/-- The inclusion of the normalized cochains into the Hochschild cochain complex is a
quasi-isomorphism: the normalized cochains compute Hochschild cohomology. -/
instance quasiIso_hochschildBimoduleNormalizedCochainComplexι :
    QuasiIso (hochschildBimoduleNormalizedCochainComplexι R A M) :=
  homotopyEquivHochschildBimoduleNormalizedCochainComplex_hom R A M ▸
    (homotopyEquivHochschildBimoduleNormalizedCochainComplex R A M).quasiIso_hom

variable {R A M}

/-- **Every cocycle of positive degree is cohomologous to a normalized one.** -/
theorem exists_sub_hochschildBimoduleCoboundary_mem_hochschildBimoduleNormalizedCochains {n : ℕ}
    {ψ : (Fin (n + 1) → A) →ₘₗ[R] M} (hψ : ψ ∈ hochschildBimoduleCocycles R A M (n + 1)) :
    ∃ φ : (Fin n → A) →ₘₗ[R] M,
      ψ - hochschildBimoduleCoboundary R A M n φ ∈
        hochschildBimoduleNormalizedCochains R A M (n + 1) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → A) →ₘₗ[R] M, _ :=
    (hochschildBimoduleCosimplicial R A M).exists_objD_add_mem_normalizedCochains (z := ψ)
      ((objD_hochschildBimoduleCosimplicial_apply ψ).trans
        (mem_hochschildBimoduleCocycles_iff.1 hψ))
  refine ⟨-φ, ?_⟩
  rw [map_neg, sub_neg_eq_add, add_comm ψ]
  exact (mem_normalizedCochains_hochschildBimoduleCosimplicial_iff _).1
    (objD_hochschildBimoduleCosimplicial_apply φ ▸ hφ)

/-- **A normalized cochain that is a coboundary is the coboundary of a normalized cochain.** -/
theorem exists_mem_hochschildBimoduleNormalizedCochains_hochschildBimoduleCoboundary_eq {n : ℕ}
    {ψ : (Fin (n + 1) → A) →ₘₗ[R] M} (hψ : ψ ∈ hochschildBimoduleNormalizedCochains R A M (n + 1))
    (h : ψ ∈ hochschildBimoduleCoboundaries R A M (n + 1)) :
    ∃ φ ∈ hochschildBimoduleNormalizedCochains R A M n,
      hochschildBimoduleCoboundary R A M n φ = ψ := by
  obtain ⟨θ, hθ⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 h
  obtain ⟨φ, hφ, h⟩ :=
    (hochschildBimoduleCosimplicial R A M).exists_mem_normalizedCochains_objD_eq
      ((mem_normalizedCochains_hochschildBimoduleCosimplicial_iff ψ).2 hψ)
      ((objD_hochschildBimoduleCosimplicial_apply θ).trans hθ)
  exact ⟨φ, (mem_normalizedCochains_hochschildBimoduleCosimplicial_iff φ).1 hφ,
    (objD_hochschildBimoduleCosimplicial_apply φ).symm.trans h⟩

end Complex

/-! ### Low degrees -/

section LowDegree

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

omit [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] in
/-- A `1`-cochain is normalized exactly when it vanishes at `1`. -/
theorem mem_hochschildBimoduleNormalizedCochains_one_iff (ψ : (Fin 1 → A) →ₘₗ[R] M) :
    ψ ∈ hochschildBimoduleNormalizedCochains R A M 1 ↔ ψ (fun _ ↦ 1) = 0 := by
  refine ⟨fun hψ ↦ hψ _ 0 rfl, fun hψ a i hi ↦ ?_⟩
  rwa [show a = fun _ ↦ 1 from funext fun k ↦ by rw [Subsingleton.elim k i, hi]]

variable (R A M) in
/-- **Every `1`-cocycle is normalized**: a derivation `D` satisfies `D 1 = D 1 + D 1`. -/
theorem hochschildBimoduleCocycles_one_le_hochschildBimoduleNormalizedCochains :
    hochschildBimoduleCocycles R A M 1 ≤ hochschildBimoduleNormalizedCochains R A M 1 := by
  intro ψ hψ
  rw [mem_hochschildBimoduleCocycles_one_iff] at hψ
  have h := hψ 1 1
  simp only [mul_one, one_smul, op_one, left_eq_add] at h
  exact (mem_hochschildBimoduleNormalizedCochains_one_iff ψ).2 h

/-- **A `1`-cochain with normalized coboundary is normalized**: `(δφ)(1, 1) = φ 1`. -/
theorem mem_hochschildBimoduleNormalizedCochains_one_of_hochschildBimoduleCoboundary_mem
    {φ : (Fin 1 → A) →ₘₗ[R] M}
    (h : hochschildBimoduleCoboundary R A M 1 φ ∈ hochschildBimoduleNormalizedCochains R A M 2) :
    φ ∈ hochschildBimoduleNormalizedCochains R A M 1 := by
  obtain ⟨f, rfl⟩ := (MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).surjective φ
  have h₁ := h (fun _ ↦ 1) 0 rfl
  rw [hochschildBimoduleCoboundary_ofSubsingleton] at h₁
  simp only [mul_one, one_smul, op_one, sub_self, zero_add] at h₁
  rw [mem_hochschildBimoduleNormalizedCochains_one_iff]
  simpa using h₁

/-- **The left unit identity of a `2`-cocycle**: the cocycle identity at `(1, 1, b)` gives
`ψ(1, b) = ψ(1, 1) b`. -/
theorem apply_one_left_eq_op_smul_of_mem_hochschildBimoduleCocycles_two
    {ψ : (Fin 2 → A) →ₘₗ[R] M} (hψ : ψ ∈ hochschildBimoduleCocycles R A M 2) (b : A) :
    ψ ![1, b] = op b • ψ ![1, 1] := by
  have h := (mem_hochschildBimoduleCocycles_two_iff ψ).1 hψ 1 1 b
  rwa [one_smul, mul_one, one_mul, sub_add_cancel, sub_eq_zero] at h

/-- **The right unit identity of a `2`-cocycle**: the cocycle identity at `(a, 1, 1)` gives
`ψ(a, 1) = a ψ(1, 1)`. -/
theorem apply_one_right_eq_smul_of_mem_hochschildBimoduleCocycles_two
    {ψ : (Fin 2 → A) →ₘₗ[R] M} (hψ : ψ ∈ hochschildBimoduleCocycles R A M 2) (a : A) :
    ψ ![a, 1] = a • ψ ![1, 1] := by
  have h := (mem_hochschildBimoduleCocycles_two_iff ψ).1 hψ a 1 1
  rw [op_one, one_smul, mul_one, mul_one, sub_add_cancel, sub_eq_zero] at h
  exact h.symm

end LowDegree

/-! ### Normalized representatives of cohomology classes -/

namespace hochschildBimoduleCohomology

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- **Every Hochschild cohomology class is the class of a normalized cocycle.** -/
theorem exists_mem_hochschildBimoduleNormalizedCochains_mk_eq {n : ℕ}
    (x : hochschildBimoduleCohomology R A M n) :
    ∃ ψ : hochschildBimoduleCocycles R A M n,
      (ψ : (Fin n → A) →ₘₗ[R] M) ∈ hochschildBimoduleNormalizedCochains R A M n ∧
        mk R A M n ψ = x := by
  obtain ⟨ψ, rfl⟩ := mk_surjective R A M n x
  cases n with
  | zero => exact ⟨ψ, by simp, rfl⟩
  | succ n =>
    obtain ⟨φ, hφ⟩ :=
      exists_sub_hochschildBimoduleCoboundary_mem_hochschildBimoduleNormalizedCochains ψ.property
    have hδ : hochschildBimoduleCoboundary R A M n φ ∈
        hochschildBimoduleCoboundaries R A M (n + 1) :=
      mem_hochschildBimoduleCoboundaries_succ_iff.2 ⟨φ, rfl⟩
    refine ⟨⟨_, sub_mem ψ.property
      (hochschildBimoduleCoboundaries_le_hochschildBimoduleCocycles R A M (n + 1) hδ)⟩, hφ,
      (mk_eq_mk_iff R A M (n + 1) _ _).2 ?_⟩
    rw [sub_sub_cancel_left]
    exact neg_mem hδ

/-- **Two normalized cocycles of positive degree have the same class exactly when they differ by
the coboundary of a normalized cochain.** -/
theorem mk_eq_mk_iff_of_mem_hochschildBimoduleNormalizedCochains {n : ℕ}
    (ψ φ : hochschildBimoduleCocycles R A M (n + 1))
    (hψ : (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) ∈ hochschildBimoduleNormalizedCochains R A M (n + 1))
    (hφ : (φ : (Fin (n + 1) → A) →ₘₗ[R] M) ∈ hochschildBimoduleNormalizedCochains R A M (n + 1)) :
    mk R A M (n + 1) ψ = mk R A M (n + 1) φ ↔
      ∃ θ ∈ hochschildBimoduleNormalizedCochains R A M n,
        hochschildBimoduleCoboundary R A M n θ = ψ - φ := by
  rw [mk_eq_mk_iff]
  exact ⟨exists_mem_hochschildBimoduleNormalizedCochains_hochschildBimoduleCoboundary_eq
      (sub_mem hψ hφ),
    fun ⟨θ, _, hθ⟩ ↦ mem_hochschildBimoduleCoboundaries_succ_iff.2 ⟨θ, hθ⟩⟩

end hochschildBimoduleCohomology

end TauCeti
