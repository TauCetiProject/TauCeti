/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ZBlock
public import TauCeti.RingTheory.CompositionSeries.MultiplicativeFunctions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.BigOperators.ZPow

/-!
# The `Irr_z`-block of the Cartan matrix and multiplicative functions

Let `A` be a finite ring annihilated by `ℓ : ℕ` (so `(ℓ : A) = 0`) and let `a ∈ Set.center A` be a
central element. Fix finite exhaustive families `(P i)` and `(S i)` of pairwise nonisomorphic
indecomposable projectives and simple `A`-modules with surjective covering maps `π j : P j ↠ S j`.

This file proves the equivalence between nonsingularity of the `Irr_z`-block `C_z` of the Cartan
matrix (`TauCeti.cartanZBlock`) and the vanishing principle for `ℚ≥0`-valued functions
multiplicative in short exact sequences on the class `𝒞` of finite `A`-modules (automatically
killed by `ℓ`) on which `a` fixes no nonzero vector
(`TauCeti.det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`): `det C_z ≠ 0` holds if and
only if every such multiplicative function equal to `1` on projective modules in `𝒞` is
identically `1` on `𝒞`.

## Proof

1. **Forward direction (`det C_z ≠ 0 → φ = 1`)**: expanding `φ(P j) = 1` along composition
   factors gives `φ(S j) ≠ 0` (since `[P j : S j] ≥ 1`) and `(C_z)ᵀ (log φ(S i)) = 0`, forcing
   `φ(S i) = 1` for all `i ∈ Irr_z` and hence `φ(M) = 1` on `𝒞`.
2. **Converse (`φ = 1 → det C_z ≠ 0`)**: if `det C_z = 0`, `Matrix.exists_vecMul_eq_zero_iff`
   produces a nonzero integer vector `v` with `v ᵥ* C_z = 0`, and
   `M ↦ ∏_{i ∈ Irr_z} (2 ^ v i) ^ [M : S i]` is multiplicative in short exact sequences, equals `1`
   on every finitely generated projective `A`-module (as `Q` expands in `K₀(proj A)` as a
   combination of the `P j`, and `[P j : S i] = 0` for `j ∉ Irr_z`), yet evaluates to
   `2 ^ v i₀ ≠ 1` on a simple module `S i₀` with `v i₀ ≠ 0`.

## Main results

* `TauCeti.det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: over a finite ring `A` with
  `(ℓ : A) = 0` and central `a ∈ Set.center A`, `det C_z ≠ 0` holds if and only if every
  `ℚ≥0`-valued function multiplicative in short exact sequences on `𝒞` and equal to `1` on
  projective modules in `𝒞` is identically `1` on `𝒞`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, Lemma 2.10.
* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject
open scoped Matrix

namespace TauCeti

universe u v

/-! ### Equivalence with multiplicative functions on `𝒞` -/

section MultiplicativeEquiv

open Classical in
/-- Log-kernel step: if `det C_z ≠ 0`, `c i ≠ 0`, and `∏ i, c i ^ C_z(i, j) = 1` for every
`j ∈ Irr_z`, then `c i = 1` for all `i ∈ Irr_z`. -/
private theorem eq_one_of_prod_pow_cartanZBlock_eq_one
    {A : Type u} [Ring A] [IsArtinianRing A] {a : A}
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hind : ∀ i, IsIndecomposableModule A (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (hdet : (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0)
    (c : {j : I // IsIrrZ a (S j).obj} → ℚ≥0)
    (hc_ne : ∀ i, c i ≠ 0)
    (hprod : ∀ j : {j : I // IsIrrZ a (S j).obj},
      ∏ i : {j : I // IsIrrZ a (S j).obj},
        c i ^ jordanHolderMultiplicity A (P j.val).obj (S i.val) = 1)
    (i : {j : I // IsIrrZ a (S j).obj}) : c i = 1 := by
  let Iz := {j : I // IsIrrZ a (S j).obj}
  set Cz := cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  let CzR : Matrix Iz Iz ℝ := (Int.castRingHom ℝ).mapMatrix Cz
  let v : Iz → ℝ := fun idx ↦ Real.log (c idx : ℝ)
  -- Taking real logarithms turns the multiplicative system into `CzRᵀ *ᵥ v = 0`.
  have hker : CzRᵀ *ᵥ v = 0 := by
    ext j
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hprodR : (∏ idx : Iz, (c idx : ℝ) ^
        jordanHolderMultiplicity A (P j.val).obj (S idx.val)) = 1 := by
      simpa only [map_prod, map_pow, map_one, NNRat.coe_castHom] using
        congrArg (NNRat.castHom ℝ) (hprod j)
    have hlog := congrArg Real.log hprodR
    rw [Real.log_one, Real.log_prod fun idx _ ↦ pow_ne_zero _ (by exact_mod_cast hc_ne idx)] at hlog
    rw [← hlog]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Real.log_pow, Matrix.transpose_apply]
    simp only [CzR, RingHom.mapMatrix_apply, Matrix.map_apply, Cz, cartanZBlock_apply,
      cartanMatrix_apply, v, Int.coe_castRingHom, Int.cast_natCast]
  have hdetR : CzRᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, ← RingHom.map_det]
    simpa using hdet
  have hpos : (0 : ℝ) < (c i : ℝ) :=
    lt_of_le_of_ne (NNRat.cast_nonneg _) (Ne.symm (by exact_mod_cast hc_ne i))
  have hlog0 : Real.log (c i : ℝ) = 0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetR hker) i
  exact_mod_cast Real.eq_one_of_pos_of_log_eq_zero hpos hlog0

open Classical in
/-- Forward direction of `det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: if
`det C_z ≠ 0`, then every multiplicative function on `𝒞` equal to `1` on projectives is `1`. -/
private theorem forall_multiplicative_eq_one_of_det_cartanZBlock_ne_zero
    {A : Type u} [Ring A] [Finite A]
    {ℓ : ℕ} (hℓ : (ℓ : A) = 0) {a : A} (ha : a ∈ Set.center A)
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hind : ∀ i, IsIndecomposableModule A (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[A] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    (hdet : (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0) :
    ∀ φ : ModuleCat.{u} A → ℚ≥0,
      MultiplicativeInClass a ℓ φ →
      (∀ Q : ModuleCat.{u} A, Finite Q → (∀ m : Q, ℓ • m = 0) →
        (∀ m : Q, a • m = m → m = 0) → Module.Projective A Q → φ Q = 1) →
      ∀ M : ModuleCat.{u} A, Finite M → (∀ m : M, ℓ • m = 0) →
        (∀ m : M, a • m = m → m = 0) → φ M = 1 := by
  let Iz := {j : I // IsIrrZ a (S j).obj}
  have hkill : ∀ (N : Type u) [AddCommGroup N] [Module A N] (m : N), ℓ • m = 0 :=
    fun _ _ _ m ↦ by rw [← Nat.cast_smul_eq_nsmul A, hℓ, zero_smul]
  have hnonisoZ : Pairwise fun i j : Iz ↦ IsEmpty ((S i.val : Type u) ≃ₗ[A] S j.val) :=
    fun _ _ h ↦ hSnoniso (Subtype.coe_ne_coe.mpr h)
  have hexhZ : ∀ (T : Type u) [AddCommGroup T] [Module A T], IsSimpleModule A T →
      Finite T → (∀ m : T, ℓ • m = 0) → (∀ m : T, a • m = m → m = 0) →
      ∃ i : Iz, Nonempty (T ≃ₗ[A] S i.val) := fun T _ _ hT _ _ hzT ↦ by
    obtain ⟨i, ⟨e⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive (FGModuleCat.of A T) hT
    have : Nontrivial T := IsSimpleModule.nontrivial A T
    obtain ⟨x, hx0⟩ := exists_ne (0 : T)
    exact ⟨⟨i, e.isIrrZ_iff.mp (isIrrZ_iff_exists.mpr ⟨x, fun hax ↦ hx0 (hzT x hax)⟩)⟩, ⟨e⟩⟩
  intro φ hmul hproj M _ hℓM hzM
  have : Subsingleton (0 : ModuleCat.{u} A) := ModuleCat.subsingleton_of_isZero (isZero_zero _)
  have hφ0 : φ 0 = 1 :=
    hproj 0 Finite.of_subsingleton (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ ↦ Subsingleton.elim _ _) inferInstance
  -- Expand `φ(P j) = 1` over the composition factors in `Irr_z` and deduce `φ(S j) ≠ 0`.
  have hprod_Pj (j : Iz) :
      ∏ i : Iz, φ (ModuleCat.of A (S i.val)) ^
        jordanHolderMultiplicity A (P j.val).obj (S i.val) = 1 := by
    have ⟨_, hpr⟩ := finiteProjectiveModules_iff.mp (P j.val).property
    have : Finite (P j.val).obj := Module.finite_of_finite A
    have hzP := eq_zero_of_smul_eq_self_of_isIrrZ a P S hind π hπ ha j.val j.property
    have hPj : φ (P j.val).obj = 1 := hproj _ inferInstance (hkill _) hzP hpr
    exact (eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (a := a) (ℓ := ℓ)
      (S := fun i : Iz ↦ (S i.val : Type u)) hmul hφ0 hnonisoZ hexhZ
      (P j.val).obj (hkill _) hzP).symm.trans hPj
  have hφS_ne_zero (j : Iz) : φ (ModuleCat.of A (S j.val)) ≠ 0 := fun h0 ↦ by
    have ⟨_⟩ := (finiteProjectiveModules_iff.mp (P j.val).property).1
    have := (ModuleCat.isFG_iff (S j.val).obj).mp (S j.val).property
    have hpos : 0 < jordanHolderMultiplicity A (P j.val).obj (S j.val) := by
      have h1 := jordanHolderMultiplicity_le_of_surjective (S := (S j.val : Type u))
        (π j.val) (hπ j.val)
      rwa [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (S j.val)
        (LinearEquiv.refl A _)] at h1
    exact one_ne_zero ((hprod_Pj j).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, zero_pow hpos.ne'])))
  -- Apply the log-kernel lemma to force `φ(S i) = 1` on `Irr_z`, hence `φ(M) = 1`.
  have hφS_eq_one (i : Iz) : φ (ModuleCat.of A (S i.val)) = 1 :=
    eq_one_of_prod_pow_cartanZBlock_eq_one P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
      hdet (fun idx ↦ φ (ModuleCat.of A (S idx.val))) hφS_ne_zero hprod_Pj i
  rw [eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (a := a) (ℓ := ℓ)
    (S := fun i : Iz ↦ (S i.val : Type u)) hmul hφ0 hnonisoZ hexhZ M hℓM hzM]
  exact Finset.prod_eq_one fun i _ ↦ by rw [hφS_eq_one i, one_pow]

open Classical in
/-- Test function `M ↦ ∏ i, (2 ^ v i) ^ [M : S i]` on finite-length `A`-modules (extended by `1`
outside finite-length modules). -/
private noncomputable def prodTwoZpow
    {A : Type u} [Ring A]
    {I : Type v} [Fintype I] (S : I → FGModuleCat.{u} A) (v : I → ℤ)
    (M : ModuleCat.{u} A) : ℚ≥0 :=
  if h : IsNoetherian A M ∧ IsArtinian A M then
    let _ := h.1; let _ := h.2
    ∏ i : I, ((2 : ℚ≥0) ^ v i) ^ jordanHolderMultiplicity A M (S i)
  else 1

open Classical in
/-- Value of `prodTwoZpow` on a finite-length module. -/
private theorem prodTwoZpow_of_finite
    {A : Type u} [Ring A]
    {I : Type v} [Fintype I] (S : I → FGModuleCat.{u} A) (v : I → ℤ)
    (M : ModuleCat.{u} A) [IsNoetherian A M] [IsArtinian A M] :
    prodTwoZpow S v M = ∏ i : I, ((2 : ℚ≥0) ^ v i) ^ jordanHolderMultiplicity A M (S i) := by
  have hfl : IsNoetherian A M ∧ IsArtinian A M := ⟨inferInstance, inferInstance⟩
  simp only [prodTwoZpow, hfl, and_self, ↓reduceDIte]

open Classical in
/-- `prodTwoZpow` is multiplicative in short exact sequences of finite modules. -/
private theorem multiplicativeInClass_prodTwoZpow
    {A : Type u} [Ring A] [IsArtinianRing A] {a : A} {ℓ : ℕ}
    {I : Type v} [Fintype I] (S : I → FGModuleCat.{u} A) (v : I → ℤ) :
    MultiplicativeInClass a ℓ (prodTwoZpow S v) := by
  intro T hT _ _ _
  have : Finite T.X₁ := Finite.of_injective T.f.hom hT.moduleCat_injective_f
  have : Finite T.X₃ := Finite.of_surjective T.g.hom hT.moduleCat_surjective_g
  have : Module.Finite A T.X₁ := Module.Finite.of_finite
  have : Module.Finite A T.X₂ := Module.Finite.of_finite
  have : Module.Finite A T.X₃ := Module.Finite.of_finite
  rw [prodTwoZpow_of_finite, prodTwoZpow_of_finite, prodTwoZpow_of_finite]
  exact prod_pow_jordanHolderMultiplicity_eq_mul_of_shortExact
    (fun i ↦ (2 : ℚ≥0) ^ v i) (fun i ↦ (S i : Type u)) hT

open Classical in
/-- If `v ᵥ* C_z = 0`, then `prodTwoZpow (fun i ↦ S i.val) v Q = 1` for every finitely generated
projective `A`-module `Q`. -/
private theorem prodTwoZpow_eq_one_of_projective
    {A : Type u} [Ring A] [IsArtinianRing A] {a : A} (ha : a ∈ Set.center A)
    {I : Type v} [Fintype I]
    (P : I → (finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hind : ∀ i, IsIndecomposableModule A (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[A] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    {v : {j : I // IsIrrZ a (S j).obj} → ℤ}
    (hv_ker : v ᵥ* cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive = 0)
    (Q : ModuleCat.{u} A) [Module.Finite A Q] [Module.Projective A Q] :
    prodTwoZpow (fun i : {j : I // IsIrrZ a (S j).obj} ↦ S i.val) v Q = 1 := by
  let Iz := {j : I // IsIrrZ a (S j).obj}
  let Qproj : (finiteProjectiveModules A).FullSubcategory :=
    ⟨Q, finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  set bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  have hcoord (i : Iz) : (jordanHolderMultiplicity A Q (S i.val) : ℤ) =
      ∑ j : I, bP.repr (ExactK0.of Qproj) j *
        cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j :=
    jordanHolderMultiplicity_projective_eq_sum_cartanMatrix P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive Qproj i.val
  have hsum_zero : ∑ i : Iz, v i * (jordanHolderMultiplicity A Q (S i.val) : ℤ) = 0 := by
    simp_rw [hcoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : IsIrrZ a (S j).obj
    · calc ∑ i : Iz, v i * (bP.repr (ExactK0.of Qproj) j *
            cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j)
        _ = bP.repr (ExactK0.of Qproj) j *
            (v ᵥ* cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive) ⟨j, hj⟩ := by
          rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cartanZBlock_apply]; ring
        _ = 0 := by rw [hv_ker, Pi.zero_apply, mul_zero]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i.val j = 0 := by
        rw [cartanMatrix_apply]
        exact_mod_cast jordanHolderMultiplicity_eq_zero_of_isIrrZ_of_not_isIrrZ a P S hind
          π hπ ha i.val j i.property hj
      rw [h0, mul_zero, mul_zero]
  rw [prodTwoZpow_of_finite]
  simp_rw [← zpow_natCast, ← zpow_mul]
  rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (by norm_num : (2 : ℚ≥0) ≠ 0).isUnit,
    hsum_zero, zpow_zero]

open Classical in
/-- Converse direction of `det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one`: if
`det C_z = 0`, a nonzero integer vector in `ker C_zᵀ` yields a nontrivial multiplicative function
on `𝒞` equal to `1` on projectives. -/
private theorem det_cartanZBlock_ne_zero_of_forall_multiplicative_eq_one
    {A : Type u} [Ring A] [Finite A]
    {ℓ : ℕ} (hℓ : (ℓ : A) = 0) {a : A} (ha : a ∈ Set.center A)
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hind : ∀ i, IsIndecomposableModule A (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[A] (S j).obj) (hπ : ∀ j, Function.Surjective (π j))
    (hforall : ∀ φ : ModuleCat.{u} A → ℚ≥0,
      MultiplicativeInClass a ℓ φ →
      (∀ Q : ModuleCat.{u} A, Finite Q → (∀ m : Q, ℓ • m = 0) →
        (∀ m : Q, a • m = m → m = 0) → Module.Projective A Q → φ Q = 1) →
      ∀ M : ModuleCat.{u} A, Finite M → (∀ m : M, ℓ • m = 0) →
        (∀ m : M, a • m = m → m = 0) → φ M = 1) :
    (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  let Iz := {j : I // IsIrrZ a (S j).obj}
  by_contra hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let φ := prodTwoZpow (fun i : Iz ↦ S i.val) v
  have hmul : MultiplicativeInClass a ℓ φ :=
    multiplicativeInClass_prodTwoZpow (fun i : Iz ↦ S i.val) v
  have hproj (Q : ModuleCat.{u} A) (_ : Finite Q) (_ : ∀ m : Q, ℓ • m = 0)
      (_ : ∀ m : Q, a • m = m → m = 0) (_ : Module.Projective A Q) : φ Q = 1 := by
    have : Module.Finite A Q := Module.Finite.of_finite
    exact prodTwoZpow_eq_one_of_projective ha P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive π hπ hv_ker Q
  -- Evaluate `φ` at a simple module `S i₀` with `v i₀ ≠ 0` to get `2 ^ (v i₀) = 1`.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Iz, v i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv_ne (funext h)
  have := (ModuleCat.isFG_iff (S i₀.val).obj).mp (S i₀.val).property
  have hzS := eq_zero_of_smul_eq_self_of_injective_smulLeft_sub_one
    ((isIrrZ_iff_bijective_smulLeft_sub_one ha).mp i₀.property).1
  have hkillS : ∀ m : (S i₀.val).obj, ℓ • m = 0 := fun m ↦ by
    rw [← Nat.cast_smul_eq_nsmul A, hℓ, zero_smul]
  have hφ_eq := hforall φ hmul hproj (S i₀.val).obj (Module.finite_of_finite A) hkillS hzS
  have hφ_val : φ (S i₀.val).obj = (2 : ℚ≥0) ^ v i₀ := by
    dsimp only [φ]
    rw [prodTwoZpow_of_finite, Finset.prod_eq_single i₀]
    · rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (S i₀.val)
        (LinearEquiv.refl A _), pow_one]
    · intro i _ hi
      rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        (hSnoniso (Subtype.coe_ne_coe.mpr hi.symm)), pow_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  exact hi₀ ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp (hφ_val.symm.trans hφ_eq))

open Classical in
/-- **Equivalence between nonsingularity of `C_z` and the multiplicative-function principle.**
Let `A` be a finite ring with `(ℓ : A) = 0`, `a ∈ Set.center A`, and `(P i)`, `(S i)` finite
exhaustive families of pairwise nonisomorphic indecomposable projectives and simple `A`-modules
with surjective covering maps `π j : P j ↠ S j`. Then `det C_z ≠ 0` holds if and only if every
`ℚ≥0`-valued function `φ`, multiplicative in short exact sequences on finite `A`-modules (killed
by `ℓ`) on which `a` fixes no nonzero vector and equal to `1` on projective such modules, is
identically `1` on all such modules. -/
theorem det_cartanZBlock_ne_zero_iff_forall_multiplicative_eq_one
    {A : Type u} [Ring A] [Finite A]
    {ℓ : ℕ} (hℓ : (ℓ : A) = 0) {a : A} (ha : a ∈ Set.center A)
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hind : ∀ i, IsIndecomposableModule A (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (π : ∀ j : I, (P j).obj →ₗ[A] (S j).obj) (hπ : ∀ j, Function.Surjective (π j)) :
    (cartanZBlock a P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 ↔
      ∀ φ : ModuleCat.{u} A → ℚ≥0,
        MultiplicativeInClass a ℓ φ →
        (∀ Q : ModuleCat.{u} A, Finite Q → (∀ m : Q, ℓ • m = 0) →
          (∀ m : Q, a • m = m → m = 0) → Module.Projective A Q → φ Q = 1) →
        ∀ M : ModuleCat.{u} A, Finite M → (∀ m : M, ℓ • m = 0) →
          (∀ m : M, a • m = m → m = 0) → φ M = 1 :=
  ⟨forall_multiplicative_eq_one_of_det_cartanZBlock_ne_zero hℓ ha P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive π hπ,
    det_cartanZBlock_ne_zero_of_forall_multiplicative_eq_one hℓ ha P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive π hπ⟩

end MultiplicativeEquiv

end TauCeti
