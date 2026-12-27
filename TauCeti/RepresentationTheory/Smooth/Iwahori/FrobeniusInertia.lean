/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.FirstDiagonal
public import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Sorted
public import TauCeti.RepresentationTheory.Smooth.UOperator.Eigenspace
public import TauCeti.Topology.Algebra.Group.Subgroup

import TauCeti.Algebra.Polynomial.Eval.SemiconjScalar
import TauCeti.Algebra.Polynomial.SeparableKer
import TauCeti.LinearAlgebra.Matrix.Trace.PolynomialAction
import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Frobenius and inertia matrices on parahoric eigenspaces

Let `K` be a valued field with valuation subring `𝒪` and maximal ideal `𝔪`, and let `ρ` be a
smooth `R`-linear representation of `GL_m(K)` on `V`. For a block labelling `τ : m → α` and
scalar function `c : GL_m(K) → R`, the **parahoric eigenspace** `ρ.parahoricEigenspace τ c`
consists of the vectors fixed by the pro-`p` Iwahori subgroup `I₁` on which every element `k` of
the parahoric subgroup `P_τ = parahoricSubgroup τ 𝔪` acts by `c k`.

Given a ring homomorphism `e : R →+* L`, an `L`-algebra `A`, a vector `z : V`, a uniformizer
`ϖ : Kˣ`, and scalars `d : m → R`, two elements `F, T : A` are **parahoric compatible** with
`(z, ϖ, d)` (`Representation.IsParahoricCompatible`) when:

1. every polynomial over `L` vanishing at every `e (d i)` annihilates `T`,
2. `F` and `T` commute, and
3. there exist characters `θ i : Kˣ →* Rˣ` with a pro-`p` Iwahori exponent `ℓ : V →ₗ[R] R` for
   `normalizedTorusChar δ θ` satisfying `ℓ z ≠ 0`, such that
   `∏ i, (X - C (e (θ i ϖ * d i ^ b)))` annihilates `F * T ^ b` for every `b : ℕ`.

This file provides:

* `Representation.parahoricEigenspace` and `Representation.mem_parahoricEigenspace_iff`:
  the parahoric eigenspace submodule and its membership characterization.
* `Representation.doubleCosetOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace`:
  the line-stabilizer parahoric eigenspace is preserved by `[I₁ diag(ϖ, 1, …, 1) I₁]`.
* `Representation.IsParahoricCompatible`: the parahoric compatibility predicate.
* `Representation.isParahoricCompatible_of_mem_parahoricEigenspace`:
  produces `IsParahoricCompatible` for a nonzero vector `y` in `ρ.parahoricEigenspace τ c`
  (when a unit `u` separates the blocks of `τ`) from an invariant anisotropic sesquilinear form
  and sorted pro-`p` Iwahori polynomial compatibility for `F, T : Aˣ`.
* `Representation.trace_mul_smul_aeval_doubleCosetOperator_eq`:
  for a line-stabilizer parahoric eigenspace (`χ u ≠ 0` and `(χ u) ^ b` distinct for `b : Fin N`,
  as holds whenever `(χ u) ^ N! ≠ 1`), parahoric compatibility on an invariant subspace `S` yields
  the Frobenius–Hecke trace identity
  `e.symm ((T₀ - 1) * M).trace • aeval U G y = e.symm (aeval F (G.map e) * (T₀ - 1) * M).trace • y`
  for every polynomial `G` and matrix `M`.

## References

* Adapted from `New.Patching.parahoricEigenspace` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` and `New.Patching.IsParahoricCompatible`,
  `New.Patching.isParahoricCompatible_galRep`, and
  `New.Patching.hecke_eq_frob_on_parahoricEigenspace` in
  `src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized from algebraic modular forms on definite unitary groups to arbitrary smooth
  representations of `GL_m(K)` and `L`-algebras.
-/

public section

open Matrix Polynomial WithZero

namespace Representation

section ParahoricEigenspace

variable {R K Γ₀ V m α : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [Fintype m] [LinearOrder m] [LinearOrder α]

/-- The **parahoric eigenspace** of a representation `ρ` of `GL_m(K)` for block labelling `τ` and
scalar function `c`: the submodule of pro-`p` Iwahori invariants on which every element `k` of
the parahoric subgroup `parahoricSubgroup τ 𝔪` acts by `c k`. -/
noncomputable def parahoricEigenspace (ρ : Representation R (GL m K) V)
    (τ : m → α) (c : GL m K → R) :
    Submodule R V :=
  invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) ⊓
    { carrier := {z : V | ∀ k ∈ (TauCeti.parahoricSubgroup τ
          (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
          (GeneralLinearGroup.map (algebraMap _ K)), ρ k z = c k • z}
      add_mem' := fun {x y} hx hy k hk ↦ by rw [map_add, hx k hk, hy k hk, smul_add]
      zero_mem' := fun k _ ↦ by simp
      smul_mem' := fun a x hx k hk ↦ by rw [map_smul, hx k hk, smul_comm] }

/-- Membership in `Representation.parahoricEigenspace`. -/
@[simp, grind =]
theorem mem_parahoricEigenspace_iff {ρ : Representation R (GL m K) V} {τ : m → α}
    {c : GL m K → R} {z : V} :
    z ∈ ρ.parahoricEigenspace τ c ↔
      z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
      ∀ k ∈ (TauCeti.parahoricSubgroup τ
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)), ρ k z = c k • z :=
  Iff.rfl

/-- The double coset operator `[I₁ diag(ϖ, 1, …, 1) I₁]` preserves the line-stabilizer parahoric
eigenspace. -/
theorem doubleCosetOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace [OrderBot m]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hP : TauCeti.HasUnitProOrder R
      ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) ≤ 1) (χ : K → R) {y : V}
    (hy : y ∈ ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
      (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥))) :
    ρ.doubleCosetOperator
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y ∈
        ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
          (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥)) := by
  rw [mem_parahoricEigenspace_iff] at hy ⊢
  refine ⟨?_, fun k hk ↦
    ρ.apply_doubleCosetOperator_diagGL_mulSingle_bot_of_mem_parahoricSubgroup hP hϖ χ hy.1 hy.2 hk⟩
  rw [← weightSpace_one] at hy ⊢
  exact ρ.doubleCosetOperator_apply_mem_weightSpace _ hy.1

end ParahoricEigenspace

section IsParahoricCompatible

variable {R L K Γ₀ V A m : Type*} [CommRing R] [CommRing L] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [AddCommGroup V] [Module R V]
  [Ring A] [Algebra L A] [Fintype m] [LinearOrder m]

/-- `ρ.IsParahoricCompatible hI δ e z ϖ d F T` states that elements `F, T` of an `L`-algebra `A`
behave as geometric Frobenius (associated to `ϖ`) and inertia matrices as seen by the vector `z`
of `ρ`:
* every polynomial over `L` vanishing at every `e (d i)` annihilates `T`,
* `F` and `T` commute, and
* there exist characters `θ i : Kˣ →* Rˣ` and a pro-`p` Iwahori exponent `ℓ` for
  `normalizedTorusChar δ θ` with `ℓ z ≠ 0` such that `∏ i, (X - C (e (θ i ϖ * d i ^ b)))`
  annihilates `F * T ^ b` for every `b : ℕ`. -/
structure IsParahoricCompatible (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (δ : Kˣ →* Rˣ) (e : R →+* L) (z : V) (ϖ : Kˣ) (d : m → R) (F T : A) : Prop where
  /-- Every polynomial over `L` vanishing at every `e (d i)` annihilates `T`. -/
  aeval_inertia_eq_zero : ∀ p : L[X], (∀ i : m, p.IsRoot (e (d i))) → aeval T p = 0
  /-- `F` and `T` commute. -/
  commute : Commute F T
  /-- There exist characters `θ i` with a pro-`p` Iwahori exponent not vanishing at `z` such that
  `∏ i, (X - C (e (θ i ϖ * d i ^ b)))` annihilates `F * T ^ b` for every `b : ℕ`. -/
  exists_characters :
    ∃ θ : m → Kˣ →* Rˣ,
      (∃ ℓ : V →ₗ[R] R,
        ρ.IsExponent ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) hI
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
            ((Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ))) ℓ ∧ ℓ z ≠ 0) ∧
      ∀ b : ℕ, aeval (F * T ^ b) (∏ i : m, (X - C (e ((θ i ϖ : R) * d i ^ b)))) = 0

end IsParahoricCompatible

section Producer

variable {K L V A α : Type*} [Field K] [Valued K ℤᵐ⁰] [Field L] [AddCommGroup V] [Module ℂ V]
  [Ring A] [Algebra L A] [LinearOrder α] {N : ℕ}

/-- **Parahoric compatibility from sorted Iwahori compatibility.**
Let `ρ` be a smooth complex representation of `GL_N(K)` with an invariant anisotropic sesquilinear
form `B`, uniformizer `ϖ`, unit `u`, and modulus character `δ`. Let `y ≠ 0` lie in
`ρ.parahoricEigenspace τ c` with finite-dimensional `I₁`-invariants in its cyclic subrepresentation,
such that `c (diag(mulSingle i u)) = c (diag(mulSingle k u))` forces `τ i = τ k`. Given `F, T : Aˣ`
such that `T` and the commutator `F * T * F⁻¹ * T⁻¹` each vanish on a separable splitting
polynomial over `L`, and every sorted pro-`p` Iwahori eigenvector `z` in the cyclic
subrepresentation of `y` with eigencharacter `normalizedTorusChar δ ξ` supplies annihilating
polynomials for `T`, `F * T * F⁻¹ * T⁻¹`, and `F * T ^ b`, the matrices `(F : A)` and `(T : A)`
are parahoric compatible with `(y, ϖ, fun i ↦ c (diag(mulSingle i u)))`. -/
theorem isParahoricCompatible_of_mem_parahoricEigenspace
    (ρ : Representation ℂ (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder ℂ
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (δ : Kˣ →* ℂˣ) (e : ℂ →+* L) {ϖ u : Kˣ}
    (hϖ : Valued.v (ϖ : K) = exp (-1)) (hu : Valued.v (u : K) = 1)
    (hδ_one : ∀ ε : Kˣ, Valued.v (ε : K) = 1 → δ ε = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : ℂ) * (δ ϖ : ℂ) = 1)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ g v w, B (ρ g v) (ρ g w) = B v w)
    (hB_aniso : ∀ v, v ≠ 0 → B v v ≠ 0)
    {y : V} (hy_ne : y ≠ 0)
    [Module.Finite ℂ ((ρ.cyclicSubrepresentation y).toSubmodule.submoduleOf (invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)))]
    (τ : Fin N → α) (c : GL (Fin N) K → ℂ)
    (hy_par : y ∈ ρ.parahoricEigenspace τ c)
    (h_blocks : ∀ i k : Fin N,
      c (GeneralLinearGroup.diagonal (Pi.mulSingle i u)) =
        c (GeneralLinearGroup.diagonal (Pi.mulSingle k u)) → τ i = τ k)
    {F T : Aˣ}
    (hT_sep : ∃ S : L[X], S.Separable ∧ S.Splits ∧ aeval (T : A) S = 0)
    (hC_sep : ∃ S : L[X], S.Separable ∧ S.Splits ∧ aeval ((F * T * F⁻¹ * T⁻¹ : Aˣ) : A) S = 0)
    (h_compat : ∀ (ξ : Fin N → Kˣ →* ℂˣ),
      Antitone (fun i ↦ ‖(ξ i ϖ : ℂ)‖) →
      (∃ z ∈ ρ.cyclicSubrepresentation y, z ≠ 0 ∧
        z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N)
          (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
        ∀ t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N),
          ρ.uOperator _ hI t z =
            (Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
              ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ ξ)) t • z) →
      aeval (T : A) (∏ i : Fin N, (X - C (e (ξ i u : ℂ)))) = 0 ∧
      aeval ((F * T * F⁻¹ * T⁻¹ : Aˣ) : A) (∏ _i : Fin N, (X - 1 : L[X])) = 0 ∧
      ∀ b : ℕ, aeval ((F : A) * (T : A) ^ b) (∏ i : Fin N, (X - C (e (ξ i (ϖ * u ^ b) : ℂ)))) = 0) :
    ρ.IsParahoricCompatible hI δ e y ϖ
      (fun i : Fin N ↦ c (GeneralLinearGroup.diagonal (Pi.mulSingle i u))) (F : A) (T : A) := by
  obtain ⟨hy_inv, hy_P⟩ := mem_parahoricEigenspace_iff.mp hy_par
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨θ, h_exp, hθ, σ, h_anti, z, hz_mem, hz_ne, hz_inv, hz_eig⟩ :=
    ρ.exists_antitone_normalizedTorusChar_uOperator_eigenvector (hI := hI) δ hϖ hδ_one hδ_unif
      B hB hB_aniso hy_inv hy_ne (fun t ↦ c (GeneralLinearGroup.diagonal t))
      (fun t ht ↦ hy_P _ <| Subgroup.mem_map.mpr ⟨GeneralLinearGroup.diagonal fun i ↦
        𝒪.unitGroupMulEquiv ⟨t i, (Valuation.mem_unitGroup_iff (v := Valued.v) (x := t i)).mpr
          (ht i)⟩,
        (TauCeti.mem_parahoricSubgroup _ _).mpr fun i j hij ↦ by simp [ne_of_apply_ne τ hij.ne],
        by ext i j; by_cases hij : i = j <;> simp [hij]⟩)
      (fun σ hσ ↦ ⟨c (TauCeti.permutationGL σ), hy_P _ <| Subgroup.mem_map.mpr
        ⟨TauCeti.permutationGL σ, (TauCeti.mem_parahoricSubgroup _ _).mpr fun i j hij ↦ by
          have hne : σ.symm i ≠ j := fun h ↦
            hij.ne (by rw [← h, h_blocks (σ.symm i) i (by simpa using hσ (σ.symm i) u hu)])
          simp [TauCeti.permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hne],
          TauCeti.map_permutationGL (algebraMap 𝒪 K) σ⟩⟩)
  obtain ⟨hT_kill, hC_kill, hFT_kill⟩ := h_compat (θ ∘ σ) h_anti ⟨z, hz_mem, hz_ne, hz_inv, hz_eig⟩
  obtain ⟨S₁, hS₁_sep, hS₁_split, hS₁_eval⟩ := hT_sep
  obtain ⟨S₂, hS₂_sep, hS₂_split, hS₂_eval⟩ := hC_sep
  refine ⟨fun p hp ↦ ?_, ?_, θ, h_exp, fun b ↦ ?_⟩
  · refine TauCeti.Polynomial.aeval_eq_zero_of_isRoot_of_splits_of_separable hS₁_sep hS₁_split
      hS₁_eval hT_kill fun x hx ↦ ?_
    simp only [IsRoot, eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      eval_sub, eval_X, eval_C, sub_eq_zero, Function.comp_apply] at hx
    obtain ⟨i, rfl⟩ := hx
    simpa only [hθ (σ i) u hu] using hp (σ i)
  · have h_one : aeval ((F * T * F⁻¹ * T⁻¹ : Aˣ) : A) (X - 1 : L[X]) = 0 :=
      TauCeti.Polynomial.aeval_eq_zero_of_isRoot_of_splits_of_separable hS₂_sep hS₂_split
        hS₂_eval hC_kill fun x hx ↦ by
          simp only [IsRoot, eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
            eval_sub, eval_X, eval_one, sub_eq_zero] at hx
          obtain ⟨_, rfl⟩ := hx
          simp [IsRoot]
    have h_eq_one : (F * T * F⁻¹ * T⁻¹ : Aˣ) = 1 :=
      Units.ext (by simpa [sub_eq_zero] using h_one)
    exact congrArg Units.val (show (F * T : Aˣ) = T * F by
      rw [← one_mul (T * F), ← h_eq_one]; group)
  · rw [show ∏ i : Fin N, (X - C (e ((θ i ϖ : ℂ) *
        c (GeneralLinearGroup.diagonal (Pi.mulSingle i u)) ^ b))) =
        ∏ i : Fin N, (X - C (e (((θ ∘ σ) i (ϖ * u ^ b) : ℂ)))) by
      rw [← Equiv.prod_comp σ]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp only [Function.comp_apply, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
          hθ (σ i) u hu]]
    exact hFT_kill b

end Producer

section Consumer

variable {R L K Γ₀ V n : Type*} [Field R] [Field L] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [AddCommGroup V] [Module R V]
  [Fintype n] [DecidableEq n] {N : ℕ} [NeZero N]

/-- **Frobenius–Hecke trace identity on a line-stabilizer parahoric eigenspace.**
Let `ρ` be a smooth `R`-linear representation of `GL_N(K)` with an `R`-submodule `S` preserved by
the pro-`p` Iwahori double coset operator `U = [I₁ diag(ϖ, 1, …, 1) I₁]`. Suppose the
line-stabilizer parahoric subgroup `P` is compact with invertible pro-order in `R`, `χ : K → R`
satisfies `χ u ≠ 0` with pairwise distinct powers `(χ u) ^ b` for `b : Fin N`, and every nonzero
vector `z` in `S ∩ ρ.parahoricEigenspace (fun i ↦ decide (i = 0)) (fun k ↦ χ (k 0 0))` is
parahoric compatible with `(F, T₀)` at `(ϖ, fun i ↦ χ (diag(mulSingle i u) 0 0))`. Then for every
`y ∈ S ∩ ρ.parahoricEigenspace ...`, every polynomial `G : R[X]`, and every matrix
`M : Matrix n n L`,
`e.symm ((T₀ - 1) * M).trace • aeval U G y = e.symm (aeval F (G.map e) * (T₀ - 1) * M).trace • y`.
-/
theorem trace_mul_smul_aeval_doubleCosetOperator_eq
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : Fin N ↦ decide (i = 0))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hP : TauCeti.HasUnitProOrder R
      ((TauCeti.parahoricSubgroup (fun i : Fin N ↦ decide (i = 0))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (δ : Kˣ →* Rˣ) (e : R ≃+* L) {ϖ u : Kˣ}
    (hϖ_lt : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (hδ : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (S : Submodule R V)
    (hSU : ∀ v ∈ S, ρ.doubleCosetOperator
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      (GeneralLinearGroup.diagonal (Pi.mulSingle 0 ϖ)) v ∈ S)
    (χ : K → R) (hχ : χ (u : K) ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin N ↦ χ (u : K) ^ b.val)
    {F T₀ : Matrix n n L}
    (hcompat : ∀ z ∈ S ⊓ ρ.parahoricEigenspace (fun i : Fin N ↦ decide (i = 0))
        (fun k ↦ χ ((k : Matrix (Fin N) (Fin N) K) 0 0)), z ≠ 0 →
      have : CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) :=
        Subgroup.compactSpace_of_le_of_isOpen_subgroupOf
          (Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot)
          (Subgroup.subgroupOf_isOpen _ _ (TauCeti.isOpen_map_iwahoriOne (K := K) (m := Fin N)))
      ρ.IsParahoricCompatible
        (hP.of_le_of_isOpen_subgroupOf
          (Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot)
          (Subgroup.subgroupOf_isOpen _ _ (TauCeti.isOpen_map_iwahoriOne (K := K) (m := Fin N))))
        δ e.toRingHom z ϖ
        (fun i : Fin N ↦ χ ((GeneralLinearGroup.diagonal (Pi.mulSingle i u) :
          Matrix (Fin N) (Fin N) K) 0 0)) F T₀)
    {y : V} (hyS : y ∈ S)
    (hyP : y ∈ ρ.parahoricEigenspace (fun i : Fin N ↦ decide (i = 0))
      (fun k ↦ χ ((k : Matrix (Fin N) (Fin N) K) 0 0)))
    (G : R[X]) (M : Matrix n n L) :
    let U := ρ.doubleCosetOperator
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      (GeneralLinearGroup.diagonal (Pi.mulSingle 0 ϖ))
    e.symm ((T₀ - 1) * M).trace • aeval U G y =
      e.symm (aeval F (G.map e.toRingHom) * (T₀ - 1) * M).trace • y := by
  intro U
  have : CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) :=
    Subgroup.compactSpace_of_le_of_isOpen_subgroupOf
      (Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot)
      (Subgroup.subgroupOf_isOpen _ _ (TauCeti.isOpen_map_iwahoriOne (K := K) (m := Fin N)))
  have hϖ_le : Valued.v (ϖ : K) ≤ 1 :=
    ((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_one_iff_le_one).mpr
      hϖ_lt.le
  refine Matrix.trace_mul_smul_aeval_eq_of_trace_mul_smul_apply_eq e U y F (T₀ - 1) M
    (fun B ↦ ?_) G
  let z : V := e.symm (B * (T₀ - 1) * M).trace • U y - e.symm (B * F * (T₀ - 1) * M).trace • y
  refine eq_of_sub_eq_zero (by_contra fun hz_ne : z ≠ 0 ↦ ?_)
  have hz : z ∈ S ⊓ ρ.parahoricEigenspace (fun i : Fin N ↦ decide (i = 0))
      (fun k ↦ χ ((k : Matrix (Fin N) (Fin N) K) 0 0)) :=
    sub_mem (Submodule.smul_mem _ _ ⟨hSU y hyS,
      ρ.doubleCosetOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace hP hϖ_le χ hyP⟩)
      (Submodule.smul_mem _ _ ⟨hyS, hyP⟩)
  have hχ_one : χ 1 = 1 :=
    smul_left_injective R hz_ne
      (by simpa using ((mem_parahoricEigenspace_iff.mp hz.2).2 1 (one_mem _)).symm)
  let d : Fin N → R :=
    fun i ↦ χ ((GeneralLinearGroup.diagonal (Pi.mulSingle i u) : Matrix (Fin N) (Fin N) K) 0 0)
  have hd_ne (i : Fin N) (hi : i ≠ 0) : d i = 1 := by
    simp [d, Pi.mulSingle_eq_of_ne hi.symm, hχ_one]
  obtain ⟨hT_roots, hcomm, θ, ⟨ℓ, hℓ, hℓz⟩, hFT_roots⟩ := hcompat z hz hz_ne
  have hℓU : ℓ (U y) = (θ 0 ϖ : R) * ℓ y :=
    hℓ.map_doubleCosetOperator_diagGL_mulSingle_bot_apply hϖ_lt hϖ_max hδ
      (fun t ht ↦ by simp) (mem_parahoricEigenspace_iff.mp hyP).1
  have hT_semi : (T₀ - 1) * T₀ = e (d 0) • (T₀ - 1) := by
    have h_ev := hT_roots ((X - 1) * (X - C (e (d 0)))) fun i ↦ by
      by_cases hi : i = 0 <;> simp [IsRoot, d, hi, hχ_one]
    simpa [mul_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one] using h_ev
  have hFT : F * (T₀ - 1) = e (θ 0 ϖ : R) • (T₀ - 1) :=
    TauCeti.mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero
      (α := fun i : Fin N ↦ e (θ i ϖ : R)) (d := fun i : Fin N ↦ e (d i))
      (fun i hi ↦ by simp [hd_ne i hi]) (by simpa [d] using hχ)
      (fun a b hab ↦ hζ_inj (e.injective (by simpa [d, ← map_pow] using hab)))
      (fun i _ ↦ by simp) hcomm hT_semi
      (fun b ↦ by
        simpa only [d, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow] using
          hFT_roots b.val)
  have htr : e.symm (B * F * (T₀ - 1) * M).trace =
      e.symm (B * (T₀ - 1) * M).trace * (θ 0 ϖ : R) := by
    rw [show B * F * (T₀ - 1) * M = e (θ 0 ϖ : R) • (B * (T₀ - 1) * M) by
      rw [mul_assoc B F (T₀ - 1), hFT, mul_smul_comm, smul_mul_assoc],
      Matrix.trace_smul, smul_eq_mul, map_mul, e.symm_apply_apply, mul_comm]
  exact hℓz (by
    rw [map_sub, map_smul, map_smul, hℓU, htr, smul_eq_mul, smul_eq_mul, ← mul_assoc, sub_self])

end Consumer

end Representation
