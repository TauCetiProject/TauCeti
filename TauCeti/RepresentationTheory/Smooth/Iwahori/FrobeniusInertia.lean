/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.FirstDiagonal
public import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Sorted
public import TauCeti.RepresentationTheory.Smooth.UOperator.Eigenspace
public import TauCeti.Topology.Algebra.Group.Subgroup

import TauCeti.Algebra.Polynomial.Eval.SemiconjScalar
import TauCeti.Algebra.Polynomial.SeparableKer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
import TauCeti.LinearAlgebra.Matrix.Trace.PolynomialAction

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

* `Representation.IsParahoricCompatible`: the parahoric compatibility predicate.
* `Representation.isParahoricCompatible_of_mem_parahoricEigenspace`:
  produces `IsParahoricCompatible` for a nonzero vector `y` in `ρ.parahoricEigenspace τ c`
  (when the diagonal unit characters of `c` separate the blocks of `τ`) from an invariant
  anisotropic sesquilinear form and sorted pro-`p` Iwahori polynomial compatibility for
  `F, T : Aˣ`.
* `Representation.trace_mul_smul_aeval_doubleCosetOperator_eq`:
  for a line-stabilizer parahoric eigenspace (`χ u ≠ 0` and `(χ u) ^ b` distinct for
  `b : Fin (Fintype.card m)`), parahoric compatibility on a submodule `S` containing `y` and `U y`
  yields the Frobenius–Hecke trace identity
  `e.symm ((T₀ - 1) * M).trace • aeval U G y = e.symm (aeval F (G.map e) * (T₀ - 1) * M).trace • y`
  for every polynomial `G` and matrix `M`.

## References

* Adapted from `New.Patching.IsParahoricCompatible`, `New.Patching.isParahoricCompatible_galRep`,
  and `New.Patching.hecke_eq_frob_on_parahoricEigenspace` in
  `src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized from algebraic modular forms on definite unitary groups to arbitrary smooth
  representations of `GL_m(K)` and `L`-algebras.
-/

public section

open Matrix Polynomial WithZero

namespace Representation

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

/-- A diagonal matrix in `GL_m(K)` whose entries all have valuation `1` lies in the image of any
parahoric subgroup `parahoricSubgroup τ 𝔪`. -/
private theorem diagGL_mem_map_parahoricSubgroup_of_valued_eq_one {K Γ₀ m α : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [Fintype m] [DecidableEq m] [LinearOrder α]
    (τ : m → α) {t : m → Kˣ} (ht : ∀ i, Valued.v (t i : K) = 1) :
    GeneralLinearGroup.diagonal t ∈
      (TauCeti.parahoricSubgroup τ
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  refine Subgroup.mem_map.mpr ⟨GeneralLinearGroup.diagonal fun i ↦
    𝒪.unitGroupMulEquiv ⟨t i, (Valuation.mem_unitGroup_iff (v := Valued.v) (x := t i)).mpr (ht i)⟩,
    TauCeti.leviSubgroup_le_parahoricSubgroup τ _ (TauCeti.diagGL_mem_leviSubgroup τ _), ?_⟩
  rw [TauCeti.map_diagGL]
  refine congrArg GeneralLinearGroup.diagonal (funext fun i ↦ Units.ext ?_)
  simp [Units.coe_map, ValuationSubring.coe_unitGroupMulEquiv_apply]

/-- Transport `TauCeti.mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero` from `Fin N` to an
arbitrary finite index type `m` with a distinguished element `i₀`. -/
private theorem mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero_at {R A m : Type*}
    [CommRing R] [IsDomain R] [Ring A] [Algebra R A] [Module.IsTorsionFree R A] [Fintype m]
    (i₀ : m) {F T : A} {α d : m → R} (hd : ∀ i : m, i ≠ i₀ → d i = 1) (hd_ne : d i₀ ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin (Fintype.card m) ↦ d i₀ ^ b.val)
    (hα : ∀ i : m, i ≠ i₀ → α i ≠ 0) (hFT : Commute F T)
    (hT : (T - 1) * T = d i₀ • (T - 1))
    (hF : ∀ b : Fin (Fintype.card m),
      aeval (F * T ^ b.val) (∏ i : m, (X - C (α i * d i ^ b.val))) = 0) :
    F * (T - 1) = α i₀ • (T - 1) := by
  have : Nonempty m := ⟨i₀⟩
  have : NeZero (Fintype.card m) := ⟨Fintype.card_ne_zero⟩
  classical
  let e₀ : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let em : Fin (Fintype.card m) ≃ m := e₀.trans (Equiv.swap (e₀ 0) i₀)
  have h_em : em 0 = i₀ := Equiv.swap_apply_left (e₀ 0) i₀
  simpa only [h_em] using TauCeti.mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero
    (α := fun i ↦ α (em i)) (d := fun i ↦ d (em i))
    (fun i hi ↦ hd (em i) (by rwa [← h_em, ne_eq, EmbeddingLike.apply_eq_iff_eq]))
    (by simpa [h_em] using hd_ne) (by simpa [h_em] using hζ_inj)
    (fun i hi ↦ hα (em i) (by rwa [← h_em, ne_eq, EmbeddingLike.apply_eq_iff_eq]))
    hFT (by simpa [h_em] using hT)
    (fun b ↦ by
      rw [Fintype.prod_equiv em (fun i ↦ X - C (α (em i) * d (em i) ^ b.val))
        (fun i ↦ X - C (α i * d i ^ b.val)) fun _ ↦ rfl]
      exact hF b)

section Producer

variable {K L V A α : Type*} [Field K] [Valued K ℤᵐ⁰] [Field L] [AddCommGroup V] [Module ℂ V]
  [Ring A] [Algebra L A] [LinearOrder α] {N : ℕ}

/-- **Parahoric compatibility from sorted Iwahori compatibility.**
Let `ρ` be a smooth complex representation of `GL_N(K)` with an invariant anisotropic sesquilinear
form `B`, uniformizer `ϖ`, unit `u`, and modulus character `δ`. Let `y ≠ 0` lie in
`ρ.parahoricEigenspace τ c` with finite-dimensional `I₁`-invariants in its cyclic subrepresentation,
such that equal diagonal unit characters `ε ↦ c (diag(mulSingle i ε))` force `τ i = τ k`. Given
`F, T : Aˣ` such that `T` and the commutator `F * T * F⁻¹ * T⁻¹` each vanish on a squarefree
polynomial over `L`, and every sorted pro-`p` Iwahori eigenvector `z` in the cyclic
subrepresentation of `y` with eigencharacter `normalizedTorusChar δ ξ` supplies annihilating
polynomials for `T`, `F * T * F⁻¹ * T⁻¹`, and `F * T ^ b`, the elements `(F : A)` and `(T : A)`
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
      (∀ ε : Kˣ, Valued.v (ε : K) = 1 →
        c (GeneralLinearGroup.diagonal (Pi.mulSingle i ε)) =
          c (GeneralLinearGroup.diagonal (Pi.mulSingle k ε))) → τ i = τ k)
    {F T : Aˣ}
    (hT_sqf : ∃ S : L[X], Squarefree S ∧ aeval (T : A) S = 0)
    (hC_sqf : ∃ S : L[X], Squarefree S ∧ aeval ((F * T * F⁻¹ * T⁻¹ : Aˣ) : A) S = 0)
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
      (fun _ ht ↦ hy_P _ (diagGL_mem_map_parahoricSubgroup_of_valued_eq_one τ ht))
      (fun σ hσ ↦ ⟨c (TauCeti.permutationGL σ), hy_P _ <| Subgroup.mem_map.mpr
        ⟨TauCeti.permutationGL σ,
          TauCeti.leviSubgroup_le_parahoricSubgroup τ _
            (TauCeti.permutationGL_mem_leviSubgroup fun i ↦ (h_blocks i (σ i) (hσ i)).symm),
          TauCeti.map_permutationGL (algebraMap 𝒪 K) σ⟩⟩)
  obtain ⟨hT_kill, hC_kill, hFT_kill⟩ := h_compat (θ ∘ σ) h_anti ⟨z, hz_mem, hz_ne, hz_inv, hz_eig⟩
  obtain ⟨S₁, hS₁_sqf, hS₁_eval⟩ := hT_sqf
  obtain ⟨S₂, hS₂_sqf, hS₂_eval⟩ := hC_sqf
  refine ⟨fun p hp ↦ ?_, ?_, θ, h_exp, fun b ↦ ?_⟩
  · refine TauCeti.Polynomial.aeval_eq_zero_of_aeval_pow_eq_zero_of_squarefree hS₁_sqf hS₁_eval
      (n := N) ?_
    have hdvd : (∏ i : Fin N, (X - C (e ((θ ∘ σ) i u : ℂ)))) ∣ p ^ N := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun i ↦ X - C (e ((θ ∘ σ) i u : ℂ)))
          (fun _ ↦ p) fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr (by
            simpa only [Function.comp_apply, hθ (σ i) u hu] using hp (σ i))
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hT_kill
  · have h_one : aeval ((F * T * F⁻¹ * T⁻¹ : Aˣ) : A) (X - 1 : L[X]) = 0 :=
      TauCeti.Polynomial.aeval_eq_zero_of_aeval_pow_eq_zero_of_squarefree hS₂_sqf hS₂_eval
        (n := N)
        (by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hC_kill)
    have h_eq_one : (F * T * F⁻¹ * T⁻¹ : Aˣ) = 1 :=
      Units.ext (by simpa [sub_eq_zero] using h_one)
    exact Commute.units_val_iff.mpr (commutatorElement_eq_one_iff_commute.mp (by
      rw [commutatorElement_def]; exact h_eq_one))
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

variable {R L K Γ₀ V m n : Type*} [CommRing R] [IsDomain R] [CommRing L] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [AddCommGroup V] [Module R V]
  [Fintype m] [LinearOrder m] [OrderBot m] [Fintype n] [DecidableEq n]

local instance [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
    (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
    (GeneralLinearGroup.map (algebraMap _ K)))] :
    CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) :=
  Subgroup.compactSpace_of_le_of_isOpen_subgroupOf
    (Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot)
    (Subgroup.subgroupOf_isOpen _ _ (TauCeti.isOpen_map_iwahoriOne (K := K) (m := m)))

/-- **Frobenius–Hecke trace identity on a line-stabilizer parahoric eigenspace.**
Let `ρ` be a smooth `R`-linear representation of `GL_m(K)` over an integral domain `R`, let
`e : R ≃+* L` be a ring isomorphism to a commutative ring `L`, let `ϖ` be a uniformizer of `K`
and `δ : Kˣ →* Rˣ` a character normalized by `q * δ ϖ = 1`, where `q` is the residue cardinality,
and let `U = [I₁ diag(ϖ, 1, …, 1) I₁]` be the pro-`p` Iwahori double coset operator. Suppose the
line-stabilizer parahoric subgroup `P` is compact with invertible pro-order in `R`, `χ : K → R`
satisfies `χ u ≠ 0` with pairwise distinct powers `(χ u) ^ b` for `b : Fin (Fintype.card m)`,
`S` is an `R`-submodule of `V` such that every nonzero vector `z` in
`S ∩ ρ.parahoricEigenspace (fun i ↦ decide (i = ⊥)) (fun k ↦ χ (k ⊥ ⊥))` is parahoric compatible
with `(F, T₀)` at `(ϖ, fun i ↦ χ (diag(mulSingle i u) ⊥ ⊥))`, and `y` lies in `S` and the
parahoric eigenspace with `U y ∈ S`. Then for every polynomial `G : R[X]` and every matrix
`M : Matrix n n L`,
`e.symm ((T₀ - 1) * M).trace • aeval U G y = e.symm (aeval F (G.map e) * (T₀ - 1) * M).trace • y`.
-/
theorem trace_mul_smul_aeval_doubleCosetOperator_eq
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hP : TauCeti.HasUnitProOrder R
      ((TauCeti.parahoricSubgroup (fun i : m ↦ decide (i = ⊥))
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (δ : Kˣ →* Rˣ) (e : R ≃+* L) {ϖ u : Kˣ}
    (hϖ_lt : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (hδ : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (S : Submodule R V) {y : V} (hyS : y ∈ S)
    (hUy : ρ.doubleCosetOperator
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) y ∈ S)
    (χ : K → R) (hχ : χ (u : K) ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin (Fintype.card m) ↦ χ (u : K) ^ b.val)
    {F T₀ : Matrix n n L}
    (hcompat : ∀ z ∈ S ⊓ ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
        (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥)), z ≠ 0 →
      ρ.IsParahoricCompatible
        (hP.of_le_of_isOpen_subgroupOf
          (Subgroup.map_mono TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot)
          (Subgroup.subgroupOf_isOpen _ _ (TauCeti.isOpen_map_iwahoriOne (K := K) (m := m))))
        δ e.toRingHom z ϖ
        (fun i : m ↦ χ ((GeneralLinearGroup.diagonal (Pi.mulSingle i u) :
          Matrix m m K) ⊥ ⊥)) F T₀)
    (hyP : y ∈ ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
      (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥)))
    (G : R[X]) (M : Matrix n n L) :
    let U := ρ.doubleCosetOperator
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))
    e.symm ((T₀ - 1) * M).trace • aeval U G y =
      e.symm (aeval F (G.map e.toRingHom) * (T₀ - 1) * M).trace • y := by
  intro U
  let : IsDomain L := e.symm.injective.isDomain e.symm
  have hϖ_le : Valued.v (ϖ : K) ≤ 1 :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_one_iff_le_one.2 hϖ_lt.le
  refine Matrix.trace_mul_smul_aeval_eq_of_trace_mul_smul_apply_eq e U y F (T₀ - 1) M (fun B ↦ ?_) G
  let z : V := e.symm (B * (T₀ - 1) * M).trace • U y - e.symm (B * F * (T₀ - 1) * M).trace • y
  refine eq_of_sub_eq_zero (by_contra fun hz_ne : z ≠ 0 ↦ ?_)
  have hz : z ∈ S ⊓ ρ.parahoricEigenspace (fun i : m ↦ decide (i = ⊥))
      (fun k ↦ χ ((k : Matrix m m K) ⊥ ⊥)) :=
    sub_mem (Submodule.smul_mem _ _ ⟨hUy,
      ρ.doubleCosetOperator_diagGL_mulSingle_bot_mem_parahoricEigenspace hP hϖ_le χ hyP⟩)
      (Submodule.smul_mem _ _ ⟨hyS, hyP⟩)
  obtain ⟨hT_roots, hcomm, θ, ⟨ℓ, hℓ, hℓz⟩, hFT_roots⟩ := hcompat z hz hz_ne
  have hχ_one : χ 1 = 1 := mul_right_cancel₀ hℓz <| by
    simpa [smul_eq_mul] using
      congrArg ℓ ((mem_parahoricEigenspace_iff.mp hz.2).2 1 (one_mem _)).symm
  let d : m → R := fun i ↦ χ ((GeneralLinearGroup.diagonal (Pi.mulSingle i u) : Matrix m m K) ⊥ ⊥)
  have hd_ne (i : m) (hi : i ≠ ⊥) : d i = 1 := by simp [d, Pi.mulSingle_eq_of_ne hi.symm, hχ_one]
  have hℓU : ℓ (U y) = (θ ⊥ ϖ : R) * ℓ y :=
    hℓ.map_doubleCosetOperator_diagGL_mulSingle_bot_apply hϖ_lt hϖ_max hδ
      (fun t ht ↦ by simp) (mem_parahoricEigenspace_iff.mp hyP).1
  have hT_semi : (T₀ - 1) * T₀ = e (d ⊥) • (T₀ - 1) := by
    have h_ev := hT_roots ((X - 1) * (X - C (e (d ⊥)))) fun i ↦ by
      by_cases hi : i = ⊥ <;> simp [IsRoot, d, hi, hχ_one]
    simpa [mul_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one] using h_ev
  have hFT : F * (T₀ - 1) = e (θ ⊥ ϖ : R) • (T₀ - 1) :=
    mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero_at ⊥
      (α := fun i ↦ e (θ i ϖ : R)) (d := fun i ↦ e (d i))
      (fun i hi ↦ by simp [hd_ne i hi]) (by simpa [d] using hχ)
      (fun a b hab ↦ hζ_inj (e.injective (by simpa [d, ← map_pow] using hab)))
      (fun i _ ↦ by simp) hcomm hT_semi
      (fun b ↦ by simpa only [d, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow]
        using hFT_roots b.val)
  have htr : e.symm (B * F * (T₀ - 1) * M).trace =
      e.symm (B * (T₀ - 1) * M).trace * (θ ⊥ ϖ : R) := by
    rw [show B * F * (T₀ - 1) * M = e (θ ⊥ ϖ : R) • (B * (T₀ - 1) * M) by
      rw [mul_assoc B F (T₀ - 1), hFT, mul_smul_comm, smul_mul_assoc],
      Matrix.trace_smul, smul_eq_mul, map_mul, e.symm_apply_apply, mul_comm]
  exact hℓz (by
    rw [map_sub, map_smul, map_smul, hℓU, htr, smul_eq_mul, smul_eq_mul, ← mul_assoc, sub_self])

end Consumer

end Representation
