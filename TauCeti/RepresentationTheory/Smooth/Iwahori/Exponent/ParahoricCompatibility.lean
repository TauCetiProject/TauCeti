/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusChar
public import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.FirstDiagonal

import TauCeti.Algebra.Polynomial.Eval.SemiconjScalar
import TauCeti.Algebra.Polynomial.Eval.SemilinearFunctional

/-!
# Parahoric compatibility and Frobenius–Hecke identities

Let `K` be a valued field with valuation subring `𝒪` and uniformizer `ϖ`, `I₁ ⊆ GL_m(K)` the
pro-`p` Iwahori subgroup, and `ρ` a smooth `R`-linear representation of `GL_m(K)` on `V`. Given a
ring homomorphism `e : R →+* L` and an `L`-algebra `A`, two elements `F, T : A` are
*parahoric-compatible* with a vector `z : V` and diagonal scalars `d : m → R`
(`Representation.IsParahoricCompatible`) if:

* every polynomial over `L` vanishing at all `e (d i)` annihilates `T`;
* `F` and `T` commute; and
* there are characters `θ : m → Kˣ →* Rˣ` and a pro-`p` Iwahori exponent `ℓ : V →ₗ[R] R` for the
  normalized torus character `TauCeti.normalizedTorusChar δ θ` with `ℓ z ≠ 0` such that
  `∏ i, (X - C (e (θ i ϖ * d i ^ b)))` annihilates `F * T ^ b` for every `b : ℕ`.

When `L` is an integral domain (`[IsDomain L]`), `A` is torsion-free over `L`
(`[Module.IsTorsionFree L A]`), and `d` separates the bottom coordinate `⊥` from the others
(`e (d i) = 1` for `i ≠ ⊥`, `e (d ⊥) ≠ 0`, and the first `#m` powers of `e (d ⊥)` are distinct —
for instance when `e (d ⊥) ^ (#m)! ≠ 1`, by
`IsLeftRegular.injective_pow_fin_of_pow_factorial_ne_one`),
parahoric compatibility forces `F * (T - 1) = e (θ ⊥ ϖ) • (T - 1)`
(`Representation.IsParahoricCompatible.exists_exponent_mul_sub_one_eq_smul_sub_one`).

When moreover `[Algebra R L] [Algebra R A] [IsScalarTower R L A]`, `ϖ` is a uniformizer,
`(Nat.card (ResidueField 𝒪) : R) * δ ϖ = 1`, `y` is fixed by `I₁`, `U = [I₁ diag(ϖ, 1, …, 1) I₁]`,
`φ : A →ₗ[R] R` is an `R`-linear functional, and every nonzero discrepancy
`φ (b * (T - 1)) • U y - φ (b * F * (T - 1)) • y` (as `b : A` varies) is parahoric-compatible with
`(F, T)` for `d`, combining scalar extraction with the action of `U` through an exponent yields
the polynomial Hecke–Frobenius identity `φ (b * (T - 1)) • aeval U G y =
φ (b * aeval F G * (T - 1)) • y`
(`Representation.smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`). Specializing to a
ring equivalence `e : R ≃+* L` and `F, T, M : Matrix n n L` yields the trace-weighted identity
`e.symm ((T - 1) * M).trace • aeval U G y = e.symm (aeval F (G.map e) * (T - 1) * M).trace • y`
when every nonzero discrepancy
`e.symm (B * (T - 1) * M).trace • U y - e.symm (B * F * (T - 1) * M).trace • y` is
parahoric-compatible with `(F, T)` for `d`
(`Representation.trace_mul_smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`).

## Main definitions

* `Representation.IsParahoricCompatible`: compatibility of a commuting pair `(F, T)` with a vector
  `z` of a smooth representation of `GL_m(K)` via pro-`p` Iwahori exponents.

## Main results

* `Representation.IsParahoricCompatible.trivial`: witness on the trivial representation.
* `Representation.IsParahoricCompatible.exists_exponent_mul_sub_one_eq_smul_sub_one`:
  extracting `F * (T - 1) = e (θ ⊥ ϖ) • (T - 1)` from parahoric compatibility when `e (d i) = 1`
  for `i ≠ ⊥`.
* `Representation.smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`:
  polynomial comparison between `[I₁ diag(ϖ, 1, …, 1) I₁]` and `F` along an `R`-linear functional.
* `Representation.trace_mul_smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`:
  specialization to matrix traces via a ring equivalence `e : R ≃+* L`.

## Provenance

Adapted from `New.Patching.IsParahoricCompatible` and the `IsParahoricCompatible`-to-trace-identity
step of `New.Patching.hecke_eq_frob_on_parahoricEigenspace` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), generalized to
arbitrary valued fields, coefficient rings, and torsion-free algebras.
-/

public section

open IsLocalRing Matrix Polynomial

namespace Representation

section Definition

variable {R L A K Γ₀ V m : Type*} [CommRing R] [CommRing L] [Ring A] [Algebra L A]
  [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [AddCommGroup V] [Module R V] [Fintype m] [LinearOrder m]

/-- `IsParahoricCompatible ρ hI δ e z ϖ d F T` states that `F, T : A` behave as Frobenius and
inertia operators seen by the vector `z` of a smooth representation `ρ` of `GL_m(K)`: `F` and `T`
commute, `T` is killed by every polynomial vanishing at all `e (d i)`, and there are characters
`θ : m → Kˣ →* Rˣ` with a pro-`p` Iwahori exponent `ℓ` for `normalizedTorusChar δ θ` not vanishing
at `z` such that `∏ i, (X - C (e (θ i ϖ * d i ^ b)))` kills `F * T ^ b` for every `b : ℕ`. -/
structure IsParahoricCompatible
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (δ : Kˣ →* Rˣ) (e : R →+* L)
    (z : V) (ϖ : Kˣ) (d : m → R) (F T : A) : Prop where
  /-- Every polynomial over `L` vanishing at all `e (d i)` annihilates `T`. -/
  aeval_inertia_eq_zero :
    ∀ p : L[X], (∀ i : m, p.IsRoot (e (d i))) → aeval T p = 0
  /-- `F` and `T` commute. -/
  commute : Commute F T
  /-- There are characters `θ i` with an exponent `ℓ` for `normalizedTorusChar δ θ` not vanishing
  at `z`, such that `∏ i, (X - C (e (θ i ϖ * d i ^ b)))` kills `F * T ^ b` for all `b`. -/
  exists_characters :
    ∃ θ : m → Kˣ →* Rˣ,
      (∃ ℓ : V →ₗ[R] R,
        ρ.IsExponent
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))) hI
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
            ((Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ))) ℓ ∧
        ℓ z ≠ 0) ∧
      ∀ b : ℕ,
        aeval (F * T ^ b) (∏ i : m, (X - C (e ((θ i ϖ : R) * d i ^ b)))) = 0

/-- Witness of `IsParahoricCompatible` on the trivial representation with `z = 1`, `d = 1`, `T = 1`,
and `F` the scalar of the normalized trivial character at `ϖ` in a chosen slot `i₀`. -/
theorem IsParahoricCompatible.trivial [Nontrivial R]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (δ : Kˣ →* Rˣ) (e : R →+* L) (ϖ : Kˣ) (i₀ : m) :
    let θ := (TauCeti.normalizedTorusChar (m := m) δ).symm 1
    IsParahoricCompatible (Representation.trivial R (GL m K) R) hI δ e (1 : R) ϖ
      (fun _ ↦ 1) (algebraMap L A (e (θ i₀ ϖ : R))) (1 : A) := by
  intro θ
  have hθ : TauCeti.normalizedTorusChar (m := m) δ θ = 1 :=
    (TauCeti.normalizedTorusChar δ).apply_symm_apply 1
  refine ⟨fun p hp ↦ ?_, Commute.one_right _, θ, ⟨LinearMap.id, ?_, one_ne_zero⟩, fun b ↦ ?_⟩
  · have h1 : p.IsRoot 1 := by simpa only [map_one] using hp i₀
    rw [aeval_def, eval₂_at_one, h1.eq_zero, map_zero]
  · refine isExponent_iff.mpr fun t v ↦ ?_
    obtain ⟨t', ht', ht⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp t.prop
    obtain rfl : t = ⟨GeneralLinearGroup.diagonal t',
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht'⟩ := Subtype.ext ht.symm
    rw [smoothAverage_apply_of_mem_invariants _ hI (fun _ ↦ rfl), Valuation.dominantDiagChar_diagGL,
      MonoidHom.comp_apply, hθ]
    simp
  · rw [one_pow, mul_one, aeval_algebraMap_apply, map_prod,
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp), map_zero]

end Definition

section ScalarAction

variable {R L A K Γ₀ V m : Type*} [CommRing R] [CommRing L] [IsDomain L]
  [Ring A] [Algebra L A] [Module.IsTorsionFree L A]
  [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [AddCommGroup V] [Module R V] [Fintype m] [LinearOrder m] [OrderBot m]

/-- If `F, T : A` are parahoric-compatible with `z` for a diagonal `d` with `e (d i) = 1` off `⊥`,
`e (d ⊥) ≠ 0`, and the first `#m` powers of `e (d ⊥)` distinct, then there are characters `θ` and an
exponent `ℓ` not vanishing at `z` such that `F * (T - 1) = e (θ ⊥ ϖ) • (T - 1)`. -/
theorem IsParahoricCompatible.exists_exponent_mul_sub_one_eq_smul_sub_one
    {ρ : Representation R (GL m K) V} [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    {hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))}
    {δ : Kˣ →* Rˣ} {e : R →+* L} {z : V} {ϖ : Kˣ} {d : m → R} {F T : A}
    (h : IsParahoricCompatible ρ hI δ e z ϖ d F T)
    (hd : ∀ i : m, i ≠ ⊥ → e (d i) = 1) (hd_ne : e (d ⊥) ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin (Fintype.card m) ↦ e (d ⊥) ^ b.val) :
    ∃ θ : m → Kˣ →* Rˣ,
      (∃ ℓ : V →ₗ[R] R,
        ρ.IsExponent
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))) hI
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
            ((Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ))) ℓ ∧
        ℓ z ≠ 0) ∧
      F * (T - 1) = e (θ ⊥ ϖ : R) • (T - 1) := by
  obtain ⟨hT, hFT, θ, h_exp, hF⟩ := h
  have : NeZero (Fintype.card m) := ⟨Fintype.card_ne_zero⟩
  let eₘ : Fin (Fintype.card m) ≃o m := Fintype.orderIsoFinOfCardEq (α := m) rfl
  have heₘ_zero : eₘ 0 = ⊥ := eₘ.map_bot
  have hT_eq : (T - 1) * T = e (d ⊥) • (T - 1) := by
    have h_roots (i : m) : ((X - 1) * (X - C (e (d ⊥)))).IsRoot (e (d i)) := by
      by_cases hi : i = ⊥
      · simp [hi]
      · simp [hd i hi]
    have h0 : (T - 1) * (T - algebraMap L A (e (d ⊥))) = 0 := by
      simpa using hT _ h_roots
    rw [mul_sub, sub_eq_zero, ← Algebra.commutes, ← Algebra.smul_def] at h0
    exact h0
  have hmul : F * (T - 1) = e (θ (eₘ 0) ϖ : R) • (T - 1) := by
    refine TauCeti.mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero
      (α := fun i : Fin (Fintype.card m) ↦ e (θ (eₘ i) ϖ : R))
      (d := fun i : Fin (Fintype.card m) ↦ e (d (eₘ i)))
      (fun i hi ↦ hd (eₘ i) (fun h0 ↦ hi (eₘ.injective (h0.trans heₘ_zero.symm))))
      (by simpa [heₘ_zero] using hd_ne)
      (by simpa [heₘ_zero] using hζ_inj)
      (fun i _ ↦ (Units.isUnit (θ (eₘ i) ϖ)).map e |>.ne_zero)
      hFT (by simpa [heₘ_zero] using hT_eq)
      (fun b ↦ ?_)
    have hprod : ∏ i : Fin (Fintype.card m),
        (X - C (e (θ (eₘ i) ϖ : R) * e (d (eₘ i)) ^ b.val)) =
        ∏ i : m, (X - C (e ((θ i ϖ : R) * d i ^ b.val))) := by
      rw [← Equiv.prod_comp eₘ.toEquiv]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [map_mul, map_pow]
    rw [hprod]
    exact hF b.val
  rw [heₘ_zero] at hmul
  exact ⟨θ, h_exp, hmul⟩

/-- Polynomial Hecke–Frobenius comparison along an `R`-linear functional: let `[Algebra R L]`,
`[Algebra R A]`, `[IsScalarTower R L A]`, let `ϖ` be a uniformizer (`hϖ`, `hmax`),
`δ : Kˣ →* Rˣ` satisfy `(Nat.card (ResidueField 𝒪) : R) * δ ϖ = 1`, and `d : m → R` satisfy
`algebraMap R L (d i) = 1` for `i ≠ ⊥`, `algebraMap R L (d ⊥) ≠ 0`, and distinct first `#m` powers
of `algebraMap R L (d ⊥)`. If `y` is fixed by `I₁`, `U = [I₁ diag(ϖ, 1, …, 1) I₁]`, and every
nonzero `φ (b * (T - 1)) • U y - φ (b * F * (T - 1)) • y` is parahoric-compatible with `(F, T)` for
`d` via `algebraMap R L`, then
`φ (b * (T - 1)) • aeval U G y = φ (b * aeval F G * (T - 1)) • y` for every `G : R[X]` and
`b : A`. -/
theorem smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible
    [Algebra R L] [Algebra R A] [IsScalarTower R L A]
    {ρ : Representation R (GL m K) V} [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    {hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))}
    {δ : Kˣ →* Rˣ} {ϖ : Kˣ} {d : m → R} {F T : A}
    (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hmax : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (hδ : (Nat.card (ResidueField (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (hd : ∀ i : m, i ≠ ⊥ → algebraMap R L (d i) = 1) (hd_ne : algebraMap R L (d ⊥) ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin (Fintype.card m) ↦ algebraMap R L (d ⊥) ^ b.val)
    (φ : A →ₗ[R] R) {y : V}
    (hy : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hcompat : ∀ b : A,
      let U := ρ.doubleCosetOperator
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))
      let z := φ (b * (T - 1)) • U y - φ (b * F * (T - 1)) • y
      z ≠ 0 → IsParahoricCompatible ρ hI δ (algebraMap R L) z ϖ d F T)
    (G : R[X]) (b : A) :
    let U := ρ.doubleCosetOperator
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))
    φ (b * (T - 1)) • aeval U G y =
      φ (b * aeval F G * (T - 1)) • y := by
  intro U
  have hdeg1 (b' : A) : φ (b' * (T - 1)) • U y = φ (b' * F * (T - 1)) • y := by
    let z := φ (b' * (T - 1)) • U y - φ (b' * F * (T - 1)) • y
    refine sub_eq_zero.mp (by_contra fun hz : z ≠ 0 ↦ ?_)
    obtain ⟨θ, ⟨ℓ, hℓ, hℓz⟩, hFT⟩ :=
      (hcompat b' hz).exists_exponent_mul_sub_one_eq_smul_sub_one hd hd_ne hζ_inj
    have hℓU : ℓ (U y) = (θ ⊥ ϖ : R) • ℓ y :=
      hℓ.map_doubleCosetOperator_diagGL_mulSingle_bot_apply hϖ hmax hδ (fun t ht ↦ by simp) hy
    have hφF : φ (b' * F * (T - 1)) = (θ ⊥ ϖ : R) * φ (b' * (T - 1)) := by
      rw [mul_assoc, hFT, algebraMap_smul, mul_smul_comm, map_smul, smul_eq_mul]
    exact hℓz (by
      rw [map_sub, map_smul, map_smul, hℓU, hφF]
      simp only [smul_eq_mul]
      ring)
  let ψ : A →ₗ[R] R := φ.comp (LinearMap.mulRight R (T - 1))
  simpa [ψ] using LinearMap.smul_aeval_apply_eq_of_smul_apply_eq ψ U y F hdeg1 G b

/-- Matrix-trace form of `smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`
(specialized to a ring equivalence `e : R ≃+* L` and `φ B = e.symm (B * M).trace`): for a
uniformizer `ϖ` (`hϖ`, `hmax`), `δ : Kˣ →* Rˣ` with `(Nat.card (ResidueField 𝒪) : R) * δ ϖ = 1`,
`F, T, M : Matrix n n L`, `d : m → R` with `d i = 1` for `i ≠ ⊥`, `e (d ⊥) ≠ 0`, and the first
`#m` powers of `e (d ⊥)` distinct, if `y` is fixed by `I₁` and every nonzero
`e.symm (B * (T - 1) * M).trace • U y - e.symm (B * F * (T - 1) * M).trace • y` is
parahoric-compatible with `(F, T)` for `d`, then
`e.symm ((T - 1) * M).trace • aeval U G y = e.symm (aeval F (G.map e) * (T - 1) * M).trace • y`. -/
theorem trace_mul_smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Representation R (GL m K) V} [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    {hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))}
    {δ : Kˣ →* Rˣ} (e : R ≃+* L) {ϖ : Kˣ} {d : m → R} {F T M : Matrix n n L}
    (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hmax : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (hδ : (Nat.card (ResidueField (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (hd : ∀ i : m, i ≠ ⊥ → d i = 1) (hd_ne : e (d ⊥) ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin (Fintype.card m) ↦ e (d ⊥) ^ b.val) {y : V}
    (hy : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hcompat : ∀ B : Matrix n n L,
      let U := ρ.doubleCosetOperator
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))
      let z := e.symm (B * (T - 1) * M).trace • U y - e.symm (B * F * (T - 1) * M).trace • y
      z ≠ 0 → IsParahoricCompatible ρ hI δ e.toRingHom z ϖ d F T)
    (G : R[X]) :
    let U := ρ.doubleCosetOperator
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))
    e.symm ((T - 1) * M).trace • aeval U G y =
      e.symm (aeval F (G.map e.toRingHom) * (T - 1) * M).trace • y := by
  let : Algebra R L := e.toRingHom.toAlgebra
  let : Algebra R (Matrix n n L) := Algebra.compHom (Matrix n n L) e.toRingHom
  have : IsScalarTower R L (Matrix n n L) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φ : Matrix n n L →ₗ[R] R :=
    (AlgEquiv.ofCommutes e fun _ ↦ rfl).symm.toLinearMap.comp
      (((Matrix.traceLinearMap n L L).comp (LinearMap.mulRight L M)).restrictScalars R)
  have hφ (B : Matrix n n L) : φ B = e.symm (B * M).trace := rfl
  have hG : aeval F (G.map e.toRingHom) = aeval F G :=
    aeval_map_algebraMap L F G
  rw [hG]
  simpa only [hφ, one_mul] using
    smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible (L := L) hϖ hmax hδ
      (fun i hi ↦ by rw [hd i hi, map_one]) hd_ne hζ_inj φ hy hcompat G 1

end ScalarAction

end Representation
