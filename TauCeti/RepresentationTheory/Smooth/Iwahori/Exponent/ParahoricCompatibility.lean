/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.FirstDiagonal
public import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Sorted
public import TauCeti.RepresentationTheory.Smooth.UOperator.Eigenspace

import TauCeti.Algebra.Polynomial.Eval.SemiconjScalar
import TauCeti.Algebra.Polynomial.Eval.SemilinearFunctional
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character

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

When `d` separates the bottom coordinate `⊥` from the others (`d i = 1` for `i ≠ ⊥`,
`e (d ⊥) ≠ 0`, and the first `#m` powers of `e (d ⊥)` are distinct — for instance when
`e (d ⊥) ^ (#m)! ≠ 1`), parahoric compatibility forces `F * (T - 1) = e (θ ⊥ ϖ) • (T - 1)`
(`Representation.IsParahoricCompatible.exists_exponent_mul_sub_one_eq_smul_sub_one`). Combining
this with the action of the first diagonal double coset operator
`U = [I₁ diag(ϖ, 1, …, 1) I₁]` through an exponent yields the polynomial Hecke–Frobenius identity
along any semilinear functional
(`Representation.smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`)
and, for matrices over `L`, the trace-weighted identity
`e.symm ((T - 1) * M).trace • G(U) y = e.symm (G(F) * (T - 1) * M).trace • y`
(`Representation.trace_mul_smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`).

Finally,
`Representation.exists_antitone_normalizedTorusChar_uOperator_eigenvector_of_mem_parahoricEigenspace`
extracts a sorted pro-`p` Iwahori eigenvector and nonvanishing exponent from any nonzero vector in
a parahoric eigenspace whose block structure refines the values of the scalar action on single-slot
unit diagonal matrices.

## Main definitions

* `Representation.IsParahoricCompatible`: compatibility of a commuting pair `(F, T)` with a vector
  `z` of a smooth representation of `GL_m(K)` via pro-`p` Iwahori exponents.

## Main results

* `Representation.IsParahoricCompatible.trivial`: witness on the trivial representation.
* `Representation.IsParahoricCompatible.exists_exponent_mul_sub_one_eq_smul_sub_one`:
  extracting `F * (T - 1) = e (θ ⊥ ϖ) • (T - 1)` from parahoric compatibility on a line-type
  diagonal `d`.
* `Representation.smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`:
  polynomial comparison between `[I₁ diag(ϖ, 1, …, 1) I₁]` and `F` along a semilinear functional.
* `Representation.trace_mul_smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`:
  specialization to matrix traces.
* `Representation.exists_antitone_normalizedTorusChar_uOperator_eigenvector_of_mem_parahoricEigenspace`
  extracts a sorted pro-`p` Iwahori eigenvector and exponent from a parahoric eigenspace.

## Provenance

Adapted from `New.Patching.IsParahoricCompatible`, the parahoric-to-sorted-eigenvector step of
`New.Patching.isParahoricCompatible_galRep`, and the `IsParahoricCompatible`-to-trace-identity
step of `New.Patching.hecke_eq_frob_on_parahoricEigenspace` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), generalized to
arbitrary valued fields, coefficient rings, and torsion-free algebras.
-/

public section

open IsLocalRing Matrix Polynomial WithZero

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

/-- If `F, T : A` are parahoric-compatible with `z` for a diagonal `d` equal to `1` off `⊥`, with
`e (d ⊥) ≠ 0` and the first `#m` powers of `e (d ⊥)` distinct, then there are characters `θ` and an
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
    (hd : ∀ i : m, i ≠ ⊥ → d i = 1) (hd_ne : e (d ⊥) ≠ 0)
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
    have h0 := hT _ h_roots
    rw [map_mul, map_sub, map_sub, aeval_X, map_one, aeval_C, Algebra.algebraMap_eq_smul_one,
      mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h0
    exact h0
  have hmul : F * (T - 1) = e (θ (eₘ 0) ϖ : R) • (T - 1) := by
    refine TauCeti.mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero
      (α := fun i : Fin (Fintype.card m) ↦ e (θ (eₘ i) ϖ : R))
      (d := fun i : Fin (Fintype.card m) ↦ e (d (eₘ i)))
      (fun i hi ↦ by
        rw [hd (eₘ i) (fun h0 ↦ hi (eₘ.injective (h0.trans heₘ_zero.symm))), map_one])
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

/-- Polynomial Hecke–Frobenius comparison along a semilinear functional: if `y` is fixed by `I₁`,
`U = [I₁ diag(ϖ, 1, …, 1) I₁]`, and every nonzero `φ (b * (T - 1)) • U y - φ (b * F * (T - 1)) • y`
is parahoric-compatible with `(F, T)` for a line-type diagonal `d`, then
`φ (b * (T - 1)) • aeval U G y = φ (b * aeval F (G.map e) * (T - 1)) • y` for every `G : R[X]`
and `b : A`. -/
theorem smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible
    {ρ : Representation R (GL m K) V} [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    {hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))}
    {δ : Kˣ →* Rˣ} (e : R ≃+* L) {ϖ : Kˣ} {d : m → R} {F T : A}
    (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hmax : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (hδ : (Nat.card (ResidueField (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (hd : ∀ i : m, i ≠ ⊥ → d i = 1) (hd_ne : e (d ⊥) ≠ 0)
    (hζ_inj : Function.Injective fun b : Fin (Fintype.card m) ↦ e (d ⊥) ^ b.val)
    (φ : A →ₛₗ[e.symm.toRingHom] R) {y : V}
    (hy : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (hcompat : ∀ b : A,
      let U := ρ.doubleCosetOperator
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)))
        (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))
      let z := φ (b * (T - 1)) • U y - φ (b * F * (T - 1)) • y
      z ≠ 0 → IsParahoricCompatible ρ hI δ e.toRingHom z ϖ d F T)
    (G : R[X]) (b : A) :
    let U := ρ.doubleCosetOperator
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ))
    φ (b * (T - 1)) • aeval U G y =
      φ (b * aeval F (G.map e.toRingHom) * (T - 1)) • y := by
  intro U
  have hdeg1 (b' : A) : φ (b' * (T - 1)) • U y = φ (b' * F * (T - 1)) • y := by
    let z := φ (b' * (T - 1)) • U y - φ (b' * F * (T - 1)) • y
    refine sub_eq_zero.mp (by_contra fun hz : z ≠ 0 ↦ ?_)
    obtain ⟨θ, ⟨ℓ, hℓ, hℓz⟩, hFT⟩ :=
      (hcompat b' hz).exists_exponent_mul_sub_one_eq_smul_sub_one hd hd_ne hζ_inj
    have hℓU : ℓ (U y) = (θ ⊥ ϖ : R) • ℓ y :=
      hℓ.map_doubleCosetOperator_diagGL_mulSingle_bot_apply hϖ hmax hδ (fun t ht ↦ by simp) hy
    have hφF : φ (b' * F * (T - 1)) = (θ ⊥ ϖ : R) * φ (b' * (T - 1)) := by
      rw [mul_assoc, hFT, mul_smul_comm, map_smulₛₗ]
      simp [smul_eq_mul]
    exact hℓz (by
      rw [map_sub, map_smul, map_smul, hℓU, hφF]
      simp only [smul_eq_mul]
      ring)
  let ψ : A →ₛₗ[e.symm.toRingHom] R :=
    { toFun := fun b' ↦ φ (b' * (T - 1))
      map_add' := fun b₁ b₂ ↦ by rw [add_mul, map_add]
      map_smul' := fun a b' ↦ by rw [smul_mul_assoc, map_smulₛₗ] }
  have hG : (G.map e.toRingHom).map e.symm.toRingHom = G := by
    rw [Polynomial.map_map, e.symm_toRingHom_comp_toRingHom, Polynomial.map_id]
  have hψ (b' : A) : ψ b' = φ (b' * (T - 1)) := rfl
  simpa only [hψ, hG] using
    LinearMap.smul_aeval_apply_eq_of_smul_apply_eq ψ U y F hdeg1 (G.map e.toRingHom) b

/-- Matrix-trace form of `smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible`:
for `F, T, M : Matrix n n L` and a line-type diagonal `d` with `e (d ⊥) ≠ 0` and the first `#m`
powers of `e (d ⊥)` distinct,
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
  let φ : Matrix n n L →ₛₗ[e.symm.toRingHom] R :=
    { toFun := fun B ↦ e.symm (B * M).trace
      map_add' := fun B C ↦ by simp [add_mul]
      map_smul' := fun a B ↦ by simp [trace_smul, smul_eq_mul] }
  have hφ (B : Matrix n n L) : φ B = e.symm (B * M).trace := rfl
  simpa only [hφ, one_mul] using
    smul_aeval_doubleCosetOperator_eq_of_isParahoricCompatible e hϖ hmax hδ hd hd_ne
      hζ_inj φ hy hcompat G 1

end ScalarAction

section ParahoricSorted

variable {K V α : Type*} [Field K] [Valued K ℤᵐ⁰] [AddCommGroup V] [Module ℂ V]
  [LinearOrder α] {N : ℕ}
  {ρ : Representation ℂ (GL (Fin N) K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder ℂ
    ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}

/-- For a nonzero vector `y` in a parahoric eigenspace `ρ.parahoricEigenspace f c` whose block
labelling `f` identifies slots where `c (diag (mulSingle i u))` agree (for a fixed unit `u`),
`exists_antitone_normalizedTorusChar_uOperator_eigenvector` produces characters `θ i` with an
exponent nonvanishing at `y` and a sorted pro-`p` Iwahori eigenvector in the cyclic span of `y`. -/
theorem exists_antitone_normalizedTorusChar_uOperator_eigenvector_of_mem_parahoricEigenspace
    (δ : Kˣ →* ℂˣ) {ϖ u : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) (hu : Valued.v (u : K) = 1)
    (hδ_one : ∀ ε : Kˣ, Valued.v (ε : K) = 1 → δ ε = 1)
    (hδ_unif : (Nat.card (ResidueField (Valued.v (R := K)).valuationSubring) : ℂ) *
      (δ ϖ : ℂ) = 1)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ g v w, B (ρ g v) (ρ g w) = B v w)
    (hB_aniso : ∀ v, v ≠ 0 → B v v ≠ 0)
    {y : V} (hy_ne : y ≠ 0)
    [Module.Finite ℂ ((ρ.cyclicSubrepresentation y).toSubmodule.submoduleOf (invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)))]
    (f : Fin N → α) (c : GL (Fin N) K → ℂ)
    (hy : y ∈ ρ.parahoricEigenspace f c)
    (h_blocks : ∀ i k : Fin N,
      c (GeneralLinearGroup.diagonal (Pi.mulSingle i u)) =
        c (GeneralLinearGroup.diagonal (Pi.mulSingle k u)) → f i = f k) :
    ∃ θ : Fin N → Kˣ →* ℂˣ,
      (∃ ℓ : V →ₗ[ℂ] ℂ,
        IsExponent ρ ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) hI
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N))
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
            ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ θ))) ℓ ∧ ℓ y ≠ 0) ∧
      (∀ (i : Fin N) (ε : Kˣ), Valued.v (ε : K) = 1 →
        (θ i ε : ℂ) = c (GeneralLinearGroup.diagonal (Pi.mulSingle i ε))) ∧
      ∃ σ : Equiv.Perm (Fin N), Antitone (fun i ↦ ‖(θ (σ i) ϖ : ℂ)‖) ∧
        ∃ z ∈ ρ.cyclicSubrepresentation y, z ≠ 0 ∧ z ∈ invariants (ρ.comp
          ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
          ∀ t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N),
            uOperator ρ _ hI t z =
              (Valued.v (R := K)).valuationSubring.valuation.dominantDiagChar
                ((Units.coeHom ℂ).comp (TauCeti.normalizedTorusChar δ (θ ∘ σ))) t • z := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨hyI, hyP⟩ := (mem_parahoricEigenspace_iff).mp hy
  refine exists_antitone_normalizedTorusChar_uOperator_eigenvector (hI := hI) δ hϖ hδ_one hδ_unif
    B hB hB_aniso hyI hy_ne (fun t ↦ c (GeneralLinearGroup.diagonal t)) (fun t ht ↦ ?_)
    (fun σ hσ ↦ ?_)
  · have ht_unit (i : Fin N) : ∃ ε : 𝒪ˣ, Units.map (algebraMap 𝒪 K : 𝒪 →* K) ε = t i :=
      ⟨𝒪.unitGroupMulEquiv ⟨t i, (Valuation.mem_unitGroup_iff (v := Valued.v) (x := t i)).mpr
        (ht i)⟩, Units.ext rfl⟩
    choose ε hε using ht_unit
    have hmem : GeneralLinearGroup.diagonal ε ∈
        TauCeti.parahoricSubgroup f (maximalIdeal 𝒪) :=
      TauCeti.leviSubgroup_le_parahoricSubgroup f (maximalIdeal 𝒪) <|
        (TauCeti.mem_leviSubgroup f).mpr fun i j hij ↦ by
          simp [ne_of_apply_ne f hij]
    have hdiag : GeneralLinearGroup.map (algebraMap 𝒪 K) (GeneralLinearGroup.diagonal ε) =
        GeneralLinearGroup.diagonal t := by
      ext i j
      by_cases hij : i = j
      · subst hij; simpa using congrArg Units.val (hε i)
      · simp [hij]
    exact hyP _ ⟨_, hmem, hdiag⟩
  · have hσf : ∀ i : Fin N, f (σ i) = f i := fun i ↦
      (h_blocks i (σ i) (hσ i u hu)).symm
    have hmem : TauCeti.permutationGL (k := 𝒪) σ ∈
        TauCeti.parahoricSubgroup f (maximalIdeal 𝒪) :=
      TauCeti.leviSubgroup_le_parahoricSubgroup f (maximalIdeal 𝒪)
        (TauCeti.permutationGL_mem_leviSubgroup hσf)
    have hperm : GeneralLinearGroup.map (algebraMap 𝒪 K) (TauCeti.permutationGL (k := 𝒪) σ) =
        TauCeti.permutationGL (k := K) σ := by
      ext i j
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite]
    exact ⟨c (TauCeti.permutationGL σ), hyP _ ⟨_, hmem, hperm⟩⟩

end ParahoricSorted

end Representation
