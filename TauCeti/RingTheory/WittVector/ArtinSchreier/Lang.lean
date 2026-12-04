/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.WittVector.PadicConstants

import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.TensorProduct.Basic
import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic

/-!
# Lang's equation and unramified periods over Witt vectors

Let `k` be a perfect, absolutely integrally closed ring of characteristic `p`, and let `T` be a
finite projective `ℤ_[p]`-algebra. Equipping `W(k)` with a `ℤ_[p]`-algebra structure given by
`padicConstants p k`, we solve the rank-one multiplicative Lang equation `(1 ⊗ a) * φ(y) = y` in
`(W(k) ⊗[ℤ_[p]] T)ˣ` whenever `1 - a` is nilpotent modulo `p`, and deduce stability of the
`T`-line of `y` under `φ^n ∘ W(f)` for ring endomorphisms `f` of `k` (for `k` a domain), together
with the Weil-pair action.

## Main results

* `TauCeti.WittVector.frobeniusAlgHom`: the Witt Frobenius as a `ℤ_[p]`-algebra endomorphism of
  `W(k)`.
* `TauCeti.WittVector.frobeniusTensor`: the Frobenius `ℤ_[p]`-algebra endomorphism `φ ⊗ id` on
  `W(k) ⊗[ℤ_[p]] T`, with iterate lemmas `frobeniusTensor_pow_tmul` and
  `frobeniusTensor_pow_one_tmul`.
* `TauCeti.WittVector.mapTensor`: the base-changed map `W(f) ⊗ id` on `W(k) ⊗[ℤ_[p]] T` induced by
  `f : k →+* k'`, with functoriality and Frobenius-commutation lemmas.
* `TauCeti.WittVector.exists_one_tmul_eq_of_frobeniusTensor_eq`: over a domain `k` and flat `T`,
  every Frobenius-fixed element of `W(k) ⊗[ℤ_[p]] T` lies in `1 ⊗ T`.
* `TauCeti.WittVector.mapTensor_frobeniusTensor_pow_mapTensor_eq`: a Weil pair `(f, n)` acts
  trivially on `W(k) ⊗[ℤ_[p]] T` after reduction to `W(k₀) ⊗[ℤ_[p]] T`.
* `TauCeti.WittVector.one_tmul_pow_mul_frobeniusTensor_pow_mapTensor_eq_of_mul_frobeniusTensor_eq`:
  any solution of `(1 ⊗ a) * φ(y) = y` satisfies `(1 ⊗ a)^n * φ^n(W(f) y) = W(f) y`.
* `TauCeti.WittVector.exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq`: any unit solution of
  `(1 ⊗ a) * φ(y) = y` over a domain `k` and flat `T` has its `T`-line preserved by `φ^n ∘ W(f)`.
* `TauCeti.WittVector.surjective_frobeniusTensor_sub_id`: `φ ⊗ id - id` is surjective on
  `W(k) ⊗[ℤ_[p]] T` when `k` is perfect and absolutely integrally closed.
* `TauCeti.WittVector.surjective_mul_frobeniusTensor_sub_id`: `(1 ⊗ a) * (φ ⊗ id) - id` is
  surjective on `W(k) ⊗[ℤ_[p]] T` when `1 - a` is nilpotent modulo `p`.
* `TauCeti.WittVector.one_sub_one_tmul_mem_jacobson`: `1 - 1 ⊗ a` lies in the Jacobson radical of
  `W(k) ⊗[ℤ_[p]] T` when `1 - a` is nilpotent modulo `p`.
* `TauCeti.WittVector.exists_isUnit_mul_frobeniusTensor_eq`: Lang's equation `(1 ⊗ a) * φ(y) = y`
  has a unit solution in `W(k) ⊗[ℤ_[p]] T` when `1 - a` is nilpotent modulo `p`.
* `TauCeti.WittVector.exists_unramified_period`: existence of an unramified period unit in
  `W(k) ⊗[ℤ_[p]] T` with line stability and Weil-pair action.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Characters.lean` (`New.Period.exists_frobenius_smul_sub_eq`,
`New.Period.exists_one_tmul_eq_of_frobenius_smul_eq`,
`New.Period.map_toWittResidue_smul_of_isWeilPair`,
`New.Period.exists_isUnit_mul_frobenius_smul_eq`, `New.Period.exists_unramified_period`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]

local notation "𝕎" => _root_.WittVector p

/-- The Witt Frobenius as a `ℤ_[p]`-algebra endomorphism of `W(k)`. -/
def frobeniusAlgHom [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k) :
    𝕎 k →ₐ[ℤ_[p]] 𝕎 k where
  toRingHom := _root_.WittVector.frobenius
  commutes' z := by simp [hAlg]

@[simp]
theorem frobeniusAlgHom_apply [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k) (w : 𝕎 k) :
    frobeniusAlgHom hAlg w = _root_.WittVector.frobenius w := by rfl

/-- The Witt Frobenius extended to a `ℤ_[p]`-algebra endomorphism `φ ⊗ id` of `W(k) ⊗[ℤ_[p]] T`. -/
def frobeniusTensor [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] :
    𝕎 k ⊗[ℤ_[p]] T →ₐ[ℤ_[p]] 𝕎 k ⊗[ℤ_[p]] T :=
  Algebra.TensorProduct.rTensor T (frobeniusAlgHom hAlg)

@[simp]
theorem frobeniusTensor_tmul [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (w : 𝕎 k) (t : T) :
    frobeniusTensor hAlg T (w ⊗ₜ[ℤ_[p]] t) = _root_.WittVector.frobenius w ⊗ₜ[ℤ_[p]] t := by
  simp [frobeniusTensor]

theorem frobeniusTensor_one_tmul [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (t : T) :
    frobeniusTensor hAlg T ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] t) = (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] t := by
  simp

@[simp]
theorem frobeniusTensor_pow_tmul [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (r : ℕ) (w : 𝕎 k) (t : T) :
    (frobeniusTensor hAlg T ^ r) (w ⊗ₜ[ℤ_[p]] t) =
      (_root_.WittVector.frobenius^[r] w) ⊗ₜ[ℤ_[p]] t := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, frobeniusTensor_tmul, Function.iterate_succ_apply']

theorem frobeniusTensor_pow_one_tmul [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (r : ℕ) (t : T) :
    (frobeniusTensor hAlg T ^ r) ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] t) = (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] t := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', AlgHom.mul_apply, ih, frobeniusTensor_one_tmul]

private lemma frobeniusTensor_pow_frobeniusTensor [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (n : ℕ) (x : 𝕎 k ⊗[ℤ_[p]] T) :
    (frobeniusTensor hAlg T ^ n) (frobeniusTensor hAlg T x) =
      frobeniusTensor hAlg T ((frobeniusTensor hAlg T ^ n) x) := by
  simp only [← AlgHom.mul_apply, ← pow_succ, pow_succ']

/-- The base-changed linear map `(φ - id) ⊗ id` acts on `W(k) ⊗[ℤ_[p]] T` as
`frobeniusTensor - id`. -/
theorem rTensor_frobenius_sub_id_apply [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (z : 𝕎 k ⊗[ℤ_[p]] T) :
    ((frobeniusAlgHom hAlg).toLinearMap - LinearMap.id).rTensor T z =
      frobeniusTensor hAlg T z - z := by
  induction z using TensorProduct.inductionOn with
  | tmul w t => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]; abel

/-- The `ℤ_[p]`-algebra map `W(f) ⊗ id` from `W(k) ⊗[ℤ_[p]] T` to `W(k') ⊗[ℤ_[p]] T` induced by
a ring homomorphism `f : k →+* k'`. -/
def mapTensor {k' : Type*} [CommRing k'] [CharP k' p] [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k) [Algebra ℤ_[p] (𝕎 k')]
    (hAlg' : algebraMap ℤ_[p] (𝕎 k') = padicConstants p k')
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') :
    𝕎 k ⊗[ℤ_[p]] T →ₐ[ℤ_[p]] 𝕎 k' ⊗[ℤ_[p]] T :=
  Algebra.TensorProduct.rTensor T
    { toRingHom := _root_.WittVector.map f
      commutes' := fun z ↦ by simp [hAlg, hAlg'] }

@[simp]
theorem mapTensor_tmul {k' : Type*} [CommRing k'] [CharP k' p] [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k) [Algebra ℤ_[p] (𝕎 k')]
    (hAlg' : algebraMap ℤ_[p] (𝕎 k') = padicConstants p k')
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') (w : 𝕎 k) (t : T) :
    mapTensor hAlg hAlg' T f (w ⊗ₜ[ℤ_[p]] t) = _root_.WittVector.map f w ⊗ₜ[ℤ_[p]] t := by
  simp [mapTensor]

@[simp]
theorem mapTensor_id [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] :
    mapTensor hAlg hAlg T (RingHom.id k) = AlgHom.id ℤ_[p] (𝕎 k ⊗[ℤ_[p]] T) := by
  ext x <;> simp

theorem mapTensor_comp {k' k'' : Type*} [CommRing k'] [CharP k' p] [CommRing k''] [CharP k'' p]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    [Algebra ℤ_[p] (𝕎 k')] (hAlg' : algebraMap ℤ_[p] (𝕎 k') = padicConstants p k')
    [Algebra ℤ_[p] (𝕎 k'')] (hAlg'' : algebraMap ℤ_[p] (𝕎 k'') = padicConstants p k'')
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (g : k' →+* k'') (f : k →+* k') :
    mapTensor hAlg hAlg'' T (g.comp f) =
      (mapTensor hAlg' hAlg'' T g).comp (mapTensor hAlg hAlg' T f) := by
  apply Algebra.TensorProduct.ext'
  intro w t
  simp only [AlgHom.comp_apply, mapTensor_tmul]
  congr 1

/-- `frobeniusTensor` commutes with `mapTensor`. -/
theorem frobeniusTensor_comp_mapTensor {k' : Type*} [CommRing k'] [CharP k' p]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    [Algebra ℤ_[p] (𝕎 k')] (hAlg' : algebraMap ℤ_[p] (𝕎 k') = padicConstants p k')
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') :
    (frobeniusTensor hAlg' T).comp (mapTensor hAlg hAlg' T f) =
      (mapTensor hAlg hAlg' T f).comp (frobeniusTensor hAlg T) := by
  ext x <;> simp [map_frobenius]

@[simp]
theorem frobeniusTensor_mapTensor {k' : Type*} [CommRing k'] [CharP k' p]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    [Algebra ℤ_[p] (𝕎 k')] (hAlg' : algebraMap ℤ_[p] (𝕎 k') = padicConstants p k')
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') (z : 𝕎 k ⊗[ℤ_[p]] T) :
    frobeniusTensor hAlg' T (mapTensor hAlg hAlg' T f z) =
      mapTensor hAlg hAlg' T f (frobeniusTensor hAlg T z) :=
  AlgHom.congr_fun (frobeniusTensor_comp_mapTensor hAlg hAlg' T f) z

/-- Over a domain `k` of characteristic `p` and a flat `ℤ_[p]`-algebra `T`, every element of
`W(k) ⊗[ℤ_[p]] T` fixed by `φ ⊗ id` has the form `1 ⊗ o` for some `o : T`. -/
theorem exists_one_tmul_eq_of_frobeniusTensor_eq [IsDomain k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Flat ℤ_[p] T]
    {z : 𝕎 k ⊗[ℤ_[p]] T} (hz : frobeniusTensor hAlg T z = z) :
    ∃ o : T, (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o = z := by
  let d : 𝕎 k →ₗ[ℤ_[p]] 𝕎 k := (frobeniusAlgHom hAlg).toLinearMap - LinearMap.id
  have hexact : Function.Exact (Algebra.linearMap ℤ_[p] (𝕎 k)) d := fun c ↦ by
    refine ⟨fun hc ↦ ?_, fun ⟨r, hr⟩ ↦ by subst hr; simp [d, hAlg]⟩
    obtain ⟨r, hr⟩ := (frobenius_eq_self_iff (p := p) (k := k)).mp (sub_eq_zero.mp hc)
    exact ⟨r, by rw [Algebra.linearMap_apply, hAlg, hr]⟩
  obtain ⟨u, hu⟩ := (Module.Flat.rTensor_exact T hexact z).mp
    (by rw [rTensor_frobenius_sub_id_apply, hz, sub_self])
  obtain ⟨o, rfl⟩ := (TensorProduct.lid ℤ_[p] T).symm.surjective u
  exact ⟨o, by simpa using hu⟩

/-- A Weil pair `(f, n)` (meaning `(π (f x)) ^ (p ^ n) = π x` for all `x ∈ k`) acts trivially on
`W(k) ⊗[ℤ_[p]] T` after base-changing `W(π) : W(k) → W(k₀)`. -/
theorem mapTensor_frobeniusTensor_pow_mapTensor_eq [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    {k₀ : Type*} [CommRing k₀] [CharP k₀ p] [Algebra ℤ_[p] (𝕎 k₀)]
    (hAlg₀ : algebraMap ℤ_[p] (𝕎 k₀) = padicConstants p k₀) (π : k →+* k₀)
    {f : k →+* k} {n : ℕ} (hweil : ∀ x : k, (π (f x)) ^ (p ^ n) = π x) (z : 𝕎 k ⊗[ℤ_[p]] T) :
    mapTensor hAlg hAlg₀ T π ((frobeniusTensor hAlg T ^ n) (mapTensor hAlg hAlg T f z)) =
      mapTensor hAlg hAlg₀ T π z := by
  induction z using TensorProduct.inductionOn with
  | tmul w t =>
    rw [mapTensor_tmul, frobeniusTensor_pow_tmul, mapTensor_tmul, mapTensor_tmul]
    congr 1; ext i
    rw [map_coeff, iterate_frobenius_coeff, map_pow, map_coeff, map_coeff]
    exact hweil (w.coeff i)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Any solution `y` of `(1 ⊗ a) * φ(y) = y` satisfies `(1 ⊗ a)^n * φ^n(W(f) y) = W(f) y`. -/
theorem one_tmul_pow_mul_frobeniusTensor_pow_mapTensor_eq_of_mul_frobeniusTensor_eq
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] {a : T} {y : 𝕎 k ⊗[ℤ_[p]] T}
    (hy_eq : ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor hAlg T y = y) (f : k →+* k) (n : ℕ) :
    ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) ^ n * (frobeniusTensor hAlg T ^ n) (mapTensor hAlg hAlg T f y) =
      mapTensor hAlg hAlg T f y := by
  let φ := frobeniusTensor hAlg T; let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  induction n with
  | zero => simp
  | succ m ih =>
    calc α ^ (m + 1) * (φ ^ (m + 1)) (mapTensor hAlg hAlg T f y)
        = α ^ m * (α * (φ ^ m) (mapTensor hAlg hAlg T f (φ y))) := by
          rw [pow_succ, mul_assoc, pow_succ, AlgHom.mul_apply, frobeniusTensor_mapTensor]
      _ = α ^ m * (φ ^ m) (mapTensor hAlg hAlg T f (α * φ y)) := by
          simp [φ, α, map_mul]
      _ = mapTensor hAlg hAlg T f y := by rw [hy_eq, ih]

/-- Any unit solution `y` of `(1 ⊗ a) * φ(y) = y` over a domain `k` and flat `ℤ_[p]`-algebra `T`
has its `T`-line preserved by `φ^n ∘ W(f)`: `φ^n(W(f) y) ∈ (1 ⊗ T) · y`. -/
theorem exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq [IsDomain k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Flat ℤ_[p] T]
    {a : T} {y : 𝕎 k ⊗[ℤ_[p]] T} (hy : IsUnit y)
    (hy_eq : ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor hAlg T y = y) (f : k →+* k) (n : ℕ) :
    ∃ o : T, (frobeniusTensor hAlg T ^ n) (mapTensor hAlg hAlg T f y) =
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o) * y := by
  let φ := frobeniusTensor hAlg T; let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  obtain ⟨z, hz⟩ : y ∣ (φ ^ n) (mapTensor hAlg hAlg T f y) := hy.dvd
  have hz_fix : φ z = z := by
    have hstep1 : α * φ (mapTensor hAlg hAlg T f y) = mapTensor hAlg hAlg T f y := by
      simpa [φ, α] using
        one_tmul_pow_mul_frobeniusTensor_pow_mapTensor_eq_of_mul_frobeniusTensor_eq hAlg hy_eq f 1
    have hiter : α * φ ((φ ^ n) (mapTensor hAlg hAlg T f y)) =
        (φ ^ n) (mapTensor hAlg hAlg T f y) := by
      have h := congrArg (φ ^ n) hstep1
      simpa only [map_mul, φ, α, frobeniusTensor_pow_one_tmul,
        frobeniusTensor_pow_frobeniusTensor] using h
    exact hy.mul_left_cancel <| by
      calc y * φ z = (α * φ y) * φ z := by rw [hy_eq]
        _ = α * φ (y * z) := by rw [map_mul, mul_assoc]
        _ = y * z := by rw [← hz, hiter]
  obtain ⟨o, ho⟩ := exists_one_tmul_eq_of_frobeniusTensor_eq hAlg hz_fix
  exact ⟨o, by rw [hz, ho, mul_comm]⟩

variable [PerfectRing k p]

private lemma isAdicComplete_span_natCast_tensor [Algebra ℤ_[p] (𝕎 k)]
    (R : Type*) [CommRing R] (T : Type*) [CommRing T] [Algebra ℤ_[p] T]
    [Module.Projective ℤ_[p] T] [Module.Finite ℤ_[p] T] [Algebra R (𝕎 k ⊗[ℤ_[p]] T)] :
    IsAdicComplete (Ideal.span {(p : R)}) (𝕎 k ⊗[ℤ_[p]] T) := by
  have := IsAdicComplete.of_finite_projective (Ideal.span {(p : 𝕎 k)}) (𝕎 k ⊗[ℤ_[p]] T)
  have hW : IsAdicComplete (Ideal.span {(p : 𝕎 k ⊗[ℤ_[p]] T)}) (𝕎 k ⊗[ℤ_[p]] T) := by
    have hmap : (Ideal.span {(p : 𝕎 k)}).map (algebraMap (𝕎 k) (𝕎 k ⊗[ℤ_[p]] T)) =
        Ideal.span {(p : 𝕎 k ⊗[ℤ_[p]] T)} := by
      simp [Ideal.map_span]
    rw [← hmap]
    exact (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p : 𝕎 k)}) (𝕎 k ⊗[ℤ_[p]] T)).mpr
      inferInstance
  have hR : (Ideal.span {(p : R)}).map (algebraMap R (𝕎 k ⊗[ℤ_[p]] T)) =
      Ideal.span {(p : 𝕎 k ⊗[ℤ_[p]] T)} := by
    simp [Ideal.map_span]
  exact (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p : R)}) (𝕎 k ⊗[ℤ_[p]] T)).mp (hR ▸ hW)

/-- The map `φ ⊗ id - id` is surjective on `W(k) ⊗[ℤ_[p]] T` whenever `k` is perfect and
absolutely integrally closed. -/
theorem surjective_frobeniusTensor_sub_id [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] :
    Function.Surjective fun z : 𝕎 k ⊗[ℤ_[p]] T ↦ frobeniusTensor hAlg T z - z := by
  let d : 𝕎 k →ₗ[ℤ_[p]] 𝕎 k := (frobeniusAlgHom hAlg).toLinearMap - LinearMap.id
  have hd : Function.Surjective d := fun c ↦ by
    simpa only [d, LinearMap.sub_apply, AlgHom.toLinearMap_apply, frobeniusAlgHom_apply,
      LinearMap.id_apply, one_mul] using
        _root_.WittVector.surjective_frobenius_sub_mul (1 : 𝕎 k) c
  intro v; obtain ⟨x, hx⟩ := d.rTensor_surjective T hd v
  exact ⟨x, by simpa only [← rTensor_frobenius_sub_id_apply] using hx⟩

/-- If `k` is perfect and absolutely integrally closed, `T` is a finite projective `ℤ_[p]`-algebra,
and `1 - a` is nilpotent modulo `p`, then `x ↦ (1 ⊗ a) * φ(x) - x` is surjective on
`W(k) ⊗[ℤ_[p]] T`. -/
theorem surjective_mul_frobeniusTensor_sub_id [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e) :
    Function.Surjective fun x : 𝕎 k ⊗[ℤ_[p]] T ↦
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor hAlg T x - x := by
  obtain ⟨e, b, hb⟩ := h_nilp
  let φ := frobeniusTensor hAlg T; let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  have happrox (m : ℕ) (v : 𝕎 k ⊗[ℤ_[p]] T) :
      ∃ n w : 𝕎 k ⊗[ℤ_[p]] T, v = α * φ n - n + (1 - α) ^ m * w := by
    induction m with
    | zero => exact ⟨0, v, by simp⟩
    | succ m ih =>
      obtain ⟨n, w, hv⟩ := ih
      obtain ⟨x, rfl⟩ := surjective_frobeniusTensor_sub_id hAlg T w
      refine ⟨n + (1 - α) ^ m * x, φ x, ?_⟩
      simp only [hv, map_add, map_mul, map_pow, map_sub, map_one, φ, α, frobeniusTensor_one_tmul]
      ring
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : IsAdicComplete I (𝕎 k ⊗[ℤ_[p]] T) :=
    isAdicComplete_span_natCast_tensor (p := p) (k := k) ℤ T
  let P : (𝕎 k ⊗[ℤ_[p]] T) →ₗ[ℤ] (𝕎 k ⊗[ℤ_[p]] T) :=
    ((AddMonoidHom.mulLeft α).comp φ.toAddMonoidHom - AddMonoidHom.id _).toIntLinearMap
  apply surjective_of_mkQ_comp_surjective (I := I) (f := P)
  intro y; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (I • ⊤) y; obtain ⟨n, w, hv⟩ := happrox e v
  refine ⟨n, (Submodule.Quotient.eq _).mpr ?_⟩
  have hdiff : P n - v = -((p : ℤ) • (((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] b) * w)) := by
    have hPz : P n = α * φ n - n := by simp [P]
    rw [hPz, hv, Algebra.TensorProduct.one_sub_one_tmul_pow_eq_smul (c := (p : ℤ_[p]))
      (by simpa [Algebra.smul_def] using hb)]
    simp only [Algebra.smul_def, map_natCast]
    ring
  rw [hdiff]; exact neg_mem (Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)

/-- If `k` is perfect, `T` is a finite projective `ℤ_[p]`-algebra, and `1 - a` is nilpotent modulo
`p`, then `1 - 1 ⊗ a` lies in the Jacobson radical of `W(k) ⊗[ℤ_[p]] T`. -/
theorem one_sub_one_tmul_mem_jacobson [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e) :
    1 - (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a ∈ Ideal.jacobson (⊥ : Ideal (𝕎 k ⊗[ℤ_[p]] T)) := by
  obtain ⟨e, b, hb⟩ := h_nilp
  have := isAdicComplete_span_natCast_tensor (p := p) (k := k) (𝕎 k ⊗[ℤ_[p]] T) T
  refine Ideal.isRadical_jacobson _ ⟨e, ?_⟩
  rw [Ideal.jacobson_bot]
  refine IsAdicComplete.le_jacobson (Ideal.span {(p : 𝕎 k ⊗[ℤ_[p]] T)}) ?_
  rw [Ideal.mem_span_singleton,
    Algebra.TensorProduct.one_sub_one_tmul_pow_eq_smul (c := (p : ℤ_[p]))
      (by simpa [Algebra.smul_def] using hb),
    Algebra.smul_def, map_natCast, map_natCast]
  exact dvd_mul_right _ _

/-- **Lang's equation in `W(k) ⊗[ℤ_[p]] T`.** If `k` is perfect and absolutely integrally closed,
`T` is a finite projective `ℤ_[p]`-algebra, and `1 - a` is nilpotent modulo `p`, then there exists
a unit `y ∈ (W(k) ⊗[ℤ_[p]] T)ˣ` such that `(1 ⊗ a) * φ(y) = y`. -/
theorem exists_isUnit_mul_frobeniusTensor_eq [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e) :
    ∃ y : 𝕎 k ⊗[ℤ_[p]] T, IsUnit y ∧
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor hAlg T y = y := by
  let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  obtain ⟨x, hx⟩ := surjective_mul_frobeniusTensor_sub_id hAlg a h_nilp 1
  refine ⟨(1 - α) * x + 1, ?_, ?_⟩
  · exact Ring.mem_jacobson_iff.mp
      (Ideal.jacobson_bot.le (one_sub_one_tmul_mem_jacobson a h_nilp)) x
  · rw [map_add, map_mul, map_sub, map_one, frobeniusTensor_one_tmul]
    linear_combination (1 - α) * hx

/-- **Existence of unramified periods (Lang's equation with group and Weil-pair actions).**
Under the hypotheses of `exists_isUnit_mul_frobeniusTensor_eq` with `k` a domain, given a
ring-endomorphism action of a monoid `G` on `k` and a residual map `π : k →+* k₀` to a ring of
characteristic `p`, there is a unit `y ∈ (W(k) ⊗[ℤ_[p]] T)ˣ` such that `(1 ⊗ a) * φ(y) = y`,
every `(n, g) ∈ ℕ × G` preserves the `T`-line `(1 ⊗ T) · y`, and every Weil pair `(g, n)` satisfies
`φ^n (g • y) = y` and `g • y = (1 ⊗ a^n) * y`. -/
theorem exists_unramified_period [IsDomain k] [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e)
    {G : Type*} [Monoid G] [MulSemiringAction G k]
    {k₀ : Type*} [CommRing k₀] [CharP k₀ p] (π : k →+* k₀) :
    ∃ y : 𝕎 k ⊗[ℤ_[p]] T,
      IsUnit y ∧
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor hAlg T y = y ∧
      (∀ (n : ℕ) (g : G), ∃ o : T,
        (frobeniusTensor hAlg T ^ n)
          (mapTensor hAlg hAlg T (MulSemiringAction.toRingHom G k g) y) =
          ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o) * y) ∧
      (∀ (g : G) (n : ℕ), (∀ x : k, (π (g • x)) ^ (p ^ n) = π x) →
        (frobeniusTensor hAlg T ^ n)
          (mapTensor hAlg hAlg T (MulSemiringAction.toRingHom G k g) y) = y ∧
        mapTensor hAlg hAlg T (MulSemiringAction.toRingHom G k g) y =
          ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] (a ^ n)) * y) := by
  obtain ⟨y, hy, hy_eq⟩ := exists_isUnit_mul_frobeniusTensor_eq hAlg a h_nilp
  refine ⟨y, hy, hy_eq, fun n g ↦
    exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq hAlg hy hy_eq _ n, fun g n hweil ↦ ?_⟩
  let f := MulSemiringAction.toRingHom G k g
  have hstep := one_tmul_pow_mul_frobeniusTensor_pow_mapTensor_eq_of_mul_frobeniusTensor_eq
    hAlg hy_eq f n
  obtain ⟨o, ho⟩ := exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq hAlg hy hy_eq f n
  let _ : Algebra ℤ_[p] (𝕎 k₀) := (padicConstants p k₀).toAlgebra
  have hAlg₀ : algebraMap ℤ_[p] (𝕎 k₀) = padicConstants p k₀ := rfl
  have := CharP.nontrivial_of_char_ne_one (R := k₀) (Fact.out : p.Prime).ne_one
  let red := mapTensor hAlg hAlg₀ T π
  have hweil_fix : (frobeniusTensor hAlg T ^ n) (mapTensor hAlg hAlg T f y) = y := by
    have hred_y := mapTensor_frobeniusTensor_pow_mapTensor_eq hAlg hAlg₀ π (f := f) hweil y
    rw [ho, map_mul] at hred_y
    have h1 : red ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o) = 1 :=
      (hy.map red).mul_right_cancel (by simpa [red, mul_one] using hred_y)
    have h2 : (1 : 𝕎 k₀) ⊗ₜ[ℤ_[p]] o = (1 : 𝕎 k₀) ⊗ₜ[ℤ_[p]] (1 : T) := by
      simpa [red, Algebra.TensorProduct.one_def] using h1
    rw [ho, Algebra.TensorProduct.includeRight_injective
      (padicConstants_injective (p := p) (k := k₀)) h2, ← Algebra.TensorProduct.one_def, one_mul]
  exact ⟨hweil_fix, by rw [← hstep, hweil_fix, Algebra.TensorProduct.tmul_pow, one_pow]⟩

end TauCeti.WittVector
