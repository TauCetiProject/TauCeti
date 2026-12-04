/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.WittVector.PadicConstants

import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic

/-!
# Lang's equation and unramified periods over Witt vectors

Let `k` be a perfect, absolutely integrally closed ring of characteristic `p`, and let `T` be a
finite projective `ℤ_[p]`-algebra. Equipping `W(k)` with a `ℤ_[p]`-algebra structure given by
`padicConstants p k`, we solve the rank-one multiplicative Lang equation `(1 ⊗ a) * φ(y) = y` in
`(W(k) ⊗[ℤ_[p]] T)ˣ` whenever `1 - a` is nilpotent modulo `p`, and deduce the stability of the
`T`-line of `y` under commuting ring endomorphisms together with the Weil-pair action.

## Main results

* `TauCeti.WittVector.frobeniusTensor`, `TauCeti.WittVector.frobeniusTensor_tmul`: the Frobenius
  `ℤ_[p]`-algebra endomorphism `φ ⊗ id` on `W(k) ⊗[ℤ_[p]] T`.
* `TauCeti.WittVector.mapTensor`, `TauCeti.WittVector.mapTensor_tmul`: the base-changed map
  `W(f) ⊗ id` on `W(k) ⊗[ℤ_[p]] T` induced by `f : k →+* k'`.
* `TauCeti.WittVector.exists_one_tmul_eq_of_frobeniusTensor_eq`: over a domain `k` and flat `T`,
  every Frobenius-fixed element of `W(k) ⊗[ℤ_[p]] T` lies in `1 ⊗ T`.
* `TauCeti.WittVector.map_frobeniusTensor_pow_mapTensor_eq`: a Weil pair `(f, n)` acts trivially
  on `W(k) ⊗[ℤ_[p]] T` after reduction to `W(k₀) ⊗[ℤ_[p]] T`.
* `TauCeti.WittVector.surjective_frobeniusTensor_sub_id`: `φ ⊗ id - id` is surjective on
  `W(k) ⊗[ℤ_[p]] T` when `k` is perfect and absolutely integrally closed.
* `TauCeti.WittVector.surjective_mul_frobeniusTensor_sub_id`: `(1 ⊗ a) * (φ ⊗ id) - id` is
  surjective on `W(k) ⊗[ℤ_[p]] T` when `1 - a` is nilpotent modulo `p`.
* `TauCeti.WittVector.exists_isUnit_mul_frobeniusTensor_eq`: Lang's equation `(1 ⊗ a) * φ(y) = y`
  has a unit solution in `W(k) ⊗[ℤ_[p]] T` when `1 - a` is nilpotent modulo `p`.
* `TauCeti.WittVector.exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq`: any unit solution of
  `(1 ⊗ a) * φ(y) = y` has its `T`-line preserved by `φ^n ∘ W(f)`.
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

/-- The Witt Frobenius extended to a `ℤ_[p]`-algebra endomorphism `φ ⊗ id` of `W(k) ⊗[ℤ_[p]] T`. -/
def frobeniusTensor [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] :
    𝕎 k ⊗[ℤ_[p]] T →ₐ[ℤ_[p]] 𝕎 k ⊗[ℤ_[p]] T :=
  Algebra.TensorProduct.map
    { toRingHom := _root_.WittVector.frobenius
      commutes' := fun z ↦ by simp [hAlg] }
    (AlgHom.id ℤ_[p] T)

@[simp]
theorem frobeniusTensor_tmul [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (w : 𝕎 k) (t : T) :
    frobeniusTensor hAlg T (w ⊗ₜ[ℤ_[p]] t) = _root_.WittVector.frobenius w ⊗ₜ[ℤ_[p]] t := by rfl

/-- The `ℤ_[p]`-algebra map `W(f) ⊗ id` from `W(k) ⊗[ℤ_[p]] T` to `W(k') ⊗[ℤ_[p]] T` induced by
a ring homomorphism `f : k →+* k'`. -/
def mapTensor {k' : Type*} [CommRing k'] [CharP k' p] [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k) [Algebra ℤ_[p] (𝕎 k')]
    (hAlg' : algebraMap ℤ_[p] (𝕎 k') = padicConstants p k')
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') :
    𝕎 k ⊗[ℤ_[p]] T →ₐ[ℤ_[p]] 𝕎 k' ⊗[ℤ_[p]] T :=
  Algebra.TensorProduct.map
    { toRingHom := _root_.WittVector.map f
      commutes' := fun z ↦ by simp [hAlg, hAlg'] }
    (AlgHom.id ℤ_[p] T)

@[simp]
theorem mapTensor_tmul {k' : Type*} [CommRing k'] [CharP k' p] [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k) [Algebra ℤ_[p] (𝕎 k')]
    (hAlg' : algebraMap ℤ_[p] (𝕎 k') = padicConstants p k')
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') (w : 𝕎 k) (t : T) :
    mapTensor hAlg hAlg' T f (w ⊗ₜ[ℤ_[p]] t) = _root_.WittVector.map f w ⊗ₜ[ℤ_[p]] t := by rfl

/-- Over a domain `k` of characteristic `p` and a flat `ℤ_[p]`-algebra `T`, every element of
`W(k) ⊗[ℤ_[p]] T` fixed by `φ ⊗ id` has the form `1 ⊗ o` for some `o : T`. -/
theorem exists_one_tmul_eq_of_frobeniusTensor_eq [IsDomain k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Flat ℤ_[p] T]
    {z : 𝕎 k ⊗[ℤ_[p]] T} (hz : frobeniusTensor hAlg T z = z) :
    ∃ o : T, (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o = z := by
  let φ₀ : 𝕎 k →ₐ[ℤ_[p]] 𝕎 k :=
    { toRingHom := _root_.WittVector.frobenius, commutes' := fun z ↦ by simp [hAlg] }
  let d : 𝕎 k →ₗ[ℤ_[p]] 𝕎 k := φ₀.toLinearMap - LinearMap.id
  have happly (x : 𝕎 k ⊗[ℤ_[p]] T) : d.rTensor T x = frobeniusTensor hAlg T x - x := by
    induction x using TensorProduct.inductionOn with
    | tmul w t => simp [d, φ₀]
    | add x y hx hy => rw [map_add, hx, hy, map_add]; abel
  have hexact : Function.Exact (Algebra.linearMap ℤ_[p] (𝕎 k)) d := fun c ↦ by
    refine ⟨fun hc ↦ ?_, fun ⟨r, hr⟩ ↦ by subst hr; simp [d, φ₀, hAlg]⟩
    obtain ⟨r, hr⟩ := (frobenius_eq_self_iff (p := p) (k := k)).mp (sub_eq_zero.mp hc)
    exact ⟨r, by rw [Algebra.linearMap_apply, hAlg, hr]⟩
  obtain ⟨u, hu⟩ := (Module.Flat.rTensor_exact T hexact z).mp (by rw [happly, hz, sub_self])
  obtain ⟨o, rfl⟩ := (TensorProduct.lid ℤ_[p] T).symm.surjective u
  exact ⟨o, by simpa using hu⟩

/-- A Weil pair `(f, n)` (meaning `(π (f x)) ^ (p ^ n) = π x` for all `x ∈ k`) acts trivially on
`W(k) ⊗[ℤ_[p]] T` after base-changing `W(π) : W(k) → W(k₀)`. -/
theorem map_frobeniusTensor_pow_mapTensor_eq [Algebra ℤ_[p] (𝕎 k)]
    (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    {k₀ : Type*} [CommRing k₀] [CharP k₀ p] [Algebra ℤ_[p] (𝕎 k₀)]
    (hAlg₀ : algebraMap ℤ_[p] (𝕎 k₀) = padicConstants p k₀) (π : k →+* k₀)
    {f : k →+* k} {n : ℕ} (hweil : ∀ x : k, (π (f x)) ^ (p ^ n) = π x) (z : 𝕎 k ⊗[ℤ_[p]] T) :
    mapTensor hAlg hAlg₀ T π ((frobeniusTensor hAlg T ^ n) (mapTensor hAlg hAlg T f z)) =
      mapTensor hAlg hAlg₀ T π z := by
  induction z using TensorProduct.inductionOn with
  | tmul w t =>
    have hpow (u : 𝕎 k) (r : ℕ) : (frobeniusTensor hAlg T ^ r) (u ⊗ₜ[ℤ_[p]] t) =
        (_root_.WittVector.frobenius^[r] u) ⊗ₜ[ℤ_[p]] t := by
      induction r with
      | zero => rfl
      | succ r hr =>
        rw [pow_succ', AlgHom.mul_apply, hr, frobeniusTensor_tmul, Function.iterate_succ_apply']
    have hcoeff (r : ℕ) (u : 𝕎 k) (i : ℕ) :
        (_root_.WittVector.frobenius^[r] u).coeff i = (u.coeff i) ^ (p ^ r) := by
      induction r generalizing u with
      | zero => simp
      | succ r hr => rw [Function.iterate_succ_apply', coeff_frobenius_charP, hr, pow_succ, pow_mul]
    rw [mapTensor_tmul, hpow, mapTensor_tmul, mapTensor_tmul]
    congr 1; ext i
    rw [map_coeff, hcoeff, map_pow, map_coeff, map_coeff]
    exact hweil (w.coeff i)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Any unit solution `y` of `(1 ⊗ a) * φ(y) = y` over a domain `k` and flat `ℤ_[p]`-algebra `T`
satisfies `(1 ⊗ a)^m * φ^m(W(f) y) = W(f) y` and has its `T`-line preserved by `φ^n ∘ W(f)`. -/
theorem exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq [IsDomain k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Flat ℤ_[p] T]
    {a : T} {y : 𝕎 k ⊗[ℤ_[p]] T} (hy : IsUnit y)
    (hy_eq : ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor hAlg T y = y) (f : k →+* k) (n : ℕ) :
    (((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) ^ n * (frobeniusTensor hAlg T ^ n) (mapTensor hAlg hAlg T f y) =
      mapTensor hAlg hAlg T f y) ∧
    ∃ o : T, (frobeniusTensor hAlg T ^ n) (mapTensor hAlg hAlg T f y) =
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o) * y := by
  let φ := frobeniusTensor hAlg T; let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  have hα_pow (m : ℕ) : (φ ^ m) α = α := by
    induction m with | zero => rfl | succ m ih => rw [pow_succ', AlgHom.mul_apply, ih]; simp [φ, α]
  have hcomm (z : 𝕎 k ⊗[ℤ_[p]] T) :
      φ (mapTensor hAlg hAlg T f z) = mapTensor hAlg hAlg T f (φ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul w t => simp [φ, map_frobenius] | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  have hstep (m : ℕ) : α ^ m * (φ ^ m) (mapTensor hAlg hAlg T f y) = mapTensor hAlg hAlg T f y := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hαf : mapTensor hAlg hAlg T f α = α := by simp [α]
      calc α ^ (m + 1) * (φ ^ (m + 1)) (mapTensor hAlg hAlg T f y)
          = α ^ m * (α * (φ ^ m) (mapTensor hAlg hAlg T f (φ y))) := by
            rw [pow_succ, mul_assoc, pow_succ, AlgHom.mul_apply, hcomm]
        _ = α ^ m * (φ ^ m) (mapTensor hAlg hAlg T f (α * φ y)) := by
            rw [map_mul (mapTensor hAlg hAlg T f), map_mul (φ ^ m), hαf, hα_pow]
        _ = mapTensor hAlg hAlg T f y := by rw [hy_eq, ih]
  refine ⟨hstep n, ?_⟩
  obtain ⟨z, hz⟩ : y ∣ (φ ^ n) (mapTensor hAlg hAlg T f y) := hy.dvd
  have hz_fix : φ z = z := by
    have hstep1 : α * φ (mapTensor hAlg hAlg T f y) = mapTensor hAlg hAlg T f y := by
      simpa using hstep 1
    have hiter := congrArg (φ ^ n) hstep1
    rw [map_mul, hα_pow, ← AlgHom.mul_apply, ← pow_succ, pow_succ', AlgHom.mul_apply] at hiter
    exact hy.mul_left_cancel <| by
      calc y * φ z = (α * φ y) * φ z := by rw [hy_eq]
        _ = α * φ (y * z) := by rw [map_mul, mul_assoc]
        _ = y * z := by rw [← hz, hiter]
  obtain ⟨o, ho⟩ := exists_one_tmul_eq_of_frobeniusTensor_eq hAlg hz_fix
  exact ⟨o, by rw [hz, ho, mul_comm]⟩

variable [PerfectRing k p]

/-- The map `φ ⊗ id - id` is surjective on `W(k) ⊗[ℤ_[p]] T` whenever `k` is perfect and
absolutely integrally closed. -/
theorem surjective_frobeniusTensor_sub_id [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] :
    Function.Surjective fun z : 𝕎 k ⊗[ℤ_[p]] T ↦ frobeniusTensor hAlg T z - z := by
  let φ₀ : 𝕎 k →ₐ[ℤ_[p]] 𝕎 k :=
    { toRingHom := _root_.WittVector.frobenius, commutes' := fun z ↦ by simp [hAlg] }
  let d : 𝕎 k →ₗ[ℤ_[p]] 𝕎 k := φ₀.toLinearMap - LinearMap.id
  have hd : Function.Surjective d := fun c ↦ by
    simpa only [d, φ₀, LinearMap.sub_apply, AlgHom.toLinearMap_apply, AlgHom.coe_mk,
      RingHom.coe_coe, LinearMap.id_apply, one_mul] using
        _root_.WittVector.surjective_frobenius_sub_mul (1 : 𝕎 k) c
  have happly (z : 𝕎 k ⊗[ℤ_[p]] T) : d.rTensor T z = frobeniusTensor hAlg T z - z := by
    induction z using TensorProduct.inductionOn with
    | tmul w t => simp [d, φ₀]
    | add x y hx hy => rw [map_add, hx, hy, map_add]; abel
  intro v; obtain ⟨x, hx⟩ := d.rTensor_surjective T hd v
  exact ⟨x, by simpa only [← happly] using hx⟩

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
  have hα : φ α = α := by simp [φ, α]
  have happrox (m : ℕ) (v : 𝕎 k ⊗[ℤ_[p]] T) :
      ∃ n w : 𝕎 k ⊗[ℤ_[p]] T, v = α * φ n - n + (1 - α) ^ m * w := by
    induction m with
    | zero => exact ⟨0, v, by simp⟩
    | succ m ih =>
      obtain ⟨n, w, hv⟩ := ih
      obtain ⟨x, rfl⟩ := surjective_frobeniusTensor_sub_id hAlg T w
      refine ⟨n + (1 - α) ^ m * x, φ x, ?_⟩
      simp only [hv, map_add, map_mul, map_pow, map_sub, map_one, hα]; ring
  have hpow : (1 - α) ^ e = (p : 𝕎 k) • ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] b) := by
    have h1 : (1 - α) ^ e = (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] ((1 - a) ^ e) := by
      simpa [α, Algebra.TensorProduct.one_def, TensorProduct.tmul_sub] using
        ((Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := 𝕎 k) (B := T)).map_pow
          (1 - a) e).symm
    rw [h1, hb, ← nsmul_eq_mul, ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_one]
    simp [TensorProduct.smul_tmul']
  have : IsAdicComplete (Ideal.span {(p : 𝕎 k)}) (𝕎 k ⊗[ℤ_[p]] T) :=
    IsAdicComplete.of_finite_projective (Ideal.span {(p : 𝕎 k)}) (𝕎 k ⊗[ℤ_[p]] T)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI : I.map (algebraMap ℤ (𝕎 k)) = Ideal.span {(p : 𝕎 k)} := by simp [I, Ideal.map_span]
  have : IsAdicComplete I (𝕎 k ⊗[ℤ_[p]] T) :=
    (IsAdicComplete.map_algebraMap_iff (R := ℤ) (S := 𝕎 k) I (𝕎 k ⊗[ℤ_[p]] T)).mp
      (hI ▸ inferInstance)
  let P : (𝕎 k ⊗[ℤ_[p]] T) →ₗ[ℤ] (𝕎 k ⊗[ℤ_[p]] T) :=
    ((AddMonoidHom.mulLeft α).comp φ.toAddMonoidHom - AddMonoidHom.id _).toIntLinearMap
  apply surjective_of_mkQ_comp_surjective (I := I) (f := P)
  intro y; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (I • ⊤) y; obtain ⟨n, w, hv⟩ := happrox e v
  refine ⟨n, (Submodule.Quotient.eq _).mpr ?_⟩
  have hdiff : P n - v = -((p : ℤ) • (((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] b) * w)) := by
    have hPz : P n = α * φ n - n := rfl
    rw [hPz, hv, hpow, Algebra.smul_mul_assoc, Algebra.smul_def, map_natCast, natCast_zsmul,
      nsmul_eq_mul]; abel
  rw [hdiff]; exact neg_mem (Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)

/-- **Lang's equation in `W(k) ⊗[ℤ_[p]] T`.** If `k` is perfect and absolutely integrally closed,
`T` is a finite projective `ℤ_[p]`-algebra, and `1 - a` is nilpotent modulo `p`, then there exists
a unit `y ∈ (W(k) ⊗[ℤ_[p]] T)ˣ` such that `(1 ⊗ a) * φ(y) = y`. -/
theorem exists_isUnit_mul_frobeniusTensor_eq [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e) :
    ∃ y : 𝕎 k ⊗[ℤ_[p]] T, IsUnit y ∧
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor hAlg T y = y := by
  obtain ⟨e, b, hb⟩ := h_nilp
  let φ := frobeniusTensor hAlg T; let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  obtain ⟨x, hx⟩ := surjective_mul_frobeniusTensor_sub_id hAlg a ⟨e, b, hb⟩ 1
  refine ⟨(1 - α) * x + 1, ?_, ?_⟩
  · have hpow : (1 - α) ^ e = (p : 𝕎 k) • ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] b) := by
      have h1 : (1 - α) ^ e = (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] ((1 - a) ^ e) := by
        simpa [α, Algebra.TensorProduct.one_def, TensorProduct.tmul_sub] using
          ((Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := 𝕎 k) (B := T)).map_pow
            (1 - a) e).symm
      rw [h1, hb, ← nsmul_eq_mul, ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_one]
      simp [TensorProduct.smul_tmul']
    have : IsAdicComplete (Ideal.span {(p : 𝕎 k)}) (𝕎 k ⊗[ℤ_[p]] T) :=
      IsAdicComplete.of_finite_projective (Ideal.span {(p : 𝕎 k)}) (𝕎 k ⊗[ℤ_[p]] T)
    have : IsAdicComplete ((Ideal.span {(p : 𝕎 k)}).map
        (algebraMap (𝕎 k) (𝕎 k ⊗[ℤ_[p]] T))) (𝕎 k ⊗[ℤ_[p]] T) :=
      (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p : 𝕎 k)}) (𝕎 k ⊗[ℤ_[p]] T)).mpr
        inferInstance
    refine Ring.mem_jacobson_iff.mp (Ideal.jacobson_bot.le (Ideal.isRadical_jacobson _ ⟨e, ?_⟩)) x
    rw [Ideal.jacobson_bot]
    refine IsAdicComplete.le_jacobson ((Ideal.span {(p : 𝕎 k)}).map
      (algebraMap (𝕎 k) (𝕎 k ⊗[ℤ_[p]] T))) ?_
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, hpow, Algebra.smul_def]
    exact dvd_mul_right _ _
  · have hα : φ α = α := by simp [φ, α]
    rw [map_add, map_mul, map_sub, map_one, hα]
    linear_combination (1 - α) * hx

/-- **Existence of unramified periods (Lang's equation with group and Weil-pair actions).**
Under the hypotheses of `exists_isUnit_mul_frobeniusTensor_eq` with `k` a domain, given a
ring-endomorphism action of a monoid `G` on `k` and a residual map `π : k →+* k₀` to a nontrivial
ring of characteristic `p`, there is a unit `y ∈ (W(k) ⊗[ℤ_[p]] T)ˣ` such that `(1 ⊗ a) * φ(y) = y`,
every `(n, g) ∈ ℕ × G` preserves the `T`-line `(1 ⊗ T) · y`, and every Weil pair `(g, n)` satisfies
`φ^n (g • y) = y` and `g • y = (1 ⊗ a^n) * y`. -/
theorem exists_unramified_period [IsDomain k] [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)] (hAlg : algebraMap ℤ_[p] (𝕎 k) = padicConstants p k)
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e)
    {G : Type*} [Monoid G] [MulSemiringAction G k]
    {k₀ : Type*} [CommRing k₀] [CharP k₀ p] [Nontrivial k₀] (π : k →+* k₀) :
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
    (exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq hAlg hy hy_eq _ n).right, fun g n hweil ↦ ?_⟩
  let f := MulSemiringAction.toRingHom G k g
  obtain ⟨hstep, o, ho⟩ := exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq hAlg hy hy_eq f n
  let _ : Algebra ℤ_[p] (𝕎 k₀) := (padicConstants p k₀).toAlgebra
  have hAlg₀ : algebraMap ℤ_[p] (𝕎 k₀) = padicConstants p k₀ := rfl
  let red := mapTensor hAlg hAlg₀ T π
  have hweil_fix : (frobeniusTensor hAlg T ^ n) (mapTensor hAlg hAlg T f y) = y := by
    have hred_y := map_frobeniusTensor_pow_mapTensor_eq hAlg hAlg₀ π (f := f) hweil y
    rw [ho, map_mul] at hred_y
    have h1 : red ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o) = 1 :=
      (hy.map red).mul_right_cancel (by simpa [red, mul_one] using hred_y)
    have h2 : (1 : 𝕎 k₀) ⊗ₜ[ℤ_[p]] o = (1 : 𝕎 k₀) ⊗ₜ[ℤ_[p]] (1 : T) := by
      simpa [red, Algebra.TensorProduct.one_def] using h1
    rw [ho, Algebra.TensorProduct.includeRight_injective
      (padicConstants_injective (p := p) (k := k₀)) h2, ← Algebra.TensorProduct.one_def, one_mul]
  have hpow_a : ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) ^ n = (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] (a ^ n) :=
    ((Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := 𝕎 k) (B := T)).map_pow a n).symm
  exact ⟨hweil_fix, by rw [← hstep, hweil_fix, hpow_a]⟩

end TauCeti.WittVector
