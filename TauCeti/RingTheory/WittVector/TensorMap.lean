/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.PadicConstants

import Mathlib.RingTheory.WittVector.Identities

/-!
# Base-changed Frobenius and functorial maps on `W(k) ⊗[ℤ_[p]] T`

For a characteristic-`p` ring `k` with `W(k)` carrying its canonical `ℤ_[p]`-algebra structure
and any `ℤ_[p]`-algebra `T`, this file defines:

* `TauCeti.WittVector.frobeniusTensor`: the Frobenius `ℤ_[p]`-algebra endomorphism `φ ⊗ id` on
  `W(k) ⊗[ℤ_[p]] T`, with iterate lemma `frobeniusTensor_pow_tmul`.
* `TauCeti.WittVector.mapTensor`: the base-changed map `W(f) ⊗ id` on `W(k) ⊗[ℤ_[p]] T` induced by
  a ring homomorphism `f : k →+* k'`, with functoriality (`mapTensor_id`, `mapTensor_comp`) and
  Frobenius-commutation lemmas (`frobeniusTensor_comp_mapTensor`, `frobeniusTensor_mapTensor`).

## Provenance

Extracted from `TauCeti/RingTheory/WittVector/ArtinSchreier/Lang.lean`, originally adapted from
`src/Lib/PadicHodge/Characters.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]

local notation "𝕎" => _root_.WittVector p

/-- The Witt Frobenius extended to a `ℤ_[p]`-algebra endomorphism `φ ⊗ id` of `W(k) ⊗[ℤ_[p]] T`. -/
def frobeniusTensor (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [Algebra ℤ_[p] (_root_.WittVector p k)] (T : Type*) [CommRing T] [Algebra ℤ_[p] T] :
    _root_.WittVector p k ⊗[ℤ_[p]] T →ₐ[ℤ_[p]] _root_.WittVector p k ⊗[ℤ_[p]] T :=
  Algebra.TensorProduct.rTensor T
    (_root_.WittVector.frobeniusAlgHom (R := ℤ_[p]) (K := k) fun z ↦ by
      rw [algebraMap_eq_padicConstants, frobenius_padicConstants])

@[simp]
theorem frobeniusTensor_tmul [Algebra ℤ_[p] (𝕎 k)]
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (w : 𝕎 k) (t : T) :
    frobeniusTensor p k T (w ⊗ₜ[ℤ_[p]] t) =
      _root_.WittVector.frobenius w ⊗ₜ[ℤ_[p]] t := by
  simp [frobeniusTensor]

@[simp]
theorem frobeniusTensor_pow_tmul [Algebra ℤ_[p] (𝕎 k)]
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (r : ℕ) (w : 𝕎 k) (t : T) :
    (frobeniusTensor p k T ^ r) (w ⊗ₜ[ℤ_[p]] t) =
      (_root_.WittVector.frobenius^[r] w) ⊗ₜ[ℤ_[p]] t := by
  rw [AlgHom.coe_pow]
  have hsc : Function.Semiconj (· ⊗ₜ[ℤ_[p]] t)
      _root_.WittVector.frobenius (frobeniusTensor p k T) :=
    fun w' ↦ (frobeniusTensor_tmul T w' t).symm
  exact (hsc.iterate_right r w).symm

/-- The `ℤ_[p]`-algebra map `W(f) ⊗ id` from `W(k) ⊗[ℤ_[p]] T` to `W(k') ⊗[ℤ_[p]] T` induced by
a ring homomorphism `f : k →+* k'`. -/
def mapTensor (p : ℕ) [Fact p.Prime] {k k' : Type*} [CommRing k] [CharP k p] [CommRing k']
    [CharP k' p] [Algebra ℤ_[p] (_root_.WittVector p k)] [Algebra ℤ_[p] (_root_.WittVector p k')]
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') :
    _root_.WittVector p k ⊗[ℤ_[p]] T →ₐ[ℤ_[p]] _root_.WittVector p k' ⊗[ℤ_[p]] T :=
  Algebra.TensorProduct.rTensor T (f.wittVectorMapAlgHom fun z ↦ by simp)

@[simp]
theorem mapTensor_tmul {k' : Type*} [CommRing k'] [CharP k' p] [Algebra ℤ_[p] (𝕎 k)]
    [Algebra ℤ_[p] (𝕎 k')] {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    (f : k →+* k') (w : 𝕎 k) (t : T) :
    mapTensor p T f (w ⊗ₜ[ℤ_[p]] t) = _root_.WittVector.map f w ⊗ₜ[ℤ_[p]] t := by
  simp [mapTensor]

@[simp]
theorem mapTensor_id [Algebra ℤ_[p] (𝕎 k)] (T : Type*) [CommRing T] [Algebra ℤ_[p] T] :
    mapTensor p T (RingHom.id k) = AlgHom.id ℤ_[p] (𝕎 k ⊗[ℤ_[p]] T) := by
  apply Algebra.TensorProduct.ext'
  intro w t
  simp [_root_.WittVector.map_id]

theorem mapTensor_comp {k' k'' : Type*} [CommRing k'] [CharP k' p] [CommRing k''] [CharP k'' p]
    [Algebra ℤ_[p] (𝕎 k)] [Algebra ℤ_[p] (𝕎 k')] [Algebra ℤ_[p] (𝕎 k'')]
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (g : k' →+* k'') (f : k →+* k') :
    mapTensor p T (g.comp f) =
      (mapTensor p T g).comp (mapTensor p T f) := by
  apply Algebra.TensorProduct.ext'
  intro w t
  simp [_root_.WittVector.map_comp]

/-- `frobeniusTensor` commutes with `mapTensor`. -/
theorem frobeniusTensor_comp_mapTensor {k' : Type*} [CommRing k'] [CharP k' p]
    [Algebra ℤ_[p] (𝕎 k)] [Algebra ℤ_[p] (𝕎 k')]
    (T : Type*) [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') :
    (frobeniusTensor p k' T).comp (mapTensor p T f) =
      (mapTensor p T f).comp (frobeniusTensor p k T) := by
  ext x <;> simp [map_frobenius]

@[simp]
theorem frobeniusTensor_mapTensor {k' : Type*} [CommRing k'] [CharP k' p]
    [Algebra ℤ_[p] (𝕎 k)] [Algebra ℤ_[p] (𝕎 k')]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (f : k →+* k') (z : 𝕎 k ⊗[ℤ_[p]] T) :
    frobeniusTensor p k' T (mapTensor p T f z) =
      mapTensor p T f (frobeniusTensor p k T z) :=
  AlgHom.congr_fun (frobeniusTensor_comp_mapTensor T f) z

end TauCeti.WittVector
