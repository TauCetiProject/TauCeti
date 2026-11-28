/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RingTheory.Spectrum.Prime.Rank.Decomposition

import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.Idempotents.BalancedExtension
import TauCeti.RingTheory.Spectrum.Prime.Idempotent
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Zero and base-change API for clopen-glued modules

This file extends the clopen-glued module `PrimeSpectrum.ClopenGlued` from
`TauCeti.RingTheory.Spectrum.Prime.Rank.Decomposition` with its vanishing on the zero rank
function (`PrimeSpectrum.subsingleton_clopenGlued_zero`) and compatibility with arbitrary extension
of scalars (`PrimeSpectrum.balancedExtensionClopenGluedEquiv`), together with its coordinatewise
pure-tensor evaluation rule (`PrimeSpectrum.coe_balancedExtensionClopenGluedEquiv_tmul`).

## Main definitions

* `PrimeSpectrum.balancedExtensionClopenGluedEquiv`: compatibility of `PrimeSpectrum.ClopenGlued`
  with arbitrary extension of scalars along `φ : R →+* S`.

## Main results

* `PrimeSpectrum.subsingleton_clopenGlued_zero`: `PrimeSpectrum.ClopenGlued 0` is a
  subsingleton.
* `PrimeSpectrum.coe_balancedExtensionClopenGluedEquiv_tmul`: coordinatewise evaluation of
  `PrimeSpectrum.balancedExtensionClopenGluedEquiv` on pure tensors.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2, pp. 71–72
  and Exercise II.2.6, p. 79.
-/

public section

open scoped Pointwise
open TopologicalSpace

universe u v

namespace PrimeSpectrum

private theorem smul_top_eq_span_singleton {R : Type*} [CommRing R] (e : R) :
    e • (⊤ : Submodule R R) = Ideal.span {e} := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, trivial, hy.symm⟩⟩

/-- The clopen-glued module for the zero rank function is trivial. -/
instance subsingleton_clopenGlued_zero (R : Type u) [CommRing R] :
    Subsingleton (ClopenGlued (0 : LocallyConstant (PrimeSpectrum R) ℕ)) :=
  have (k : (0 : LocallyConstant (PrimeSpectrum R) ℕ).range_finite.toFinset) :
      Subsingleton (Fin k.val →
        ↥(fiberIdempotent (0 : LocallyConstant (PrimeSpectrum R) ℕ).isLocallyConstant k.val •
          (⊤ : Submodule R R))) := by
    obtain ⟨_, hp⟩ := (0 : LocallyConstant (PrimeSpectrum R) ℕ).range_finite.mem_toFinset.1
      k.property
    have hk : k.val = 0 := hp.symm
    rw [hk]
    infer_instance
  inferInstance

section BaseChange

variable {R : Type u} [CommRing R] (f : LocallyConstant (PrimeSpectrum R) ℕ)

/-- Every value in the finite range of `f ∘ Spec φ` lies in the finite range of `f`. -/
theorem mem_range_finite_of_mem_comap {S : Type v} [CommRing S] (φ : R →+* S) {k : ℕ}
    (hk : k ∈ (f.comap ⟨comap φ, continuous_comap φ⟩).range_finite.toFinset) :
    k ∈ f.range_finite.toFinset := by
  obtain ⟨q, hq⟩ :=
    (f.comap ⟨comap φ, continuous_comap φ⟩).range_finite.mem_toFinset.1 hk
  exact f.range_finite.mem_toFinset.2 ⟨comap φ q, hq⟩

private theorem fiberIdempotent_eq {R' : Type*} [CommRing R']
    (g : LocallyConstant (PrimeSpectrum R') ℕ) (k : ℕ) :
    fiberIdempotent g.isLocallyConstant k =
      (isIdempotentElemEquivClopens.symm (g.fiberClopens k)).val :=
  ((eq_fiberIdempotent_iff g.isLocallyConstant
    (isIdempotentElemEquivClopens.symm (g.fiberClopens k)).prop).2
    ((congrArg SetLike.coe (basicOpen_isIdempotentElemEquivClopens_symm _)).trans
      (LocallyConstant.coe_fiberClopens g k))).symm

private theorem map_fiberIdempotent {S : Type v} [CommRing S] (φ : R →+* S) (k : ℕ) :
    φ (fiberIdempotent f.isLocallyConstant k) =
      fiberIdempotent (f.comap ⟨comap φ, continuous_comap φ⟩).isLocallyConstant k := by
  rw [fiberIdempotent_eq, fiberIdempotent_eq, ← LocallyConstant.preimage_fiberClopens]
  exact (congrArg Subtype.val
    (isIdempotentElemEquivClopens_symm_comap φ (f.fiberClopens k))).symm

private noncomputable def factorBalancedExtensionEquiv {S : Type v} [CommRing S] (φ : R →+* S)
    (k : ℕ) :
    TauCeti.BalancedExtension φ
        ↥(fiberIdempotent f.isLocallyConstant k • (⊤ : Submodule R R)) ≃ₗ[S]
      ↥(fiberIdempotent (f.comap ⟨comap φ, continuous_comap φ⟩).isLocallyConstant k •
        (⊤ : Submodule S S)) :=
  (TauCeti.BalancedExtension.congr φ
    (LinearEquiv.ofEq _ _ (smul_top_eq_span_singleton _))).trans <|
    ((isIdempotentElem_fiberIdempotent f.isLocallyConstant k).balancedExtensionSpanSingletonEquiv
      φ).trans <|
      (LinearEquiv.ofEq _ _ (by rw [map_fiberIdempotent])).trans
        (LinearEquiv.ofEq _ _ (smul_top_eq_span_singleton _)).symm

private theorem coe_ofEq_submodule {S : Type*} [Ring S] {p q : Submodule S S} (h : p = q)
    (y : p) : (LinearEquiv.ofEq p q h y : S) = (y : S) :=
  (rfl)

@[simp]
private theorem coe_factorBalancedExtensionEquiv_tmul {S : Type v} [CommRing S] (φ : R →+* S)
    (k : ℕ) (s : S)
    (x : ↥(fiberIdempotent f.isLocallyConstant k • (⊤ : Submodule R R))) :
    (factorBalancedExtensionEquiv f φ k (TauCeti.BalancedExtension.tmul φ s x) : S) =
      s * φ (x : R) := by
  simp only [factorBalancedExtensionEquiv, LinearEquiv.trans_apply,
    TauCeti.BalancedExtension.congr_tmul, LinearEquiv.ofEq_symm, coe_ofEq_submodule]
  exact (IsIdempotentElem.coe_balancedExtensionSpanSingletonEquiv_tmul φ
    (isIdempotentElem_fiberIdempotent f.isLocallyConstant k) s _).trans (by rfl)

private noncomputable def rankPieceBalancedExtensionEquiv {S : Type v} [CommRing S] (φ : R →+* S)
    (k : ℕ) :
    TauCeti.BalancedExtension φ
        (Fin k → ↥(fiberIdempotent f.isLocallyConstant k • (⊤ : Submodule R R))) ≃ₗ[S]
      (Fin k → ↥(fiberIdempotent (f.comap ⟨comap φ, continuous_comap φ⟩).isLocallyConstant k •
        (⊤ : Submodule S S))) :=
  (TauCeti.BalancedExtension.piEquiv φ (Fin k) _).trans
    (LinearEquiv.piCongrRight fun _ ↦ factorBalancedExtensionEquiv f φ k)

@[simp]
private theorem coe_rankPieceBalancedExtensionEquiv_tmul {S : Type v} [CommRing S] (φ : R →+* S)
    (k : ℕ) (s : S)
    (x : Fin k → ↥(fiberIdempotent f.isLocallyConstant k • (⊤ : Submodule R R))) (i : Fin k) :
    (rankPieceBalancedExtensionEquiv f φ k (TauCeti.BalancedExtension.tmul φ s x) i : S) =
      s * φ (x i : R) := by
  simp only [rankPieceBalancedExtensionEquiv, LinearEquiv.trans_apply,
    TauCeti.BalancedExtension.piEquiv_tmul, LinearEquiv.piCongrRight_apply,
    coe_factorBalancedExtensionEquiv_tmul]

private theorem range_comap_subset {S : Type v} [CommRing S] (φ : R →+* S) :
    ((f.comap ⟨comap φ, continuous_comap φ⟩).range_finite.toFinset : Set ℕ) ⊆
      (f.range_finite.toFinset : Set ℕ) :=
  fun _ hk ↦ mem_range_finite_of_mem_comap f φ hk

private theorem subsingleton_rankPiece_of_notMem_comap {S : Type v} [CommRing S] (φ : R →+* S)
    (k : ℕ) (_ : k ∈ (f.range_finite.toFinset : Set ℕ))
    (hk : k ∉ ((f.comap ⟨comap φ, continuous_comap φ⟩).range_finite.toFinset : Set ℕ)) :
    Subsingleton (Fin k →
      ↥(fiberIdempotent (f.comap ⟨comap φ, continuous_comap φ⟩).isLocallyConstant k •
        (⊤ : Submodule S S))) := by
  have h0 :
      fiberIdempotent (f.comap ⟨comap φ, continuous_comap φ⟩).isLocallyConstant k = 0 :=
    (fiberIdempotent_eq_zero_iff _).2 fun hmem ↦
      hk ((f.comap ⟨comap φ, continuous_comap φ⟩).range_finite.mem_toFinset.2 hmem)
  have : Subsingleton
      ↥(fiberIdempotent (f.comap ⟨comap φ, continuous_comap φ⟩).isLocallyConstant k •
        (⊤ : Submodule S S)) := by
    rw [h0, zero_smul, Submodule.zero_eq_bot]
    infer_instance
  infer_instance

/-- Extension of scalars along `φ : R →+* S` carries `PrimeSpectrum.ClopenGlued f` to the
clopen-glued module of the pulled-back rank function on `Spec S`. -/
noncomputable def balancedExtensionClopenGluedEquiv {S : Type v} [CommRing S] (φ : R →+* S) :
    TauCeti.BalancedExtension φ (ClopenGlued f) ≃ₗ[S]
      ClopenGlued (f.comap ⟨comap φ, continuous_comap φ⟩) :=
  ((TauCeti.BalancedExtension.piEquiv φ f.range_finite.toFinset _).trans
    (LinearEquiv.piCongrRight fun k ↦ rankPieceBalancedExtensionEquiv f φ k.val)).trans
    (LinearEquiv.piRestrictOfSubsingleton S _ (range_comap_subset f φ)
      (subsingleton_rankPiece_of_notMem_comap f φ))

/-- Coordinatewise evaluation of `PrimeSpectrum.balancedExtensionClopenGluedEquiv` on a pure
tensor `s ⊗ x`. -/
@[simp]
theorem coe_balancedExtensionClopenGluedEquiv_tmul {S : Type v} [CommRing S] (φ : R →+* S)
    (s : S) (x : ClopenGlued f)
    (k : (f.comap ⟨comap φ, continuous_comap φ⟩).range_finite.toFinset)
    (i : Fin k.val) :
    (balancedExtensionClopenGluedEquiv f φ (TauCeti.BalancedExtension.tmul φ s x) k i : S) =
      s * φ (x ⟨k.val, mem_range_finite_of_mem_comap f φ k.property⟩ i : R) := by
  simp only [balancedExtensionClopenGluedEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.piRestrictOfSubsingleton_apply, LinearEquiv.piCongrRight_apply,
    TauCeti.BalancedExtension.piEquiv_tmul, coe_rankPieceBalancedExtensionEquiv_tmul]

end BaseChange

end PrimeSpectrum
