/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Deformation.Regular
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Recognition of completed étale lifts along a principal ideal

Let `L` lift an étale algebra `D` over `B ⧸ (r)`. If an `r`-adically complete `B`-algebra `C`
has special fibre identified with `D` and multiplication by `r` on `C` is injective,
there is a unique isomorphism from the completion of `L` to `C` respecting this identification.
In particular `C` need not come with a presentation as the completion of an étale algebra.

When `r` is regular on `B`, regularity on `C` is also necessary. For instance the reduction
`ℤ₂ → 𝔽₂` induces an isomorphism modulo `2`, but the target has `2`-torsion.

The comparison is `TauCeti.EtaleDeformation.completionEquiv`. Its underlying
map comes from `TauCeti.EtaleDeformation.completionHomEquiv`, and
`TauCeti.EtaleDeformation.existsUnique_completionEquiv_iff` gives the recognition criterion.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782, Theorem 2.9,
  for the application to completed coefficient algebras.
-/

public section

open scoped TensorProduct nonZeroDivisors
open Ideal

namespace TauCeti.EtaleDeformation

variable {B : Type*} [CommRing B] {r : B} {D : Type*} [CommRing D]
  [Algebra (B ⧸ span {r}) D] (L : EtaleDeformation (span {r}) D)

variable {C : Type*} [CommRing C] [Algebra B C]

section Complete

variable [IsAdicComplete ((span {r}).map (algebraMap B C)) C]

private theorem lTensor_completionHomEquiv_symm (hI : (span {r}).FG)
    (φ : D →ₐ[B ⧸ span {r}] (B ⧸ span {r}) ⊗[B] C) (d : D) :
    Algebra.TensorProduct.lTensor (S := B ⧸ span {r}) (B ⧸ span {r})
      ((L.completionHomEquiv hI C).symm φ) ((L.completionMarking hI).symm d) = φ d := by
  simpa only [AlgEquiv.reduceMap_apply, AlgEquiv.coe_refl, id_eq] using
    DFunLike.congr_fun (L.reduceMap_completionHomEquiv_symm_apply hI C φ) d

/-- A map of special fibres is bijective exactly when its lift is bijective, provided
`r` acts injectively on the complete target. -/
theorem bijective_completionHomEquiv_symm_iff (hC : IsSMulRegular C r)
    (φ : D →ₐ[B ⧸ span {r}] (B ⧸ span {r}) ⊗[B] C) :
    Function.Bijective ((L.completionHomEquiv (Submodule.fg_span_singleton r) C).symm φ) ↔
      Function.Bijective φ := by
  have hI : (span {r}).FG := Submodule.fg_span_singleton r
  let f := (L.completionHomEquiv hI C).symm φ
  have hL := (IsAdicComplete.map_algebraMap_iff _ _).mp (L.isAdicComplete_completion hI)
  have hT := (IsAdicComplete.map_algebraMap_iff (S := C) (span {r}) C).mp inferInstance
  rw [← AlgHom.coe_toLinearMap f, hC.bijective_iff_bijective_lTensor_quotient]
  have hbase :
      (Algebra.TensorProduct.lTensor (S := B ⧸ span {r}) (B ⧸ span {r}) f).restrictScalars B =
        Algebra.TensorProduct.map (AlgHom.id B (B ⧸ span {r})) f := by ext <;> simp
  have h : ⇑(f.toLinearMap.lTensor (B ⧸ span {r})) =
      φ ∘ L.completionMarking hI := by
    funext x
    rw [AlgHom.lTensor_toLinearMap_apply, ← hbase, AlgHom.restrictScalars_apply]
    simpa only [AlgEquiv.symm_apply_apply, Function.comp_apply] using
      L.lTensor_completionHomEquiv_symm hI φ (L.completionMarking hI x)
  rw [h]
  exact (L.completionMarking hI).bijective.of_comp_iff φ

variable (hC : IsSMulRegular C r) (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D)

/-- The underlying map of the comparison is the unique lift of the inverse marking. -/
@[simp]
theorem toAlgHom_completionEquiv :
    (L.completionEquiv ((isDerivedComplete_map_iff (S := C)).mp
      IsDerivedComplete.of_isAdicComplete) hC ε : L.completion →ₐ[B] C) =
      (L.completionHomEquiv (Submodule.fg_span_singleton r) C).symm ε.symm.toAlgHom := by
  symm
  apply L.completionEquiv_unique
  ext d
  rw [AlgEquiv.reduceMap_apply, L.lTensor_completionHomEquiv_symm (Submodule.fg_span_singleton r)
    ε.symm.toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, AlgHom.id_apply]

/-- On elements the comparison acts by the lift of the inverse marking. -/
@[simp]
theorem completionEquiv_apply (x : L.completion) :
    L.completionEquiv ((isDerivedComplete_map_iff (S := C)).mp
      IsDerivedComplete.of_isAdicComplete) hC ε x =
      (L.completionHomEquiv (Submodule.fg_span_singleton r) C).symm ε.symm.toAlgHom x :=
  DFunLike.congr_fun (L.toAlgHom_completionEquiv hC ε) x

include hC in
/-- There is exactly one isomorphism inducing the prescribed identification of special fibres.
Only the target needs to be `r`-torsion-free. -/
theorem existsUnique_completionEquiv :
    ∃! e : L.completion ≃ₐ[B] C,
      (L.completionMarking (Submodule.fg_span_singleton r)).reduceEquiv ε e = AlgEquiv.refl := by
  have hD : IsDerivedComplete (span {r}) C :=
    (isDerivedComplete_map_iff (S := C)).mp IsDerivedComplete.of_isAdicComplete
  refine ⟨L.completionEquiv hD hC ε, L.reduceEquiv_completionEquiv hD hC ε, fun e he ↦ ?_⟩
  refine AlgEquiv.coe_toAlgHom_injective (L.completionEquiv_unique hD hC ε e ?_)
  rw [← AlgEquiv.toAlgHom_reduceEquiv, he]
  rfl

end Complete

/-- For a regular parameter on the base, a marked algebra is uniquely isomorphic to the
completed étale lift over its marking precisely when it is complete and the parameter
acts injectively. -/
theorem existsUnique_completionEquiv_iff (hr : r ∈ B⁰)
    (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D) :
    (∃! e : L.completion ≃ₐ[B] C,
      (L.completionMarking (Submodule.fg_span_singleton r)).reduceEquiv ε e = AlgEquiv.refl) ↔
      IsAdicComplete ((span {r}).map (algebraMap B C)) C ∧ IsSMulRegular C r := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hC⟩ ↦ L.existsUnique_completionEquiv hC ε⟩
  obtain ⟨e, -, -⟩ := h
  have hL := (IsAdicComplete.map_algebraMap_iff _ _).mp
    (L.isAdicComplete_completion (Submodule.fg_span_singleton r))
  exact ⟨(IsAdicComplete.map_algebraMap_iff _ _).mpr
    (IsAdicComplete.of_linearEquiv e.toLinearEquiv),
    (e.toLinearEquiv.isSMulRegular_congr r).mp (L.isSMulRegular_completion hr)⟩

end TauCeti.EtaleDeformation
