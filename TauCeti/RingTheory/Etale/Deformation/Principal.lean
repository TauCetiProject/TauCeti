/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Deformation.Completion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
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

The comparison is `TauCeti.EtaleDeformation.completionEquivOfIsSMulRegular`. Its underlying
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

/-- A nonzerodivisor of the base acts injectively on the completion of an étale lift
along the principal ideal it generates. -/
theorem isSMulRegular_completion (hr : r ∈ B⁰) : IsSMulRegular L.completion r := by
  have hE : IsSMulRegular L.carrier r := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
  rw [← isSMulRegular_algebraMap_iff L.carrier] at hE ⊢
  unfold completion
  rw [Ideal.map_span, Set.image_singleton]
  exact hE.adicCompletion

variable {C : Type*} [CommRing C] [Algebra B C]

section Complete

variable [IsAdicComplete ((span {r}).map (algebraMap B C)) C]

private theorem lTensor_eq_completionHomEquiv (hI : (span {r}).FG)
    (f : L.completion →ₐ[B] C) (x : (B ⧸ span {r}) ⊗[B] L.completion) :
    Algebra.TensorProduct.lTensor (S := B ⧸ span {r}) (B ⧸ span {r}) f x =
      L.completionHomEquiv hI C f (L.completionMarking hI x) := by
  rw [completionHomEquiv_apply, AlgEquiv.reduceMap_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.coe_refl, id_eq]

/-- The lift of the inverse marking is bijective when `r` acts injectively on the complete
target. -/
theorem bijective_completionHomEquiv_symm (hC : IsSMulRegular C r)
    (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D) :
    Function.Bijective ((L.completionHomEquiv (Submodule.fg_span_singleton r) C).symm
      ε.symm.toAlgHom) := by
  have hI : (span {r}).FG := Submodule.fg_span_singleton r
  let f := (L.completionHomEquiv hI C).symm ε.symm.toAlgHom
  have hL := (IsAdicComplete.map_algebraMap_iff _ _).mp (L.isAdicComplete_completion hI)
  have hT := (IsAdicComplete.map_algebraMap_iff (S := C) (span {r}) C).mp inferInstance
  rw [← AlgHom.coe_toLinearMap f, hC.bijective_iff_bijective_lTensor_quotient]
  have hbase :
      (Algebra.TensorProduct.lTensor (S := B ⧸ span {r}) (B ⧸ span {r}) f).restrictScalars B =
        Algebra.TensorProduct.map (AlgHom.id B (B ⧸ span {r})) f := by ext <;> simp
  have h : ⇑(f.toLinearMap.lTensor (B ⧸ span {r})) =
      ⇑((L.completionMarking hI).trans ε.symm) := by
    funext x
    rw [AlgHom.lTensor_toLinearMap_apply, ← hbase, AlgHom.restrictScalars_apply,
      L.lTensor_eq_completionHomEquiv hI, AlgEquiv.trans_apply]
    dsimp only [f]
    rw [Equiv.apply_symm_apply, AlgEquiv.coe_toAlgHom]
  rw [h]
  exact AlgEquiv.bijective _

/-- The comparison with an `r`-adically complete algebra on which `r` acts injectively,
given a marking of its special fibre by `D`. The map lifts the inverse marking. -/
noncomputable def completionEquivOfIsSMulRegular (hC : IsSMulRegular C r)
    (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D) : L.completion ≃ₐ[B] C :=
  AlgEquiv.ofBijective _ (L.bijective_completionHomEquiv_symm hC ε)

/-- The underlying map is the unique lift of the inverse marking. -/
@[simp]
theorem toAlgHom_completionEquivOfIsSMulRegular (hC : IsSMulRegular C r)
    (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D) :
    (L.completionEquivOfIsSMulRegular hC ε : L.completion →ₐ[B] C) =
      (L.completionHomEquiv (Submodule.fg_span_singleton r) C).symm ε.symm.toAlgHom :=
  (rfl)

/-- On elements the comparison acts by the lift of the inverse marking. -/
@[simp]
theorem completionEquivOfIsSMulRegular_apply (hC : IsSMulRegular C r)
    (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D) (x : L.completion) :
    L.completionEquivOfIsSMulRegular hC ε x =
      (L.completionHomEquiv (Submodule.fg_span_singleton r) C).symm ε.symm.toAlgHom x :=
  (rfl)

/-- The comparison intertwines the two markings. -/
@[simp]
theorem reduceEquiv_completionEquivOfIsSMulRegular (hC : IsSMulRegular C r)
    (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D) :
    (L.completionMarking (Submodule.fg_span_singleton r)).reduceEquiv ε
      (L.completionEquivOfIsSMulRegular hC ε) = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  rw [AlgEquiv.toAlgHom_reduceEquiv, toAlgHom_completionEquivOfIsSMulRegular]
  ext d
  rw [AlgEquiv.reduceMap_apply, L.lTensor_eq_completionHomEquiv (Submodule.fg_span_singleton r),
    Equiv.apply_symm_apply]
  simp

/-- There is exactly one isomorphism inducing the prescribed identification of special fibres.
Only the target needs to be `r`-torsion-free. -/
theorem existsUnique_completionEquiv (hC : IsSMulRegular C r)
    (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D) :
    ∃! e : L.completion ≃ₐ[B] C,
      (L.completionMarking (Submodule.fg_span_singleton r)).reduceEquiv ε e = AlgEquiv.refl := by
  refine ⟨L.completionEquivOfIsSMulRegular hC ε,
    L.reduceEquiv_completionEquivOfIsSMulRegular hC ε, fun e he ↦ ?_⟩
  apply AlgEquiv.coe_toAlgHom_injective
  rw [toAlgHom_completionEquivOfIsSMulRegular, Equiv.eq_symm_apply]
  ext d
  apply ε.injective
  simpa only [AlgEquiv.reduceEquiv_apply, L.lTensor_eq_completionHomEquiv
    (Submodule.fg_span_singleton r), AlgEquiv.apply_symm_apply, AlgEquiv.coe_refl,
    id_eq, AlgEquiv.coe_toAlgHom] using DFunLike.congr_fun he d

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
