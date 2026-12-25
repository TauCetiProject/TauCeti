/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Deformation.Regular
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.AdicCompletion.Basic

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

variable (hC : IsSMulRegular C r) (ε : (B ⧸ span {r}) ⊗[B] C ≃ₐ[B ⧸ span {r}] D)

include hC in
/-- There is exactly one isomorphism inducing the prescribed identification of special fibres.
Only the target needs to be `r`-torsion-free. -/
theorem existsUnique_completionEquiv :
    ∃! e : L.completion ≃ₐ[B] C,
      (L.completionMarking (Submodule.fg_span_singleton r)).reduceEquiv ε e = AlgEquiv.refl :=
  L.existsUnique_completionEquiv_of_isDerivedComplete
    ((isDerivedComplete_map_iff (S := C)).mp IsDerivedComplete.of_isAdicComplete) hC ε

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
