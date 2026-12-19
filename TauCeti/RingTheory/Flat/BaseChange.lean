/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.RingTheory.Flat.Basic

/-!
# Membership in a base change along a flat quotient

Let `R → S` be an injective ring homomorphism. Let `p` be a submodule of an `R`-module `M`
such that the quotient `M ⧸ p` is flat over `R`. Then `1 ⊗ₜ x` lies in the base change of `p`
to `S` if and only if `x` lies in `p`.

## Main definitions

None.

## Main results

* `TauCeti.one_tmul_mem_baseChange_iff`: the membership criterion for `p`.

## References

* Raynaud, §2.1, pp. 259–260, the source that the roadmap item cites for this result.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Let `R → S` be injective and let `M ⧸ p` be flat over `R`.
Then `1 ⊗ₜ x` lies in the base change of `p` to `S` if and only if `x` lies in `p`. -/
theorem one_tmul_mem_baseChange_iff {M : Type*} [AddCommGroup M] [Module R M]
    (hinj : Function.Injective (algebraMap R S)) (p : Submodule R M)
    [Module.Flat R (M ⧸ p)] (x : M) :
    (1 : S) ⊗ₜ[R] x ∈ p.baseChange S ↔ x ∈ p := by
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  refine ⟨fun hw => ?_, fun hx => Submodule.tmul_mem_baseChange_of_mem _ hx⟩
  obtain ⟨y, hy⟩ := hw
  have h0 : ∀ z : S ⊗[R] p, p.mkQ.baseChange S ((p.subtype.baseChange S) z) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn
    next a m =>
      have hm : (Submodule.Quotient.mk (m : M) : M ⧸ p) = 0 :=
        (Submodule.Quotient.mk_eq_zero p).2 m.2
      simp [LinearMap.baseChange_tmul, hm]
    next z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  have h1 := h0 y
  rw [hy, LinearMap.baseChange_tmul, Submodule.mkQ_apply] at h1
  have h2 : (1 : S) ⊗ₜ[R] (Submodule.Quotient.mk x : M ⧸ p) =
      (1 : S) ⊗ₜ[R] (0 : M ⧸ p) := by
    rw [h1, TensorProduct.tmul_zero]
  have h3 : TensorProduct.mk R S (M ⧸ p) 1 (Submodule.Quotient.mk x) =
      TensorProduct.mk R S (M ⧸ p) 1 0 := h2
  exact (Submodule.Quotient.mk_eq_zero p).1
    (Module.Flat.tensorProduct_mk_injective (R := R) (S := S) (M := M ⧸ p) h3)

end TauCeti
