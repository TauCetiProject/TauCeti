/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Tensor products of smooth representations

The diagonal action sends a pure tensor to the tensor of the two translated vectors.
The intersection of the two stabilizers fixes the pure tensor.
Smooth vectors form a submodule, so tensor induction gives smoothness for all tensors.

## Main results

* `Representation.instIsSmoothTprod`: The diagonal tensor product of smooth representations
  is smooth.

## References

* J. Bernstein, *Representations of p-adic groups*, Chapter I, §1.1, for smooth representations.
-/

public section

open scoped TensorProduct

namespace Representation

/-- The diagonal tensor product of two smooth representations is smooth. -/
instance instIsSmoothTprod {k G V W : Type*} [CommSemiring k] [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    [IsSmooth ρ] [IsSmooth σ] : IsSmooth (ρ.tprod σ) := by
  refine isSmooth_iff_forall_mem_smoothVectors.2 fun z => ?_
  refine TensorProduct.inductionOn
    (motive := fun x => x ∈ (ρ.tprod σ).smoothVectors) z ?_ ?_
  · intro v w
    have hv : IsOpen (ρ.stabilizer v : Set G) := IsSmooth.isOpen_stabilizer v
    have hw : IsOpen (σ.stabilizer w : Set G) := IsSmooth.isOpen_stabilizer w
    have hle : ρ.stabilizer v ⊓ σ.stabilizer w ≤ (ρ.tprod σ).stabilizer (v ⊗ₜ[k] w) := by
      intro g hg
      obtain ⟨hgv, hgw⟩ := Subgroup.mem_inf.1 hg
      exact mem_stabilizer.2 (by
        rw [tprod_apply, TensorProduct.map_tmul, mem_stabilizer.1 hgv, mem_stabilizer.1 hgw])
    apply mem_smoothVectors_iff.2
    exact Subgroup.isOpen_mono hle (by simpa only [Subgroup.coe_inf] using hv.inter hw)
  · intro x y hx hy
    exact (ρ.tprod σ).smoothVectors.toSubmodule.add_mem hx hy

end Representation
