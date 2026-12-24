/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Tensor.Pi.External
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Locally finite external tensor products of representations

On a pure tensor it suffices to tensor the finite-dimensional spans of the
individual orbits. This applies, in particular, to the compact groups at the
archimedean places of a number field.
-/

public section

open scoped TensorProduct

namespace Representation

variable {ι : Type*} [Finite ι] {k : Type*} [Field k]
  {G V : ι → Type*} [∀ i, Monoid (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {ρ : ∀ i, Representation k (G i) (V i)}

/-- A pure tensor of locally finite vectors is locally finite under the
product action. -/
theorem isGFinite_piExternalTensor_tprod {v : ∀ i, V i}
    (h : ∀ i, (ρ i).IsGFinite (v i)) :
    (piExternalTensor ρ).IsGFinite (PiTensorProduct.tprod k v) := by
  let S (i : ι) := Submodule.span k (Set.range fun g ↦ ρ i g (v i))
  have : ∀ i, FiniteDimensional k (S i) := fun i ↦ ((ρ i).isGFinite_iff (v i)).mp (h i)
  let u (g : ∀ i, G i) (i : ι) : S i :=
    ⟨ρ i (g i) (v i), Submodule.subset_span (Set.mem_range_self _)⟩
  apply IsGFinite.of_apply_eq (PiTensorProduct.map fun i ↦ (S i).subtype)
    (u := fun g ↦ PiTensorProduct.tprod k (u g))
  intro g
  rw [piExternalTensor_apply_tprod, PiTensorProduct.map_tprod]
  rfl

/-- An external tensor product of locally finite actions is locally finite. -/
theorem isGFinite_piExternalTensor
    (h : ∀ i, ∀ v, (ρ i).IsGFinite v) (x : ⨂[k] i, V i) :
    (piExternalTensor ρ).IsGFinite x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f => exact (isGFinite_piExternalTensor_tprod (fun i ↦ h i (f i))).smul c
  | add x y hx hy => exact hx.add hy

end Representation
