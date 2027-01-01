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
# Locally finite indexed tensor products of representations

An action is locally finite if every vector is `G`-finite
(`Representation.IsGFinite`), i.e. its orbit spans a finite-dimensional subspace.
For the diagonal action, the orbit of a pure tensor lies in the image of the
tensor product of the individual orbit spans. It follows that finite tensor
products of locally finite actions are locally finite for both the diagonal
action (`Representation.isGFinite_piTensorProduct`) and the external action
of the product monoid (`Representation.isGFinite_piExternalTensor`).
For a single pure tensor, `Representation.isGFinite_piExternalTensor_tprod`
only needs finiteness of the chosen vectors.
For pullback along a monoid homomorphism see `Representation.IsGFinite.comp`.

For infinitely many two-dimensional factors over 𝔽₂, independent coordinate swaps
can give a pure tensor an infinite orbit.
-/

public section

open scoped TensorProduct

namespace Representation

variable {ι : Type*} [Finite ι] {k : Type*} [Field k] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {K : Type*} [Monoid K] {ρ : ∀ i, Representation k K (V i)}

/-- The pure tensor of a finite family of locally finite vectors is locally finite for
the diagonal action. -/
theorem isGFinite_piTensorProduct_tprod {v : ∀ i, V i}
    (h : ∀ i, (ρ i).IsGFinite (v i)) :
    (piTensorProduct ρ).IsGFinite (PiTensorProduct.tprod k v) := by
  let S (i : ι) := Submodule.span k (Set.range fun g ↦ ρ i g (v i))
  have : ∀ i, FiniteDimensional k (S i) := fun i ↦ ((ρ i).isGFinite_iff (v i)).mp (h i)
  let u (g : K) (i : ι) : S i :=
    ⟨ρ i g (v i), Submodule.subset_span (Set.mem_range_self _)⟩
  apply IsGFinite.of_apply_eq (PiTensorProduct.map fun i ↦ (S i).subtype)
    (u := fun g ↦ PiTensorProduct.tprod k (u g))
  intro g
  rw [piTensorProduct_apply_tprod, PiTensorProduct.map_tprod]
  simp only [u, Submodule.subtype_apply]

/-- The diagonal action on a finite tensor product of locally finite actions is locally finite. -/
theorem isGFinite_piTensorProduct
    (h : ∀ i, ∀ v, (ρ i).IsGFinite v) (x : ⨂[k] i, V i) :
    (piTensorProduct ρ).IsGFinite x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f => exact (isGFinite_piTensorProduct_tprod (fun i ↦ h i (f i))).smul c
  | add x y hx hy => exact hx.add hy

variable {G : ι → Type*} [∀ i, Monoid (G i)] {σ : ∀ i, Representation k (G i) (V i)}

/-- A pure tensor of locally finite vectors is locally finite for the product monoid. -/
theorem isGFinite_piExternalTensor_tprod {v : ∀ i, V i}
    (h : ∀ i, (σ i).IsGFinite (v i)) :
    (piExternalTensor σ).IsGFinite (PiTensorProduct.tprod k v) := by
  rw [piExternalTensor_eq_piTensorProduct]
  exact isGFinite_piTensorProduct_tprod (fun i ↦ (h i).comp (Pi.evalMonoidHom G i))

/-- An external tensor product of a finite family of locally finite actions is locally finite. -/
theorem isGFinite_piExternalTensor
    (h : ∀ i, ∀ v, (σ i).IsGFinite v) (x : ⨂[k] i, V i) :
    (piExternalTensor σ).IsGFinite x := by
  rw [piExternalTensor_eq_piTensorProduct]
  exact isGFinite_piTensorProduct (fun i v ↦ (h i v).comp (Pi.evalMonoidHom G i)) x

end Representation
