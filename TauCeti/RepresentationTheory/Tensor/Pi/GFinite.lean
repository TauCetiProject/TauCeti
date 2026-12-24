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

For a diagonal action the orbit of a pure tensor lies in the image of the
tensor product of the individual orbit spans. It follows that an external
tensor product of locally finite actions stays locally finite after pullback
along a homomorphism into the product. In particular this applies to the
compact groups at the archimedean places of a number field.
-/

public section

open scoped TensorProduct

namespace Representation

variable {ι : Type*} [Finite ι] {k : Type*} [Field k] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {K : Type*} [Monoid K] {ρ : ∀ i, Representation k K (V i)}

/-- The tensor of locally finite vectors is locally finite for the diagonal action. -/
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
  rfl

/-- The diagonal action on a finite tensor product of locally finite actions is locally finite. -/
theorem isGFinite_piTensorProduct
    (h : ∀ i, ∀ v, (ρ i).IsGFinite v) (x : ⨂[k] i, V i) :
    (piTensorProduct ρ).IsGFinite x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f => exact (isGFinite_piTensorProduct_tprod (fun i ↦ h i (f i))).smul c
  | add x y hx hy => exact hx.add hy

/-- Pullback of an external tensor product of locally finite actions is locally finite.
Use the identity homomorphism for the full product action. -/
theorem isGFinite_piExternalTensor_comp {G : ι → Type*} [∀ i, Monoid (G i)]
    {σ : ∀ i, Representation k (G i) (V i)} (p : K →* ∀ i, G i)
    (h : ∀ i, ∀ v, (σ i).IsGFinite v) (x : ⨂[k] i, V i) :
    IsGFinite ((piExternalTensor σ).comp p) x := by
  have he : (piExternalTensor σ).comp p =
      piTensorProduct (fun i ↦ (σ i).comp ((Pi.evalMonoidHom G i).comp p)) := by
    apply MonoidHom.ext
    intro g
    rw [MonoidHom.comp_apply, piExternalTensor_apply, piTensorProduct_apply]
    rfl
  rw [he]
  refine isGFinite_piTensorProduct (fun i v ↦ ?_) x
  have := ((σ i).isGFinite_iff v).mp (h i v)
  exact IsGFinite.of_forall_apply_mem (W := Submodule.span k (Set.range fun g ↦ σ i g v))
    fun a ↦ Submodule.subset_span ⟨p a i, rfl⟩

end Representation
