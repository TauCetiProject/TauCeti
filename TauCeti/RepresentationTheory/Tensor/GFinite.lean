/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GFinite
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RepresentationTheory.Intertwining.Tprod

/-!
# Finite orbit spans in a tensor product

The tensor of two G-finite vectors is G-finite under the diagonal action
(`Representation.IsGFinite.tmul`). This gives the finiteness condition for
tensor products of (𝔤, K)-modules. Hence an equivariant bilinear map sends two
G-finite vectors to a G-finite vector (`Representation.IsGFinite.map₂`).
-/

public section

open scoped TensorProduct

namespace Representation

variable {k G V W U : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}

/-- The tensor of two G-finite vectors is G-finite under the diagonal action. -/
theorem IsGFinite.tmul {v : V} {w : W} (hv : ρ.IsGFinite v) (hw : σ.IsGFinite w) :
    (ρ.tprod σ).IsGFinite (v ⊗ₜ[k] w) := by
  let S := Submodule.span k (Set.range fun g ↦ ρ g v)
  let T := Submodule.span k (Set.range fun g ↦ σ g w)
  have : FiniteDimensional k S := (ρ.isGFinite_iff v).mp hv
  have : FiniteDimensional k T := (σ.isGFinite_iff w).mp hw
  apply IsGFinite.of_forall_apply_mem (W := LinearMap.range (TensorProduct.map S.subtype T.subtype))
  intro g
  let x : S := ⟨ρ g v, Submodule.subset_span (Set.mem_range_self _)⟩
  let y : T := ⟨σ g w, Submodule.subset_span (Set.mem_range_self _)⟩
  exact ⟨x ⊗ₜ[k] y, by rw [tprod_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl⟩

/-- An equivariant bilinear map sends two G-finite vectors to a G-finite vector. -/
theorem IsGFinite.map₂ (B : V →ₗ[k] W →ₗ[k] U) (hB : ∀ g v w, B (ρ g v) (σ g w) = τ g (B v w))
    {v : V} {w : W} (hv : ρ.IsGFinite v) (hw : σ.IsGFinite w) : τ.IsGFinite (B v w) := by
  simpa using (hv.tmul hw).map (.tprodLift ρ σ τ B hB)

end Representation
