/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Invariants
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Invariant tensors with a trivial factor

Tensoring a representation with a projective module on which the group acts trivially commutes
with taking invariants. The identification is induced by the inclusion on the nontrivial
factor and is independent of the basis used to establish it. In particular, when taking
symmetric-group invariants of Schur–Weyl blocks, the tensor factors carrying only the
general linear actions can be taken outside the fixed space. For the use of these blocks
in rectangular polynomial duality, see R. Howe, *Perspectives on invariant theory*, §2.1.
-/

public section

open scoped TensorProduct

namespace Representation

variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

/-- With a trivial action on the projective factor `V`, the invariant tensors are the image
of `V ⊗ Wᴳ` under tensoring the inclusion `Wᴳ → W`. -/
theorem invariants_trivial_tprod_eq_range (ρ : Representation k G W) [Module.Projective k V] :
    ((trivial k G V).tprod ρ).invariants = LinearMap.range (ρ.invariants.subtype.lTensor V) := by
  have hact (g : G) : ((trivial k G V).tprod ρ) g = (ρ g).lTensor V := by
    refine TensorProduct.ext' fun v w ↦ ?_
    simp [tprod_apply]
  -- The fixed space is the common kernel of the differences from the identity.
  have hker : (⨅ g, LinearMap.ker (ρ g - LinearMap.id)) = ρ.invariants := by
    ext w
    simp [Submodule.mem_iInf, mem_invariants, sub_eq_zero]
  -- Over the free module `V →₀ k`, the common-kernel lemma identifies the invariant tensors.
  have hfree (y : (V →₀ k) ⊗[k] W) :
      (∀ g, (ρ g).lTensor (V →₀ k) y = y) ↔
        y ∈ LinearMap.range (ρ.invariants.subtype.lTensor (V →₀ k)) := by
    rw [← hker, ← TensorProduct.forall_lTensor_eq_zero_iff_mem_range]
    refine forall_congr' fun g ↦ ?_
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_id]
    exact (sub_eq_zero (a := (ρ g).lTensor (V →₀ k) y) (b := y)).symm
  ext x
  simp only [mem_invariants, hact]
  constructor
  · -- Push `x` into the free module retracting onto `V`, and pull the witness back.
    intro hx
    obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective k V›
    have hcomm (g : G) (y : V ⊗[k] W) :
        (ρ g).lTensor (V →₀ k) (s.rTensor W y) = s.rTensor W ((ρ g).lTensor V y) := by
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor]
    obtain ⟨z, hz⟩ := (hfree (s.rTensor W x)).mp fun g ↦ by rw [hcomm, hx]
    refine ⟨(Finsupp.linearCombination k id).rTensor _ z, ?_⟩
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hs,
      LinearMap.rTensor_id, LinearMap.id_apply]
  · rintro ⟨z, rfl⟩ g
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    congr 2
    ext w
    exact (mem_invariants ρ w).mp w.property g

/-- Tensoring with a projective trivial factor commutes with taking invariant vectors. The forward
map is induced by the inclusion of the invariants on the second factor. -/
noncomputable def trivialTprodInvariantsEquiv (ρ : Representation k G W) [Module.Projective k V] :
    V ⊗[k] ρ.invariants ≃ₗ[k] ((trivial k G V).tprod ρ).invariants := by
  exact (LinearEquiv.ofInjective (ρ.invariants.subtype.lTensor V)
    (Module.Flat.lTensor_preserves_injective_linearMap _ ρ.invariants.injective_subtype)).trans
    (LinearEquiv.ofEq _ _ ρ.invariants_trivial_tprod_eq_range.symm)

/-- In the ambient tensor product, the identification is the tensor of the inclusion. -/
@[simp] theorem coe_trivialTprodInvariantsEquiv_apply (ρ : Representation k G W)
    [Module.Projective k V] (x : V ⊗[k] ρ.invariants) :
    (ρ.trivialTprodInvariantsEquiv x : V ⊗[k] W) = ρ.invariants.subtype.lTensor V x := by
  simp [trivialTprodInvariantsEquiv, LinearEquiv.ofInjective_apply]

/-- In the ambient tensor product, the inverse identification is undone by tensoring the
inclusion. -/
@[simp] theorem lTensor_subtype_trivialTprodInvariantsEquiv_symm_apply
    (ρ : Representation k G W) [Module.Projective k V]
    (x : ((trivial k G V).tprod ρ).invariants) :
    ρ.invariants.subtype.lTensor V (ρ.trivialTprodInvariantsEquiv.symm x) = x := by
  rw [← coe_trivialTprodInvariantsEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The fixed-tensor identification respects maps of the trivial factor and intertwiners of the
other factor. This includes the actions of groups commuting with the one whose invariants are
being taken. -/
theorem coe_trivialTprodInvariantsEquiv_map {V' W' : Type*} [AddCommGroup V']
    [AddCommGroup W'] [Module k V'] [Module k W'] [Module.Projective k V] [Module.Projective k V']
    (ρ : Representation k G W) {σ : Representation k G W'}
    (f : V →ₗ[k] V') (g : ρ.IntertwiningMap σ) (x : V ⊗[k] ρ.invariants) :
    (σ.trivialTprodInvariantsEquiv (TensorProduct.map f g.invariantsMap x) : V' ⊗[k] W') =
      TensorProduct.map f g.toLinearMap (ρ.trivialTprodInvariantsEquiv x : V ⊗[k] W) := by
  simp only [coe_trivialTprodInvariantsEquiv_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_map, LinearMap.map_comp_lTensor]
  congr 1
  ext v w
  simp

end Representation
