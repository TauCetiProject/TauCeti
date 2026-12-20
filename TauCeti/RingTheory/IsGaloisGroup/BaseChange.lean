/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Galois groups under faithfully flat base change

Let a finitely generated group act by algebra automorphisms on `B/R`. If the fixed elements
come from `R`, the fixed elements after flat base change to `S` come from `S`. Faithfully flat
base change also preserves faithfulness of the action. This allows one to extend the base of
a ramified Galois extension of rings without assuming that the action defines an étale torsor.

We use `Algebra.TensorProduct.rightMulSemiringAction` on the second factor and
`Representation.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg`
for the underlying linear representation.
-/

public section

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

variable (G R B S : Type*) [Group G] [Monoid.FG G] [CommRing R] [Ring B] [Algebra R B]
  [CommRing S] [Algebra R S] [MulSemiringAction G B]

/-- Flat scalar extension preserves the property that every fixed element is a scalar. -/
theorem TauCeti.Algebra.IsInvariant.baseChange [SMulCommClass G R B] [Module.Flat R S]
    [Algebra.IsInvariant R B G] :
    Algebra.IsInvariant S (S ⊗[R] B) G := by
  let ρ := Representation.ofDistribMulAction R G B
  refine ⟨fun z hz ↦ ?_⟩
  have hbot (b : B) : b ∈ (⊥ : Subalgebra R B).toSubmodule ↔ ∀ g, ρ g b = b := by
    rw [Subalgebra.mem_toSubmodule, Algebra.mem_bot]
    refine ⟨?_, Algebra.IsInvariant.isInvariant b⟩
    rintro ⟨r, rfl⟩ g
    exact smul_algebraMap g r
  have hfix (g : G) : ρ.baseChange S g z = z := by
    have hg := hz g
    rw [Algebra.TensorProduct.rightMulSemiringAction_smul_def,
      AlgHom.coe_tensorProduct_map_id] at hg
    rw [Representation.baseChange_apply]
    -- Both linear maps on B are the original action of g.
    exact hg
  have h := (ρ.mem_range_lTensor_subtype_iff_fixed_baseChange_of_fg _ hbot).2 hfix
  apply Algebra.mem_bot.mp
  rw [← Subalgebra.baseChange_bot (R := R), ← Subalgebra.mem_toSubmodule,
    Subalgebra.toSubmodule_baseChange]
  simpa only [Submodule.baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor] using h

attribute [local instance] IsGaloisGroup.commutes in
/-- For the action through the second factor, faithfully flat extension of scalars preserves
a finitely generated Galois group in the sense of `IsGaloisGroup`. -/
theorem TauCeti.IsGaloisGroup.baseChange [Module.FaithfullyFlat R S] [h : IsGaloisGroup G R B] :
    IsGaloisGroup G S (S ⊗[R] B) := by
  have := h.isInvariant
  have := h.faithful
  let ι : B →[G] (S ⊗[R] B) := ⟨fun b ↦ 1 ⊗ₜ[R] b, fun _ _ ↦ by simp⟩
  refine ⟨FaithfulSMul.of_injective ι ?_, inferInstance,
    TauCeti.Algebra.IsInvariant.baseChange G R B S⟩
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) B
