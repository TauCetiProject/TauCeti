/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.ExternalTensor
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.GKModule.CommutingAction.Multiplicity

/-!
# Irreducibility of the two factors

Suppose a joint representation is given as the external tensor product of a
`(𝔤, K)`-module and a representation of `D`. If the joint representation is irreducible,
then the first factor is irreducible as a `(𝔤, K)`-module and the second as a
`D`-representation. This recovers the irreducibility of each factor in a given
decomposition.
-/

public section

open scoped TensorProduct

namespace TauCeti.GKModule

variable {k L K D V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Monoid K]
  {Ad : Representation k K L} [Representation.IsLieAction Ad]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  {M : GKModule Ad V} {U : Type*} [AddCommGroup U] [Module k U]
  [Monoid D] {σ : Representation k D U}

local notation "T" => TrivialLieModule k L U

-- With either pure tensor inclusion as i, the kernel of a joint quotient map
-- pulls back to the given submodule P. If P is nonzero, the kernel is everything.
private theorem mem_of_quotient
    {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
    {N : GKModule Ad W} {A : M.CommutingAction D} {B : N.CommutingAction D} {q : M.Hom N}
    (h : A.IsIrreducible) (hq : A.ρ.IsIntertwiningMap B.ρ q.toLieModuleHom.toLinearMap)
    {P : Submodule k U} (hp : P ≠ ⊥) (i : U → V) (hi : ∀ x, x ≠ 0 → i x ≠ 0)
    (hP : ∀ x, q (i x) = 0 ↔ x ∈ P) (x : U) : x ∈ P := by
  let f : A.jointHom B :=
    ⟨q.toLieModuleHom, CommutingAction.toLieModuleHom_mem_jointHom.mpr hq⟩
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hf := h.jointHom_eq_zero f (hi y hne) ((hP y).mpr hy)
  apply (hP x).mp
  simpa [f] using congrArg (fun g : A.jointHom B ↦ g.val (i x)) hf

/-- The archimedean factor of an irreducible external tensor is irreducible. -/
theorem CommutingAction.IsIrreducible.of_externalTensor_left
    (h : (M.externalTensor σ).IsIrreducible) :
    M.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial (T ⊗[k] V) := (TensorProduct.comm k V T).toEquiv.symm.nontrivial
  have : Nontrivial V := TensorProduct.nontrivial_right (R := k) (M := T)
  have : Nontrivial T := TensorProduct.nontrivial_right (R := k) (M := V)
  obtain ⟨u, hu⟩ := exists_ne (0 : T)
  apply GKModule.IsIrreducible.mk
  intro P hp
  have hp' : P.toLieSubmodule.toSubmodule ≠ ⊥ := by
    simpa only [Ne, LieSubmodule.toSubmodule_eq_bot, GKSubmodule.toLieSubmodule_bot] using
      GKSubmodule.toLieSubmodule_injective.ne hp
  refine top_le_iff.mp fun v _ ↦ GKSubmodule.mem_toLieSubmodule.mp
    ((LieSubmodule.mem_toSubmodule P.toLieSubmodule).mp (mem_of_quotient h
      (P.mkQ.isIntertwiningMap_externalTensor (Representation.IntertwiningMap.id σ)) hp'
      (fun x ↦ x ⊗ₜ[k] u) (fun _ hx ↦ tmul_ne_zero hx hu) ?_ v))
  intro x
  suffices LieSubmodule.Quotient.mk (N := P.toLieSubmodule) x ⊗ₜ[k] u = 0 ↔ x ∈ P by
    simpa [Hom.id_apply] using this
  rw [← GKSubmodule.mem_toLieSubmodule, ← LieSubmodule.Quotient.mk_eq_zero']
  simp only [tmul_eq_zero_iff, hu, or_false]

/-- The other factor of an irreducible external tensor is irreducible as well. -/
theorem CommutingAction.IsIrreducible.of_externalTensor_right
    (h : (M.externalTensor σ).IsIrreducible) :
    σ.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial T := TensorProduct.nontrivial_right (R := k) (M := V)
  have : Nontrivial U := (TrivialLieModule.equiv k L U).toEquiv.symm.nontrivial
  have := h.of_externalTensor_left.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨fun P ↦ or_iff_not_imp_left.mpr fun hp ↦ ?_⟩
  have hp' : P.toSubmodule ≠ ⊥ := by
    simpa only [Subrepresentation.toSubmodule_bot] using
      Subrepresentation.toSubmodule_injective.ne hp
  refine top_le_iff.mp fun u _ ↦ Subrepresentation.mem_toSubmodule.mp
    (mem_of_quotient h ((Hom.id M).isIntertwiningMap_externalTensor P.mkQ) hp'
      (fun x ↦ v ⊗ₜ[k] (TrivialLieModule.equiv k L U).symm x)
      (fun _ hx ↦ tmul_ne_zero hv ((TrivialLieModule.equiv k L U).symm.map_ne_zero_iff.mpr hx))
      ?_ u)
  intro x
  suffices v ⊗ₜ[k] (TrivialLieModule.equiv k L (U ⧸ P.toSubmodule)).symm
      (Submodule.Quotient.mk x) = 0 ↔ x ∈ P by
    simpa [Hom.id_apply] using this
  have hq : Submodule.Quotient.mk (p := P.toSubmodule) x = 0 ↔ x ∈ P :=
    (Submodule.Quotient.mk_eq_zero P.toSubmodule).trans Subrepresentation.mem_toSubmodule
  rw [tmul_eq_zero_iff, or_iff_right hv, LinearEquiv.map_eq_zero_iff, hq]

end TauCeti.GKModule
