/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.ExternalTensor
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Irreducibility of the two factors

If the joint representation on a tensor product is irreducible, then
both factors are irreducible. Tensoring a quotient map with the identity
exhibits a proper nonzero submodule of either factor as an obstruction to
joint irreducibility.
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
  have mem (y : U) : i y ∈ q.ker ↔ y ∈ P := Hom.mem_ker.trans (hP y)
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hn : q.ker ≠ ⊥ := by
    intro he
    have hm := (mem y).mpr hy
    rw [he, GKSubmodule.mem_bot] at hm
    exact hi y hne hm
  apply (mem x).mp
  rw [h.eq_top _ hq.isStable_ker hn]
  exact GKSubmodule.mem_top _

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
  have hp' : P.toLieSubmodule.toSubmodule ≠ ⊥ :=
    LieSubmodule.toSubmodule_injective.ne (GKSubmodule.toLieSubmodule_injective.ne hp)
  refine top_le_iff.mp fun v _ ↦ mem_of_quotient h
    (P.mkQ.isIntertwiningMap_externalTensor (Representation.IntertwiningMap.id σ)) hp'
    (fun x ↦ x ⊗ₜ[k] u) (fun _ hx ↦ tmul_ne_zero hx hu) ?_ v
  intro x
  rw [Representation.IntertwiningMap.toLinearMap_id, Hom.trivial_id, Hom.tensor_tmul,
    Hom.id_apply, LieSubmodule.mem_toSubmodule, GKSubmodule.mem_toLieSubmodule]
  have hq : P.mkQ x = 0 ↔ x ∈ P := by
    rw [← Hom.mem_ker, GKSubmodule.ker_mkQ]
  rw [← hq]
  exact ⟨fun hx ↦ by_contra fun hn ↦ tmul_ne_zero hn hu hx, fun hx ↦ by
    rw [hx, TensorProduct.zero_tmul]⟩

/-- The other factor of an irreducible external tensor is irreducible as well. -/
theorem CommutingAction.IsIrreducible.of_externalTensor_right
    (h : (M.externalTensor σ).IsIrreducible) :
    σ.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial U := TensorProduct.nontrivial_right (R := k) (M := V) (N := T)
  have := h.of_externalTensor_left.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨fun P ↦ or_iff_not_imp_left.mpr fun hp ↦ ?_⟩
  have hp' : P.toSubmodule ≠ ⊥ := Subrepresentation.toSubmodule_injective.ne hp
  refine top_le_iff.mp fun u _ ↦ mem_of_quotient h
    ((Hom.id M).isIntertwiningMap_externalTensor P.mkQ) hp'
    (fun x ↦ v ⊗ₜ[k] (TrivialLieModule.equiv k L U).symm x)
    (fun _ hx ↦ tmul_ne_zero hv ((TrivialLieModule.equiv k L U).symm.map_ne_zero_iff.mpr hx)) ?_ u
  intro x
  rw [Hom.tensor_tmul, Hom.id_apply, Hom.trivial_apply, LinearEquiv.apply_symm_apply,
    Subrepresentation.toLinearMap_mkQ, Submodule.mkQ_apply,
    ← Submodule.Quotient.mk_eq_zero P.toSubmodule]
  constructor
  · intro hx
    by_contra hn
    exact tmul_ne_zero hv
      ((TrivialLieModule.equiv k L (U ⧸ P.toSubmodule)).symm.map_ne_zero_iff.mpr hn) hx
  · intro hx
    rw [hx, map_zero, TensorProduct.tmul_zero]

end TauCeti.GKModule
