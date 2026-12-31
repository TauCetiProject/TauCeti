/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointGenEigenspace

/-!
# Generalized eigenspaces of a commuting action on a `(𝔤, K)`-module

Let `C` be an action of a monoid `H` on a `(𝔤, K)`-module `M` that commutes with `𝔤` and `K`. The
joint generalized eigenspace of `C` for a character `χ` of `H` is a `(𝔤, K)`-submodule of `M`, and
it is stable under every action on `M` that commutes with `C`.

Suppose that the translates of every vector under `C` span a finite-dimensional space and that the
operators of `C` commute with each other. Then, over an algebraically closed field, `M` is the
direct sum of these submodules. For the action of the centre of an adelic group on automorphic
forms, the operators commute, and the first condition is the subject of
`TauCeti/RepresentationTheory/GKModule/CommutingAction/CentralTranslation.lean`.

## Main definitions

* `TauCeti.GKModule.CommutingAction.genWeightSubmodule C χ`: the joint generalized eigenspace of the
  action `C` for the character `χ`, as a `(𝔤, K)`-submodule.

## Main statements

* `TauCeti.GKModule.CommutingAction.iSupIndep_genWeightSubmodule`: the generalized eigenspaces for
  distinct characters are independent.
* `TauCeti.GKModule.CommutingAction.isInternal_genWeightSubmodule`: over an algebraically closed
  field, the decomposition into generalized characters under an action by commuting operators with
  finite-dimensional orbit spans.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Module Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V} {N : GKModule Ad W}
  {G H : Type*} [Monoid G] [Monoid H]

/-- The joint generalized eigenspace of a commuting action `C` of `H` for the character `χ`, as a
`(𝔤, K)`-submodule: the vectors killed by a power of `C.ρ h - χ h` for every `h`. -/
def genWeightSubmodule (C : CommutingAction M H) (χ : H →* k) : GKSubmodule M where
  toLieSubmodule :=
    { toSubmodule := ⨅ h, End.maxGenEigenspace (C.ρ h) (χ h)
      lie_mem {x _} hv := End.mapsTo_iInf_genEigenspace_of_comm (g := LieModule.toEnd k 𝔤 V x)
        (fun h ↦ LinearMap.ext fun w ↦ C.map_lie h x w) (fun h ↦ χ h) ⊤ hv }
  apply_mem a _ hv := End.mapsTo_iInf_genEigenspace_of_comm (g := M.ρ a)
    (fun h ↦ LinearMap.ext fun w ↦ C.map_ρ h a w) (fun h ↦ χ h) ⊤ hv

variable {C : CommutingAction M H} {χ : H →* k}

theorem toSubmodule_genWeightSubmodule (C : CommutingAction M H) (χ : H →* k) :
    (C.genWeightSubmodule χ).toLieSubmodule.toSubmodule =
      ⨅ h, End.maxGenEigenspace (C.ρ h) (χ h) :=
  (rfl)

@[simp]
theorem mem_genWeightSubmodule {v : V} :
    v ∈ C.genWeightSubmodule χ ↔ ∀ h, ∃ n : ℕ, ((C.ρ h - χ h • 1) ^ n) v = 0 :=
  End.mem_iInf_maxGenEigenspace_iff (fun h ↦ C.ρ h) _ v

/-- The generalized eigenspaces of an action commuting with `A` are stable under `A`. -/
theorem isStable_genWeightSubmodule {A : CommutingAction M G}
    (hc : ∀ h g, Commute (C.ρ h) (A.ρ g)) : A.IsStable (C.genWeightSubmodule χ) :=
  A.isStable_iff.2 fun g _ hv ↦
    End.mapsTo_iInf_genEigenspace_of_comm (fun h ↦ hc h g) (fun h ↦ χ h) ⊤ hv

/-- A joint intertwiner carries generalized eigenspaces into those for the same character. -/
theorem map_mem_genWeightSubmodule {C' : CommutingAction N H} {f : M.Hom N}
    (hf : C.ρ.IsIntertwiningMap C'.ρ f.toLieModuleHom.toLinearMap) {v : V}
    (hv : v ∈ C.genWeightSubmodule χ) : f v ∈ C'.genWeightSubmodule χ := by
  refine (Submodule.mem_iInf _).2 fun h ↦ ?_
  exact End.mapsTo_genEigenspace_of_comp f.toLieModuleHom.toLinearMap
    (LinearMap.ext fun w ↦ (hf.isIntertwining h w).symm) (χ h) ⊤ ((Submodule.mem_iInf _).1 hv h)

/-- The generalized eigenspaces of a commuting action for distinct characters are independent. -/
theorem iSupIndep_genWeightSubmodule (C : CommutingAction M H) :
    iSupIndep fun χ : H →* k ↦ (C.genWeightSubmodule χ).toLieSubmodule.toSubmodule :=
  (iSupIndep.iInf _ fun h ↦ End.independent_maxGenEigenspace (C.ρ h)).comp DFunLike.coe_injective

variable [IsAlgClosed k]

/-- **Decomposition into generalized characters.** Over an algebraically closed field, let `C` be an
action by commuting operators under which every vector has finite-dimensional span. Then the module
is the direct sum of the generalized eigenspaces of `C`. For the finiteness see
`TauCeti.GKModule.CommutingAction.isGFinite_of_isSmooth`. -/
theorem isInternal_genWeightSubmodule [DecidableEq (H →* k)]
    (hcomm : ∀ h h', Commute (C.ρ h) (C.ρ h')) (hfin : ∀ v, C.ρ.IsGFinite v) :
    DirectSum.IsInternal fun χ : H →* k ↦
      (C.genWeightSubmodule χ).toLieSubmodule.toSubmodule := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨C.iSupIndep_genWeightSubmodule, ?_⟩
  simpa only [top_inf_eq, toSubmodule_genWeightSubmodule] using
    iSup_inf_iInf_maxGenEigenspace_eq_of_isGFinite hcomm (p := ⊤)
      (fun _ _ _ ↦ Submodule.mem_top) (fun v _ ↦ hfin v)
      fun h v _ ↦ (hfin v).mem_iSup_maxGenEigenspace h

end TauCeti.GKModule.CommutingAction
