/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingSpace.Sphere.Moore.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic

/-!
# The based path fibration of the contractible loops along the constant loops

Let `Q` be a space, `x` a point of `Q`, `𝓛₀Q` its contractible free loops, `i_Q : Q → 𝓛₀Q` the
inclusion of the constant loops (`TauCeti.constContractibleLoop`) and `⋆` the constant loop at `x`.
The Moore-path replacement of the inclusion of `⋆` into `𝓛₀Q` is the based path fibration of
`𝓛₀Q`, the Moore paths in `𝓛₀Q` from `⋆` over their end points. Its base change along `i_Q`, the
pairs of a point `y` of `Q` and a Moore path in `𝓛₀Q` from `⋆` to `i_Q y`, is homeomorphic to the
space `P_{⋆→Q} 𝓛₀Q` of Moore paths in `𝓛₀Q` from `⋆` to a constant loop
(`TauCeti.BasedConstContractibleMoorePaths`), by forgetting `y`, which the constant loop at the
end determines (`TauCeti.constContractibleLoopPullbackHomeomorph`). So `P_{⋆→Q} 𝓛₀Q` is a homotopy
pullback of `i_Q` and the inclusion of `⋆`, the form in which Barraud, Damian, Humilière and Oancea
use it in the proof of their Proposition 5.11.

## Main definitions

* `TauCeti.constContractibleLoopPullbackHomeomorph`: the base change of the based path fibration of
  `𝓛₀Q` along `i_Q` is `P_{⋆→Q} 𝓛₀Q`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and its proof.
-/

public section

noncomputable section

namespace TauCeti

open MooreReplacement

variable (Q : Type*) [TopologicalSpace Q] (x : Q)

/-- **`P_{⋆→Q} 𝓛₀Q` is the base change of the based path fibration of `𝓛₀Q` along the constant
loops.** The base change along `i_Q : Q → 𝓛₀Q` of the Moore-path replacement of the inclusion of
the constant loop `⋆` at `x`, the pairs of a point `y` of `Q` and a Moore path in `𝓛₀Q` from `⋆` to
`i_Q y`, is homeomorphic to the space `P_{⋆→Q} 𝓛₀Q` of Moore paths in `𝓛₀Q` from `⋆` to a constant
loop, by forgetting `y`, which the constant loop at the end determines. -/
def constContractibleLoopPullbackHomeomorph :
    {y : Q × MooreReplacement (ContinuousMap.const Unit (constContractibleLoop x)) //
        constContractibleLoop y.1 =
          endpoint (ContinuousMap.const Unit (constContractibleLoop x)) y.2} ≃ₜ
      BasedConstContractibleMoorePaths Q x where
  toFun y := ⟨y.val.2.path, by
    rw [MoorePath.mem_pathsBetween, MooreReplacement.source_path]
    exact ⟨rfl, y.val.1, y.property.trans (endpoint_apply _)⟩⟩
  invFun γ := ⟨(basepointContractibleLoop γ.val.target, MooreReplacement.mk () γ.val
      (Set.mem_singleton_iff.mp (MoorePath.mem_pathsBetween.mp γ.property).1)), by
    rw [endpoint_apply, MooreReplacement.path_mk]
    obtain ⟨y, hy⟩ := (MoorePath.mem_pathsBetween.mp γ.property).2
    exact (congrArg (constContractibleLoop ∘ basepointContractibleLoop) hy.symm).trans
      ((congrArg constContractibleLoop (basepointContractibleLoop_constContractibleLoop y)).trans
        hy)⟩
  left_inv y := by
    refine Subtype.ext (Prod.ext ?_ (MooreReplacement.ext (Subsingleton.elim _ _)
      (MooreReplacement.path_mk (p := ContinuousMap.const Unit (constContractibleLoop x)) ()
        y.val.2.path y.val.2.source_path)))
    exact (congrArg basepointContractibleLoop (y.property.trans (endpoint_apply _)).symm).trans
      (basepointContractibleLoop_constContractibleLoop _)
  right_inv γ := Subtype.ext (MooreReplacement.path_mk (p := ContinuousMap.const Unit
    (constContractibleLoop x)) () γ.val
    (Set.mem_singleton_iff.mp (MoorePath.mem_pathsBetween.mp γ.property).1))
  continuous_toFun := continuous_induced_rng.2
    (MooreReplacement.continuous_path.comp (continuous_snd.comp continuous_subtypeVal))
  continuous_invFun := continuous_induced_rng.2 <|
    (basepointContractibleLoop.continuous.comp
      (MoorePath.continuous_target.comp continuous_subtypeVal)).prodMk
        (MooreReplacement.continuous_mk (p := ContinuousMap.const Unit (constContractibleLoop x))
          (f := fun _ : BasedConstContractibleMoorePaths Q x ↦ ()) continuous_const
          continuous_subtypeVal
          fun γ ↦ Set.mem_singleton_iff.mp (MoorePath.mem_pathsBetween.mp γ.property).1)

@[simp]
theorem coe_constContractibleLoopPullbackHomeomorph_apply
    (y : {y : Q × MooreReplacement (ContinuousMap.const Unit (constContractibleLoop x)) //
        constContractibleLoop y.1 =
          endpoint (ContinuousMap.const Unit (constContractibleLoop x)) y.2}) :
    (constContractibleLoopPullbackHomeomorph Q x y : MoorePath (contractibleLoops Q)) =
      y.val.2.path := by
  simp [constContractibleLoopPullbackHomeomorph]

@[simp]
theorem constContractibleLoopPullbackHomeomorph_symm_apply_fst
    (γ : BasedConstContractibleMoorePaths Q x) :
    ((constContractibleLoopPullbackHomeomorph Q x).symm γ).val.1 =
      basepointContractibleLoop γ.val.target :=
  (rfl)

@[simp]
theorem constContractibleLoopPullbackHomeomorph_symm_apply_snd_path
    (γ : BasedConstContractibleMoorePaths Q x) :
    ((constContractibleLoopPullbackHomeomorph Q x).symm γ).val.2.path = γ.val :=
  MooreReplacement.path_mk _ _ _

end TauCeti
