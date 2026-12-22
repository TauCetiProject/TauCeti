/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.GKModule.Subquotient
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Compatible modules for a compact group

Let `K` be a compact Lie group and `M` a compatible `(𝔤, K)`-module over `ℝ` or `ℂ`. Every vector
of `M` lies in a finite-dimensional `K`-stable subspace, on which `K` acts with smooth matrix
coefficients, hence semisimply. So the action of `K` on `M` is semisimple. By the results of
`TauCeti/RepresentationTheory/GKModule/Subquotient.lean`, quotients of admissible compatible modules
are admissible, and, for finite-dimensional `𝔤`, subquotients of compatible Harish-Chandra modules
are Harish-Chandra modules. In particular, for finite-dimensional `𝔤`, the irreducible subquotients
of a finitely generated admissible compatible module are admissible.

## Main statements

* `TauCeti.GKModule.IsCompatible.isSemisimpleRepresentation`: the action of a compact Lie group `K`
  on a compatible `(𝔤, K)`-module is semisimple.
* `TauCeti.GKModule.IsCompatible.hasFiniteMultiplicities_quotient`: a quotient of an admissible
  compatible module is admissible.
* `TauCeti.GKModule.IsCompatible.isHarishChandraModule_quotient`,
  `TauCeti.GKModule.IsCompatible.isHarishChandraModule_subquotient`: quotients and, for
  finite-dimensional `𝔤`, subquotients of a compatible Harish-Chandra module are Harish-Chandra
  modules.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.GKModule.IsCompatible

open _root_.Representation

variable {k 𝔤 : Type*} [RCLike k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Module ℝ 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  [IsTopologicalGroup K] [CompactSpace K]
  {Ad : Representation k K 𝔤} [Ad.IsLieAction] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V} {ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤}

/-- **The action of a compact Lie group `K` on a compatible `(𝔤, K)`-module is semisimple**: every
`K`-stable subspace has a `K`-stable complement. -/
theorem isSemisimpleRepresentation (hM : M.IsCompatible ι) :
    M.ρ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_iSup_eq_top (σ := M.ρ.cyclicSubrepresentation)
    (fun v ↦ ?_) (eq_top_iff.2 fun v _ ↦
      Submodule.mem_iSup_of_mem v (M.ρ.mem_cyclicSubrepresentation_self v))
  have : FiniteDimensional k (M.ρ.cyclicSubrepresentation v).toSubmodule := by
    rw [toSubmodule_cyclicSubrepresentation]
    exact (isGFinite_iff _ _).1 (M.isGFinite v)
  refine isSemisimpleRepresentation_of_continuous _ fun f w ↦ ?_
  -- Extend the functional `f` from the subspace to `V`.
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  refine (hM.contMDiff F w).continuous.congr fun g ↦ ?_
  rw [← hF, LinearMap.comp_apply, Submodule.subtype_apply,
    Subrepresentation.coe_toRepresentation_apply]

/-- A quotient of an admissible compatible `(𝔤, K)`-module, for a compact Lie group `K`, is
admissible. -/
theorem hasFiniteMultiplicities_quotient (hM : M.IsCompatible ι)
    (hadm : M.ρ.HasFiniteMultiplicities) (N : GKSubmodule M) :
    (M.quotient N).ρ.HasFiniteMultiplicities :=
  have := hM.isSemisimpleRepresentation
  GKModule.hasFiniteMultiplicities_quotient hadm N

/-- A quotient of a compatible Harish-Chandra module, for a compact Lie group `K`, is a
Harish-Chandra module. -/
theorem isHarishChandraModule_quotient (hM : M.IsCompatible ι) (hHC : M.IsHarishChandraModule)
    (N : GKSubmodule M) : (M.quotient N).IsHarishChandraModule :=
  have := hM.isSemisimpleRepresentation
  hHC.quotient N

/-- **Subquotients of compatible Harish-Chandra modules.** For a compact Lie group `K` and
finite-dimensional `𝔤`, every subquotient of a compatible Harish-Chandra module is a Harish-Chandra
module. In particular an irreducible subquotient is admissible. -/
theorem isHarishChandraModule_subquotient [FiniteDimensional k 𝔤] (hM : M.IsCompatible ι)
    (hHC : M.IsHarishChandraModule) (N : GKSubmodule M) (N' : GKSubmodule (M.submodule N)) :
    ((M.submodule N).quotient N').IsHarishChandraModule :=
  have := hM.isSemisimpleRepresentation
  hHC.subquotient N N'

end TauCeti.GKModule.IsCompatible
