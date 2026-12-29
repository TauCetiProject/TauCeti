/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution

/-!
# The trace distribution at a Hecke function

Let `ρ` be a smooth representation with finite projective invariants of a group `G` in which the
compact open subgroups of pro-order invertible in a commutative ring `A` form a basis at `1`, and
let `K` be a compact open subgroup whose invariants `V^K` are finitely generated projective. This
file evaluates the trace distribution `Representation.traceDistribution` at the test function of
a Hecke function `f` at level `K`: it is `μ(K)` times the trace on `V^K` of the Hecke operator
`v ↦ ∑_{gK ∈ G/K} f g • ρ g v` (`Representation.traceDistribution_toCompactlySupported`).

## Main results

* `Representation.traceDistribution_toCompactlySupported`: the trace distribution at the test
  function of a Hecke function `f` at a compact open level `K` is `μ(K)` times the trace of the
  Hecke operator of `f` on `V^K`.
-/

public section

noncomputable section

open MulOpposite TauCeti TauCeti.HaarMeasureWithValues Subgroup.HeckeFunctionAlgebra

namespace Representation

section Level

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]
  [ρ.HasFiniteProjectiveInvariants] (hG : HasCofinalUnitProOrder A G)

/-- **The trace distribution at a Hecke function.** For a compact open subgroup `K` whose
invariants `V^K` are finitely generated projective and a Hecke function `f` at level `K`, the
trace distribution at the test function of `f` is `μ(K)` times the trace on `V^K` of the Hecke
operator `v ↦ ∑_{gK ∈ G/K} f g • ρ g v`, which is the right action of the kernel of
`f^ι x = f x⁻¹` (`Subgroup.HeckeFunctionAlgebra.coe_rightAction_toLevelAlgEquiv_compInv`). The
instance `FiniteStabilizerOrbits G (G ⧸ K)` holds for every compact open `K`, by
`IsHeckeTriple.top_of_isCompact_of_isOpen`. -/
theorem traceDistribution_toCompactlySupported (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [FiniteStabilizerOrbits G (G ⧸ (K : Subgroup G))]
    [Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype))]
    [Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype))]
    (f : (K : Subgroup G).HeckeFunctionAlgebra A) (μ : HaarMeasureWithValues A G) :
    ρ.traceDistribution hG (toCompactlySupported K hK f) μ =
      μ (K.toCompactOpens hK) * LinearMap.projectiveTrace A _
        (HeckeAlgebraLevel.rightAction ρ
          (op (toLevelAlgEquiv (K : Subgroup G) A (compInv (K : Subgroup G) A f)))) := by
  -- The test function of a Hecke function is invariant under left translation by `K`.
  have hf : toCompactlySupported K hK f ∈
      invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype) := by
    intro x
    ext y
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      compactlySupportedRep_apply_coe, smul_eq_mul, coe_toCompactlySupported]
    exact f.isHeckeFunction.mul_left y (K.inv_mem x.property)
  rw [traceDistribution_eq_projectiveTrace ρ hG K hf, ← smul_eq_mul, ← map_smul]
  congr 1
  ext v
  simp only [coe_integratedActionInvariants_apply, LinearMap.smul_apply, Submodule.coe_smul,
    coe_rightAction_toLevelAlgEquiv_compInv]
  exact integratedAction_toCompactlySupported K hK μ ρ f fun u hu ↦ v.property ⟨u, hu⟩

end Level

end Representation
