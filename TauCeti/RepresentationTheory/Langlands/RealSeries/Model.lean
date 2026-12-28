/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Admissible
public import TauCeti.Topology.Algebra.PointTopology.Separation
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The full real group in the relative discrete series test

For a real coordinate Hopf algebra, use the point topology on the full group of real points.
A model specifies Lie charts, smoothness of regular functions and a maximal compact subgroup.
The closed-subgroup theorem supplies its embedded Lie structure. The complexified Lie
algebra and the compact differential then determine the type of local Harish-Chandra modules.

The map from complex regular functions to smooth functions on the real group is determined by
evaluation. Its differential is used to compare infinitesimal characters. Keeping the full
compact subgroup also retains the action of central signs.

See Buzzard–Gee §3.2 and Adams–Vogan, _Contragredient representations and characterizing
the local Langlands correspondence_, Proposition 4.6 and Definition 6.6.
-/

public noncomputable section

open TauCeti.Lie WithConv Manifold
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.Langlands.RealSeries

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u w

/-- Real points with their point topology, including all connected components. -/
abbrev points (H : Type*) [Semiring H] [Algebra ℝ H] := WithConv (H →ₐ[ℝ] ℝ)

variable (H : Type*) [Semiring H] [HopfAlgebra ℝ H]

/-- Lie structures on the real points and a full maximal compact subgroup.
The real regular functions must be smooth in the chosen charts. -/
structure Model where
  /-- The real vector space modelling the full group. -/
  E : Type u
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [charts : ChartedSpace E (points H)]
  [lie : LieGroup 𝓘(ℝ, E) ∞ (points H)]
  /-- Regular functions restrict to smooth real functions. -/
  smooth (a : H) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun g : points H ↦ g.ofConv a
  /-- The maximal compact subgroup. -/
  K : Subgroup (points H)
  /-- Maximality among all compact subgroups in the point topology. -/
  maximal : Maximal (fun U : Subgroup (points H) ↦ IsCompact (U : Set (points H))) K

variable {H} (m : Model H)

namespace Model

attribute [instance] normed space finite charts lie

instance : CompleteSpace m.E := FiniteDimensional.completeSpace ℝ m.E

/-- Model the maximal compact subgroup on its Lie algebra. -/
abbrev compactModel :=
  ↥(lieSubalgebraOfSubgroup (I := 𝓘(ℝ, m.E)) m.K).toSubmodule

/-- The subgroup is closed in the full group, hence carries an embedded Lie structure. -/
def subgroup : EmbeddedLieSubgroupData 𝓘(ℝ, m.E) m.K m.compactModel :=
  EmbeddedLieSubgroupData.ofIsClosed m.maximal.prop.isClosed

instance : CompactSpace m.K := isCompact_iff_compactSpace.mp m.maximal.prop

instance : ChartedSpace m.compactModel m.K := m.subgroup.chartedSpace

instance : LieGroup 𝓘(ℝ, m.compactModel) ∞ m.K := m.subgroup.lieGroup

/-- The complexified Lie algebra of the group of real points. -/
abbrev algebra := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, m.E) (points H)

/-- The differential of the compact inclusion followed by complexification. -/
def compactInclusion : GroupLieAlgebra 𝓘(ℝ, m.compactModel) m.K →ₗ[ℝ] m.algebra :=
  (TauCeti.LieAlgebra.includeRight ℝ (GroupLieAlgebra 𝓘(ℝ, m.E) (points H)) ℂ).toLinearMap.comp
    (m.K.subtype.groupLieAlgebraMap 𝓘(ℝ, m.compactModel) 𝓘(ℝ, m.E)).toLinearMap

/-- The compact differential sends a tangent vector to the complexification of its image. -/
@[simp]
theorem compactInclusion_apply (X : GroupLieAlgebra 𝓘(ℝ, m.compactModel) m.K) :
    m.compactInclusion X =
      1 ⊗ₜ[ℝ] (m.K.subtype.groupLieAlgebraMap 𝓘(ℝ, m.compactModel) 𝓘(ℝ, m.E)) X :=
  TauCeti.LieAlgebra.includeRight_apply ℝ _ ℂ _

/-- The differential of the inclusion respects Lie brackets after complexification. -/
theorem compactInclusion_lie (X Y : GroupLieAlgebra 𝓘(ℝ, m.compactModel) m.K) :
    m.compactInclusion ⁅X, Y⁆ = ⁅m.compactInclusion X, m.compactInclusion Y⁆ := by
  let ι : ContMDiffMonoidMorphism 𝓘(ℝ, m.compactModel) 𝓘(ℝ, m.E) ∞ m.K (points H) :=
    ⟨m.K.subtype, m.subgroup.contMDiff_subtypeVal⟩
  rw [compactInclusion_apply, compactInclusion_apply, compactInclusion_apply,
    LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  exact congrArg (fun z ↦ (1 : ℂ) ⊗ₜ[ℝ] z) (ι.groupLieAlgebraMap_lie X Y)

/-- The differential of the embedded subgroup stays injective after complexification. -/
theorem compactInclusion_injective : Function.Injective m.compactInclusion := by
  rw [compactInclusion, TauCeti.LieAlgebra.coe_includeRight]
  exact (Module.Flat.tensorProduct_mk_injective ℝ _ ℂ).comp
    m.subgroup.injective_groupLieAlgebraMap_subtype

/-- An irreducible admissible module with the differential of the full compact subgroup. -/
abbrev ModuleData :=
  TauCeti.GKModule.IrreducibleAdmissible.{w} ((complexAd 𝓘(ℝ, m.E) (points H)).comp m.K.subtype)
    m.compactInclusion

private def evalReal : H →ₐ[ℝ] C^∞⟮𝓘(ℝ, m.E), points H; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun a := ⟨fun g ↦ (g.ofConv a : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp (m.smooth a)⟩
  map_zero' := ContMDiffMap.ext fun g ↦ by simp
  map_one' := ContMDiffMap.ext fun g ↦ by simp
  -- The bundled functions here are subtype constructors. Unfold ContMDiffMap in both rewrites.
  map_add' a b := ContMDiffMap.ext fun g ↦ by
    erw [ContMDiffMap.coe_add, Pi.add_apply]
    simpa only [map_add] using! Complex.ofReal_add (g.ofConv a) (g.ofConv b)
  map_mul' a b := ContMDiffMap.ext fun g ↦ by
    erw [ContMDiffMap.coe_mul, Pi.mul_apply]
    simpa only [map_mul] using! Complex.ofReal_mul (g.ofConv a) (g.ofConv b)
  commutes' a := ContMDiffMap.ext fun g ↦ by simp

/-- Restriction of complex regular functions to the real group. -/
def eval : ℂ ⊗[ℝ] H →ₐ[ℂ] C^∞⟮𝓘(ℝ, m.E), points H; 𝓘(ℝ, ℂ), ℂ⟯ :=
  Algebra.TensorProduct.liftEquivRight ℝ ℂ H _ m.evalReal

@[simp]
theorem eval_tmul (z : ℂ) (a : H) (g : points H) :
    m.eval (z ⊗ₜ[ℝ] a) g = z * (g.ofConv a : ℂ) := by
  rw [eval, Algebra.TensorProduct.liftEquivRight_apply, Algebra.TensorProduct.lift_tmul,
    Algebra.ofId_apply, algebraMap_eq_complexSmoothConstants, ContMDiffMap.coe_mul,
    Pi.mul_apply, complexSmoothConstants_apply]
  -- Applying the defining function of evalReal gives the complex value at g.
  rfl

/-- Values on real regular functions already determine the complex restriction map. -/
theorem eval_unique (f : ℂ ⊗[ℝ] H →ₐ[ℂ] C^∞⟮𝓘(ℝ, m.E), points H; 𝓘(ℝ, ℂ), ℂ⟯)
    (hf : ∀ (a : H) (g : points H), f (1 ⊗ₜ[ℝ] a) g = (g.ofConv a : ℂ)) :
    f = m.eval := by
  apply (Algebra.TensorProduct.liftEquivRight ℝ ℂ H _).symm.injective
  ext a g
  exact (hf a g).trans (by simp)

end Model

end TauCeti.Langlands.RealSeries
