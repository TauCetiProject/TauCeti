/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Comparison
import Mathlib.Topology.Algebra.Algebra

/-!
# Continuity of period-trivialized cocycles

The criterion `Representation.continuous_of_mem_periodCocycles_of_isInducing` uses continuous
basis coordinates and orbit maps in the representation and an equivariant comparison algebra.
Continuity follows when the scalar-extended coordinates induce the coefficient topology and the
comparison algebra has continuous addition and scalar multiplication by the base ring.

The compact case `Representation.continuous_of_mem_periodCocycles_of_compactSpace` obtains the
induced topology from compactness of the coefficient module, Hausdorffness of the comparison
algebra, and injectivity of the scalar map.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G B V : Type*} [CommRing F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V]

/-- A period-trivialized cocycle is continuous if the basis coordinates and the orbit maps of the
representation and comparison algebra are continuous, and the scalar-extended coordinates induce
the coefficient topology. The comparison algebra receives an equivariant map from the period ring
and has continuous addition and scalar multiplication by the base ring. -/
theorem continuous_of_mem_periodCocycles_of_isInducing
    {C ι : Type*} [CommRing C] [Algebra F C] [MulSemiringAction G C]
    [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace C]
    [ContinuousAdd C] [ContinuousSMul F C] {ρ : Representation F G V} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) (φ : B →ₐ[F] C)
    (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b) (e : Basis ι F V)
    (hinducing : Topology.IsInducing fun (v : V) i ↦ algebraMap F C (e.repr v i))
    (hcoord : ∀ i, Continuous fun v ↦ e.repr v i)
    (hρ : ∀ v, Continuous fun g ↦ ρ g v) (hC : ∀ b : C, Continuous fun g : G ↦ g • b) :
    Continuous c := by
  have : SMulCommClass G F C := ⟨fun g a x ↦ by
    have hfix : g • algebraMap F C a = algebraMap F C a := by
      calc
        g • algebraMap F C a = φ (g • algebraMap F B a) := by rw [hφ, φ.commutes]
        _ = algebraMap F C a := by rw [smul_algebraMap, φ.commutes]
    simp only [Algebra.smul_def, smul_mul', hfix]⟩
  obtain ⟨y, hy⟩ := mem_periodCocycles_iff.mp (periodCocycles_le_of_algHom ρ φ hφ hc)
  have hOrbit (z : C ⊗[F] V) (i : ι) :
      Continuous fun g ↦ (e.baseChange C).repr (ρ.periodAction C g z) i := by
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [periodAction_tmul, Basis.baseChange_repr_tmul]
      exact ((hcoord i).comp (hρ v)).fun_smul (hC b)
    | add z w hz hw =>
      simpa only [map_add, add_apply] using hz.fun_add hw
  refine hinducing.continuous_iff.mpr (continuous_pi ?_)
  intro i
  have hformula : (fun g ↦ algebraMap F C (e.repr (c g) i)) =
      fun g ↦ (e.baseChange C).repr (ρ.periodAction C g y) i - (e.baseChange C).repr y i := by
    funext g
    have h := congrArg (fun z : C ⊗[F] V ↦ (e.baseChange C).repr z i) (hy g)
    simpa only [Basis.baseChange_repr_tmul, ← Algebra.algebraMap_eq_smul_one,
      map_sub, sub_apply] using h
  simpa only [Function.comp_apply, ← sub_eq_add_neg, ← hformula] using
    (hOrbit y i).fun_add (continuous_const (y := -((e.baseChange C).repr y i)))

/-- A period-trivialized cocycle in a compact coefficient module is continuous if the basis
coordinates and the orbit maps of the representation and comparison algebra are continuous. The
comparison algebra receives an equivariant map from the period ring, is Hausdorff with injective
scalar map, and has continuous addition and scalar multiplication by the base ring. -/
theorem continuous_of_mem_periodCocycles_of_compactSpace
    {C ι : Type*} [CommRing C] [Algebra F C] [MulSemiringAction G C]
    [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace V] [CompactSpace V]
    [TopologicalSpace C] [T2Space C] [ContinuousAdd C] [ContinuousSMul F C]
    {ρ : Representation F G V} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) (φ : B →ₐ[F] C)
    (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b)
    (e : Basis ι F V) (hscalar : Function.Injective (algebraMap F C))
    (hcoord : ∀ i, Continuous fun v ↦ e.repr v i)
    (hρ : ∀ v, Continuous fun g ↦ ρ g v) (hC : ∀ b : C, Continuous fun g : G ↦ g • b) :
    Continuous c := by
  have hinj : Function.Injective (fun (v : V) i ↦ algebraMap F C (e.repr v i)) := by
    intro v w h
    apply e.repr.injective
    exact Finsupp.ext fun i ↦ hscalar (congrFun h i)
  have he_cont : Continuous (fun (v : V) i ↦ algebraMap F C (e.repr v i)) :=
    continuous_pi fun i ↦ (continuous_algebraMap F C).comp (hcoord i)
  exact continuous_of_mem_periodCocycles_of_isInducing hc φ hφ e
    (he_cont.isClosedEmbedding hinj).isEmbedding.isInducing hcoord hρ hC

end Representation
