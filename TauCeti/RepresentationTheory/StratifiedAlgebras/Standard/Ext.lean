/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient

/-!
# First extensions between standard quotients

For a family of projectives `P i`, the trace presentation computes the first extensions
from a standard quotient. Unless `i < j`, every map from `P i` to the standard at `j`
kills the trace kernel. Hence vanishing of the first extension group is equivalent
to vanishing of all maps from that kernel to the standard at `j`.

The order is a preorder. Distinct but equivalent labels therefore give vanishing
in both directions when the kernels have strictly higher flags.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (P : I → ModuleCat.{v} R)
  [∀ i, Projective (P i)] {i j : I}

/-- Outside the strict upper set of `i`, every map to the standard at `j` kills the
standard kernel at `i`. For incomparable labels the map itself vanishes. -/
theorem standardKernel_le_ker_of_not_lt (hij : ¬ i < j)
    (g : P i ⟶ standardQuotient P j) :
    standardKernel P i ≤ LinearMap.ker g.hom := by
  rw [standardKernel_le_ker_iff]
  intro k hk f
  by_cases h : i ≤ j
  · have hji : j ≤ i := of_not_not fun hn ↦ hij (lt_of_le_not_ge h hn)
    exact hom_standardQuotient_eq_zero P j k (fun hkj ↦ hk (hkj.trans hji)) _
  · rw [hom_standardQuotient_eq_zero P j i h g, comp_zero]

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- The connecting homomorphism in degree zero has trivial kernel for a target
standard outside the strict upper set. -/
theorem ext_standardQuotient_eq_zero_iff (hij : ¬ i < j) :
    (∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1, x = 0) ↔
      ∀ f : ModuleCat.of R (standardKernel P i) ⟶ standardQuotient P j, f = 0 := by
  have hS := (standardKernel P i).shortExact_quotientShortComplex
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := hS.exists_f_comp_eq_of_ext_eq_zero h f
    rw [← hg]
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
      standardKernel_le_ker_of_not_lt P hij g x.property)
  · intro h x
    have hp : Projective (standardKernel P i).quotientShortComplex.X₂ :=
      inferInstanceAs (Projective (P i))
    exact hS.ext_eq_zero_of_exists_f_comp_eq (fun f ↦ ⟨0, (comp_zero).trans (h f).symm⟩) x

/-- A strictly higher standard flag on the kernel forces the first extensions
out of the corresponding standard to be strictly directed. -/
theorem ext_eq_zero_of_standardKernel_flag
    (hi : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P (Set.Ioi i))
      (ModuleCat.of R (standardKernel P i))) (hij : ¬ i < j)
    (x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1) : x = 0 :=
  (ext_standardQuotient_eq_zero_iff P hij).mpr
    (hom_eq_zero_of_standardFlag P hi (fun _ _ ↦ inferInstance)
      (fun _ hik hkj ↦ hij (lt_of_lt_of_le hik hkj))) x

end TauCeti.StratifiedAlgebras
