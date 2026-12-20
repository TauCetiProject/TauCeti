/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.CategoryTheory.Exact.ExtOrthogonal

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

section

variable {R : Type u} [Ring R] {I : Type w}
  {M N : ModuleCat.{v} R} {n : ℕ}

/-- The middle term of the standard presentation is projective whenever `P i` is.
The quotient short complex bundles its ambient module as `ModuleCat.of R (P i)`,
which is definitionally equal to `P i`. -/
theorem projective_standardKernel_quotientShortComplex_X₂ [LE I] (P : I → ModuleCat.{v} R)
    (i : I) [Projective (P i)] : Projective (standardKernel P i).quotientShortComplex.X₂ :=
  inferInstanceAs (Projective (P i))

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- A nonzero extension from a standard-filtered object is detected, in the same
degree, by some allowed standard. This includes degree zero. -/
theorem exists_standard_ext_ne_zero [LE I] {P : I → ModuleCat.{v} R} {s : Set I}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M)
    {x : Ext.{t} M N n} (hx : x ≠ 0) :
    ∃ i ∈ s, ∃ y : Ext.{t} (standardQuotient P i) N n, y ≠ 0 := by
  by_contra! h
  let Q := ObjectProperty.singleton N
  have hle : standardObjects P s ≤ Q.extLeftOrthogonal n := by
    intro X hX
    obtain ⟨i, hi, ⟨e⟩⟩ := (standardObjects_iff _).mp hX
    rw [ObjectProperty.extLeftOrthogonal_iff]
    intro Y hY
    obtain rfl := (ObjectProperty.singleton_iff N Y).mp hY
    exact ext_eq_zero_of_iso e (h i hi)
  have ho := ExactStructure.hasFiniteFlag_le (Q.isExtensionClosed_extLeftOrthogonal n) hle M hM
  exact hx (ObjectProperty.extLeftOrthogonal_iff.mp ho
    ((ObjectProperty.singleton_iff N N).mpr rfl) x)

end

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

/-- When `¬ i < j`, first extensions from the standard at `i` to the standard at `j`
vanish iff every map from the standard kernel at `i` to the standard at `j` vanishes. -/
theorem ext_standardQuotient_eq_zero_iff (hij : ¬ i < j) :
    (∀ x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1, x = 0) ↔
      ∀ f : ModuleCat.of R (standardKernel P i) ⟶ standardQuotient P j, f = 0 := by
  have hS := (standardKernel P i).shortExact_quotientShortComplex
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := hS.exists_f_comp_eq_of_ext_eq_zero h f
    rw [← hg]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    simpa [ModuleCat.hom_comp, LinearMap.mem_ker, Submodule.quotientShortComplex] using
      standardKernel_le_ker_of_not_lt P hij g x.property
  · intro h x
    have := projective_standardKernel_quotientShortComplex_X₂ P i
    exact hS.ext_eq_zero_of_exists_f_comp_eq (fun f ↦ ⟨0, (comp_zero).trans (h f).symm⟩) x

/-- A strictly higher standard flag on the kernel forces the first extensions
out of the corresponding standard to be strictly directed. -/
theorem ext_eq_zero_of_hasFiniteFlag
    (hi : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P (Set.Ioi i))
      (ModuleCat.of R (standardKernel P i))) (hij : ¬ i < j)
    (x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1) : x = 0 :=
  (ext_standardQuotient_eq_zero_iff P hij).mpr
    (hom_eq_zero_of_hasFiniteFlag_standardObjects P hi (fun _ _ ↦ inferInstance)
      (fun _ hik hkj ↦ hij (lt_of_lt_of_le hik hkj))) x

end TauCeti.StratifiedAlgebras
