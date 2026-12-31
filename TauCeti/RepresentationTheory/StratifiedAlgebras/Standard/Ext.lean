/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ext

/-!
# First extensions between standard quotients

When `P i` is projective, its trace presentation computes the first extensions
from the standard at `i`. Unless `i < j`, every map from `P i` to the standard at `j`
kills the trace kernel. Hence vanishing of the first extension group is equivalent
to vanishing of all maps from that kernel to the standard at `j`.

For a family of projectives over a preorder, distinct but equivalent labels give
vanishing in both directions when the kernels have strictly higher flags.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w w'

section

variable {R : Type u} [Ring R] {I : Type w}
  {M N : ModuleCat.{v} R} {n : ℕ}

/-- The middle term of the standard presentation is projective whenever `P i` is.
The quotient short complex bundles its ambient module as `ModuleCat.of R (P i)`,
which is definitionally equal to `P i`. -/
instance projective_standardKernel_quotientShortComplex_X₂ [LE I] (P : I → ModuleCat.{v} R)
    (i : I) [Projective (P i)] : Projective (standardKernel P i).quotientShortComplex.X₂ :=
  inferInstanceAs (Projective (P i))

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- A nonzero extension from a standard-filtered object is detected, in the same
degree, by some allowed standard. This includes degree zero. -/
theorem exists_standardQuotient_ext_ne_zero [LE I] {P : I → ModuleCat.{v} R} {s : Set I}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M)
    {x : Ext.{t} M N n} (hx : x ≠ 0) :
    ∃ i ∈ s, ∃ y : Ext.{t} (standardQuotient P i) N n, y ≠ 0 := by
  obtain ⟨Z, hZ, y, hy⟩ := hM.exists_ext_ne_zero hx
  obtain ⟨i, hi, ⟨e⟩⟩ := (standardObjects_iff _).mp hZ
  refine ⟨i, hi, ?_⟩
  by_contra! h
  exact hy (ext_eq_zero_of_iso e h y)

/-- To test vanishing from standard flags to flags by a family, test just
the pairs of generators. The family on the right can use any index type. -/
theorem ext_eq_zero_of_hasFiniteFlag_standardObjects [LE I]
    {P : I → ModuleCat.{v} R} {s : Set I} {J : Type w'}
    {Y : J → ModuleCat.{v} R}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Y).isoClosure N)
    (h : ∀ i ∈ s, ∀ j, ∀ x : Ext.{t} (standardQuotient P i) (Y j) n, x = 0)
    (x : Ext.{t} M N n) : x = 0 := by
  refine hM.ext_eq_zero hN ?_ x
  intro X Z hX hZ y
  obtain ⟨i, hi, ⟨e⟩⟩ := (standardObjects_iff _).mp hX
  simp only [ObjectProperty.prop_isoClosure_iff, ObjectProperty.ofObj_iff] at hZ
  obtain ⟨_, ⟨j, rfl⟩, ⟨f⟩⟩ := hZ
  exact (extAddEquivOfIso e f n).map_eq_zero_iff.mp (h i hi j _)

end

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (P : I → ModuleCat.{v} R)
  {i j : I} [Projective (P i)]

/-- Outside the strict upper set of `i`, every map to the standard at `j` kills the
standard kernel at `i`. For incomparable labels the map itself vanishes. -/
theorem standardKernel_le_ker_of_not_lt (hij : ¬ i < j)
    (g : P i ⟶ standardQuotient P j) :
    standardKernel P i ≤ LinearMap.ker g.hom := by
  rw [standardKernel_le_ker_iff]
  intro k hk f
  by_cases h : i ≤ j
  · have hji : j ≤ i := of_not_not fun hn ↦ hij (lt_of_le_not_ge h hn)
    obtain ⟨p, hp⟩ := Projective.factors g (standardQuotientπ P j)
    rw [← hp, ← Category.assoc]
    exact (standardKernel_le_ker_iff P j _).mp (ker_standardQuotientπ P j).ge k
      (fun hkj ↦ hk (hkj.trans hji)) (f ≫ p)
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
    exact hS.ext_eq_zero_of_exists_f_comp_eq (fun f ↦ ⟨0, (comp_zero).trans (h f).symm⟩) x

/-- A strictly higher standard flag on the kernel forces the first extensions
out of the corresponding standard to be strictly directed. Only `P i` and the
presenters of nonzero higher standards need to be projective. -/
theorem ext_eq_zero_of_hasFiniteFlag {E : ExactStructure (ModuleCat.{v} R)}
    (hi : E.hasFiniteFlag (standardObjects P (Set.Ioi i)) (ModuleCat.of R (standardKernel P i)))
    (hp : ∀ k ∈ Set.Ioi i, ¬ IsZero (standardQuotient P k) → Projective (P k)) (hij : ¬ i < j)
    (x : Ext.{t} (standardQuotient P i) (standardQuotient P j) 1) : x = 0 :=
  (ext_standardQuotient_eq_zero_iff P hij).mpr
    (hom_eq_zero_of_hasFiniteFlag_standardObjects P hi hp
      (fun _ hik _ hkj ↦ hij (lt_of_lt_of_le hik hkj))) x

end TauCeti.StratifiedAlgebras
