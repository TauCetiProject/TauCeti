/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Costandard
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Criterion
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Ext
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# First extensions between standards and costandards for an adapted preorder

Nonzero first extensions between standards strictly increase the label, and nonzero first
extensions between costandards strictly decrease the label, even without filtrations of the
projective covers.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [r : Preorder I]
  {D : LabelledCovers.{u, v} R I} {i j : I}

/-- For an adapted preorder the kernel at a label has no maps to a standard
unless its label is strictly higher. -/
theorem IsAdapted.hom_standardKernel_standardQuotient_eq_zero (h : IsAdapted D) (hij : ¬ i < j)
    (f : ModuleCat.of R (standardKernel D.P i) ⟶ standardQuotient D.P j) : f = 0 := by
  have hk := (isIso_pseudostandardComparison_iff D.P i).mp
    (h.isIso_pseudostandardComparison i)
  revert f
  rw [← hk]
  refine @standardKernel_hom_eq_zero R _ I (LE.ofLT I) D.P i (standardQuotient D.P j) ?_
  intro k hk
  rw [LE.ofLT_le_iff, not_not] at hk
  exact hom_standardQuotient_eq_zero D.P j k (fun hkj ↦ hij (lt_of_lt_of_le hk hkj))

/-- Nonzero first extensions between standards strictly increase the label
for any adapted preorder, even without projective flags. -/
theorem IsAdapted.ext_standardQuotient_eq_zero [HasExt.{t} (ModuleCat.{v} R)]
    (h : IsAdapted D) (hij : ¬ i < j)
    (x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) 1) : x = 0 :=
  (ext_standardQuotient_eq_zero_iff D.P hij).mpr
    (h.hom_standardKernel_standardQuotient_eq_zero hij) x

/-- Nonzero first extensions between costandards strictly decrease the label for any adapted
preorder (Dlab–Ringel, Lemma 1.3(b) dual). -/
theorem IsAdapted.ext_costandard_eq_zero [HasExt.{t} (ModuleCat.{v} R)]
    {E : I → ModuleCat.{v} R} {ι : ∀ k, D.L k ⟶ E k} [∀ k, Injective (E k)]
    (h : IsAdapted D) (hι : ∀ k, IsEssentialMono (ι k)) (hji : ¬ j < i)
    (x : Ext.{t} (costandard E i) (costandard E j) 1) : x = 0 := by
  obtain ⟨M, f, g, w, hS, rfl⟩ := Ext.exists_extClass_eq x
  have := hS.mono_f
  obtain ⟨u, hu⟩ := Injective.factors (costandardι E j) f
  have hmax : ∀ k, (∃ t : D.P k ⟶ M, t ≠ 0) → ¬ j < k := by
    rintro k ⟨t, ht⟩ hjk
    by_cases htg : t ≫ g = 0
    · obtain ⟨t', ht'⟩ := hS.exact.lift' t htg
      have ht'ne : t' ≠ 0 := fun e ↦ ht (by rw [← ht', e, zero_comp])
      have hkj : k ≤ j := by
        by_contra hnkj
        exact ht'ne (((D.supportedOn_iff _ _).mp (supportedOn_costandard hι j)) k hnkj t')
      exact hjk.not_ge hkj
    · have hki : k ≤ i := by
        by_contra hnki
        exact htg (((D.supportedOn_iff _ _).mp (supportedOn_costandard hι i)) k hnki (t ≫ g))
      exact hji (lt_of_lt_of_le hjk hki)
  obtain ⟨a, ha⟩ := h.exists_comp_costandardι_eq_of_maximal (hι j) hmax u
    (fun l _ ↦ ⟨ι l, hι l⟩)
  refine hS.extClass_eq_zero_iff_isSplitMono.mpr ⟨⟨a, ?_⟩⟩
  apply (cancel_mono (costandardι E j)).mp
  rw [Category.assoc, ha, hu, Category.id_comp]

end TauCeti.StratifiedAlgebras
