/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelSeries
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.End
public import TauCeti.Algebra.Module.ProjectiveCover.Ext
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Comparison
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Descending chains detected by extensions of simples

Pulling a nonzero extension back along the standard head map either detects
it on the standard or gives nonvanishing one degree lower on a strictly lower
simple. Iteration terminates because each step decreases the degree.
Only the standard at the current label needs division endomorphisms for one step.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I} {i : I} {N : ModuleCat.{v} R} {n : ℕ}

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- A nonzero extension from a simple that vanishes on the standard implies
a nonzero extension one degree lower from a strictly lower simple, if the standard
has finite length or radical layers detect extensions over a semiprimary ring. -/
theorem exists_lt_ext_ne_zero
    (hd : IsFiniteLength R (standardQuotient D.P i) ∨
      (IsSemiprimaryRing R ∧ EnoughInjectives (ModuleCat.{v} R)))
    (h : ∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f)
    {x : Ext.{t} (D.L i) N (n + 1)} (hx : x ≠ 0)
    (he : (Ext.mk₀ (standardHead D i le_rfl)).comp x (zero_add _) = 0) :
    ∃ j, j < i ∧ ∃ y : Ext.{t} (D.L j) N n, y ≠ 0 := by
  have hS := LinearMap.shortExact_shortComplexKer
    ((ModuleCat.epi_iff_surjective (standardHead D i le_rfl)).mp inferInstance)
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS N x he (add_comm 1 n)
  have hy' : y ≠ 0 := by
    intro hzero
    rw [hzero, Ext.comp_zero] at hy
    exact hx hy.symm
  have hs := supportedOn_ker_standardHead D i h
  rcases hd with hfin | ⟨_, _⟩
  · obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
    exact D.exists_simple_ext_ne_zero_of_supportedOn hs hy'
  · exact D.exists_simple_ext_ne_zero_of_supportedOn_of_isSemiprimaryRing hs hy'

namespace HasDivisionStandardEnds

/-- A nonzero extension from a simple can be detected on a standard after
descending a strict chain from the original label. Each descent costs one degree
and uses detection on the kernel of the corresponding standard head. -/
theorem exists_series_of_ext_ne_zero (h : HasDivisionStandardEnds D)
    (hd : ∀ i, IsFiniteLength R (standardQuotient D.P i) ∨
      (IsSemiprimaryRing R ∧ EnoughInjectives (ModuleCat.{v} R)))
    {x : Ext.{t} (D.L i) N n} (hx : x ≠ 0) :
    ∃ (p : LTSeries I) (b : ℕ), p.last = i ∧ p.length + b = n ∧
      ∃ y : Ext.{t} (standardQuotient D.P p.head) N b, y ≠ 0 := by
  induction n generalizing i with
  | zero =>
    refine ⟨RelSeries.singleton _ i, 0, rfl, rfl,
      (Ext.mk₀ (standardHead D i le_rfl)).comp x (zero_add _), ?_⟩
    exact fun he ↦ hx (Ext.precomp_mk₀_injective_of_epi N (standardHead D i le_rfl)
      (he.trans (map_zero _).symm))
  | succ n ih =>
    by_cases he : (Ext.mk₀ (standardHead D i le_rfl)).comp x (zero_add _) = 0
    · have hi := ((hasDivisionStandardEnds_def D).mp h i).2
      obtain ⟨j, hji, y, hy⟩ := exists_lt_ext_ne_zero (hd i) hi hx he
      obtain ⟨p, b, rfl, hab, hz⟩ := ih hy
      refine ⟨p.snoc i hji, b, RelSeries.last_snoc .., ?_, ?_⟩
      · rw [RelSeries.snoc_length]
        omega
      · rwa [RelSeries.head_snoc]
    · exact ⟨RelSeries.singleton _ i, n + 1, rfl, zero_add _, _, he⟩

end HasDivisionStandardEnds

end TauCeti.StratifiedAlgebras
