/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Orthogonality
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Basic
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Restriction

/-!
# Positive Ext vanishing for standard and proper costandard flags

Under prestandard stratification, positive Ext vanishing for individual factors
extends to arbitrary finite flags of standards and proper costandards.
Vanishing of maps to proper costandards excludes their labels from a standard flag.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} {M N : ModuleCat.{v} R}
  {s r : Set I}

variable {E : I → ModuleCat.{v} R}
variable [Preorder I] {D : LabelledCovers.{u, v} R I} {ι : ∀ k, D.L k ⟶ E k}
  [∀ k, Injective (E k)]

variable [HasExt.{t} (ModuleCat.{v} R)]

namespace IsPrestandardlyStratified

/-- Standard flags are left orthogonal in every positive degree to flags
by proper costandards. Neither set of labels has to be an order ideal. -/
theorem ext_eq_zero_of_hasFiniteFlag_standardObjects_properCostandardObjects
    (h : IsPrestandardlyStratified D) (hι : ∀ k, IsEssentialMono (ι k))
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (properCostandardObjects ι r) N)
    {n : ℕ} (x : Ext.{t} M N (n + 1)) : x = 0 :=
  ext_eq_zero_of_hasFiniteFlag_standardObjects hM hN
    (fun _ _ _ ↦ h.ext_standardQuotient_properCostandard_eq_zero hι) x

omit [HasExt.{t} (ModuleCat.{v} R)] in
/-- A standard flag can omit the labels in `s` if every map to a proper costandard
at one of those labels vanishes. Only labels in the original flag set `r` need testing. -/
theorem hasFiniteFlag_sdiff_of_hom_properCostandard_eq_zero (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i))
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P r) M)
    (hz : ∀ j ∈ r ∩ s, ∀ f : M ⟶ properCostandard ι j, f = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P (r \ s)) M := by
  let := HasExt.standard (ModuleCat.{v} R)
  refine hM.restrict_of_epi_mem
    (Q := fun X ↦ ∀ j ∈ r ∩ s, ∀ f : X ⟶ properCostandard ι j, f = 0) hz ?_ ?_
  · intro X hX k hkr q hq
    refine ⟨hkr, ?_⟩
    intro hk
    have := (hι k).mono
    have he := hX k ⟨hkr, hk⟩ ((q ≫ standardHead D k le_rfl) ≫ properCostandardSocle ι k)
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero _
      ((comp_eq_zero_iff_of_epi _).mp he))
  intro S hS h₃ h₂ j hj f
  obtain ⟨k, _, ⟨e⟩⟩ := (standardObjects_iff D.P).mp h₃
  have hs := (ExactStructure.abelian_conflation S).mp hS
  obtain ⟨g, hg⟩ := hs.exists_f_comp_eq_of_ext_eq_zero
    (ext_eq_zero_of_iso e (h.ext_standardQuotient_properCostandard_eq_zero hι)) f
  rw [← hg, h₂ j hj g, comp_zero]

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
