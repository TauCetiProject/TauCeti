/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.FilteredOrthogonality

/-!
# Positive Ext vanishing for a quasihereditary order

For a quasihereditary order, proper costandards agree with ordinary costandards.
Thus positive Ext vanishes from standard flags to ordinary costandard flags.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} {E : I → ModuleCat.{v} R}

variable [PartialOrder I] {D : LabelledCovers.{u, v} R I}
  {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)] {i j : I}

namespace IsQuasihereditary

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- Standards and costandards for a quasihereditary order are orthogonal
in every positive degree. -/
theorem ext_standardQuotient_costandard_eq_zero (h : IsQuasihereditary D)
    (hι : ∀ k, IsEssentialMono (ι k)) {n : ℕ}
    (x : Ext.{t} (standardQuotient D.P i) (costandard E j) (n + 1)) : x = 0 := by
  obtain ⟨hs, hd⟩ := (isQuasihereditary_def D).mp h
  let e := (hd.properCostandardIsoCostandard hι j).symm
  exact (extAddEquivOfIso (Iso.refl _) e _).map_eq_zero_iff.mp
    (hs.ext_standardQuotient_properCostandard_eq_zero hι _)

/-- Positive Ext vanishing between standard and costandard flags for
a quasihereditary order, with arbitrary restrictions on the labels. -/
theorem ext_eq_zero_of_hasFiniteFlag_standardObjects_costandardObjects (h : IsQuasihereditary D)
    (hι : ∀ k, IsEssentialMono (ι k)) {M N : ModuleCat.{v} R} {s r : Set I}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (costandardObjects E r) N)
    {n : ℕ} (x : Ext.{t} M N (n + 1)) : x = 0 := by
  obtain ⟨hs, hd⟩ := (isQuasihereditary_def D).mp h
  rw [← hd.properCostandardObjects_eq_costandardObjects hι] at hN
  exact hs.ext_eq_zero_of_hasFiniteFlag_standardObjects_properCostandardObjects
    hι hM hN x

end IsQuasihereditary

end TauCeti.StratifiedAlgebras
