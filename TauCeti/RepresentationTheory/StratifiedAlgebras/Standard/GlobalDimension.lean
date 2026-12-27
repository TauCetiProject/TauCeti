/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import TauCeti.Algebra.Module.ProjectiveCover.GlobalDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.End
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Comparison
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Chains

/-!
# Global dimension from projective dimensions of standards

A nonzero extension from a simple descends to an extension from a standard
by `exists_series_of_ext_ne_zero`. Each strict step costs one degree. Thus a
bound on the projective dimensions of the standards below a label, including
the label itself, gives a bound for the simple after adding the label's height.
Division endomorphism rings suffice for descent, without any flag hypothesis.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I} [IsSemiprimaryRing R] [EnoughInjectives (ModuleCat.{v} R)]

namespace HasDivisionStandardEnds

variable {d : ℕ}

/-- If standards at labels `j ≤ i` have projective dimension at most `d`, the simple at `i`
has projective dimension at most the height of `i` plus `d`. -/
theorem projectiveDimension_simple_le (h : HasDivisionStandardEnds D) (i : I)
    (hd : ∀ j ≤ i, HasProjectiveDimensionLE (standardQuotient D.P j) d) :
    projectiveDimension (D.L i) ≤ (Order.height i : WithBot ℕ∞) + d := by
  let := HasExt.standard (ModuleCat.{v} R)
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ ?_
  rw [hasProjectiveDimensionLT_iff]
  intro m hm N x
  by_contra hx
  obtain ⟨p, b, rfl, rfl, y, hy⟩ := exists_series_of_ext_ne_zero (D := D)
    (fun j _ _ hz ↦ D.exists_simple_ext_ne_zero_of_supportedOn_of_isSemiprimaryRing
      (supportedOn_ker_standardHead D j ((hasDivisionStandardEnds_def D).mp h j).2) hz) hx
  have := hd p.head p.head_le_last
  have hb : b ≤ d := le_of_not_gt fun hlt ↦
    hy (y.eq_zero_of_hasProjectiveDimensionLT (d + 1) hlt)
  apply hn.not_ge
  refine (Nat.cast_le.mpr hm).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (by exact_mod_cast Order.length_le_height_last (p := p)) (Nat.cast_le.mpr hb)

/-- A module supported on `s` has projective dimension at most `a + d` if heights on `s`
are at most `a` and standards in its downward closure have projective dimension at most `d`. -/
theorem projectiveDimension_le_of_supportedOn (h : HasDivisionStandardEnds D)
    {M : ModuleCat.{v} R} {s : Set I} (hM : D.supportedOn s M)
    {a : ℕ∞} (hs : ∀ i ∈ s, Order.height i ≤ a)
    (hd : ∀ i ∈ s, ∀ j ≤ i, HasProjectiveDimensionLE (standardQuotient D.P j) d) :
    projectiveDimension M ≤ (a : WithBot ℕ∞) + d := by
  apply D.projectiveDimension_le_of_supportedOn hM
  intro i hi
  exact (h.projectiveDimension_simple_le i (hd i hi)).trans
    (add_le_add_left (WithBot.coe_le_coe.mpr (hs i hi)) _)

/-- A uniform bound for standards gives a global bound after adding the maximal
number of strict steps in the order. -/
theorem globalDimension_le_krullDim_add (h : HasDivisionStandardEnds D)
    (hd : ∀ i, HasProjectiveDimensionLE (standardQuotient D.P i) d) :
    globalDimension.{v} R ≤ Order.krullDim I + d := by
  rw [D.globalDimension_eq_iSup_simple]
  exact iSup_le fun i ↦ (h.projectiveDimension_simple_le i (fun j _ ↦ hd j)).trans
    (add_le_add (Order.height_le_krullDim i) le_rfl)

end HasDivisionStandardEnds

end TauCeti.StratifiedAlgebras
