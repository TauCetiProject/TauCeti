/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import Mathlib.Order.Fin.Tuple

/-!
# Strict chains detected by extensions of standards

A nonzero extension of degree `n` from a standard to an arbitrary module gives a
strictly increasing chain of `n` steps from the initial label. The standard at the
last label has a nonzero map to the target. For a standard target this bounds the
whole chain above by its label.

At each step dimension shifting gives a nonzero extension from the kernel. A flag
of that kernel detects a strictly higher standard with nonzero extension in the
lower degree. No linear extension of the preorder is necessary.

For an upper set of labels, this step stays inside the set. Thus vanishing
of first extensions from the corresponding standards detects the positive
right perpendicular of their finite flags.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [HasExt.{t} (ModuleCat.{v} R)]
  {N : ModuleCat.{v} R} {n : ℕ}

variable [Preorder I] {D : LabelledCovers.{u, v} R I} {i j : I}

namespace IsPrestandardlyStratified

/-- A nonzero degree-`n + 1` extension from the standard at `i` yields a nonzero
degree-`n` extension from a strictly higher standard to the same target. -/
theorem exists_gt_ext_ne_zero (h : IsPrestandardlyStratified D)
    {x : Ext.{t} (standardQuotient D.P i) N (n + 1)} (hx : x ≠ 0) :
    ∃ j, i < j ∧ ∃ y : Ext.{t} (standardQuotient D.P j) N n, y ≠ 0 := by
  have hS := (standardKernel D.P i).shortExact_quotientShortComplex
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS N x
    (Ext.eq_zero_of_projective _) (add_comm 1 n)
  have hK := (isPrestandardlyStratified_def D).mp h i
  apply exists_standardQuotient_ext_ne_zero hK (x := y)
  intro hzero
  rw [hzero, Ext.comp_zero] at hy
  exact hx hy.symm

variable {s : Set I}

/-- If first extensions from all standards in an upper set into `N` vanish, then
extensions from each of these standards into `N` vanish in every positive degree. -/
theorem ext_eq_zero_of_isUpperSet (h : IsPrestandardlyStratified D)
    (hs : IsUpperSet s)
    (hN : ∀ k ∈ s, ∀ x : Ext.{t} (standardQuotient D.P k) N 1, x = 0)
    (hi : i ∈ s) (x : Ext.{t} (standardQuotient D.P i) N (n + 1)) :
    x = 0 := by
  induction n generalizing i with
  | zero => exact hN i hi x
  | succ n ih =>
    by_contra hx
    obtain ⟨k, hik, y, hy⟩ := h.exists_gt_ext_ne_zero hx
    exact hy (ih (hs hik.le hi) y)

/-- The positive right perpendicular of the standard flags on an upper set
is determined by degree one on the generators. -/
theorem positiveExtRightOrthogonal_hasFiniteFlag_standardObjects_iff
    (h : IsPrestandardlyStratified D)
    (hs : IsUpperSet s) :
    ((ExactStructure.abelian _).hasFiniteFlag
      (standardObjects D.P s)).positiveExtRightOrthogonal.{t} N ↔
      ∀ k ∈ s, ∀ x : Ext.{t} (standardQuotient D.P k) N 1, x = 0 := by
  constructor
  · intro hN k hk x
    exact ObjectProperty.extRightOrthogonal_iff.mp
      (ObjectProperty.positiveExtRightOrthogonal_iff.mp hN 0)
      ((ExactStructure.abelian _).le_hasFiniteFlag _ _
        (standardObjects_standardQuotient D.P hk)) x
  · intro hN
    refine ObjectProperty.positiveExtRightOrthogonal_iff.mpr fun n ↦
      ObjectProperty.extRightOrthogonal_iff.mpr ?_
    intro M hM x
    by_contra hx
    obtain ⟨k, hk, y, hy⟩ := exists_standardQuotient_ext_ne_zero hM hx
    exact hy (h.ext_eq_zero_of_isUpperSet hs hN hk y)

/-- A nonzero degree-`n` extension from a standard supplies a chain of `n` strict
steps ending at a standard that maps nontrivially to the target. -/
theorem exists_strictMono_of_ext_ne_zero (h : IsPrestandardlyStratified D)
    {x : Ext.{t} (standardQuotient D.P i) N n} (hx : x ≠ 0) :
    ∃ c : Fin (n + 1) → I, StrictMono c ∧ c 0 = i ∧
      ∃ f : standardQuotient D.P (c (Fin.last n)) ⟶ N, f ≠ 0 := by
  induction n generalizing i with
  | zero =>
    exact ⟨fun _ ↦ i, (by intro a b hab; omega), rfl, Ext.addEquiv₀ x,
      fun he ↦ hx (Ext.addEquiv₀.map_eq_zero_iff.mp he)⟩
  | succ n ih =>
    obtain ⟨j, hij, y, hy⟩ := h.exists_gt_ext_ne_zero hx
    obtain ⟨c, hc, h₀, hf⟩ := ih hy
    refine ⟨Fin.cons i c, Fin.strictMono_cons.mpr ⟨?_, hc⟩, Fin.cons_zero .., ?_⟩
    · intro k
      exact lt_of_lt_of_le hij (h₀ ▸ hc.monotone (Fin.zero_le k))
    · rwa [← Fin.succ_last, Fin.cons_succ]

/-- A nonzero extension of positive degree between standards strictly increases the label. -/
theorem lt_of_positive_ext_ne_zero (h : IsPrestandardlyStratified D)
    {x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) (n + 1)}
    (hx : x ≠ 0) : i < j := by
  obtain ⟨c, hc, h₀, f, hf⟩ := h.exists_strictMono_of_ext_ne_zero hx
  rw [← h₀]
  exact lt_of_lt_of_le (hc Fin.last_pos) (le_of_standardQuotient_hom_ne_zero D.P hf)

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
