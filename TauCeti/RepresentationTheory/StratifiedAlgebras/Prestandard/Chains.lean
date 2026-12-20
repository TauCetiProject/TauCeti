/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import Mathlib.Order.Fin.Tuple
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Strict chains detected by extensions of standards

A nonzero extension of degree `n` from a standard to an arbitrary module gives a
strictly increasing chain of `n` steps from the initial label. The standard at the
last label has a nonzero map to the target. For a standard target this bounds the
whole chain above by its label.

At each step dimension shifting gives a nonzero extension from the kernel. A flag
of that kernel detects a strictly higher standard with nonzero extension in the
lower degree. No linear extension of the preorder is necessary.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [HasExt.{t} (ModuleCat.{v} R)]
  {M N : ModuleCat.{v} R} {n : ℕ}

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

variable [Preorder I] {D : LabelledCovers.{u, v} R I} {i j : I}

namespace IsPrestandardlyStratified

/-- Dimension shifting along a standard presentation, followed by detection on
one of its strictly higher factors. -/
theorem exists_gt_ext_ne_zero (h : IsPrestandardlyStratified D)
    {x : Ext.{t} (standardQuotient D.P i) N (n + 1)} (hx : x ≠ 0) :
    ∃ j, i < j ∧ ∃ y : Ext.{t} (standardQuotient D.P j) N n, y ≠ 0 := by
  have hS := (standardKernel D.P i).shortExact_quotientShortComplex
  have hp : Projective (standardKernel D.P i).quotientShortComplex.X₂ :=
    inferInstanceAs (Projective (D.P i))
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS N x
    (Ext.eq_zero_of_projective _) (add_comm 1 n)
  have hK := (isPrestandardlyStratified_iff_kernel_flags D).mp h i
  apply exists_standard_ext_ne_zero hK (x := y)
  intro hzero
  rw [hzero, Ext.comp_zero] at hy
  exact hx hy.symm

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

/-- Every positive extension between standards strictly increases the label. -/
theorem lt_of_positive_ext_ne_zero (h : IsPrestandardlyStratified D)
    {x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) (n + 1)}
    (hx : x ≠ 0) : i < j := by
  obtain ⟨c, hc, h₀, f, hf⟩ := h.exists_strictMono_of_ext_ne_zero hx
  rw [← h₀]
  exact lt_of_lt_of_le (hc Fin.last_pos) (le_of_standardQuotient_hom_ne_zero D.P hf)

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
