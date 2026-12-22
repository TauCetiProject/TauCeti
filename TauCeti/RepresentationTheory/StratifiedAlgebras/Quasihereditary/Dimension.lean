/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Chains
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# Height bounds for extensions and projective dimensions

For a simple with label `i`, the chain descending from `i` costs at most
`Order.height i` degrees. The ascending chain costs at most the Krull dimension
of the label order. If the target has restricted support, we can instead use
the height of a label in that support. This gives bounds for modules supported
on lower layers even when the longest chains elsewhere are much longer.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras.IsQuasihereditary

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I} {i j : I} {M N : ModuleCat.{v} R}
  [∀ i, IsNoetherian R (standardQuotient D.P i)]
  [∀ i, IsArtinian R (standardQuotient D.P i)]

section Extensions

variable [HasExt.{t} (ModuleCat.{v} R)] {n : ℕ} {s r : Set I}

/-- The degree of any nonzero extension between simples is at most the sum
of the heights of their labels. -/
theorem le_height_add_height_of_ext_ne_zero (h : IsQuasihereditary D)
    {x : Ext.{t} (D.L i) (D.L j) n} (hx : x ≠ 0) :
    (n : ℕ∞) ≤ Order.height i + Order.height j := by
  obtain ⟨p, q, -, rfl, rfl, rfl⟩ := h.exists_chains_of_simple_ext_ne_zero hx
  rw [Nat.cast_add]
  exact add_le_add Order.length_le_height_last Order.length_le_height_last

/-- Ext between simples with no common lower bound vanishes in every degree. -/
theorem ext_eq_zero_of_no_common_lower_bound (h : IsQuasihereditary D)
    (hij : ¬ ∃ k, k ≤ i ∧ k ≤ j) (x : Ext.{t} (D.L i) (D.L j) n) : x = 0 := by
  by_contra hx
  obtain ⟨p, q, he, rfl, rfl, -⟩ := h.exists_chains_of_simple_ext_ne_zero hx
  exact hij ⟨p.head, p.head_le_last, he.trans_le q.head_le_last⟩

/-- A nonzero extension from a finite-length module forces chains of total
length equal to its degree, ending inside the respective supports. -/
theorem exists_chains_of_supportedOn [IsNoetherian R M] [IsArtinian R M]
    (h : IsQuasihereditary D)
    (hM : D.supportedOn s M) (hN : D.supportedOn r N)
    {x : Ext.{t} M N n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last ∈ s ∧ q.last ∈ r ∧ p.length + q.length = n := by
  obtain ⟨i, hi, y, hy⟩ := D.exists_simple_ext_ne_zero_of_supportedOn hM hx
  obtain ⟨p, q, he, rfl, rfl, f, hf⟩ := h.exists_chains_of_ext_ne_zero hy
  have hj := D.mem_of_supportedOn_of_ne_zero hN (standardQuotientπ D.P q.last ≫ f)
    (fun he ↦ hf ((comp_eq_zero_iff_of_epi _).mp he))
  exact ⟨p, q, he, hi, hj, rfl⟩

/-- A height bound on each support bounds the degrees of nonzero extensions
by their sum. Only the source has to have finite length. -/
theorem ext_eq_zero_of_height_lt [IsNoetherian R M] [IsArtinian R M]
    (h : IsQuasihereditary D) (hM : D.supportedOn s M) (hN : D.supportedOn r N)
    {a b : ℕ∞} (hs : ∀ i ∈ s, Order.height i ≤ a) (hr : ∀ j ∈ r, Order.height j ≤ b)
    (hn : a + b < n) (x : Ext.{t} M N n) : x = 0 := by
  by_contra hx
  obtain ⟨p, q, -, hi, hj, rfl⟩ := h.exists_chains_of_supportedOn hM hN hx
  rw [Nat.cast_add] at hn
  exact hn.not_ge (add_le_add (Order.length_le_height_last.trans (hs _ hi))
    (Order.length_le_height_last.trans (hr _ hj)))

end Extensions

/-- The projective dimension of a simple is bounded by the height of its
label plus the maximal number of strict steps in the whole order. -/
theorem projectiveDimension_simple_le (h : IsQuasihereditary D) (i : I) :
    projectiveDimension (D.L i) ≤ (Order.height i : WithBot ℕ∞) + Order.krullDim I := by
  let := HasExt.standard (ModuleCat.{v} R)
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ ?_
  rw [hasProjectiveDimensionLT_iff]
  intro m hm N x
  by_contra hx
  obtain ⟨p, q, -, rfl, rfl, -⟩ := h.exists_chains_of_ext_ne_zero hx
  apply hn.not_ge
  refine (Nat.cast_le.mpr hm).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (by exact_mod_cast Order.length_le_height_last (p := p))
    (Order.LTSeries.length_le_krullDim q)

/-- Uniform height bounds on a support give projective dimension bounds
for all finite-length modules with that support. -/
theorem projectiveDimension_le_of_supportedOn [IsNoetherian R M] [IsArtinian R M]
    (h : IsQuasihereditary D) {s : Set I} (hM : D.supportedOn s M)
    {a : ℕ∞} (hs : ∀ i ∈ s, Order.height i ≤ a) :
    projectiveDimension M ≤ (a : WithBot ℕ∞) + Order.krullDim I := by
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ ?_
  apply D.hasProjectiveDimensionLT_of_supportedOn hM
  intro i hi
  apply projectiveDimension_lt_iff.mp
  exact (h.projectiveDimension_simple_le i).trans_lt
    ((add_le_add_left (WithBot.coe_le_coe.mpr (hs i hi)) _).trans_lt hn)

end TauCeti.StratifiedAlgebras.IsQuasihereditary
