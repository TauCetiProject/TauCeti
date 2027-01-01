/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
public import TauCeti.RingTheory.GlobalDimension
import TauCeti.Algebra.Module.ProjectiveCover.GlobalDimension
import TauCeti.Algebra.Module.ProjectiveCover.Radical
import TauCeti.Order.Extension.Refine
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Comparison
import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Dimension
import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Hereditary

/-!
# Hereditary rings and quasiheredity for every order

A ring with labelled projective covers is left hereditary if it is quasihereditary
for every linear order on the labels. Putting each label last shows that the
radical of its projective cover omits that label. Hence the ring is semiprimary.
Now a nonzero second extension between simples would violate
`IsQuasihereditary.le_height_add_height_of_ext_ne_zero` in an order putting their
labels first.

Conversely, every adapted partial order makes a left Artinian hereditary ring
quasihereditary. Together these give the left-module version of Flores, Kimura
and Rognerud, Proposition 2.14, over all left Artinian rings. An arbitrary
partial order need not be adapted, but every linear order is.
For the formulation by heredity chains over left perfect rings, see
`TauCeti.globalDimension_le_one_iff_forall_exists_hereditySeries`, and Gao,
Koenig and Psaroudakis, Corollary 3.1.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726v3).
* N. Gao, S. Koenig and C. Psaroudakis,
  [Recollements of abelian categories and ideals in heredity chains—a recursive approach
  to quasi-hereditary algebras](https://arxiv.org/abs/1804.08848v1).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I) [Small.{v} R]

/-- The ring is semiprimary if all standards have division endomorphism rings for
every linear order, without any standard flag hypothesis. -/
theorem isSemiprimaryRing_of_forall_hasDivisionStandardEnds
    (h : ∀ (_ : LinearOrder I), HasDivisionStandardEnds D) : IsSemiprimaryRing R := by
  classical
  apply D.isSemiprimaryRing_of_supportedOn_jacobson
  intro i
  let key (j : I) := if j = i then 1 else 0
  let o := refineLinearOrder key
  have hi : IsTop i := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · exact le_rfl
    · exact (refineLinearOrder_lt_of_lt key (by simp [key, hj])).le
  let e : standardQuotient D.P i ≅ D.P i :=
    Module.traceQuotientIso (fun j : {j // ¬j ≤ i} ↦ D.P j) (D.P i)
      (fun j ↦ (j.property (hi j)).elim)
  have hp := (hasDivisionStandardEnds_iff_isIso_properStandardπ D).mp (h o) i
  have hs := (isIso_properStandardπ_iff_supportedOn_jacobson D i).mp hp
  rw [← map_jacobson_of_standardQuotient D i e.hom]
  apply (D.supportedOn_le_supportedOn_iff {j | j < i} {i}ᶜ).mpr (fun _ hj ↦ ne_of_lt hj)
  exact (D.supportedOn _).prop_of_iso
    (e.toLinearEquiv.submoduleMap (Module.jacobson R (standardQuotient D.P i))).toModuleIso hs

/-- A ring is left hereditary if every linear order on the fixed simple labels
makes it quasihereditary. -/
theorem globalDimension_le_one_of_forall_isQuasihereditary
    (h : ∀ (_ : LinearOrder I), IsQuasihereditary D) : globalDimension.{u} R ≤ 1 := by
  classical
  have := isSemiprimaryRing_of_forall_hasDivisionStandardEnds D
    (fun o ↦ (isQuasihereditary_def D).mp (h o) |>.2)
  let := HasExt.standard (ModuleCat.{v} R)
  rw [globalDimension_eq_globalDimension.{u, v}, ← Nat.cast_one,
    ← ENat.WithBot.lt_add_one_iff, ← Nat.cast_succ]
  by_contra! h₂
  obtain ⟨i, j, x, hx⟩ := (D.le_globalDimension_iff_exists_ext_ne_zero 2).mp h₂
  let key (k : I) := if k = i then 0 else if k = j then 1 else 2
  let o := refineLinearOrder key
  have hi : IsBot i := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · exact le_rfl
    · apply le_of_lt (refineLinearOrder_lt_of_lt key ?_)
      unfold key
      grind
  have hi₀ := Order.height_eq_zero.mpr hi.isMin
  have hj : Order.height j ≤ ((1 : ℕ) : ℕ∞) := by
    apply Order.height_le_coe_iff.mpr
    intro k hk
    have hki : k = i := by
      by_contra hne
      apply hk.not_ge
      apply le_of_lt (refineLinearOrder_lt_of_lt key ?_)
      unfold key
      grind
    simp [hki, hi₀]
  have hn := (h o).le_height_add_height_of_ext_ne_zero hx
  rw [hi₀, zero_add] at hn
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (Nat.cast_le.mp (hn.trans hj))

/-- The hereditary conclusion also follows if every adapted partial order on
the fixed simple labels makes the ring quasihereditary. -/
theorem globalDimension_le_one_of_forall_isAdapted_imp_isQuasihereditary
    (h : ∀ (_ : PartialOrder I), IsAdapted D → IsQuasihereditary D) :
    globalDimension.{u} R ≤ 1 :=
  globalDimension_le_one_of_forall_isQuasihereditary D fun o ↦
    h o.toPartialOrder (isAdapted_of_total D)

section Artinian

variable [IsArtinianRing R]

/-- **Hereditary rings and adapted orders.** A left Artinian ring is left hereditary if and
only if every adapted partial order on the labels of its simple modules makes it
quasihereditary. -/
theorem globalDimension_le_one_iff_forall_isAdapted_imp_isQuasihereditary :
    globalDimension.{v} R ≤ 1 ↔
      ∀ (_ : PartialOrder I), IsAdapted D → IsQuasihereditary D := by
  refine ⟨fun hd _ h ↦ ?_, fun h ↦ ?_⟩
  · have (i : I) : Module.Finite R (D.P i) := (D.cover i).finite
    exact ((isLeftStronglyQuasihereditary_iff D).mp
      (h.isLeftStronglyQuasihereditary hd IsSemiprimaryRing.isNilpotent)).1
  · rw [globalDimension_eq_globalDimension.{v, u}]
    exact globalDimension_le_one_of_forall_isAdapted_imp_isQuasihereditary D h

/-- **Hereditary rings and linear orders.** A left Artinian ring is left hereditary if and only
if every linear order on the labels of its simple modules makes it quasihereditary. -/
theorem globalDimension_le_one_iff_forall_linearOrder :
    globalDimension.{v} R ≤ 1 ↔ ∀ (_ : LinearOrder I), IsQuasihereditary D := by
  refine ⟨fun hd o ↦ (globalDimension_le_one_iff_forall_isAdapted_imp_isQuasihereditary D).mp hd
    o.toPartialOrder (isAdapted_of_total D), fun h ↦ ?_⟩
  rw [globalDimension_eq_globalDimension.{v, u}]
  exact globalDimension_le_one_of_forall_isQuasihereditary D h

end Artinian

end TauCeti.StratifiedAlgebras
