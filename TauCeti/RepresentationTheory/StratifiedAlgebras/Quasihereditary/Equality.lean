/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.GlobalDimension
import Mathlib.Data.Fintype.EquivFin

/-!
# Equality in the global dimension bounds

To reach twice a chain bound, both chains detected by an extension must attain
the bound. Thus the test only involves simples at ends of longest chains with
a common starting point. For the cardinal bound each chain must exhaust the
label set, so the order is total and only the greatest simple label can occur
at either endpoint.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras.IsQuasihereditary

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I} [Small.{v} R] [IsSemiprimaryRing R]

/-- Equality in the order bound is detected by a nonzero extension between
the endpoints of two chains of maximal length with a common first label. -/
theorem globalDimension_eq_iff_exists_chains [HasExt.{t} (ModuleCat.{v} R)]
    (h : IsQuasihereditary D) {d : ℕ} (hd : ∀ p : LTSeries I, p.length ≤ d) :
    globalDimension.{v} R = ((2 * d : ℕ) : WithBot ℕ∞) ↔
      ∃ p q : LTSeries I, p.head = q.head ∧ p.length = d ∧ q.length = d ∧
        ∃ x : Ext.{t} (D.L p.last) (D.L q.last) (2 * d), x ≠ 0 := by
  rw [le_antisymm_iff, and_iff_right (h.globalDimension_le_of_length_le hd),
    D.le_globalDimension_iff_exists_ext_ne_zero.{t}]
  constructor
  · rintro ⟨i, j, x, hx⟩
    obtain ⟨p, q, he, rfl, rfl, hn⟩ :=
      h.exists_chains_of_simple_ext_ne_zero hx
    have := hd p
    have := hd q
    exact ⟨p, q, he, by omega, by omega, x, hx⟩
  · rintro ⟨p, q, -, -, -, x, hx⟩
    exact ⟨p.last, q.last, x, hx⟩

private theorem surjective_of_length_succ_eq_card {α : Type*} [PartialOrder α] [Fintype α]
    (c : LTSeries α) (hc : c.length + 1 = Fintype.card α) : Function.Surjective c :=
  ((Fintype.bijective_iff_injective_and_card c).mpr
    ⟨c.strictMono.injective, by simpa only [Fintype.card_fin] using hc⟩).surjective

private theorem isGreatest_last_of_surjective {α : Type*} [PartialOrder α]
    (c : LTSeries α) (hs : Function.Surjective c) : IsGreatest Set.univ c.last := by
  refine ⟨Set.mem_univ _, ?_⟩
  intro i _
  obtain ⟨k, rfl⟩ := hs i
  exact c.monotone (Fin.le_last k)

private theorem total_of_surjective {α : Type*} [PartialOrder α]
    (c : LTSeries α) (hs : Function.Surjective c) : Std.Total (α := α) (· ≤ ·) := by
  constructor
  intro i j
  obtain ⟨k, rfl⟩ := hs i
  obtain ⟨l, rfl⟩ := hs j
  exact (le_total k l).imp (fun hkl ↦ c.monotone hkl) (fun hlk ↦ c.monotone hlk)

/-- Attaining the cardinal bound forces a total order. In that case the
top degree is detected by a self-extension of the simple at the greatest
label. The converse needs only the indicated nonzero self-extension. -/
theorem globalDimension_eq_two_mul_natCard_sub_two_iff [HasExt.{t} (ModuleCat.{v} R)]
    (h : IsQuasihereditary D) :
    globalDimension.{v} R = ((2 * Nat.card I - 2 : ℕ) : WithBot ℕ∞) ↔
      Std.Total (α := I) (· ≤ ·) ∧ ∃ i, IsGreatest Set.univ i ∧
        ∃ x : Ext.{t} (D.L i) (D.L i) (2 * Nat.card I - 2), x ≠ 0 := by
  have := D.finite
  let := Fintype.ofFinite I
  constructor
  · intro he
    rw [Nat.card_eq_fintype_card,
      show 2 * Fintype.card I - 2 = 2 * (Fintype.card I - 1) by omega] at he ⊢
    obtain ⟨p, q, -, hp, hq, x, hx⟩ :=
      (h.globalDimension_eq_iff_exists_chains.{t} (d := Fintype.card I - 1)
        (fun s ↦ Nat.le_sub_one_of_lt s.length_lt_card)).mp he
    have := p.length_lt_card
    have hs := surjective_of_length_succ_eq_card p (by omega)
    have gp := isGreatest_last_of_surjective p hs
    have gq := isGreatest_last_of_surjective q (surjective_of_length_succ_eq_card q (by omega))
    refine ⟨total_of_surjective p hs, p.last, gp, ?_⟩
    have hne : ∃ y : Ext.{t} (D.L p.last) (D.L q.last) (2 * (Fintype.card I - 1)), y ≠ 0 :=
      ⟨x, hx⟩
    rwa [← gp.unique gq] at hne
  · rintro ⟨-, i, -, x, hx⟩
    exact le_antisymm h.globalDimension_le_two_mul_natCard_sub_two
      ((D.le_globalDimension_iff_exists_ext_ne_zero _).mpr ⟨i, i, x, hx⟩)

end TauCeti.StratifiedAlgebras.IsQuasihereditary
