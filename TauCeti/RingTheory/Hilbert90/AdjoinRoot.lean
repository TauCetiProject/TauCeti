/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Hilbert90.TameLevel
public import TauCeti.RingTheory.ProfiniteRing
import TauCeti.RingTheory.AdjoinRoot.Automorphism
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Tameness of the coefficient action on `AdjoinRoot`

Let a group `G` act on a field `L` by ring automorphisms, and let `f : L[X]` be fixed by `σ : G`.
Then `σ` acts on `AdjoinRoot f` through the coefficients. When `σ` has finite order and this
order is the order of the permutation of `L` by which `σ` acts, this action is tame at level `1`
with exponent `orderOf σ` (`TauCeti.TameHilbert90.IsTameAtLevel`), so Hilbert's Theorem 90
applies to it.

## Main results

* `TauCeti.TameHilbert90.isTameAtLevel_adjoinRootMap`: the action of `σ` on the coefficients of
  `AdjoinRoot f` is tame at level `1` with exponent `orderOf σ`.
* `TauCeti.TameHilbert90.isProfiniteRing_adjoinRoot_of_monic`: for a monic polynomial `Q` over a
  profinite ring `O`, `AdjoinRoot Q` is profinite.
* `TauCeti.TameHilbert90.adjoinRootMap_pow_eq_one_and_sum_pow_of_eq_one`: if `τ ^ p = 1`,
  `∑ i < p, (τ ^ i) e = 1`, and `Q.map τ = Q`, then the coefficient endomorphism
  `AdjoinRoot.map τ Q Q (dvd_of_eq hQτ.symm)` has period `p` and maps `AdjoinRoot.of Q e` to trace
  `1`.
-/

public section

open Polynomial

namespace TauCeti.TameHilbert90

variable {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]

/-- Let `σ : G` have finite order and act on a field `L` by a permutation of order `orderOf σ`, and
let `f : L[X]` be fixed by `σ`. Then the action of `σ` on the coefficients of `AdjoinRoot f` is
tame at level `1` with exponent `orderOf σ`. -/
theorem isTameAtLevel_adjoinRootMap {σ : G} (hσfin : IsOfFinOrder σ)
    (hσ : orderOf (MulAction.toPermHom G L σ) = orderOf σ) {f : L[X]}
    (hf : f.map (MulSemiringAction.toRingHom G L σ) = f) :
    IsTameAtLevel (AdjoinRoot.map (MulSemiringAction.toRingHom G L σ) f f (dvd_of_eq hf.symm))
      (orderOf σ) 1 := by
  set σ' : L →+* L := MulSemiringAction.toRingHom G L σ
  set τ := AdjoinRoot.map σ' f f (dvd_of_eq hf.symm)
  -- `AdjoinRoot.of` carries the action of `σ` to `τ`, and `τ` fixes the root.
  have hsemi : Function.Semiconj (AdjoinRoot.of f) σ' τ := fun b ↦
    (AdjoinRoot.map_of σ' f f _ b).symm
  have hσ'pow (k : ℕ) (a : L) : (σ' ^ k) a = (σ ^ k) • a := by
    rw [RingHom.coe_pow]; exact smul_iterate_apply σ k a
  have hof (k : ℕ) (a : L) : (τ ^ k) (AdjoinRoot.of f a) = AdjoinRoot.of f ((σ ^ k) • a) := by
    rw [AdjoinRoot.ringHom_pow_apply_of hsemi, hσ'pow]
  exact
    { map_level := map_one _
      exists_dvd_sum_range_pow_sub_one := ⟨0, one_dvd _⟩
      pow_eq_one := AdjoinRoot.ringHom_pow_eq_one_of_pow_eq_one hsemi (AdjoinRoot.map_root _ _ _ _)
        (RingHom.ext fun a ↦ by
          rw [hσ'pow, pow_orderOf_eq_one, one_smul, RingHom.one_def, RingHom.id_apply])
      pos := hσfin.orderOf_pos
      mem_of_forall_sub_mem i hi P _ hP := by
        have hne : MulAction.toPermHom G L σ ^ i ≠ 1 :=
          pow_ne_one_of_lt_orderOf hi.1.ne' (by rw [hσ]; exact hi.2)
        obtain ⟨a, ha⟩ : ∃ a : L, (σ ^ i) • a ≠ a := by
          by_contra! h
          refine hne (Equiv.ext fun a ↦ ?_)
          rw [← map_pow, MulAction.toPermHom_apply, MulAction.toPerm_apply, h, Equiv.Perm.one_apply]
        have hmem := hP (AdjoinRoot.of f a)
        rw [hof, ← map_sub] at hmem
        have hunit : IsUnit (AdjoinRoot.of f ((σ ^ i) • a - a)) := (sub_ne_zero.mpr ha).isUnit.map _
        exact P.eq_top_of_isUnit_mem hmem hunit ▸ Submodule.mem_top }

/-- For a monic polynomial `Q` over a profinite commutative ring `O`, `AdjoinRoot Q` is
profinite. -/
theorem isProfiniteRing_adjoinRoot_of_monic {O : Type*} [CommRing O] [IsProfiniteRing O]
    {Q : O[X]} (hQ : Q.Monic) : IsProfiniteRing (AdjoinRoot Q) :=
  have := hQ.free_adjoinRoot
  have := hQ.finite_adjoinRoot
  IsProfiniteRing.of_free_of_finite O

/-- If `τ ^ p = 1`, `∑ i < p, (τ ^ i) e = 1`, and `Q.map τ = Q`, then the induced endomorphism
`θ = AdjoinRoot.map τ Q Q (dvd_of_eq hQτ.symm)` on `AdjoinRoot Q` satisfies `θ ^ p = 1` and
`∑ i < p, (θ ^ i) (AdjoinRoot.of Q e) = 1`. -/
theorem adjoinRootMap_pow_eq_one_and_sum_pow_of_eq_one {O : Type*} [CommRing O]
    {τ : O →+* O} {p : ℕ} (hτ : τ ^ p = 1) {e : O}
    (he : ∑ i ∈ Finset.range p, (τ ^ i) e = 1) {Q : O[X]} (hQτ : Q.map τ = Q) :
    AdjoinRoot.map τ Q Q (dvd_of_eq hQτ.symm) ^ p = 1 ∧
      ∑ i ∈ Finset.range p,
        (AdjoinRoot.map τ Q Q (dvd_of_eq hQτ.symm) ^ i) (AdjoinRoot.of Q e) = 1 := by
  have hsemi : Function.Semiconj (AdjoinRoot.of Q) τ
      (AdjoinRoot.map τ Q Q (dvd_of_eq hQτ.symm)) := fun a ↦
    (AdjoinRoot.map_of τ Q Q _ a).symm
  exact ⟨AdjoinRoot.ringHom_pow_eq_one_of_pow_eq_one hsemi (AdjoinRoot.map_root _ _ _ _) hτ,
    by simp only [AdjoinRoot.ringHom_pow_apply_of hsemi, ← map_sum, he, map_one]⟩

end TauCeti.TameHilbert90
