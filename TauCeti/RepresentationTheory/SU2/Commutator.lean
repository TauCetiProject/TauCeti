/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ConjugacyClasses
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# Commutators in `SU(2)`

This file collects facts about commutators `⁅a, b⁆ = a b a⁻¹ b⁻¹` in `SU(2)` and the central element
`-1 = diag (e^{iπ}, e^{-iπ})` (`TauCeti.SU2.negOne`).

`SU(2)` is not commutative (`TauCeti.SU2.exists_not_commute`). If `⁅a, b⁆ = -1`, then `a` is
conjugate to `-a`, so `a` has trace `0`
(`TauCeti.SU2.trace_eq_zero_of_commutatorElement_eq_negOne`).
Consequently the pairs `(a, b)` with `⁅a, b⁆ ≠ -1` form a preconnected set
(`TauCeti.SU2.isPreconnected_setOf_commutatorElement_ne_negOne`): the conjugacy angle of `a` can be
moved to `0` or `π` through elements of nonzero trace, after which `a = ±1` is central and both
entries can be moved to `1`.

## Main results

* `TauCeti.SU2.exists_not_commute`: `SU(2)` has a noncommuting pair.
* `TauCeti.SU2.trace_eq_zero_of_commutatorElement_eq_negOne`: if `⁅a, b⁆ = -1`, then `a` has
  trace `0`.
* `TauCeti.SU2.isPreconnected_setOf_commutatorElement_ne_negOne`: the pairs `(a, b)` in `SU(2)`
  with `⁅a, b⁆ ≠ -1` form a preconnected set.
-/

public section

open Matrix Set
open scoped commutatorElement

namespace TauCeti

namespace SU2

/-- The central element `-1 = diag (e^{iπ}, e^{-iπ})` of `SU(2)`. -/
noncomputable abbrev negOne : SU2 := torusExp Real.pi

/-- The element `-1` of `SU(2)` is not the identity. -/
theorem negOne_ne_one : negOne ≠ 1 := fun h ↦ by
  have := congrArg (fun u : SU2 ↦ (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [coe_torusExp_pi] at this
  norm_num at this

/-- The element `-1` of `SU(2)` commutes with every element. -/
theorem commute_negOne (u : SU2) : Commute negOne u :=
  Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_torusExp_pi, neg_one_mul, mul_neg_one])

/-- `SU(2)` has a noncommuting pair. -/
theorem exists_not_commute : ∃ a b : SU2, ¬Commute a b := by
  by_contra! h
  exact center_ne_top ((Subgroup.eq_top_iff' _).2 fun a ↦
    Subgroup.mem_center_iff.2 fun b ↦ h b a)

/-- If `⁅a, b⁆ = -1` in `SU(2)`, then `a` has trace `0`. -/
theorem trace_eq_zero_of_commutatorElement_eq_negOne {a b : SU2} (h : ⁅a, b⁆ = negOne) :
    (a : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
  -- `a` is conjugate to `-a`.
  have hab : a = negOne * (b * a * b⁻¹) := by rw [← h, commutatorElement_def]; group
  have htr := congrArg (fun u : SU2 ↦ (u : Matrix (Fin 2) (Fin 2) ℂ).trace) hab
  have hconj : ((b * a * b⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (a : Matrix (Fin 2) (Fin 2) ℂ).trace :=
    (trace_eq_of_isConj (isConj_iff.2 ⟨b, rfl⟩)).symm
  simp only [Submonoid.coe_mul, coe_torusExp_pi, neg_mul, one_mul, trace_neg] at htr hconj
  rw [hconj] at htr
  exact self_eq_neg.1 htr

/-- The pairs `(a, b)` in `SU(2)` with `⁅a, b⁆ ≠ -1` form a preconnected set. -/
theorem isPreconnected_setOf_commutatorElement_ne_negOne :
    IsPreconnected {p : SU2 × SU2 | ⁅p.1, p.2⁆ ≠ negOne} := by
  -- The conjugacy angle of `a` can be moved to `0` or `π` through elements of nonzero trace,
  -- which keeps `⁅a, b⁆ ≠ -1`. Then `a = ±1` is central, so `b` and then `a` can be moved to `1`.
  refine isPreconnected_of_forall (1, 1) fun ⟨a, b⟩ hab ↦ ?_
  obtain ⟨θ, hθ, hconj⟩ := exists_isConj_torusExp_mem_Icc a
  obtain ⟨h, hh⟩ := isConj_iff.1 hconj.symm
  -- An interval from `θ` to an end point of `[0, π]` which meets `π / 2` at most in `θ`.
  obtain ⟨J, e, hJ, hθJ, heJ, he, hJθ⟩ : ∃ (J : Set ℝ) (e : ℝ), IsPreconnected J ∧ θ ∈ J ∧ e ∈ J ∧
      (∀ u, Commute (torusExp e) u) ∧ ∀ s ∈ J, Real.cos s = 0 → s = θ := by
    have hcos {s : ℝ} (hs : s ∈ Icc 0 Real.pi) (h0 : Real.cos s = 0) : s = Real.pi / 2 :=
      Real.injOn_cos hs ⟨by positivity, by linarith [Real.pi_pos]⟩ (by simp [h0])
    rcases le_total θ (Real.pi / 2) with hle | hle
    · refine ⟨Icc 0 θ, 0, isPreconnected_Icc, ⟨hθ.1, le_rfl⟩, ⟨le_rfl, hθ.1⟩, fun u ↦ ?_,
        fun s hs h0 ↦ le_antisymm hs.2 (hcos ⟨hs.1, hs.2.trans hθ.2⟩ h0 ▸ hle)⟩
      rw [torusExp_zero]
      exact Commute.one_left u
    · exact ⟨Icc θ Real.pi, Real.pi, isPreconnected_Icc, ⟨le_rfl, hθ.2⟩, ⟨hθ.2, le_rfl⟩,
        commute_negOne, fun s hs h0 ↦ le_antisymm (hcos ⟨hθ.1.trans hs.1, hs.2⟩ h0 ▸ hle) hs.1⟩
  have hne {u v : SU2} (huv : Commute u v) : ⁅u, v⁆ ≠ negOne := by
    rw [commutatorElement_eq_one_iff_commute.2 huv]
    exact negOne_ne_one.symm
  -- The three pieces of the connected set joining `(a, b)` to `(1, 1)`.
  let S₁ : Set (SU2 × SU2) := (fun s ↦ (h * torusExp s * h⁻¹, b)) '' J
  let S₂ : Set (SU2 × SU2) := range fun v : SU2 ↦ (torusExp e, v)
  let S₃ : Set (SU2 × SU2) := range fun u : SU2 ↦ (u, 1)
  have hS₁ : IsPreconnected S₁ := hJ.image _ (by
    have := continuous_torusExp
    fun_prop)
  have hS₂ : IsPreconnected S₂ := isPreconnected_range (by fun_prop)
  have hS₃ : IsPreconnected S₃ := isPreconnected_range (by fun_prop)
  refine ⟨S₁ ∪ (S₂ ∪ S₃), ?_, .inr (.inr ⟨1, rfl⟩), .inl ⟨θ, hθJ, by simp [hh]⟩,
    hS₁.union (torusExp e, b) ⟨e, heJ, ?_⟩ (.inl ⟨b, rfl⟩)
      (hS₂.union (torusExp e, 1) ⟨1, rfl⟩ ⟨_, rfl⟩ hS₃)⟩
  · rintro _ (⟨s, hs, rfl⟩ | ⟨v, rfl⟩ | ⟨u, rfl⟩)
    · intro hs1
      have h0 := trace_eq_zero_of_commutatorElement_eq_negOne hs1
      rw [← trace_eq_of_isConj (isConj_iff.2 ⟨h, rfl⟩), trace_torusExp] at h0
      have hsθ := hJθ s hs (by exact_mod_cast (mul_eq_zero.1 h0).resolve_left two_ne_zero)
      exact hab (by simpa [hsθ, hh] using hs1)
    · exact hne (he v)
    · exact hne (Commute.one_right u)
  · simp [(he h).symm.eq]

end SU2

end TauCeti
