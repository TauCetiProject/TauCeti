/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# When concatenation of paths on the unit interval is strictly associative or unital

Concatenation of paths on the unit interval, `Path.trans`, runs through each factor at double
speed. It is associative and unital only up to homotopy (`Path.Homotopic.trans_assoc`,
`Path.Homotopic.trans_refl`), not on the nose: the two bracketings of `γ · ℓ · δ` traverse the three
factors on different subintervals, and `γ · refl` runs through `γ` on `[0, 1/2]` only.

This file shows that the strict laws fail as soon as there is room for a nonconstant loop. For a
path `γ` ending at `y`:

* `γ · refl = γ` exactly when `γ` is constant at `y` away from time `0`
  (`Path.trans_refl_eq_self_iff`). The value at time `0` is the source of `γ`, and it need not be
  `y` in a space that is not `T₁`.
* `(γ · ℓ) · refl = γ · ℓ` for every loop `ℓ` at `y` exactly when `y` is the only point of its path
  component (`Path.forall_trans_trans_refl_eq_iff`).
* `(γ · ℓ) · δ = γ · (ℓ · δ)` for all loops `ℓ`, `δ` at `y` exactly when `y` is the only point of
  its path component (`Path.forall_trans_trans_eq_iff`).

If `z ≠ y` lies in the path component of `y`, a path `P` from `y` to `z` gives the loop `P · P⁻¹`,
which passes through `z` at time `1/2`. At time `5/8` the bracketing `(γ · (P · P⁻¹)) · refl` is
at `y`, while `γ · ((P · P⁻¹) · refl)` is at `z`; at time `3/4` the path `γ · (P · P⁻¹)` is at `z`,
so it is not constant at `y` away from `0`. Conversely, if `y` is alone in its path component,
every path ending at `y` is constant at `y` (`Path.apply_eq_of_pathComponent_eq_singleton`), and all
bracketings agree.

This is why loops on the unit interval act on a space of paths ending at `y` by concatenation only
up to homotopy, whereas concatenation of Moore paths, which adds durations, is strictly associative
and unital.

## Main results

* `Path.apply_eq_of_pathComponent_eq_singleton`: a path ending at a point alone in its path
  component is constant.
* `Path.trans_refl_eq_self_iff`: `γ · refl = γ` exactly when `γ` is constant away from `0`.
* `Path.forall_trans_trans_refl_eq_iff`, `Path.forall_trans_trans_eq_iff`: concatenation of the
  loops at `y` onto a path ending at `y` is unital, or associative, exactly when `y` is alone in
  its path component.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III.2 (the
  loop space is an H-space, associative and unital up to homotopy).
-/

public section

open Set unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-- **A path ending at a point alone in its path component is constant.** -/
theorem apply_eq_of_pathComponent_eq_singleton (hy : pathComponent y = {y}) (γ : Path x y)
    (t : I) : γ t = y := by
  have h : γ 1 ∈ pathComponent (γ t) :=
    γ.continuous.mapsTo_pathComponent t (PathConnectedSpace.joined t 1)
  rw [γ.target] at h
  simpa [hy] using mem_pathComponent_of_mem h

/-- A point of the path component of `y` is the value at time `1/2` of a loop at `y`: go to it
and come back. -/
private theorem exists_apply_half_eq (hz : z ∈ pathComponent y) :
    ∃ ℓ : Path y y, ℓ ⟨1 / 2, by norm_num, by norm_num⟩ = z := by
  obtain ⟨P⟩ := hz
  refine ⟨P.trans P.symm, ?_⟩
  rw [trans_apply, dite_eq_left (by norm_num)]
  convert P.target using 2
  ext
  norm_num

/-- At time `3/4`, the concatenation `γ · ℓ` is at the midpoint of `ℓ`. -/
private theorem trans_apply_threeQuarters (γ : Path x y) (ℓ : Path y z) :
    γ.trans ℓ ⟨3 / 4, by norm_num, by norm_num⟩ = ℓ ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [trans_apply, dite_eq_right (by norm_num)]
  congr 1
  ext
  norm_num

/-- At time `5/8`, the bracketing `(γ · ℓ) · δ` is at time `1/4` of `δ`. -/
private theorem trans_trans_apply_fiveEighths (γ : Path x y) (ℓ δ : Path y y) :
    (γ.trans ℓ).trans δ ⟨5 / 8, by norm_num, by norm_num⟩ =
      δ ⟨1 / 4, by norm_num, by norm_num⟩ := by
  rw [trans_apply, dite_eq_right (by norm_num)]
  congr 1
  ext
  norm_num

/-- At time `5/8`, the bracketing `γ · (ℓ · δ)` is at the midpoint of `ℓ`. -/
private theorem trans_trans_apply_fiveEighths' (γ : Path x y) (ℓ δ : Path y y) :
    γ.trans (ℓ.trans δ) ⟨5 / 8, by norm_num, by norm_num⟩ =
      ℓ ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [trans_apply, dite_eq_right (by norm_num), trans_apply, dite_eq_left (by norm_num)]
  congr 1
  ext
  norm_num

/-- **Concatenating the constant path returns the path only for a path constant away from `0`.**
On `[0, 1/2]` the concatenation `γ · refl` runs through `γ` at double speed, and on `[1/2, 1]` it
stays at `y`. The value at `0` is unconstrained: it is the source of `γ`, which is not `y` for the
path in the Sierpiński space that jumps from the closed point to the open one at time `0`. -/
theorem trans_refl_eq_self_iff (γ : Path x y) :
    γ.trans (Path.refl y) = γ ↔ ∀ t : I, 0 < t → γ t = y := by
  constructor
  · intro h
    -- On `[0, 1/2]`, `γ` agrees with itself at double the time, and on `(1/2, 1]` it is `y`.
    have hhalf : ∀ t : I, 1 / 2 < (t : ℝ) → γ t = y := fun t ht ↦ by
      rw [← h, trans_apply, dite_eq_right (not_le.2 ht), refl_apply]
    have hdouble : ∀ (t : I) (ht : (t : ℝ) ≤ 1 / 2),
        γ t = γ ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩ := fun t ht ↦ by
      conv_lhs => rw [← h, trans_apply, dite_eq_left ht]
    -- So `γ` is `y` on `((1/2)^(n + 1), 1]`, by induction on `n`.
    have hpow : ∀ n : ℕ, ∀ t : I, (1 / 2 : ℝ) ^ (n + 1) < t → γ t = y := by
      intro n
      induction n with
      | zero => simpa using hhalf
      | succ n ih =>
        intro t ht
        by_cases h2 : (t : ℝ) ≤ 1 / 2
        · rw [hdouble t h2]
          refine ih _ ?_
          rw [pow_succ] at ht
          dsimp only
          linarith
        · exact hhalf t (not_le.1 h2)
    intro t ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (coe_pos.2 ht) (by norm_num : (1 / 2 : ℝ) < 1)
    exact hpow n t ((pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ).trans_lt hn)
  · intro h
    ext t
    rw [trans_apply]
    split_ifs with h2
    · rcases eq_or_lt_of_le t.property.1 with h0 | h0
      · congr 1
        ext
        simp [← h0]
      · exact (h _ (coe_pos.1 (by dsimp only; linarith))).trans (h t (coe_pos.1 h0)).symm
    · exact (h t (coe_pos.1 (by linarith))).symm

/-- **Concatenating the constant path onto `γ · ℓ` returns it for every loop `ℓ` exactly when `y`
is alone in its path component.** For a point `z ≠ y` joined to `y`, the loop `ℓ` from `y` to `z`
and back makes `γ · ℓ` pass through `z` at time `3/4`. -/
theorem forall_trans_trans_refl_eq_iff (γ : Path x y) :
    (∀ ℓ : Path y y, (γ.trans ℓ).trans (Path.refl y) = γ.trans ℓ) ↔ pathComponent y = {y} := by
  refine ⟨fun h ↦ eq_singleton_iff_unique_mem.2 ⟨mem_pathComponent_self y, fun z hz ↦ ?_⟩,
    fun hy ℓ ↦ (trans_refl_eq_self_iff _).2 fun t _ ↦ apply_eq_of_pathComponent_eq_singleton hy _ t⟩
  obtain ⟨ℓ, hℓ⟩ := exists_apply_half_eq hz
  rw [← hℓ, ← trans_apply_threeQuarters γ ℓ]
  exact (trans_refl_eq_self_iff _).1 (h ℓ) _ (coe_pos.1 (by norm_num))

/-- **Concatenation of the loops at `y` onto a path ending at `y` is associative exactly when `y`
is alone in its path component.** For a point `z ≠ y` joined to `y`, take `ℓ` the loop from `y` to
`z` and back and `δ` the constant loop: at time `5/8`, `(γ · ℓ) · δ` is at `y` and `γ · (ℓ · δ)` is
at `z`. -/
theorem forall_trans_trans_eq_iff (γ : Path x y) :
    (∀ ℓ δ : Path y y, (γ.trans ℓ).trans δ = γ.trans (ℓ.trans δ)) ↔ pathComponent y = {y} := by
  refine ⟨fun h ↦ eq_singleton_iff_unique_mem.2 ⟨mem_pathComponent_self y, fun z hz ↦ ?_⟩,
    fun hy ℓ δ ↦ ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := exists_apply_half_eq hz
    have h58 := congrArg (· ⟨5 / 8, by norm_num, by norm_num⟩) (h ℓ (Path.refl y))
    simp only [trans_trans_apply_fiveEighths, trans_trans_apply_fiveEighths', refl_apply] at h58
    rw [← hℓ, ← h58]
  · ext t
    rw [apply_eq_of_pathComponent_eq_singleton hy _ t,
      apply_eq_of_pathComponent_eq_singleton hy _ t]

end Path
