/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Topology.Algebra.GroupAction.CharacterAverage

/-!
# Characters which are torsion on the stabilizers of an action

Let a topological group `G` act on a space `X`. A continuous character `χ : G → U(1)` is *torsion on
the stabilizers* of `X` if some power `χⁿ`, `n ≠ 0`, is trivial on the stabilizer of every point.
These are the characters whose line `X × ℂ`, with `G` acting on `ℂ` through `χ`, has a tensor power
which descends to the orbit space `X ⧸ G`, and so the characters with a rational first Chern class
over it (`TauCeti.OrbitCircle.rationalFirstChernClass`).

For a compact group acting on a compact Hausdorff space it is enough that for each point `x` some
nonzero power of `χ`, depending on `x`, is trivial on the stabilizer of `x`. The reason is that the
points on whose stabilizers a given character is trivial form a neighbourhood of each such point, by
averaging against that character. In particular every character is torsion on the stabilizers when
these are finite.

## Main definitions and results

* `TauCeti.IsTorsionOnStabilizers`: a common nonzero power of `χ` is trivial on all stabilizers.
* `TauCeti.IsTorsionOnStabilizers.mul`, `TauCeti.IsTorsionOnStabilizers.pow`,
  `TauCeti.IsTorsionOnStabilizers.inv`: these characters are closed under the group operations.
* `TauCeti.IsTorsionOnStabilizers.of_forall_exists`: on a compact space the power may be chosen for
  each stabilizer separately.
* `TauCeti.IsTorsionOnStabilizers.of_finite_stabilizer`: finite stabilizers.
-/

public section

open MulAction

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [MulAction G X]

variable (X) in
/-- A character `χ` of `G` is **torsion on the stabilizers** of a `G`-space `X` if one power `χⁿ`,
`n ≠ 0`, is trivial on the stabilizer of every point of `X`. -/
def IsTorsionOnStabilizers (χ : G →ₜ* Circle) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ x : X, ∀ s ∈ stabilizer G x, (χ ^ n) s = 1

namespace IsTorsionOnStabilizers

variable {χ ψ : G →ₜ* Circle}

/-- A character with a nonzero power trivial on the stabilizers is torsion on them. -/
theorem of_pow {n : ℕ} (hn : n ≠ 0) (h : ∀ x : X, ∀ s ∈ stabilizer G x, (χ ^ n) s = 1) :
    IsTorsionOnStabilizers X χ :=
  ⟨n, hn, h⟩

/-- If `χ` is torsion on the stabilizers, a nonzero power of `χ` is trivial on them. -/
theorem exists_pow (h : IsTorsionOnStabilizers X χ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : X, ∀ s ∈ stabilizer G x, (χ ^ n) s = 1 :=
  h

/-- A character trivial on the stabilizers is torsion on them. -/
theorem of_forall_eq_one (h : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) :
    IsTorsionOnStabilizers X χ :=
  of_pow one_ne_zero (by simpa only [pow_one] using h)

/-- The characters which are torsion on the stabilizers are closed under products. -/
theorem mul (hχ : IsTorsionOnStabilizers X χ) (hψ : IsTorsionOnStabilizers X ψ) :
    IsTorsionOnStabilizers X (χ * ψ) := by
  obtain ⟨m, hm, hχ⟩ := hχ
  obtain ⟨n, hn, hψ⟩ := hψ
  refine of_pow (mul_ne_zero hm hn) fun x s hs ↦ ?_
  have h₁ := hχ x s hs
  have h₂ := hψ x s hs
  rw [pow_apply] at h₁ h₂ ⊢
  rw [mul_apply, mul_pow, pow_mul, h₁, one_pow, one_mul, mul_comm m, pow_mul,
    h₂, one_pow]

/-- The powers of a character torsion on the stabilizers are torsion on them. -/
theorem pow (hχ : IsTorsionOnStabilizers X χ) (k : ℕ) : IsTorsionOnStabilizers X (χ ^ k) := by
  obtain ⟨n, hn, h⟩ := hχ
  refine of_pow hn fun x s hs ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul, pow_apply, h x s hs, one_pow]

/-- The inverse of a character torsion on the stabilizers is torsion on them. -/
theorem inv (hχ : IsTorsionOnStabilizers X χ) : IsTorsionOnStabilizers X χ⁻¹ := by
  obtain ⟨n, hn, h⟩ := hχ
  refine of_pow hn fun x s hs ↦ ?_
  rw [inv_pow, inv_apply, h x s hs, inv_one]

/-- An equivariant map `Y → X` enlarges stabilizers, so a character which is torsion on the
stabilizers of `X` is torsion on those of `Y`. -/
theorem of_mulActionHom {Y : Type*} [MulAction G Y] (a : Y →[G] X)
    (hχ : IsTorsionOnStabilizers X χ) : IsTorsionOnStabilizers Y χ := by
  obtain ⟨n, hn, h⟩ := hχ
  exact of_pow hn fun y s hs ↦ h (a y) s <| by
    rw [mem_stabilizer_iff, ← map_smul, mem_stabilizer_iff.1 hs]

/-- **Compactness.** On a compact space, a character is torsion on the stabilizers as soon as for
each point `x` some nonzero power of it, depending on `x`, is trivial on the stabilizer of `x`:
that power is trivial on the stabilizers of all points near `x`. -/
theorem of_forall_exists [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ContinuousSMul G X]
    (h : ∀ x : X, ∃ n : ℕ, n ≠ 0 ∧ ∀ s ∈ stabilizer G x, (χ ^ n) s = 1) :
    IsTorsionOnStabilizers X χ := by
  choose n hn hnχ using h
  obtain ⟨t, F, -, hF, hcover⟩ := isCompact_univ.exists_finset_smul_eq_mul_ne_zero
    (χ := fun x ↦ ((χ ^ n x : G →ₜ* Circle) : G →* Circle)) (fun x _ ↦ map_continuous (χ ^ n x))
    fun x _ ↦ hnχ x
  refine of_pow (Finset.prod_ne_zero_iff.2 fun x (_ : x ∈ t) ↦ hn x) fun y s hs ↦ ?_
  obtain ⟨x, hx, hFx⟩ := hcover y (Set.mem_univ y)
  have h : (χ ^ n x) s = 1 := (exists_continuous_smul_eq_mul_ne_zero_iff
    (χ := ((χ ^ n x : G →ₜ* Circle) : G →* Circle)) (map_continuous (χ ^ n x))).1
      ⟨F x, (F x).continuous, hF x hx, hFx⟩ s hs
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hx
  rw [pow_apply] at h ⊢
  rw [hk, pow_mul, h, one_pow]

/-- If a compact group acts on a compact space with finite stabilizers, every character is torsion
on the stabilizers. -/
theorem of_finite_stabilizer [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ContinuousSMul G X]
    (h : ∀ x : X, Finite (stabilizer G x)) (χ : G →ₜ* Circle) : IsTorsionOnStabilizers X χ :=
  of_forall_exists fun x ↦ ⟨Nat.card (stabilizer G x), have := h x; Nat.card_pos.ne', fun s hs ↦ by
    have h : (⟨s, hs⟩ : stabilizer G x) ^ Nat.card (stabilizer G x) = 1 := pow_card_eq_one'
    have h' : s ^ Nat.card (stabilizer G x) = 1 := congrArg Subtype.val h
    rw [pow_apply, ← map_pow, h', map_one]⟩

end IsTorsionOnStabilizers

end TauCeti
