/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Extension of local homomorphisms on real vector groups

Let `E` be a real vector space and `B` a subset of `E` that is star-convex at `0` and absorbent,
for instance a convex or balanced neighbourhood of `0` in a topological vector space. A map
`f : E → L` into a monoid is a *local homomorphism on `B`* when `f (x + y) = f x * f y` whenever
`x`, `y` and `x + y` lie in `B`; the values of `f` outside `B` play no role. This file proves that
such a map, into a left cancellative monoid `L`, agrees on `B` with exactly one homomorphism from
the additive group of `E` to `L`.

The extension is `x ↦ f (x / n) ^ n` for any `n ≥ 1` with `x / n ∈ B`. It does not depend on `n`:
on the segment from `0` to a point `n • y` of `B` a local homomorphism takes `k • y` to `f y ^ k`,
so that both `f (x / m) ^ m` and `f (x / n) ^ n` are `f (x / (m n)) ^ (m n)`. It is multiplicative
because `f (x / n)` and `f (y / n)` commute once `x / n`, `y / n` and `(x + y) / n` lie in `B`, the
group `E` being commutative. No commutativity is asked of `L`.

In a real topological vector space, if moreover `B` is a neighbourhood of `0` and `f` is continuous
at `0`, the extension is continuous, being a homomorphism from a topological group to a topological
monoid that is continuous at the identity.

The additive group of a real vector space thus behaves like a simply connected group, on which a
homomorphism defined near the identity extends to the whole group. This is how a topological group
that is locally isomorphic to a vector group, such as an extension of `ℝᵖ × 𝕋^q` by a discrete
group, receives from a vector group a homomorphism that is a local isomorphism.

## Main results

* `StarConvex.existsUnique_monoidHom_extension`: a local homomorphism on a star-convex absorbent
  subset `B` of a real vector space `E` agrees on `B` with exactly one homomorphism
  `Multiplicative E →* L`.
* `StarConvex.existsUnique_continuousMonoidHom_extension`: if `B` is a neighbourhood of `0` in a
  real topological vector space and the local homomorphism is continuous at `0`, it agrees on `B`
  with exactly one continuous homomorphism `Multiplicative E →ₜ* L`.

## References

* C. Chevalley, *Theory of Lie groups I*, Princeton University Press (1946), Chapter II, § VII
  (the principle of monodromy: a local homomorphism of a simply connected group extends to a
  homomorphism).
-/

public section

open Filter Multiplicative Topology

namespace StarConvex

variable {E L : Type*} [AddCommGroup E] [Module ℝ E] [Monoid L] [IsLeftCancelMul L]
  {B : Set E} {f : E → L}

/-- A local homomorphism on a set star-convex at `0` takes `n • y` to `f y ^ n` as soon as `n • y`
lies in the set. -/
private theorem map_natCast_smul (hB : StarConvex ℝ 0 B)
    (hf : ∀ x ∈ B, ∀ y ∈ B, x + y ∈ B → f (x + y) = f x * f y) {y : E} {n : ℕ}
    (hn : (n : ℝ) • y ∈ B) : f ((n : ℝ) • y) = f y ^ n := by
  -- The multiples `k • y` with `k ≤ n` lie on the segment from `0` to `n • y`.
  have hmem (k : ℕ) (hk : k ≤ n) : (k : ℝ) • y ∈ B := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa [Nat.le_zero.mp hk] using hn
    · have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have h := hB.smul_mem hn (t := k / n) (by positivity)
        (div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg n))
      rwa [smul_smul, div_mul_cancel₀ _ hn0'] at h
  have hpow (k : ℕ) (hk : k ≤ n) : f ((k : ℝ) • y) = f y ^ k := by
    induction k with
    | zero =>
      have h0 : (0 : E) ∈ B := by simpa using hmem 0 hk
      simpa [left_eq_mul] using hf 0 h0 0 h0 (by simpa using h0)
    | succ k ih =>
      have hk' : (k : ℝ) • y ∈ B := hmem k (Nat.le_of_succ_le hk)
      have hy : y ∈ B := by simpa using hmem 1 (Nat.one_le_iff_ne_zero.mpr (by omega))
      have hsucc : (k : ℝ) • y + y ∈ B := by simpa [add_smul] using hmem (k + 1) hk
      rw [Nat.cast_succ, add_smul, one_smul, hf _ hk' _ hy hsucc, ih (Nat.le_of_succ_le hk),
        pow_succ]
  exact hpow n le_rfl

/-- The value `f (x / n) ^ n` of the extension of a local homomorphism does not depend on the
positive integer `n` with `x / n` in the set. -/
private theorem pow_map_inv_smul_eq (hB : StarConvex ℝ 0 B)
    (hf : ∀ x ∈ B, ∀ y ∈ B, x + y ∈ B → f (x + y) = f x * f y) {x : E} {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hxm : (m : ℝ)⁻¹ • x ∈ B) (hxn : (n : ℝ)⁻¹ • x ∈ B) :
    f ((m : ℝ)⁻¹ • x) ^ m = f ((n : ℝ)⁻¹ • x) ^ n := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  -- Both sides are `f y ^ (m * n)` for `y = x / (m * n)`.
  have h₁ : (m : ℝ)⁻¹ • x = (n : ℝ) • ((m : ℝ) * n)⁻¹ • x := by
    rw [smul_smul]; congr 1; field_simp
  have h₂ : (n : ℝ)⁻¹ • x = (m : ℝ) • ((m : ℝ) * n)⁻¹ • x := by
    rw [smul_smul]; congr 1; field_simp
  rw [h₁, h₂, map_natCast_smul hB hf (h₁ ▸ hxm), map_natCast_smul hB hf (h₂ ▸ hxn),
    pow_right_comm]

/-- **Extension of local homomorphisms.** Let `B` be a subset of a real vector space `E` that is
star-convex at `0` and absorbent, and let `f : E → L` be a map into a left cancellative monoid,
for instance a group, with `f (x + y) = f x * f y` whenever `x`, `y` and `x + y` lie in `B`. Then
exactly one homomorphism from the additive group of `E` to `L` agrees with `f` on `B`. -/
theorem existsUnique_monoidHom_extension (hB : StarConvex ℝ 0 B) (habs : Absorbent ℝ B)
    (hf : ∀ x ∈ B, ∀ y ∈ B, x + y ∈ B → f (x + y) = f x * f y) :
    ∃! φ : Multiplicative E →* L, ∀ x ∈ B, φ (ofAdd x) = f x := by
  -- Every vector is eventually divided into `B` by the positive integers.
  have hev (x : E) : ∀ᶠ n : ℕ in atTop, n ≠ 0 ∧ (n : ℝ)⁻¹ • x ∈ B :=
    (eventually_ne_atTop 0).and <|
      ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
        (nhdsGT_le_nhdsNE 0)).eventually (habs.eventually_nhdsNE_zero x)
  choose N hN0 hNB using fun x ↦ (hev x).exists
  -- The candidate extension, computed with any admissible denominator.
  have hval (x : E) {n : ℕ} (hn : n ≠ 0) (hx : (n : ℝ)⁻¹ • x ∈ B) :
      f ((N x : ℝ)⁻¹ • x) ^ N x = f ((n : ℝ)⁻¹ • x) ^ n :=
    pow_map_inv_smul_eq hB hf (hN0 x) hn (hNB x) hx
  have hfB (x : E) (hx : x ∈ B) : f ((N x : ℝ)⁻¹ • x) ^ N x = f x := by
    simpa using hval x one_ne_zero (by simpa using hx)
  have h0 : (0 : E) ∈ B := by simpa using hNB 0
  have hf0 : f 0 = 1 := by simpa [left_eq_mul] using hf 0 h0 0 h0 (by simpa using h0)
  refine ⟨⟨⟨fun x ↦ f ((N x.toAdd : ℝ)⁻¹ • x.toAdd) ^ N x.toAdd, ?_⟩, fun x y ↦ ?_⟩, hfB,
    fun ψ hψ ↦ ?_⟩
  · simp [hf0]
  · -- A common denominator `n` for `x`, `y` and `x + y`; the two factors commute.
    obtain ⟨n, ⟨hn, hx⟩, ⟨-, hy⟩, -, hxy⟩ :=
      ((hev x.toAdd).and ((hev y.toAdd).and (hev (x.toAdd + y.toAdd)))).exists
    rw [smul_add] at hxy
    have hcomm : Commute (f ((n : ℝ)⁻¹ • x.toAdd)) (f ((n : ℝ)⁻¹ • y.toAdd)) := by
      rw [commute_iff_eq, ← hf _ hx _ hy hxy, ← hf _ hy _ hx (by rwa [add_comm]), add_comm]
    simp only [toAdd_mul]
    rw [hval _ hn (by rwa [smul_add]), hval _ hn hx, hval _ hn hy, smul_add, hf _ hx _ hy hxy,
      hcomm.mul_pow]
  · -- A homomorphism agreeing with `f` on `B` is determined by its values on `B`.
    refine MonoidHom.ext fun x ↦ ?_
    have hx : x = ofAdd ((N x.toAdd : ℝ)⁻¹ • x.toAdd) ^ N x.toAdd := by
      rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (hN0 _)),
        ofAdd_toAdd]
    conv_lhs => rw [hx]
    simp [hψ _ (hNB _)]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [TopologicalSpace L] [ContinuousMul L]

/-- **Extension of continuous local homomorphisms.** Let `B` be a neighbourhood of `0` in a real
topological vector space `E` that is star-convex at `0`, for instance a convex or balanced one, and
let `f : E → L` be a map into a left cancellative topological monoid, for instance a topological
group, that is continuous at `0` and satisfies `f (x + y) = f x * f y` whenever `x`, `y` and
`x + y` lie in `B`. Then exactly one continuous homomorphism from the additive group of `E` to `L`
agrees with `f` on `B`. -/
theorem existsUnique_continuousMonoidHom_extension (hB : StarConvex ℝ 0 B) (hB0 : B ∈ 𝓝 0)
    (hf : ∀ x ∈ B, ∀ y ∈ B, x + y ∈ B → f (x + y) = f x * f y) (hf0 : ContinuousAt f 0) :
    ∃! φ : Multiplicative E →ₜ* L, ∀ x ∈ B, φ (ofAdd x) = f x := by
  obtain ⟨φ, hφ, hφ'⟩ := hB.existsUnique_monoidHom_extension (absorbent_nhds_zero hB0) hf
  -- The extension is continuous at the identity, where it agrees with `f` near `0`.
  have hcont : ContinuousAt φ 1 := by
    rw [← ofAdd_zero, ← Homeomorph.ofAdd_apply, ← Homeomorph.ofAdd.comp_continuousAt_iff']
    exact hf0.congr (mem_of_superset hB0 fun x hx ↦ (hφ x hx).symm)
  exact ⟨⟨φ, continuous_of_continuousAt_one φ hcont⟩, hφ, fun ψ hψ ↦
    ContinuousMonoidHom.toMonoidHom_injective (hφ' ψ.toMonoidHom hψ)⟩

end StarConvex
