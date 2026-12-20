/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.WordInterpolation
import TauCeti.Topology.Algebra.Group.Word.Length

/-!
# Displacements of nearby orbits on word balls

Suppose the cosets of `u * g` have representatives in a set
with bounded coordinate image for words of length at most `4 * R`.
The estimate `exists_inner_oscillation`
bounds the variation of their coordinates on translates of a smaller word ball.
The bound holds for every correction on the right by the acting subgroup.

The theorem `forall_apply_mul_eq_of_tendsto_displacements` applies this estimate
to convergent displacements.
It gives a normalizing element when only the normalizer represents fixed cosets.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace TauCeti.Shearing

variable {G J : Type*} [Group G] {U : Subgroup G} {B : Set U} {W : Set G}
  {q : G → J → ℝ} {c d : ℕ}

/-- Displacements between two orbits when the left parameter lies in `A`. -/
def displacements (A : Set U) (g : G) : Set G :=
  {b | ∃ u ∈ A, ∃ v : U, b = u.val * g * v.val⁻¹}

@[simp] theorem mem_displacements {A : Set U} {g b : G} :
    b ∈ displacements A g ↔ ∃ u ∈ A, ∃ v : U, b = u.val * g * v.val⁻¹ := Iff.rfl

/-- If q is constant on the left cosets `x * U`, the coordinates of each element of W * U
belong to the image of W under q. -/
theorem mem_image_of_mem_mul (hsep : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y)
    {a : G} (ha : a ∈ W * (U : Set G)) : q a ∈ q '' W := by
  obtain ⟨w, hw, v, hv, rfl⟩ := ha
  exact ⟨w, hw, hsep _ _ (by rw [inv_mul_cancel_left]; exact hv)⟩

/-- A correction on the right by an element of the subgroup preserves the coordinates. -/
theorem apply_mul_inv_eq (hs : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y)
    (a : G) (v : U) : q (a * v.val⁻¹) = q a := by
  symm
  exact hs _ _ (by rw [inv_mul_cancel_left]; exact U.inv_mem v.property)

/-- If the ball of radius `4 * R` has representatives in `W`, each displacement on
the ball of radius `2 * R` changes by less than `ε` in coordinates under any word of length
at most `n`, provided `0 < n` and `L * n ≤ R`. The same `L` works for all displacements. -/
theorem exists_inner_oscillation [Fintype J] (h : WordInterpolation B q c d)
    (hs : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y) (h1 : 1 ∈ B) (hW : Bornology.IsBounded (q '' W))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (R : ℕ) (g : G), (∀ u ∈ B ^ (4 * R), u.val * g ∈ W * (U : Set G)) →
      ∀ n : ℕ, 0 < n → L * n ≤ R → ∀ a ∈ displacements (B ^ (2 * R)) g,
      ∀ u ∈ B ^ n, dist (q (u.val * a)) (q a) < ε := by
  obtain ⟨L, hl, hL⟩ := h.exists_oscillation_bound h1 hW hε
  refine ⟨L, hl, ?_⟩
  intro R g hg n hn hle a ha u hu
  obtain ⟨z, hz, v, rfl⟩ := mem_displacements.mp ha
  rw [← mul_assoc, apply_mul_inv_eq hs, apply_mul_inv_eq hs]
  apply hL n hn _ _ u hu
  intro w hw
  rw [← mul_assoc, ← Subgroup.coe_mul]
  refine mem_image_of_mem_mul hs (hg _ ?_)
  exact pow_subset_pow_right h1 (show L * n + 2 * R ≤ 4 * R by omega)
    (by rw [pow_add]; exact mul_mem_mul hw hz)

variable [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace U]

/-- Suppose the radii tend to infinity and the balls of radius `4 * R i` at `g i`
have representatives in W with bounded coordinate image. If displacements from the balls of radius
`2 * R i` converge to b, then q takes the value q b along the entire left U-orbit of b. -/
theorem forall_apply_mul_eq_of_tendsto_displacements [Finite J]
    (h : WordInterpolation B q c d) (hq : Continuous q)
    (hs : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y)
    (hb : B ∈ 𝓝 1) (hw : Bornology.IsBounded (q '' W)) {R : ℕ → ℕ} {g f : ℕ → G} {b : G}
    (hr : Tendsto R atTop atTop)
    (hsmall : ∀ᶠ i in atTop, ∀ u ∈ B ^ (4 * R i), u.val * g i ∈ W * (U : Set G))
    (hf : ∀ᶠ i in atTop, f i ∈ displacements (B ^ (2 * R i)) (g i))
    (ht : Tendsto f atTop (𝓝 b)) : ∀ u : U, q (u.val * b) = q b := by
  let := Fintype.ofFinite J
  intro u
  obtain ⟨n, hn, hu⟩ :=
    (isCompact_singleton (x := u)).exists_subset_interior_pow_of_mem_nhds_one hb
  by_contra hne
  have hdist := dist_pos.mpr hne
  obtain ⟨L, _, hl⟩ := exists_inner_oscillation h hs (mem_of_mem_nhds hb)
    hw (half_pos hdist)
  have ht' := (hq.continuousAt.tendsto.comp (tendsto_const_nhds (x := u.val) |>.mul ht)).dist
    (hq.continuousAt.tendsto.comp ht)
  apply (half_lt_self hdist).not_ge
  apply le_of_tendsto ht'
  filter_upwards [hr.eventually (eventually_ge_atTop (L * n)), hsmall, hf] with i hi hi' hi''
  exact (hl (R i) (g i) hi' n hn hi _ hi'' u (interior_subset (hu rfl))).le

/-- If fixed cosets come from the normalizer, the limit of the displacements
belongs to the normalizer. -/
theorem mem_normalizer_of_tendsto_displacements [Finite J]
    (h : WordInterpolation B q c d) (hq : Continuous q)
    (hs : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y)
    (hfix : ∀ b : G, (∀ u : U, q (u.val * b) = q b) → b ∈ Subgroup.normalizer (U : Set G))
    (hb : B ∈ 𝓝 1) (hw : Bornology.IsBounded (q '' W)) {R : ℕ → ℕ} {g f : ℕ → G} {b : G}
    (hr : Tendsto R atTop atTop)
    (hsmall : ∀ᶠ i in atTop, ∀ u ∈ B ^ (4 * R i), u.val * g i ∈ W * (U : Set G))
    (hf : ∀ᶠ i in atTop, f i ∈ displacements (B ^ (2 * R i)) (g i))
    (ht : Tendsto f atTop (𝓝 b)) : b ∈ Subgroup.normalizer (U : Set G) := by
  exact hfix b (forall_apply_mul_eq_of_tendsto_displacements h hq hs hb hw hr hsmall hf ht)

end TauCeti.Shearing
