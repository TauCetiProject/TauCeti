/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Two-sided norm bounds for families of linear maps into a Riemannian bundle

Let `φ y : G → E (f y)` be a family of linear maps from a finite-dimensional normed space into the
fibres of a continuous Riemannian bundle, for example a frame along a map `f`. If the family is
continuous and `φ y₀` is injective, then `a ‖v‖ ≤ ‖φ y v‖ ≤ b ‖v‖` for all `v`, with constants
`a > 0` and `b` which do not depend on `y` near `y₀`
(`TauCeti.exists_pos_eventually_mul_norm_le_norm_le_mul_norm`). Over a compact set of parameters the
constants are uniform (`IsCompact.exists_pos_forall_mul_norm_le_norm_le_mul_norm`), and bounds over
finitely many sets of parameters give bounds over their union
(`TauCeti.exists_pos_forall_mul_norm_le_norm_le_mul_norm_iUnion`).
-/

public section

open Bundle Filter Metric Set Topology

/-- **Two-sided norm bounds over a finite union.** If maps `φ y` between normed spaces satisfy
`a ‖v‖ ≤ ‖φ y v‖ ≤ b ‖v‖` over each of finitely many sets of parameters `y`, with constants `a > 0`
and `b` depending on the set, then they do over the union, with one pair of constants. -/
theorem TauCeti.exists_pos_forall_mul_norm_le_norm_le_mul_norm_iUnion {κ Y G : Type*} [Finite κ]
    [SeminormedAddCommGroup G] {V : Y → Type*} [∀ y, SeminormedAddCommGroup (V y)]
    {φ : ∀ y, G → V y} {S : κ → Set Y}
    (h : ∀ k, ∃ a > 0, ∃ b, ∀ y ∈ S k, ∀ v, a * ‖v‖ ≤ ‖φ y v‖ ∧ ‖φ y v‖ ≤ b * ‖v‖) :
    ∃ a > 0, ∃ b, ∀ y ∈ ⋃ k, S k, ∀ v, a * ‖v‖ ≤ ‖φ y v‖ ∧ ‖φ y v‖ ≤ b * ‖v‖ := by
  choose a ha b hab using h
  obtain ⟨A, hA⟩ := (finite_range fun k ↦ (a k)⁻¹).bddAbove
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  refine ⟨(max A 1)⁻¹, by positivity, B, fun y hy v ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  have hAk : (max A 1)⁻¹ ≤ a k :=
    inv_le_of_inv_le₀ (ha k) ((hA (mem_range_self k)).trans (le_max_left _ _))
  exact ⟨(mul_le_mul_of_nonneg_right hAk (norm_nonneg v)).trans (hab k y hk v).1,
    (hab k y hk v).2.trans (mul_le_mul_of_nonneg_right (hB (mem_range_self k)) (norm_nonneg v))⟩

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {Y : Type*} [TopologicalSpace Y] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] {f : Y → B} {φ : ∀ y, G →L[ℝ] E (f y)}

/-- **Injective linear maps into a Riemannian bundle are locally uniformly bounded above and
below.** Let `φ y : G → E (f y)` be linear maps from a finite-dimensional space, continuous in
`(y, v)` at the points `(y₀, v)`. If `φ y₀` is injective, there are `a > 0` and `b` with
`a ‖v‖ ≤ ‖φ y v‖ ≤ b ‖v‖` for all `v` and all `y` near `y₀`. -/
theorem TauCeti.exists_pos_eventually_mul_norm_le_norm_le_mul_norm {y₀ : Y}
    (hφ : ∀ v, ContinuousAt (fun p : Y × G ↦ TotalSpace.mk' F (f p.1) (φ p.1 p.2)) (y₀, v))
    (hi : Function.Injective (φ y₀)) :
    ∃ a > 0, ∃ b, ∀ᶠ y in 𝓝 y₀, ∀ v, a * ‖v‖ ≤ ‖φ y v‖ ∧ ‖φ y v‖ ≤ b * ‖v‖ := by
  have hS := isCompact_sphere (0 : G) 1
  have hc (v : G) : ContinuousAt (fun p : Y × G ↦ ‖φ p.1 p.2‖) (y₀, v) :=
    (TauCeti.continuous_norm_bundle F E).continuousAt.comp (hφ v)
  have hc₀ : ContinuousOn (fun v ↦ ‖φ y₀ v‖) (sphere 0 1) := fun v _ ↦
    ((hc v).comp (f := fun v ↦ (y₀, v)) (by fun_prop)).continuousWithinAt
  obtain ⟨a, ha, hle⟩ := hS.exists_forall_le' hc₀ (a := 0) fun v hv ↦
    norm_pos_iff.2 fun h ↦ ne_zero_of_mem_unit_sphere (⟨v, hv⟩ : sphere (0 : G) 1)
      (hi (h.trans (map_zero _).symm))
  obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn hc₀
  refine ⟨a / 2, half_pos ha, b + 1, ?_⟩
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ v ∈ sphere (0 : G) 1, a / 2 < ‖φ y v‖ ∧ ‖φ y v‖ < b + 1 :=
    hS.eventually_forall_of_forall_eventually fun v hv ↦
      ((hc v).eventually_const_lt ((half_lt_self ha).trans_le (hle v hv))).and
        ((hc v).eventually_lt_const
          (((Real.le_norm_self _).trans (hb v hv)).trans_lt (lt_add_one b)))
  filter_upwards [hev] with y hy v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨h₁, h₂⟩ := hy (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul] at h₁ h₂
  exact ⟨((lt_div_iff₀ hn).1 h₁).le, ((div_lt_iff₀ hn).1 h₂).le⟩

/-- **Uniform two-sided norm bounds over a compact set.** Let `φ y : G → E (f y)` be linear maps
from a finite-dimensional space into the fibres of a continuous Riemannian bundle, which at the
points `y` of a compact set `𝒞` are injective, and continuous in `(y, v)` at `(y, v)`. There are
`a > 0` and `b` with `a ‖v‖ ≤ ‖φ y v‖ ≤ b ‖v‖` for all `v` and all `y ∈ 𝒞`. -/
theorem IsCompact.exists_pos_forall_mul_norm_le_norm_le_mul_norm {𝒞 : Set Y} (h𝒞 : IsCompact 𝒞)
    (hφ : ∀ y ∈ 𝒞, ∀ v,
      ContinuousAt (fun p : Y × G ↦ TotalSpace.mk' F (f p.1) (φ p.1 p.2)) (y, v))
    (hi : ∀ y ∈ 𝒞, Function.Injective (φ y)) :
    ∃ a > 0, ∃ b, ∀ y ∈ 𝒞, ∀ v, a * ‖v‖ ≤ ‖φ y v‖ ∧ ‖φ y v‖ ≤ b * ‖v‖ := by
  refine h𝒞.induction_on (p := fun A ↦ ∃ a > 0, ∃ b, ∀ y ∈ A, ∀ v,
    a * ‖v‖ ≤ ‖φ y v‖ ∧ ‖φ y v‖ ≤ b * ‖v‖) ⟨1, one_pos, 0, by simp⟩ ?_ ?_ fun y hy ↦ ?_
  · rintro A A' hA ⟨a, ha, b, h⟩
    exact ⟨a, ha, b, fun y hy ↦ h y (hA hy)⟩
  · intro A A' h h'
    rw [union_eq_iUnion]
    exact TauCeti.exists_pos_forall_mul_norm_le_norm_le_mul_norm_iUnion
      (Bool.forall_bool.2 ⟨h', h⟩)
  · obtain ⟨a, ha, b, h⟩ :=
      TauCeti.exists_pos_eventually_mul_norm_le_norm_le_mul_norm (hφ y hy) (hi y hy)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, a, ha, b, fun _ h ↦ h⟩
