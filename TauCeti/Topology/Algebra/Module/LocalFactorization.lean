/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Uniqueness of the exponent and unit of a local factorization

Let `𝕜` be a group with zero with a topology, acting continuously on a Hausdorff space `E`. If a
scalar function `g` tends to `0` along a filter, two products `g x ^ m • u x` and `g x ^ n • v x`
with `m n : ℤ`, where `u` and `v` tend to nonzero limits, can agree frequently at points with
`g x ≠ 0` only if the exponents and the limits agree
(`Filter.Tendsto.eq_and_eq_of_frequently_zpow_smul_eq`).

For a point `z` of a division ring `𝕜` with continuous translations, this gives the
continuous-factor analogue of Mathlib's `AnalyticAt.unique_eventuallyEq_zpow_smul_ne_zero`: if
`(w - z) ^ m • u w` and `(w - z) ^ n • v w`, with `u` and `v` continuous and nonzero at `z`, agree
frequently as `w` tends to `z` off `z`, then `m = n`
(`ContinuousAt.eq_of_frequently_sub_zpow_smul_eq`, and for natural exponents
`ContinuousAt.eq_of_frequently_sub_pow_smul_eq`) and the leading values `u z` and `v z` agree
(`ContinuousAt.eq_and_eq_of_frequently_sub_zpow_smul_eq`). When `z` is non-isolated, equality near
`z` off `z` suffices.

In parameterized families `X × 𝕜 → E`, the same cancellation and limit uniqueness identify both
the exponent and the unit across the hyperplane `p.2 = 0`: globally on `U ×ˢ s` whenever `0` is
an accumulation point of `s` (`AccPt.eq_and_eqOn_of_zpow_smul_eq`), and locally near `(x₀, 0)`
whenever `0` is non-isolated (`Filter.Eventually.eq_and_eventuallyEq_of_eventually_zpow_smul_eq`).
When `𝕜` is a topological commutative group with zero equipped with a continuous multiplicative
star involution (in particular `ℂ` with complex conjugation), this yields the corresponding global
and local comparisons of star-conjugate local factorizations
(`AccPt.eq_and_eqOn_star_of_zpow_mul_eq`,
`Filter.Eventually.eq_and_eventuallyEq_star_of_eventually_eq_zpow_mul`).
-/

public section

open Filter Topology

section GroupWithZero

variable {𝕜 E : Type*} [GroupWithZero 𝕜] [TopologicalSpace 𝕜]
  [Zero E] [MulActionWithZero 𝕜 E] [TopologicalSpace E] [T2Space E] [ContinuousSMul 𝕜 E]

/-- If `g` tends to `0` along a filter `l`, `u` and `v` tend to nonzero limits `a` and `b` along
`l`, and `g x ^ m • u x = g x ^ n • v x` with `g x ≠ 0` frequently along `l`, then `m = n` and
`a = b`. -/
theorem Filter.Tendsto.eq_and_eq_of_frequently_zpow_smul_eq {α : Type*} {l : Filter α}
    {g : α → 𝕜} {u v : α → E} {a b : E} {m n : ℤ} (hg0 : Tendsto g l (𝓝 0))
    (hu : Tendsto u l (𝓝 a)) (ha : a ≠ 0) (hv : Tendsto v l (𝓝 b)) (hb : b ≠ 0)
    (h : ∃ᶠ x in l, g x ≠ 0 ∧ g x ^ m • u x = g x ^ n • v x) : m = n ∧ a = b := by
  wlog hmn : m ≤ n generalizing m n u v a b
  · exact (this hv hb hu ha (h.mono fun x hx ↦ ⟨hx.1, hx.2.symm⟩) (not_le.mp hmn).le).imp
      Eq.symm Eq.symm
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hmn
  -- Cancelling `g x ^ m` gives `u x = g x ^ k • v x`, frequently along `l`.
  have hcancel : ∃ᶠ x in l, u x = g x ^ k • v x := h.mono fun x ⟨hxg, hx⟩ ↦ by
    rwa [zpow_add₀ hxg, zpow_natCast, mul_smul,
      (IsUnit.mk0 _ (zpow_ne_zero m hxg)).smul_left_cancel] at hx
  cases k with
  | zero => exact ⟨by simp, tendsto_nhds_unique_of_frequently_eq hu hv (by simpa using hcancel)⟩
  | succ k =>
    -- For a positive exponent the right-hand side tends to `0`, contradicting `a ≠ 0`.
    have h0 : ∀ j : ℕ, Tendsto (fun x ↦ g x ^ (j + 1) • v x) l (𝓝 0) := by
      intro j
      induction j with
      | zero => simpa using hg0.smul hv
      | succ j ih => simpa only [pow_succ', mul_smul, smul_zero] using hg0.smul ih
    exact absurd (tendsto_nhds_unique_of_frequently_eq hu (h0 k) hcancel) ha

/-- **Global uniqueness of exponent and unit in a parameterized local factorization.**
Suppose `0 : 𝕜` is an accumulation point of `s` (`AccPt 0 (𝓟 s)`), `u, v : X × 𝕜 → E` are
slice-continuous at `0` within `s` for every `x ∈ U`, both are nonzero at `(x₀, 0)` for some
`x₀ ∈ U`, and `p.2 ^ m • u p = p.2 ^ n • v p` on `U ×ˢ (s \ {0})`. Then `m = n` and `u = v`
on all of `U ×ˢ s`. -/
theorem AccPt.eq_and_eqOn_of_zpow_smul_eq {X : Type*} {u v : X × 𝕜 → E} {U : Set X} {s : Set 𝕜}
    {m n : ℤ} (hs : AccPt (0 : 𝕜) (𝓟 s))
    (hu : ∀ x ∈ U, ContinuousWithinAt (fun z ↦ u (x, z)) s 0)
    (hv : ∀ x ∈ U, ContinuousWithinAt (fun z ↦ v (x, z)) s 0)
    (h0 : ∃ x₀ ∈ U, u (x₀, 0) ≠ 0 ∧ v (x₀, 0) ≠ 0)
    (heq : ∀ p ∈ U ×ˢ (s \ {0}), p.2 ^ m • u p = p.2 ^ n • v p) :
    m = n ∧ Set.EqOn u v (U ×ˢ s) := by
  have : (𝓝[s \ {0}] (0 : 𝕜)).NeBot := accPt_principal_iff_nhdsWithin.mp hs
  obtain ⟨x₀, hx₀, hu0, hv0⟩ := h0
  have hmn : m = n :=
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := s \ {0}))).eq_and_eq_of_frequently_zpow_smul_eq
      ((hu x₀ hx₀).tendsto.mono_left (nhdsWithin_mono _ Set.sdiff_subset)) hu0
      ((hv x₀ hx₀).tendsto.mono_left (nhdsWithin_mono _ Set.sdiff_subset)) hv0
      (eventually_mem_nhdsWithin.mono fun z hz ↦ ⟨hz.2, heq (x₀, z) ⟨hx₀, hz⟩⟩).frequently).1
  subst hmn
  refine ⟨rfl, fun p hp ↦ ?_⟩
  rcases eq_or_ne p.2 0 with hp0 | hp0
  · have hslice : (fun z ↦ u (p.1, z)) =ᶠ[𝓝[s \ {0}] (0 : 𝕜)] fun z ↦ v (p.1, z) :=
      eventually_mem_nhdsWithin.mono fun z hz ↦
        (IsUnit.mk0 _ (zpow_ne_zero m hz.2)).smul_left_cancel.mp (heq (p.1, z) ⟨hp.1, hz⟩)
    have hEq0 := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[s \ {0}] (0 : 𝕜))
      ((hu p.1 hp.1).mono Set.sdiff_subset) ((hv p.1 hp.1).mono Set.sdiff_subset) hslice
    rw [← Prod.mk.eta (p := p), hp0]
    exact hEq0
  · exact (IsUnit.mk0 _ (zpow_ne_zero m hp0)).smul_left_cancel.mp (heq p ⟨hp.1, hp.2, hp0⟩)

/-- **Local uniqueness of exponent and unit in a parameterized local factorization.**
Local counterpart of `AccPt.eq_and_eqOn_of_zpow_smul_eq`: suppose `0 : 𝕜` is non-isolated
(`(𝓝[≠] (0 : 𝕜)).NeBot`), `u, v : X × 𝕜 → E` are slice-continuous along `𝕜` at `0` for all
parameters near `x₀`, both are nonzero at `(x₀, 0)`, and `p.2 ^ m • u p = p.2 ^ n • v p` near
`(x₀, 0)` off `p.2 = 0`. Then `m = n` and `u =ᶠ[𝓝 (x₀, 0)] v`. -/
theorem Filter.Eventually.eq_and_eventuallyEq_of_eventually_zpow_smul_eq {X : Type*}
    [TopologicalSpace X] [(𝓝[≠] (0 : 𝕜)).NeBot] {u v : X × 𝕜 → E} {x₀ : X} {m n : ℤ}
    (hu : ∀ᶠ x in 𝓝 x₀, ContinuousAt (fun z ↦ u (x, z)) 0) (hu₀ : u (x₀, 0) ≠ 0)
    (hv : ∀ᶠ x in 𝓝 x₀, ContinuousAt (fun z ↦ v (x, z)) 0) (hv₀ : v (x₀, 0) ≠ 0)
    (heq : ∀ᶠ p in 𝓝 (x₀, (0 : 𝕜)), p.2 ≠ 0 → p.2 ^ m • u p = p.2 ^ n • v p) :
    m = n ∧ u =ᶠ[𝓝 (x₀, (0 : 𝕜))] v := by
  obtain ⟨U, hU, s, hs, hUs⟩ := mem_nhds_prod_iff.mp heq
  set U' := U ∩ {x | ContinuousAt (fun z ↦ u (x, z)) 0} ∩ {x | ContinuousAt (fun z ↦ v (x, z)) 0}
  have hU' : U' ∈ 𝓝 x₀ := inter_mem (inter_mem hU hu) hv
  have hs_acc : AccPt (0 : 𝕜) (𝓟 s) :=
    accPt_iff_frequently_nhdsNE.mpr (Filter.Eventually.frequently (nhdsWithin_le_nhds hs))
  obtain ⟨hmn, hEq⟩ := hs_acc.eq_and_eqOn_of_zpow_smul_eq (U := U')
    (fun _ hx ↦ hx.1.2.continuousWithinAt) (fun _ hx ↦ hx.2.continuousWithinAt)
    ⟨x₀, mem_of_mem_nhds hU', hu₀, hv₀⟩ fun p hp ↦ hUs ⟨hp.1.1.1, hp.2.1⟩ hp.2.2
  exact ⟨hmn, eventually_of_mem (prod_mem_nhds hU' hs) hEq⟩

end GroupWithZero

section DivisionRing

variable {𝕜 E : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜]
  [Zero E] [MulActionWithZero 𝕜 E] [TopologicalSpace E] [T2Space E] [ContinuousSMul 𝕜 E]

/-- If `(w - z) ^ m • u w = (w - z) ^ n • v w` frequently as `w` tends to `z` off `z`, where
`m n : ℤ` and `u` and `v` are continuous and nonzero at `z`, then the exponents `m` and `n` and
the leading values `u z` and `v z` agree. -/
theorem ContinuousAt.eq_and_eq_of_frequently_sub_zpow_smul_eq {z : 𝕜} {m n : ℤ} {u v : 𝕜 → E}
    (hu : ContinuousAt u z) (hu₀ : u z ≠ 0) (hv : ContinuousAt v z) (hv₀ : v z ≠ 0)
    (h : ∃ᶠ w in 𝓝[≠] z, (w - z) ^ m • u w = (w - z) ^ n • v w) : m = n ∧ u z = v z := by
  have hg0 : Tendsto (fun w ↦ w - z) (𝓝[≠] z) (𝓝 0) := by
    simpa only [← sub_eq_add_neg, sub_self] using
      ((continuous_add_const (-z)).tendsto z).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  exact hg0.eq_and_eq_of_frequently_zpow_smul_eq
    (hu.tendsto.mono_left nhdsWithin_le_nhds) hu₀ (hv.tendsto.mono_left nhdsWithin_le_nhds) hv₀
    ((h.and_eventually eventually_mem_nhdsWithin).mono fun _ hw ↦ ⟨sub_ne_zero.mpr hw.2, hw.1⟩)

/-- The exponent `m : ℤ` of a local factorization `(w - z) ^ m • v w`, with `v` continuous and
nonzero at `z`, is unique: two such factorizations that agree frequently as `w` tends to `z` off
`z` have the same exponent. -/
theorem ContinuousAt.eq_of_frequently_sub_zpow_smul_eq {z : 𝕜} {m n : ℤ} {u v : 𝕜 → E}
    (hu : ContinuousAt u z) (hu₀ : u z ≠ 0) (hv : ContinuousAt v z) (hv₀ : v z ≠ 0)
    (h : ∃ᶠ w in 𝓝[≠] z, (w - z) ^ m • u w = (w - z) ^ n • v w) : m = n :=
  (hu.eq_and_eq_of_frequently_sub_zpow_smul_eq hu₀ hv hv₀ h).1

/-- The exponent `m : ℕ` of a local factorization `(w - z) ^ m • v w`, with `v` continuous and
nonzero at `z`, is unique: two such factorizations that agree frequently as `w` tends to `z` off
`z` have the same exponent. -/
theorem ContinuousAt.eq_of_frequently_sub_pow_smul_eq {z : 𝕜} {m n : ℕ} {u v : 𝕜 → E}
    (hu : ContinuousAt u z) (hu₀ : u z ≠ 0) (hv : ContinuousAt v z) (hv₀ : v z ≠ 0)
    (h : ∃ᶠ w in 𝓝[≠] z, (w - z) ^ m • u w = (w - z) ^ n • v w) : m = n :=
  Int.ofNat_inj.mp <| hu.eq_of_frequently_sub_zpow_smul_eq hu₀ hv hv₀ <| by
    simpa only [zpow_natCast] using h

end DivisionRing

section Star

variable {𝕜 : Type*} [CommGroupWithZero 𝕜] [StarMul 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
  [ContinuousStar 𝕜] [T2Space 𝕜]

/-- A multiplicative star involution fixes `0` and no other element is sent to `0`. Unlike
Mathlib's `star_eq_zero`, this needs no additive structure. -/
private theorem star_eq_zero_iff_of_starMul {R : Type*} [MulZeroClass R] [StarMul R] {r : R} :
    star r = 0 ↔ r = 0 := by
  have h0 : star (0 : R) = 0 := by
    simpa only [mul_zero, star_star] using star_mul (star (0 : R)) 0
  exact ⟨fun h ↦ by rw [← star_star r, h, h0], fun h ↦ by rw [h, h0]⟩

/-- **Global comparison of star-conjugate local factorizations.**
Suppose `0 : 𝕜` is an accumulation point of `s` (`AccPt 0 (𝓟 s)`), `u : X × 𝕜 → 𝕜` is
slice-continuous at `0` within `s` and `v : Y × 𝕜 → 𝕜` is slice-continuous at `0` within
`star '' s` along `τ x` for every `x ∈ U`, both are nonzero at `(x₀, 0)` and `(τ x₀, 0)` for
some `x₀ ∈ U`, and `p.2 ^ m * u p = star ((star p.2) ^ n * v (τ p.1, star p.2))` on
`U ×ˢ (s \ {0})`. Then `m = n` and `u p = star (v (τ p.1, star p.2))` on all of `U ×ˢ s`. -/
theorem AccPt.eq_and_eqOn_star_of_zpow_mul_eq {X Y : Type*}
    {u : X × 𝕜 → 𝕜} {v : Y × 𝕜 → 𝕜} {U : Set X} {s : Set 𝕜} {m n : ℤ} {τ : X → Y}
    (hs : AccPt (0 : 𝕜) (𝓟 s))
    (hu : ∀ x ∈ U, ContinuousWithinAt (fun z ↦ u (x, z)) s 0)
    (hv : ∀ x ∈ U, ContinuousWithinAt (fun z ↦ v (τ x, z)) (star '' s) 0)
    (h0 : ∃ x₀ ∈ U, u (x₀, 0) ≠ 0 ∧ v (τ x₀, 0) ≠ 0)
    (heq : ∀ p ∈ U ×ˢ (s \ {0}),
      p.2 ^ m * u p = star ((star p.2) ^ n * v (τ p.1, star p.2))) :
    m = n ∧ Set.EqOn u (fun p ↦ star (v (τ p.1, star p.2))) (U ×ˢ s) := by
  have hstar0 : star (0 : 𝕜) = 0 := star_eq_zero_iff_of_starMul.mpr rfl
  obtain ⟨x₀, hx₀, hu0, hv0⟩ := h0
  have hv0' : star (v (τ x₀, star 0)) ≠ 0 := by
    simpa only [hstar0] using star_eq_zero_iff_of_starMul.not.mpr hv0
  refine hs.eq_and_eqOn_of_zpow_smul_eq hu (fun x hx ↦ ?_) ⟨x₀, hx₀, hu0, hv0'⟩ fun p hp ↦ ?_
  · exact continuous_star.continuousAt.comp_continuousWithinAt
      ((hv x hx).comp_of_eq continuous_star.continuousWithinAt (Set.mapsTo_image star s) hstar0)
  · simpa only [smul_eq_mul, star_mul', star_zpow₀, star_star] using heq p hp

/-- **Local comparison of star-conjugate local factorizations.**
Suppose `0 : 𝕜` is non-isolated (`(𝓝[≠] (0 : 𝕜)).NeBot`), and `D₁` and `D₂` have local
factorizations `p.2 ^ m * w₁ p` near `(x₀, 0)` and `p.2 ^ n * w₂ p` near `(τ x₀, 0)` off
`p.2 = 0`, where `w₁` and `w₂` are slice-continuous along `𝕜` at `0` near `x₀` and `τ x₀` and
nonzero at those points, `τ` is continuous at `x₀`, and
`D₁ p = star (D₂ (τ p.1, star p.2))` near `(x₀, 0)` off `p.2 = 0`. Then `m = n` and
`w₁ =ᶠ[𝓝 (x₀, 0)] fun p ↦ star (w₂ (τ p.1, star p.2))`. -/
theorem Filter.Eventually.eq_and_eventuallyEq_star_of_eventually_eq_zpow_mul {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [(𝓝[≠] (0 : 𝕜)).NeBot]
    {D₁ w₁ : X × 𝕜 → 𝕜} {D₂ w₂ : Y × 𝕜 → 𝕜} {x₀ : X} {m n : ℤ} {τ : X → Y}
    (hw₁ : ∀ᶠ x in 𝓝 x₀, ContinuousAt (fun z ↦ w₁ (x, z)) 0) (hw₁0 : w₁ (x₀, 0) ≠ 0)
    (hw₂ : ∀ᶠ y in 𝓝 (τ x₀), ContinuousAt (fun z ↦ w₂ (y, z)) 0) (hw₂0 : w₂ (τ x₀, 0) ≠ 0)
    (hτ : ContinuousAt τ x₀)
    (hform₁ : ∀ᶠ p in 𝓝 (x₀, (0 : 𝕜)), p.2 ≠ 0 → D₁ p = p.2 ^ m * w₁ p)
    (hform₂ : ∀ᶠ p in 𝓝 (τ x₀, (0 : 𝕜)), p.2 ≠ 0 → D₂ p = p.2 ^ n * w₂ p)
    (hD : ∀ᶠ p in 𝓝 (x₀, (0 : 𝕜)), p.2 ≠ 0 → D₁ p = star (D₂ (τ p.1, star p.2))) :
    m = n ∧ w₁ =ᶠ[𝓝 (x₀, (0 : 𝕜))] fun p ↦ star (w₂ (τ p.1, star p.2)) := by
  have hstar0 : star (0 : 𝕜) = 0 := star_eq_zero_iff_of_starMul.mpr rfl
  let T : X × 𝕜 → Y × 𝕜 := fun p ↦ (τ p.1, star p.2)
  have hTt : Tendsto T (𝓝 (x₀, (0 : 𝕜))) (𝓝 (τ x₀, (0 : 𝕜))) := by
    simpa only [T, Prod.map_def, hstar0] using
      hτ.tendsto.prodMap_nhds (continuous_star.tendsto (0 : 𝕜))
  refine hw₁.eq_and_eventuallyEq_of_eventually_zpow_smul_eq hw₁0
    ((hτ.eventually hw₂).mono fun x hx ↦ continuous_star.continuousAt.comp
      (hx.comp_of_eq continuous_star.continuousAt hstar0))
    (by simpa only [hstar0] using star_eq_zero_iff_of_starMul.not.mpr hw₂0) ?_
  filter_upwards [hform₁, hTt.eventually hform₂, hD] with p hp hTp hDp hp0
  simp only [smul_eq_mul, ← hp hp0, hDp hp0, hTp (star_eq_zero_iff_of_starMul.not.mpr hp0), T,
    star_mul', star_zpow₀, star_star]

end Star
