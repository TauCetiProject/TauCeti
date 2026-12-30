/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.GroupWithZero.Equiv

/-!
# Uniqueness of the exponent and unit of a local factorization

Let `𝕜` be a topological group with zero acting continuously on a Hausdorff space `E`. Along any
nontrivial filter on which a scalar function `g` tends to `0` without vanishing, a function has
a factorization `g x ^ m • u x` with `u` tending to a nonzero limit for at most one `m : ℤ`
(`Filter.Tendsto.eq_of_eventually_zpow_smul_eq`).

For a non-isolated point `z` of a topological division ring `𝕜`, this gives the continuous-factor
analogue of Mathlib's `AnalyticAt.unique_eventuallyEq_zpow_smul_ne_zero`: off `z`, a function can
be written as `(w - z) ^ m • v w` with `v` continuous and nonzero at `z` for at most one `m : ℤ`
(`ContinuousAt.eq_of_eventually_sub_zpow_smul_eq`, and for natural exponents
`ContinuousAt.eq_of_eventually_sub_pow_smul_eq`), and two such factorizations also share their
leading value `v z` (`ContinuousAt.eq_and_eq_of_eventuallyEq_sub_zpow_smul`).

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

/-- If `g` tends to `0` along a nontrivial filter `l` while staying nonzero, and
`g x ^ m • u x = g x ^ n • v x` eventually along `l` where `u` and `v` tend to nonzero limits,
then `m = n`. -/
theorem Filter.Tendsto.eq_of_eventually_zpow_smul_eq {α : Type*} {l : Filter α} [l.NeBot]
    {g : α → 𝕜} {u v : α → E} {a b : E} {m n : ℤ}
    (hg0 : Tendsto g l (𝓝 0)) (hgne : ∀ᶠ x in l, g x ≠ 0)
    (hu : Tendsto u l (𝓝 a)) (ha : a ≠ 0)
    (hv : Tendsto v l (𝓝 b)) (hb : b ≠ 0)
    (h : ∀ᶠ x in l, g x ^ m • u x = g x ^ n • v x) : m = n := by
  wlog hmn : m < n generalizing m n u v a b
  · rcases (not_lt.mp hmn).eq_or_lt with h' | h'
    · exact h'.symm
    · exact (this hv hb hu ha (h.mono fun x hx ↦ hx.symm) h').symm
  exfalso
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + (k + 1 : ℕ) := ⟨(n - m - 1).toNat, by omega⟩
  -- Cancelling `g x ^ m` gives `u x = g x ^ (k + 1) • v x`, which tends to `0`.
  have hlim : Tendsto (fun x ↦ g x ^ (k + 1) • v x) l (𝓝 a) := by
    refine hu.congr' ?_
    filter_upwards [h, hgne] with x hx hxg
    rwa [zpow_add₀ hxg, zpow_natCast, mul_smul,
      (IsUnit.mk0 _ (zpow_ne_zero m hxg)).smul_left_cancel] at hx
  have h0 : ∀ j : ℕ, Tendsto (fun x ↦ g x ^ (j + 1) • v x) l (𝓝 0) := by
    intro j
    induction j with
    | zero => simpa using hg0.smul hv
    | succ j ih => simpa only [pow_succ', mul_smul, smul_zero] using hg0.smul ih
  exact ha (tendsto_nhds_unique hlim (h0 k))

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
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := s \ {0}))).eq_of_eventually_zpow_smul_eq
      (eventually_mem_nhdsWithin.mono fun _ hz ↦ hz.2)
      ((hu x₀ hx₀).tendsto.mono_left (nhdsWithin_mono _ Set.sdiff_subset)) hu0
      ((hv x₀ hx₀).tendsto.mono_left (nhdsWithin_mono _ Set.sdiff_subset)) hv0
      (eventually_mem_nhdsWithin.mono fun z hz ↦ heq (x₀, z) ⟨hx₀, hz⟩)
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

variable {𝕜 E : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [ContinuousSub 𝕜]
  [Zero E] [MulActionWithZero 𝕜 E] [TopologicalSpace E] [T2Space E] [ContinuousSMul 𝕜 E]

/-- The exponent `m : ℤ` of a local factorization `(w - z) ^ m • v w` off `z`, with `v` continuous
and nonzero at `z`, is unique. -/
theorem ContinuousAt.eq_of_eventually_sub_zpow_smul_eq {z : 𝕜} [(𝓝[≠] z).NeBot] {m n : ℤ}
    {u v : 𝕜 → E} (hu : ContinuousAt u z) (hu₀ : u z ≠ 0) (hv : ContinuousAt v z)
    (hv₀ : v z ≠ 0) (h : ∀ᶠ w in 𝓝[≠] z, (w - z) ^ m • u w = (w - z) ^ n • v w) : m = n := by
  have hg0 : Tendsto (fun w ↦ w - z) (𝓝[≠] z) (𝓝 0) := by
    simpa only [id_eq, sub_self] using
      ((continuousAt_id (x := z)).fun_sub (continuousAt_const (y := z))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {z}ᶜ))
  exact hg0.eq_of_eventually_zpow_smul_eq
    (eventually_mem_nhdsWithin.mono fun _ hw ↦ sub_ne_zero.mpr hw)
    (hu.tendsto.mono_left nhdsWithin_le_nhds) hu₀ (hv.tendsto.mono_left nhdsWithin_le_nhds) hv₀ h

/-- The exponent `m : ℕ` of a local factorization `(w - z) ^ m • v w` off `z`, with `v` continuous
and nonzero at `z`, is unique. -/
theorem ContinuousAt.eq_of_eventually_sub_pow_smul_eq {z : 𝕜} [(𝓝[≠] z).NeBot] {m n : ℕ}
    {u v : 𝕜 → E} (hu : ContinuousAt u z) (hu₀ : u z ≠ 0) (hv : ContinuousAt v z)
    (hv₀ : v z ≠ 0) (h : ∀ᶠ w in 𝓝[≠] z, (w - z) ^ m • u w = (w - z) ^ n • v w) : m = n :=
  Int.ofNat_inj.mp <| hu.eq_of_eventually_sub_zpow_smul_eq hu₀ hv hv₀ <| by
    simpa only [zpow_natCast] using h

/-- Two local factorizations `(z - a) ^ m • u z` and `(z - a) ^ n • v z` off `a` of the same
function, with `m n : ℤ` and `u` and `v` continuous and nonzero at `a`, have the same exponent and
the same leading value. -/
theorem ContinuousAt.eq_and_eq_of_eventuallyEq_sub_zpow_smul {a : 𝕜} [(𝓝[≠] a).NeBot]
    {f u v : 𝕜 → E} {m n : ℤ} (hu : ContinuousAt u a) (hv : ContinuousAt v a) (hu₀ : u a ≠ 0)
    (hv₀ : v a ≠ 0) (hfu : f =ᶠ[𝓝[≠] a] fun z ↦ (z - a) ^ m • u z)
    (hfv : f =ᶠ[𝓝[≠] a] fun z ↦ (z - a) ^ n • v z) :
    m = n ∧ u a = v a := by
  obtain rfl : m = n := hu.eq_of_eventually_sub_zpow_smul_eq hu₀ hv hv₀ (hfu.symm.trans hfv)
  refine ⟨rfl, tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] a)
    hu.continuousWithinAt hv.continuousWithinAt ?_⟩
  -- Off `a`, the common power `(z - a) ^ m` cancels.
  filter_upwards [self_mem_nhdsWithin, hfu.symm.trans hfv] with z hz heq
  exact (IsUnit.mk0 _ (zpow_ne_zero m (sub_ne_zero.mpr hz))).smul_left_cancel.mp heq

end DivisionRing

section Star

variable {𝕜 : Type*} [CommGroupWithZero 𝕜] [StarMul 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
  [ContinuousStar 𝕜] [T2Space 𝕜]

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
  have hstar0 : star (0 : 𝕜) = 0 := map_zero (starMulAut (R := 𝕜))
  have hstar_ne : ∀ {z : 𝕜}, z ≠ 0 → star z ≠ 0 := fun {z} hz ↦ by
    simpa only [starMulAut_apply] using
      (map_ne_zero_iff (starMulAut (R := 𝕜)) (starMulAut (R := 𝕜)).injective).mpr hz
  obtain ⟨x₀, hx₀, hu0, hv0⟩ := h0
  refine hs.eq_and_eqOn_of_zpow_smul_eq hu (fun x hx ↦ ?_)
    ⟨x₀, hx₀, hu0, by simpa only [hstar0] using hstar_ne hv0⟩ fun p hp ↦ ?_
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
  have hstar0 : star (0 : 𝕜) = 0 := map_zero (starMulAut (R := 𝕜))
  have hstar_ne : ∀ {z : 𝕜}, z ≠ 0 → star z ≠ 0 := fun {z} hz ↦ by
    simpa only [starMulAut_apply] using
      (map_ne_zero_iff (starMulAut (R := 𝕜)) (starMulAut (R := 𝕜)).injective).mpr hz
  let T : X × 𝕜 → Y × 𝕜 := fun p ↦ (τ p.1, star p.2)
  have hTt : Tendsto T (𝓝 (x₀, (0 : 𝕜))) (𝓝 (τ x₀, (0 : 𝕜))) := by
    simpa only [T, Prod.map_def, hstar0] using
      hτ.tendsto.prodMap_nhds (continuous_star.tendsto (0 : 𝕜))
  refine hw₁.eq_and_eventuallyEq_of_eventually_zpow_smul_eq hw₁0
    ((hτ.eventually hw₂).mono fun x hx ↦ continuous_star.continuousAt.comp
      (hx.comp_of_eq continuous_star.continuousAt hstar0))
    (by simpa only [hstar0] using hstar_ne hw₂0) ?_
  filter_upwards [hform₁, hTt.eventually hform₂, hD] with p hp hTp hDp hp0
  simp only [smul_eq_mul, ← hp hp0, hDp hp0, hTp (hstar_ne hp0), T, star_mul', star_zpow₀,
    star_star]

end Star
