/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen

/-!
# Uniform local comparisons on compact subsets

Eventual local multiplicative comparisons to a neighbourhood's centre propagate across
a preconnected set. On a compact subset, one constant and one set of indices work at every
point. A family with nonzero values at the base point can then be normalized by those values.

This turns local Harnack estimates into the uniform bound in `IsCompact.harnack_inequality`
and supplies normalized two-sided bounds for extracting positive limits.

## Main results

* `IsPreconnected.exists_eventually_le_mul_of_locally`: comparison of any two points.
* `IsPreconnected.exists_eventually_forall_le_mul_of_locally`: two-sided compact comparison.
* `IsPreconnected.exists_forall_le_mul_of_locally`: a single comparison constant for a whole
  family of functions on a compact subset, from uniform local estimates.
* `IsPreconnected.exists_eventually_forall_inv_le_div_le_of_locally`: bounds after normalizing
  by the base value.
-/

public section

open Filter Set
open scoped Topology

variable {X ι R : Type*} [TopologicalSpace X]

section MonoidWithZero

variable [MonoidWithZero R]
  {s : Set X} {u : ι → X → R} {l : Filter ι}

/-- Eventual two-sided comparisons to each neighbourhood's centre propagate between any two
points of a preconnected set, without a sign assumption on the values. -/
theorem IsPreconnected.exists_eventually_le_mul_of_locally
    [PartialOrder R] [PosMulStrictMono R]
    (hs : IsPreconnected s)
    (hloc : ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, ∃ C : R, 0 < C ∧
      ∀ᶠ i in l, ∀ y ∈ V, u i y ≤ C * u i x ∧ u i x ≤ C * u i y)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ C : R, 0 < C ∧ ∀ᶠ i in l, u i x ≤ C * u i y := by
  let P (a b : X) := ∃ C : R, 0 < C ∧ ∀ᶠ i in l, u i a ≤ C * u i b
  refine hs.induction₂' P (fun a ha ↦ ?_) (fun a b c _ _ _ ↦ ?_) hx hy
  · obtain ⟨V, hV, C, hC, h⟩ := hloc a ha
    filter_upwards [hV] with b hb
    exact ⟨⟨C, hC, h.mono fun i hi ↦ (hi b hb).2⟩,
      ⟨C, hC, h.mono fun i hi ↦ (hi b hb).1⟩⟩
  · rintro ⟨A, hA, hab⟩ ⟨B, hB, hbc⟩
    refine ⟨A * B, ?_, ?_⟩
    · exact mul_pos hA hB
    · filter_upwards [hab, hbc] with i hi hj
      simpa only [mul_assoc] using hi.trans (mul_le_mul_of_nonneg_left hj hA.le)

/-- Eventual two-sided comparisons to each neighbourhood's centre propagate from a base point
where the values are eventually nonnegative. The comparison factor and the set of indices can
both be chosen uniformly over a compact subset. -/
theorem IsPreconnected.exists_eventually_forall_le_mul_of_locally
    [LinearOrder R] [PosMulStrictMono R] [MulPosMono R]
    (hs : IsPreconnected s) {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s)
    {p : X} (hp : p ∈ s) (hbase : ∀ᶠ i in l, 0 ≤ u i p)
    (hloc : ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, ∃ C : R, 0 < C ∧
      ∀ᶠ i in l, ∀ y ∈ V, u i y ≤ C * u i x ∧ u i x ≤ C * u i y) :
    ∃ C : R, 1 ≤ C ∧ ∀ᶠ i in l, ∀ x ∈ K, u i x ≤ C * u i p ∧ u i p ≤ C * u i x := by
  -- Carry the comparison constant as an atTop coordinate so compactness chooses one constant
  -- and one set of indices in l for all of K. Enlarging the constant preserves both bounds
  -- because hbase gives u i p ≥ 0 and the reverse comparison gives u i x ≥ 0 (hy0 below).
  let Q (t : R × ι) (x : K) := u t.2 x ≤ t.1 * u t.2 p ∧ u t.2 p ≤ t.1 * u t.2 x
  have hnear (x : K) : ∀ᶠ z : (R × ι) × K in (atTop ×ˢ l) ×ˢ 𝓝 x, Q z.1 z.2 := by
    obtain ⟨V, hV, A, hA, hlocal⟩ := hloc x (hKs x.property)
    obtain ⟨B, _, hxp⟩ := hs.exists_eventually_le_mul_of_locally hloc (hKs x.property) hp
    obtain ⟨D, hD, hpx⟩ := hs.exists_eventually_le_mul_of_locally hloc hp (hKs x.property)
    have hV' : ∀ᶠ y : K in 𝓝 x, (y : X) ∈ V := by
      have h := nhdsWithin_mono (x : X) hKs hV
      rwa [nhdsWithin_eq_map_subtypeVal x.property] at h
    have hC := eventually_ge_atTop (max (A * B) (D * A))
    filter_upwards [(hC.prod_mk (hbase.and (hlocal.and (hxp.and hpx)))).prod_mk hV'] with t ht
    obtain ⟨⟨hCt, hp0, hloc', hxp', hpx'⟩, hty⟩ := ht
    obtain ⟨hyx, hxy⟩ := hloc' t.2 hty
    have hforward : u t.1.2 t.2 ≤ (A * B) * u t.1.2 p := by
      rw [mul_assoc]
      exact hyx.trans (mul_le_mul_of_nonneg_left hxp' hA.le)
    have hback : u t.1.2 p ≤ (D * A) * u t.1.2 t.2 := by
      rw [mul_assoc]
      exact hpx'.trans (mul_le_mul_of_nonneg_left hxy hD.le)
    have hDA : 0 < D * A := mul_pos hD hA
    have hy0 : 0 ≤ u t.1.2 t.2 := le_of_not_gt fun hy ↦
      (mul_neg_of_pos_of_neg hDA hy).not_ge (hp0.trans hback)
    exact ⟨hforward.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hCt) hp0),
      hback.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hCt) hy0)⟩
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hAll : ∀ᶠ t : (R × ι) × K in (atTop ×ˢ l) ×ˢ 𝓝ˢ (univ : Set K), Q t.1 t.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ ↦ hnear x
  have hAll' : ∀ᶠ t in atTop ×ˢ l, ∀ x : K, Q t x :=
    hAll.curry.mono fun _ ht x ↦ ht.self_of_nhdsSet x (mem_univ x)
  obtain ⟨_, hC, _, hi, h⟩ := eventually_prod_iff.1 hAll'
  obtain ⟨C, hC1, hC'⟩ := ((eventually_ge_atTop (1 : R)).and hC).exists
  exact ⟨C, hC1, hi.mono fun _ hi' x hx ↦ h hC' hi' ⟨x, hx⟩⟩

end MonoidWithZero

/-- **Global comparison from uniform local estimates.** Let `K` be a compact subset of a
preconnected set `s`, and let `P` be a property of functions `X → R` whose members are nonnegative
on `K` and satisfy a uniform local two-sided comparison: at each `a ∈ s` there is a neighbourhood
`V` in `s` and `C > 0` such that `u z ≤ C * u a` and `u a ≤ C * u z` for every `u` with `P u` and
every `z ∈ V`. Then a single constant compares any two values of every such `u` on `K`. This is
the global step shared by the Harnack inequalities for harmonic functions on a finite-dimensional
real inner product space (`IsCompact.harnack_inequality`) and on a Riemann surface
(`IsCompact.harnack_inequality_riemannSurface`). -/
theorem IsPreconnected.exists_forall_le_mul_of_locally
    [MonoidWithZero R] [LinearOrder R] [PosMulStrictMono R] [MulPosMono R]
    {s K : Set X} {P : (X → R) → Prop}
    (hs : IsPreconnected s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hbase : ∀ u, P u → ∀ x ∈ K, 0 ≤ u x)
    (hloc : ∀ a ∈ s, ∃ V ∈ 𝓝[s] a, ∃ C : R, 0 < C ∧
      ∀ u, P u → ∀ z ∈ V, u z ≤ C * u a ∧ u a ≤ C * u z) :
    ∃ C : R, 0 ≤ C ∧ ∀ u, P u → ∀ x ∈ K, ∀ y ∈ K, u x ≤ C * u y := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, le_rfl, by simp⟩
  -- A local constant `C > 0` at `p` rules out `1 < 0`: strict monotonicity of left
  -- multiplication by `C` would give `C = C * 1 < C * 0 = 0`. Hence `0 ≤ 1`.
  have h01 : (0 : R) ≤ 1 := by
    by_contra h
    obtain ⟨_, _, C, hC, -⟩ := hloc p (hKs hp)
    have hC0 : C < 0 := by
      simpa only [mul_one, mul_zero] using mul_lt_mul_of_pos_left (not_le.mp h) hC
    exact (not_lt.mpr hC.le) hC0
  let F := {u : X → R // P u}
  have hloc' : ∀ a ∈ s, ∃ V ∈ 𝓝[s] a, ∃ C : R, 0 < C ∧
      ∀ᶠ u : F in ⊤, ∀ z ∈ V, u.val z ≤ C * u.val a ∧ u.val a ≤ C * u.val z := by
    intro a ha
    obtain ⟨V, hV, C, hC, h⟩ := hloc a ha
    exact ⟨V, hV, C, hC, eventually_top.2 fun u z hz => h u.val u.property z hz⟩
  obtain ⟨C, hC, h⟩ := hs.exists_eventually_forall_le_mul_of_locally
    (u := fun u : F => u.val) (l := ⊤) hK hKs (hKs hp)
    (eventually_top.2 fun u => hbase u.val u.property p hp) hloc'
  have hC₀ : 0 ≤ C := h01.trans hC
  refine ⟨C * C, ?_, fun u hu x hx y hy => ?_⟩
  · exact mul_nonneg hC₀ hC₀
  have h' := eventually_top.1 h ⟨u, hu⟩
  rw [mul_assoc]
  exact (h' x hx).1.trans (mul_le_mul_of_nonneg_left (h' y hy).2 hC₀)

/-- After normalizing by a nonzero value at the base point, local comparisons give a uniform
upper bound and a positive lower bound on every compact subset. -/
theorem IsPreconnected.exists_eventually_forall_inv_le_div_le_of_locally
    [DivisionRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {s K : Set X} (hs : IsPreconnected s) (hK : IsCompact K) (hKs : K ⊆ s)
    {p : X} (hp : p ∈ s) {u : ι → X → R} {l : Filter ι}
    (hbase : ∀ᶠ i in l, u i p ≠ 0)
    (hloc : ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, ∃ C : R, 0 < C ∧
      ∀ᶠ i in l, ∀ y ∈ V, u i y ≤ C * u i x ∧ u i x ≤ C * u i y) :
    ∃ C : R, 1 ≤ C ∧ ∀ᶠ i in l, ∀ x ∈ K, C⁻¹ ≤ u i x / u i p ∧ u i x / u i p ≤ C := by
  let v i x := u i x / u i p
  let w i x := max (v i x) 0
  have hlocal : ∀ x ∈ s, ∃ V ∈ 𝓝[s] x, ∃ C : R, 0 < C ∧
      ∀ᶠ i in l, ∀ y ∈ V, w i y ≤ C * w i x ∧ w i x ≤ C * w i y := by
    intro x hx
    obtain ⟨V, hV, C, hC, h⟩ := hloc x hx
    let D := max C C⁻¹
    refine ⟨V, hV, D, hC.trans_le (le_max_left ..), ?_⟩
    filter_upwards [hbase, h] with i hi h
    intro y hy
    obtain ⟨hyx, hxy⟩ := h y hy
    have hmax {a b : X} {B : R} (hB : 0 ≤ B) (hBD : B ≤ D)
        (hab : v i a ≤ B * v i b) : w i a ≤ D * w i b := by
      calc
        w i a ≤ B * w i b := by
          dsimp only [w]
          rw [mul_max_of_nonneg _ _ hB, mul_zero]
          exact max_le_max hab le_rfl
        _ ≤ D * w i b := mul_le_mul_of_nonneg_right hBD (le_max_right ..)
    obtain hneg | hpos := lt_or_gt_of_ne hi
    · have hreverse {a b : X} (hab : u i a ≤ C * u i b) : v i b ≤ C⁻¹ * v i a := by
        apply (le_inv_mul_iff₀ hC).2
        simp only [v, div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonpos_right hab (inv_nonpos.mpr hneg.le)
      exact ⟨hmax (inv_nonneg.mpr hC.le) (le_max_right ..) (hreverse hxy),
        hmax (inv_nonneg.mpr hC.le) (le_max_right ..) (hreverse hyx)⟩
    · have hforward {a b : X} (hab : u i a ≤ C * u i b) : v i a ≤ C * v i b := by
        simpa only [v, mul_div_assoc] using div_le_div_of_nonneg_right hab hpos.le
      exact ⟨hmax hC.le (le_max_left ..) (hforward hyx),
        hmax hC.le (le_max_left ..) (hforward hxy)⟩
  obtain ⟨C, hC, h⟩ := hs.exists_eventually_forall_le_mul_of_locally
    (u := w) hK hKs hp (.of_forall fun _ ↦ le_max_right ..) hlocal
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbase, h] with i hi h
  intro x hx
  have hp' : w i p = 1 := by simp [w, v, hi]
  obtain ⟨hu, hl⟩ := h x hx
  rw [hp', mul_one] at hu
  rw [hp'] at hl
  have hx' : 0 < v i x := by
    by_contra! hn
    simp only [w, max_eq_right hn, mul_zero] at hl
    exact (not_le_of_gt zero_lt_one) hl
  simp only [w, max_eq_left hx'.le] at hl hu
  exact ⟨(inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hC)).2 hl, hu⟩
