/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import TauCeti.Analysis.Normed.Group.ControlledClosure
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.Localization.Defs
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Gluing functions on two overlapping relative period annuli

For exponents `0 < r ≤ s ≤ s' ≤ t`, the relative period annulus with exponents in `[r, t]` is
covered by those with exponents in `[r, s']` and `[s, t]`, which overlap in the annulus with
exponents in `[s, s']`; for `s = s'` this is a circle. This file proves that functions glue along
this cover, and that every function on the overlap is a difference of functions on the two annuli:
the sequence

```text
0 → B_[r,t] → B_[r,s'] × B_[s,t] → B_[s,s'] → 0
```

is exact, where the second map is the difference of the two restrictions. Moreover the first map is
isometric for the maximum norm on the product, and the second is strict: every `w` has a preimage of
norm at most `‖w‖`. If `(A, A⁺)` is a perfectoid Tate pair, so that these rings are the rings of
functions on closed annuli of the relative period domain, this is the exactness of the Čech complex
of the structure sheaf for this cover. That identification is not proved here.

A bounded ramified Witt vector `x` is a sum `u + v` of bounded vectors such that the norm of `u` on
`[r, s']` and the norm of `v` on `[s, t]` are at most the norm of `x` on `[s, s']`
(`TauCeti.RamifiedWittVector.exists_add_eq_forall_gaussNorm_le`). The idea is the one for Laurent
series, with powers of the variable replaced by the size of the coordinates: the coordinates of `x`
with `f(xₙ) ≥ 1` go into `u`, and the others into `v`. With the condition `f(xₙ) ≥ δ ^ qⁿ` instead,
where `q` is the cardinality of the residue field, one of the two functions can be made small on the
circle with exponent `r` or `t`, at the cost of a constant factor in the bound of the other.

## Main results

* `TauCeti.RamifiedWittVector.existsUnique_intervalRingRestrict_eq`: functions on the two annuli
  that agree on the overlap glue uniquely.
* `TauCeti.RamifiedWittVector.exists_intervalRingRestrict_sub_eq`: every function on the overlap is
  a difference of functions on the two annuli of at most the same norm.
* `TauCeti.RamifiedWittVector.exists_intervalRingRestrict_sub_eq_norm_le_rpow`: such a difference
  with a threshold `δ > 0`, which controls the norms of the two functions on the outer circles.
* `TauCeti.RamifiedWittVector.isCoprime_intervalRing_iff`: two functions generate the unit ideal if
  and only if their restrictions to the two annuli do.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 5.2.9 (splitting by the size of the coordinates), Lemma 5.2.10, and the proof of
  Theorem 5.3.16, which assembles such an exact sequence.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s s' t : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {hr : 0 < r}
  (hrs : r ≤ s) (hss' : s ≤ s') (hst : s' ≤ t)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The bounded ramified Witt vectors with `π` inverted, normed for an interval. -/
local notation "L[" hr ", " hs "]" => IntervalLocalization hpow hπ hc hr hs

/-- The interval ring of an interval. -/
local notation "B[" hr ", " hs "]" => IntervalRing hpow hπ hc hr hs

variable (hpow hc hr) in
/-- **Splitting functions on the overlap of two annuli**, for fractions `x / πⁿ` of bounded vectors:
these are sums of functions on the two annuli, with a threshold `δ > 0` that controls the norms of
the summands on the outer circles. -/
private theorem exists_add_eq_norm_mk'_le {δ : ℝ} (hδ : 0 < δ) (x : Wᵇ)
    (m : Submonoid.powers (algebraMap O Wᵇ π)) : ∃ u v : Wᵇ, u + v = x ∧
      ‖IsLocalization.mk' L[hr, hr] u m‖ ≤ δ ^ (r - s) *
        ‖IsLocalization.mk' L[hr.trans_le hrs, (hr.trans_le hrs).trans_le hss'] x m‖ ∧
      ‖IsLocalization.mk' L[((hr.trans_le hrs).trans_le hss').trans_le hst,
          ((hr.trans_le hrs).trans_le hss').trans_le hst] v m‖ ≤ δ ^ (t - s') *
        ‖IsLocalization.mk' L[hr.trans_le hrs, (hr.trans_le hrs).trans_le hss'] x m‖ ∧
      ‖IsLocalization.mk' L[hr, (hr.trans_le hrs).trans_le hss'] u m‖ ≤ max (δ ^ (r - s)) 1 *
        ‖IsLocalization.mk' L[hr.trans_le hrs, (hr.trans_le hrs).trans_le hss'] x m‖ ∧
      ‖IsLocalization.mk' L[hr.trans_le hrs, ((hr.trans_le hrs).trans_le hss').trans_le hst] v m‖ ≤
        max 1 (δ ^ (t - s')) *
          ‖IsLocalization.mk' L[hr.trans_le hrs, (hr.trans_le hrs).trans_le hss'] x m‖ := by
  obtain ⟨u, v, huv, h⟩ := exists_add_eq_forall_gaussNorm_le _ _ hπ hδ x
  obtain ⟨_, n, rfl⟩ := m
  have hs := hr.trans_le hrs
  have hn := pow_pos hc.1 n
  have hu := (h hc.1.le hc.2.le hr hrs).1
  have hu' := (h hc.1.le hc.2.le (hs.trans_le hss') le_rfl).1
  have hv := (h hc.1.le hc.2.le (hs.trans_le hss') hst).2
  have hv' := (h hc.1.le hc.2.le hs le_rfl).2
  rw [sub_self, Real.rpow_zero] at hu' hv'
  have h0 {ρ : ℝ} := gaussNorm_nonneg (c := c) (ρ := ρ) (apply_nonneg f)
    (x : RamifiedWittVector π A)
  simp only [IntervalLocalization.norm_mk', max_self, ← mul_div_assoc,
    max_mul_of_nonneg _ _ (h0.trans (le_max_left _ _))]
  refine ⟨u, v, huv, ?_, ?_, ?_, ?_⟩ <;> gcongr ?_ / _
  · exact hu.trans (by gcongr; exact le_max_left _ _)
  · exact hv.trans (by gcongr; exact le_max_right _ _)
  · exact max_le_max (hu.trans (by gcongr; exact le_max_left _ _))
      (hu'.trans (by gcongr; exact le_max_right _ _))
  · exact max_le_max (hv'.trans (by gcongr; exact le_max_left _ _))
      (hv.trans (by gcongr; exact le_max_right _ _))

/-- The splitting with a threshold for a fraction `x / πⁿ` on the overlap. -/
private theorem exists_restrict_sub_restrict_eq_coe {δ : ℝ} (hδ : 0 < δ)
    (w : L[hr.trans_le hrs, (hr.trans_le hrs).trans_le hss']) :
    ∃ (y : B[hr, (hr.trans_le hrs).trans_le hss'])
      (z : B[hr.trans_le hrs, ((hr.trans_le hrs).trans_le hss').trans_le hst]),
      intervalRingRestrict hpow hπ hc hr _ hrs hss' le_rfl y -
          intervalRingRestrict hpow hπ hc _ _ le_rfl hss' hst z = w ∧
        ‖intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl (hrs.trans hss') y‖ ≤
          δ ^ (r - s) * ‖w‖ ∧
        ‖intervalRingRestrict hpow hπ hc _ _ (hss'.trans hst) le_rfl le_rfl z‖ ≤
          δ ^ (t - s') * ‖w‖ ∧
        ‖y‖ ≤ max (δ ^ (r - s)) 1 * ‖w‖ ∧ ‖z‖ ≤ max 1 (δ ^ (t - s')) * ‖w‖ := by
  obtain ⟨x, m, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) w
  obtain ⟨u, v, rfl, h⟩ := exists_add_eq_norm_mk'_le hpow hc hr hrs hss' hst hδ x m
  refine ⟨(IsLocalization.mk' L[hr, (hr.trans_le hrs).trans_le hss'] u m : L[hr, _]),
    -(IsLocalization.mk' L[hr.trans_le hrs, ((hr.trans_le hrs).trans_le hss').trans_le hst] v m :
      L[hr.trans_le hrs, ((hr.trans_le hrs).trans_le hss').trans_le hst]), ?_, ?_⟩
  · rw [map_neg, sub_neg_eq_add, intervalRingRestrict_coe_mk', intervalRingRestrict_coe_mk',
      ← Completion.coe_add, IsLocalization.mk'_add_mk'_same]
  · simpa only [map_neg, norm_neg, intervalRingRestrict_coe_mk', Completion.norm_coe] using h

/-- **Splitting a function on the overlap of two annuli with a threshold.** Every function `w` on
the overlap is a difference of functions `y` and `z` on the two annuli, where the threshold `δ > 0`
controls the norms on the two outer circles: if `r < s`, then for large `δ` the function `y` is
small on the circle with exponent `r`, and if `s' < t`, then for small `δ` the function `z` is small
on the circle with exponent `t`. -/
theorem exists_intervalRingRestrict_sub_eq_norm_le_rpow {δ : ℝ} (hδ : 0 < δ)
    (w : B[hr.trans_le hrs, (hr.trans_le hrs).trans_le hss']) :
    ∃ (y : B[hr, (hr.trans_le hrs).trans_le hss'])
      (z : B[hr.trans_le hrs, ((hr.trans_le hrs).trans_le hss').trans_le hst]),
      intervalRingRestrict hpow hπ hc hr _ hrs hss' le_rfl y -
          intervalRingRestrict hpow hπ hc _ _ le_rfl hss' hst z = w ∧
        ‖intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl (hrs.trans hss') y‖ ≤
          δ ^ (r - s) * ‖w‖ ∧
        ‖intervalRingRestrict hpow hπ hc _ _ (hss'.trans hst) le_rfl le_rfl z‖ ≤
          δ ^ (t - s') * ‖w‖ ∧
        ‖y‖ ≤ max (δ ^ (r - s)) 1 * ‖w‖ ∧ ‖z‖ ≤ max 1 (δ ^ (t - s')) * ‖w‖ := by
  let g₁ := intervalRingRestrict hpow hπ hc hr ((hr.trans_le hrs).trans_le hss') hrs hss' le_rfl
  let g₂ := intervalRingRestrict hpow hπ hc (hr.trans_le hrs)
    (((hr.trans_le hrs).trans_le hss').trans_le hst) le_rfl hss' hst
  -- The difference of the two restrictions, as a map on the product with the maximum norm.
  let g := (AddMonoidHom.ofClass g₁).comp (.fst _ _) - (AddMonoidHom.ofClass g₂).comp (.snd _ _)
  have hg (y z) : g (y, z) = g₁ y - g₂ z := by simp [g]
  have hgc : Continuous g := by
    refine .congr (f := fun p ↦ g₁ p.1 - g₂ p.2) ?_ fun p ↦ (hg p.1 p.2).symm
    fun_prop
  have split := exists_restrict_sub_restrict_eq_coe (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
    hrs hss' hst hδ
  have hκ₁ : 0 < δ ^ (r - s) := by positivity
  have hκ₂ : 0 < δ ^ (t - s') := by positivity
  generalize δ ^ (r - s) = κ₁ at split hκ₁ ⊢
  generalize δ ^ (t - s') = κ₂ at split hκ₂ ⊢
  -- Split a fraction `x` near `w`, and lift the remainder `w - x`, which is as small as needed.
  obtain ⟨x, p, hp, hp', hxw⟩ := AddMonoidHom.exists_apply_eq_sub_coe_norm_le hgc (fun x ↦ by
    obtain ⟨y, z, h, -, -, hy, hz⟩ := split x
    exact ⟨(y, z), by rw [hg, h],
      (max_le_max hy hz).trans_eq (max_mul_of_nonneg _ _ (norm_nonneg x)).symm⟩) w
    (show 0 < min (min κ₁ κ₂) 1 by positivity)
  obtain ⟨y, z, h, hy, hz, hy', hz'⟩ := split x
  -- Both summands satisfy each of the bounds.
  have add_le {E : Type _} [SeminormedAddCommGroup E] [IsUltrametricDist E] {u v : E} {κ : ℝ}
      (hu : ‖u‖ ≤ κ * ‖x‖) (hv : ‖v‖ ≤ ‖p‖) (hκ : min (min κ₁ κ₂) 1 ≤ κ) :
      ‖u + v‖ ≤ κ * ‖w‖ := by
    have : 0 ≤ κ := le_trans (by positivity) hκ
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hu.trans (by gcongr)) (hv.trans (hp'.trans (by gcongr))))
  refine ⟨y + p.1, z + p.2, ?_, ?_, ?_, add_le hy' (norm_fst_le p) (by simp),
    add_le hz' (norm_snd_le p) (by simp)⟩
  · rw [← Prod.mk.eta (p := p), hg] at hp
    rw [map_add, map_add, add_sub_add_comm, h, hp, add_sub_cancel]
  · rw [map_add]
    exact add_le hy ((norm_intervalRingRestrict_le ..).trans (norm_fst_le p)) (by simp)
  · rw [map_add]
    exact add_le hz ((norm_intervalRingRestrict_le ..).trans (norm_snd_le p)) (by simp)

/-- **Every function on the overlap of two annuli is a difference of functions on the two annuli**
of at most the same norm. -/
theorem exists_intervalRingRestrict_sub_eq
    (w : B[hr.trans_le hrs, (hr.trans_le hrs).trans_le hss']) :
    ∃ (y : B[hr, (hr.trans_le hrs).trans_le hss'])
      (z : B[hr.trans_le hrs, ((hr.trans_le hrs).trans_le hss').trans_le hst]),
      intervalRingRestrict hpow hπ hc hr _ hrs hss' le_rfl y -
          intervalRingRestrict hpow hπ hc _ _ le_rfl hss' hst z = w ∧
        ‖y‖ ≤ ‖w‖ ∧ ‖z‖ ≤ ‖w‖ := by
  obtain ⟨y, z, h, -, -, hy, hz⟩ :=
    exists_intervalRingRestrict_sub_eq_norm_le_rpow hrs hss' hst one_pos w
  exact ⟨y, z, h, by simpa using hy, by simpa using hz⟩

variable (hpow hr) in
/-- The distance in an interval ring of two fractions with the same denominator. -/
private theorem dist_coe_mk' (hs : 0 < s) (a b : Wᵇ) (m : Submonoid.powers (algebraMap O Wᵇ π)) :
    dist ((IsLocalization.mk' L[hr, hs] a m : L[hr, hs]) : B[hr, hs])
        (IsLocalization.mk' L[hr, hs] b m : L[hr, hs]) =
      ‖IsLocalization.mk' L[hr, hs] (a - b) m‖ := by
  rw [Completion.dist_eq, dist_eq_norm, IsLocalization.mk'_sub_mk'_same]

/-- Functions on two annuli that agree on the overlap are approximated by the restrictions of a
function on the union. -/
private theorem exists_dist_intervalRingRestrict_lt
    {y : B[hr, (hr.trans_le hrs).trans_le hss']}
    {z : B[hr.trans_le hrs, ((hr.trans_le hrs).trans_le hss').trans_le hst]}
    (h : intervalRingRestrict hpow hπ hc hr _ hrs hss' le_rfl y =
      intervalRingRestrict hpow hπ hc _ _ le_rfl hss' hst z) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : B[hr, ((hr.trans_le hrs).trans_le hss').trans_le hst],
      dist y (intervalRingRestrict hpow hπ hc hr _ le_rfl (hrs.trans hss') hst x) < ε ∧
        dist z (intervalRingRestrict hpow hπ hc hr _ hrs (hss'.trans hst) le_rfl x) < ε := by
  -- Approximate `y` and `z` by fractions `a / πⁿ` and `b / πⁿ` with a common denominator.
  obtain ⟨y', hy⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe y ε hε
  obtain ⟨z', hz⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe z ε hε
  obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) y'
  obtain ⟨b, n, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) z'
  rw [← IsLocalization.mk'_cancel a m n] at hy
  rw [← IsLocalization.mk'_cancel b n m, mul_comm n m] at hz
  generalize a * (n : Wᵇ) = a at hy
  generalize b * (m : Wᵇ) = b at hz
  generalize m * n = m at hy hz
  -- Their difference is small on the overlap, because `y` and `z` agree there.
  have hab :
      ‖IsLocalization.mk' L[hr.trans_le hrs, (hr.trans_le hrs).trans_le hss'] (a - b) m‖ < ε := by
    rw [← dist_coe_mk' hpow (hr.trans_le hrs) ((hr.trans_le hrs).trans_le hss'),
      ← intervalRingRestrict_coe_mk' (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
        (hs := (hr.trans_le hrs).trans_le hss') hrs hss' le_rfl a m,
      ← intervalRingRestrict_coe_mk' (hpow := hpow) (hπ := hπ) (hc := hc)
        (hr := hr.trans_le hrs) (hs := ((hr.trans_le hrs).trans_le hss').trans_le hst)
        le_rfl hss' hst b m]
    refine (dist_triangle_max _ (intervalRingRestrict hpow hπ hc hr _ hrs hss' le_rfl y)
      _).trans_lt (max_lt ?_ ?_)
    · rw [dist_comm, dist_eq_norm, ← map_sub]
      exact (norm_intervalRingRestrict_le ..).trans_lt (by rwa [← dist_eq_norm])
    · rw [h, dist_eq_norm, ← map_sub]
      exact (norm_intervalRingRestrict_le ..).trans_lt (by rwa [← dist_eq_norm])
  -- Split the difference as `u + v`. Then `a - u = b + v` gives the approximation.
  obtain ⟨u, v, huv, -, -, hu, hv⟩ :=
    exists_add_eq_norm_mk'_le hpow hc hr hrs hss' hst one_pos (a - b) m
  simp only [Real.one_rpow, max_self, one_mul] at hu hv
  refine ⟨(IsLocalization.mk' L[hr, ((hr.trans_le hrs).trans_le hss').trans_le hst] (a - u) m :
    L[hr, ((hr.trans_le hrs).trans_le hss').trans_le hst]), ?_, ?_⟩ <;>
    rw [intervalRingRestrict_coe_mk']
  · refine (dist_triangle_max _ _ _).trans_lt (max_lt hy ?_)
    rw [dist_coe_mk', sub_sub_cancel]
    exact hu.trans_lt hab
  · refine (dist_triangle_max _ _ _).trans_lt (max_lt hz ?_)
    rw [dist_comm, dist_coe_mk', show a - u - b = v by linear_combination -huv]
    exact hv.trans_lt hab

/-- **Functions glue along the cover of an annulus by two overlapping annuli**: a function on
`[r, s']` and a function on `[s, t]` with the same restriction to `[s, s']` come from a unique
function on `[r, t]`. -/
theorem existsUnique_intervalRingRestrict_eq
    {y : B[hr, (hr.trans_le hrs).trans_le hss']}
    {z : B[hr.trans_le hrs, ((hr.trans_le hrs).trans_le hss').trans_le hst]}
    (h : intervalRingRestrict hpow hπ hc hr _ hrs hss' le_rfl y =
      intervalRingRestrict hpow hπ hc _ _ le_rfl hss' hst z) :
    ∃! x : B[hr, ((hr.trans_le hrs).trans_le hss').trans_le hst],
      intervalRingRestrict hpow hπ hc hr _ le_rfl (hrs.trans hss') hst x = y ∧
        intervalRingRestrict hpow hπ hc hr _ hrs (hss'.trans hst) le_rfl x = z := by
  -- The two restrictions form an isometry `ρ` into the product, whose range is closed.
  let ρ (x : B[hr, ((hr.trans_le hrs).trans_le hss').trans_le hst]) :=
    (intervalRingRestrict hpow hπ hc hr _ le_rfl (hrs.trans hss') hst x,
      intervalRingRestrict hpow hπ hc hr _ hrs (hss'.trans hst) le_rfl x)
  have hρ : Isometry ρ := .of_dist_eq fun x x' ↦ by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub,
      ← norm_eq_max_norm_intervalRingRestrict (hrs.trans hss') hst hrs (hss'.trans hst)]
  have hyz : (y, z) ∈ Set.range ρ := by
    rw [← hρ.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨x, hx⟩ := exists_dist_intervalRingRestrict_lt hrs hss' hst h hε
    exact ⟨x, max_lt hx.1 hx.2⟩
  obtain ⟨x, hx⟩ := hyz
  exact ⟨x, Prod.ext_iff.1 hx, fun x' hx' ↦ hρ.injective ((Prod.ext_iff.2 hx').trans hx.symm)⟩

/-- **Coprimality is local for the cover of an annulus by two overlapping annuli**: two functions
on `[r, t]` generate the unit ideal if and only if their restrictions to `[r, s']` and to `[s, t]`
do. -/
theorem isCoprime_intervalRing_iff
    {x y : B[hr, ((hr.trans_le hrs).trans_le hss').trans_le hst]} :
    IsCoprime x y ↔
      IsCoprime (intervalRingRestrict hpow hπ hc hr _ le_rfl (hrs.trans hss') hst x)
          (intervalRingRestrict hpow hπ hc hr _ le_rfl (hrs.trans hss') hst y) ∧
        IsCoprime (intervalRingRestrict hpow hπ hc hr _ hrs (hss'.trans hst) le_rfl x)
          (intervalRingRestrict hpow hπ hc hr _ hrs (hss'.trans hst) le_rfl y) := by
  have hs := hr.trans_le hrs
  have hs' := hs.trans_le hss'
  have ht := hs'.trans_le hst
  let g₁ := (intervalRingRestrict hpow hπ hc hr ht le_rfl (hrs.trans hss') hst).toRingHom
  let g₂ := (intervalRingRestrict hpow hπ hc hr ht hrs (hss'.trans hst) le_rfl).toRingHom
  refine ⟨fun h ↦ ⟨by simpa [g₁] using h.map g₁, by simpa [g₂] using h.map g₂⟩,
    fun ⟨⟨a₁, b₁, h₁⟩, a₂, b₂, h₂⟩ ↦ ?_⟩
  refine IsCoprime.of_map_of_forall_exists_sub_eq (g := g₁.prod g₂)
    (d₀ := (intervalRingRestrict hpow hπ hc hr hs' hrs hss' le_rfl).toRingHom.comp (.fst _ _))
    (d₁ := (intervalRingRestrict hpow hπ hc hs ht le_rfl hss' hst).toRingHom.comp (.snd _ _))
    ?_ ?_ ?_ ?_ ⟨(a₁, a₂), (b₁, b₂), by simp [Prod.ext_iff, g₁, g₂, h₁, h₂]⟩
  · intro x x' h
    refine (existsUnique_intervalRingRestrict_eq hrs hss' hst (by simp)).unique ?_ ⟨rfl, rfl⟩
    simpa [g₁, g₂] using h
  · ext x
    simp [g₁, g₂]
  · exact fun p hp ↦ (existsUnique_intervalRingRestrict_eq hrs hss' hst
      (by simpa using hp)).exists.imp fun _ h ↦ by simp [g₁, g₂, h]
  · intro w
    obtain ⟨y, z, h, -⟩ := exists_intervalRingRestrict_sub_eq hrs hss' hst w
    exact ⟨(y, z), by simpa using h⟩

end TauCeti.RamifiedWittVector
