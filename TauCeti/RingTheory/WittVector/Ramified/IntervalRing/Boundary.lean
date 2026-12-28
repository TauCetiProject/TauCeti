/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import Mathlib.Analysis.Normed.Group.ControlledClosure
import Mathlib.Analysis.Normed.Group.HomCompletion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The boundary of the fundamental annulus

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`. The Frobenius multiplies exponents by the
cardinality `q` of the residue field of `O`, so the closed annulus with exponents in `[r, q r]` is a
fundamental domain, whose two boundary circles are glued by the Frobenius. This gives two maps
`B_[r,q r] → B_[r,r]`: the restriction `ρ` to the inner circle, and the composite `φ` of the
restriction to the outer circle and the Frobenius. A Frobenius-invariant function on the whole
period domain is a function `x` on the fundamental annulus with `φ x = ρ x`.

This file proves the estimates for `ρ` and `φ` that are used to compute the cohomology of bundles
which are glued from the fundamental annulus: the two maps determine the norm, every function on
the boundary circle is a sum `φ a + ρ b` with control of `ρ a` and `φ b`, and the three circles
theorem holds across the Frobenius. The algebra `A` need not be perfect.

## Main definitions

* `TauCeti.RamifiedWittVector.boundaryRestrict`, `TauCeti.RamifiedWittVector.boundaryFrobenius`: the
  maps `ρ` and `φ`.

## Main results

* `TauCeti.RamifiedWittVector.norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius`: the norm of
  `B_[r,q r]` in terms of `ρ` and `φ`.
* `TauCeti.RamifiedWittVector.exists_boundaryFrobenius_add_boundaryRestrict_eq_norm_le`: the
  splitting of a function on the boundary circle.
* `TauCeti.RamifiedWittVector.norm_boundaryFrobenius_le_rpow_mul_rpow`: the three circles theorem
  across the Frobenius.
* `TauCeti.RamifiedWittVector.intervalRingMap_boundaryRestrict`,
  `TauCeti.RamifiedWittVector.intervalRingMap_boundaryFrobenius`: the two maps commute with changes
  of the coefficient algebra.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 5.2.9, for the splitting by the size of the coordinates.
* The formal proof of the splitting follows that of
  `TauCeti.RamifiedWittVector.exists_intervalRingRestrict_sub_eq` in
  `TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue`: split a fraction near the given
  function, and lift the small remainder. The norm formula is a case of
  `TauCeti.RamifiedWittVector.norm_eq_max_norm_intervalRingRestrict` in the same file.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r)

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The functions on the circle with exponent `r`. -/
local notation "B₀" => IntervalRing hpow hπ hc hr hr

/-- The functions on the fundamental annulus with exponents in `[r, q r]`. -/
local notation "B₁" => IntervalRing hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

/-- The exponents of the fundamental annulus are in order. -/
local notation "r≤qr" =>
  (le_mul_of_one_le_left (le_of_lt hr) (Iff.mpr Nat.one_le_cast Nat.card_pos) : r ≤ (q : ℝ) * r)

/-! ### The two boundary maps -/

/-- Restriction of functions on the fundamental annulus with exponents in `[r, q r]` to the boundary
circle with exponent `r`. -/
noncomputable def boundaryRestrict : B₁ →ₐ[O] B₀ :=
  (intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl r≤qr).restrictScalars O

/-- Restriction of functions on the fundamental annulus with exponents in `[r, q r]` to the boundary
circle with exponent `q r`, followed by the Frobenius to the circle with exponent `r`. -/
noncomputable def boundaryFrobenius : B₁ →ₐ[O] B₀ :=
  (intervalRingFrobenius hpow hπ hc hr hr).comp
    ((intervalRingRestrict hpow hπ hc hr _ r≤qr le_rfl le_rfl).restrictScalars O)

variable {hpow hπ hc hr}

theorem boundaryRestrict_apply (x : B₁) : boundaryRestrict hpow hπ hc hr x =
    intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl r≤qr x :=
  (rfl)

theorem boundaryFrobenius_apply (x : B₁) : boundaryFrobenius hpow hπ hc hr x =
    intervalRingFrobenius hpow hπ hc hr hr
      (intervalRingRestrict hpow hπ hc hr _ r≤qr le_rfl le_rfl x) :=
  (rfl)

/-- On bounded vectors, `boundaryRestrict` is the inclusion. -/
@[simp]
theorem boundaryRestrict_algebraMap (x : Wᵇ) :
    boundaryRestrict hpow hπ hc hr (algebraMap Wᵇ B₁ x) = algebraMap Wᵇ B₀ x := by
  simp [boundaryRestrict_apply]

/-- On bounded vectors, `boundaryFrobenius` is the Frobenius of ramified Witt vectors. -/
@[simp]
theorem boundaryFrobenius_algebraMap (x : Wᵇ) :
    boundaryFrobenius hpow hπ hc hr (algebraMap Wᵇ B₁ x) =
      algebraMap Wᵇ B₀ (boundedFrobenius _ _ hπ x) := by
  simp [boundaryFrobenius_apply]

theorem norm_boundaryRestrict_le (x : B₁) : ‖boundaryRestrict hpow hπ hc hr x‖ ≤ ‖x‖ :=
  norm_intervalRingRestrict_le ..

theorem norm_boundaryFrobenius_le (x : B₁) : ‖boundaryFrobenius hpow hπ hc hr x‖ ≤ ‖x‖ := by
  rw [boundaryFrobenius_apply, norm_intervalRingFrobenius]
  exact norm_intervalRingRestrict_le ..

@[fun_prop]
theorem continuous_boundaryRestrict : Continuous (boundaryRestrict hpow hπ hc hr) :=
  continuous_intervalRingRestrict ..

@[fun_prop]
theorem continuous_boundaryFrobenius : Continuous (boundaryFrobenius hpow hπ hc hr) :=
  (continuous_intervalRingFrobenius.comp (continuous_intervalRingRestrict r≤qr le_rfl le_rfl)).congr
    fun x ↦ (boundaryFrobenius_apply x).symm

/-- The norm of a function on the fundamental annulus is the maximum of the norms of its two images
on the boundary circle. -/
theorem norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius (x : B₁) :
    ‖x‖ = max ‖boundaryRestrict hpow hπ hc hr x‖ ‖boundaryFrobenius hpow hπ hc hr x‖ := by
  simpa only [boundaryRestrict_apply, boundaryFrobenius_apply, norm_intervalRingFrobenius] using
    norm_eq_max_norm_intervalRingRestrict le_rfl r≤qr r≤qr le_rfl x

/-! ### Splitting functions on the boundary circle -/

/-- The splitting of a fraction `x / πᵏ` on the boundary circle into the parts of `x` with large and
with small coordinates. -/
private theorem exists_boundaryFrobenius_add_boundaryRestrict_eq_coe {δ : ℝ} (hδ : 0 < δ)
    (y : IntervalLocalization hpow hπ hc hr hr) : ∃ a b : B₁,
      boundaryFrobenius hpow hπ hc hr a + boundaryRestrict hpow hπ hc hr b = y ∧
      ‖boundaryRestrict hpow hπ hc hr a‖ ≤ δ ^ (r / q - r) * ‖y‖ ∧
      ‖boundaryFrobenius hpow hπ hc hr b‖ ≤ δ ^ (q * r - r) * ‖y‖ ∧
      ‖a‖ ≤ max (δ ^ (r / q - r)) 1 * ‖y‖ ∧ ‖b‖ ≤ max 1 (δ ^ (q * r - r)) * ‖y‖ := by
  obtain ⟨x, ⟨_, k, rfl⟩, rfl⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) y
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  have hqr := mul_pos hq hr
  have hrq : r / q ≤ r := div_le_self hr.le (Nat.one_le_cast.2 Nat.card_pos)
  have hck := pow_pos hc.1 k
  obtain ⟨u, v, rfl, h⟩ := exists_add_eq_forall_gaussNorm_le _ _ hπ hδ x
  have hu := (h hc.1.le hc.2.le (div_pos hr hq) hrq).1
  have hu' := (h hc.1.le hc.2.le hr le_rfl).1
  have hv := (h hc.1.le hc.2.le hr r≤qr).2
  have hv' := (h hc.1.le hc.2.le hr le_rfl).2
  rw [sub_self, Real.rpow_zero] at hu' hv'
  -- The preimage of `u` under the Frobenius is `V u / π`.
  have hVu {s : ℝ} (hs : 0 < s) : gaussNorm f c s ((boundedVerschiebung _ _ hπ u : Wᵇ) : W A) /
      c ^ (k + 1) = gaussNorm f c (s / q) (u : W A) / c ^ k := by
    rw [coe_boundedVerschiebung, gaussNorm_verschiebung hc.1.le hs, pow_succ',
      mul_div_mul_left _ _ hc.1.ne']
  have hF : boundedFrobenius _ _ hπ (boundedVerschiebung _ _ hπ u) = algebraMap O Wᵇ π * u := by
    simp
  refine ⟨((IsLocalization.mk' (IntervalLocalization hpow hπ hc hr hqr)
      (boundedVerschiebung _ _ hπ u) (⟨algebraMap O Wᵇ π ^ (k + 1), k + 1, rfl⟩ :
        Submonoid.powers _) : IntervalLocalization hpow hπ hc hr _) : B₁),
    ((IsLocalization.mk' (IntervalLocalization hpow hπ hc hr hqr) v
      (⟨algebraMap O Wᵇ π ^ k, k, rfl⟩ : Submonoid.powers _) :
        IntervalLocalization hpow hπ hc hr _) : B₁), ?_⟩
  simp only [boundaryFrobenius_apply, boundaryRestrict_apply, norm_intervalRingFrobenius]
  simp only [intervalRingRestrict_coe_mk', intervalRingFrobenius_coe_mk', hF, Completion.norm_coe,
    IntervalLocalization.norm_mk', max_self, hVu hr]
  simp only [← max_div_div_right (pow_pos hc.1 _).le, hVu hr, hVu hqr,
    mul_div_cancel_left₀ _ hq.ne',
    max_mul_of_nonneg _ _ (div_nonneg (gaussNorm_nonneg (apply_nonneg f) _) hck.le),
    ← mul_div_assoc]
  refine ⟨?_, by gcongr, by gcongr, max_le_max (by gcongr) (by gcongr),
    max_le_max (by gcongr) (by gcongr)⟩
  rw [← Completion.coe_add, ← IsLocalization.mk'_add]
  exact congrArg _ (IsLocalization.mk'_eq_of_eq (by simp only [Submonoid.coe_mul]; ring))

/-- **Splitting a function on the boundary circle.** Every function `y` on the circle with exponent
`r` is the sum `φ a + ρ b` of the images of two functions on the fundamental annulus, where the
threshold `δ > 0` controls the sizes of `ρ a` and `φ b`: for large `δ`, the function `ρ a` is small,
and for small `δ`, the function `φ b` is small.

For a fraction `x / πᵏ` this is the splitting of the ramified Witt vector `x` into the part whose
coordinates satisfy `f xₙ ≥ δ ^ q ^ n` and the rest. -/
theorem exists_boundaryFrobenius_add_boundaryRestrict_eq_norm_le {δ : ℝ} (hδ : 0 < δ) (y : B₀) :
    ∃ a b : B₁, boundaryFrobenius hpow hπ hc hr a + boundaryRestrict hpow hπ hc hr b = y ∧
      ‖boundaryRestrict hpow hπ hc hr a‖ ≤ δ ^ (r / q - r) * ‖y‖ ∧
      ‖boundaryFrobenius hpow hπ hc hr b‖ ≤ δ ^ (q * r - r) * ‖y‖ ∧
      ‖a‖ ≤ max (δ ^ (r / q - r)) 1 * ‖y‖ ∧ ‖b‖ ≤ max 1 (δ ^ (q * r - r)) * ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, 0, by simp⟩
  have split := exists_boundaryFrobenius_add_boundaryRestrict_eq_coe hδ
    (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
  have hκ₁ : 0 < δ ^ (r / q - r) := by positivity
  have hκ₂ : 0 < δ ^ (q * r - r) := by positivity
  generalize δ ^ (r / q - r) = κ₁ at split hκ₁ ⊢
  generalize δ ^ (q * r - r) = κ₂ at split hκ₂ ⊢
  let g := AddMonoidHom.mkNormedAddGroupHom ((boundaryFrobenius hpow hπ hc hr : B₁ →+ B₀).coprod
      (boundaryRestrict hpow hπ hc hr : B₁ →+ B₀)) 1 fun p ↦ by
    rw [one_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le_max
      (norm_boundaryFrobenius_le _) (norm_boundaryRestrict_le _)
  have hg (p) : g p = boundaryFrobenius hpow hπ hc hr p.1 + boundaryRestrict hpow hπ hc hr p.2 :=
    rfl
  have lift (x : IntervalLocalization hpow hπ hc hr hr) :
      ∃ p, g p = NormedAddCommGroup.toCompl x ∧ ‖p‖ ≤ (max κ₁ 1 ⊔ max 1 κ₂) * ‖x‖ := by
    obtain ⟨a, b, h, -, -, ha, hb⟩ := split x
    exact ⟨(a, b), h, (max_le_max ha hb).trans_eq (max_mul_of_nonneg _ _ (norm_nonneg x)).symm⟩
  have hC : 0 < max κ₁ 1 ⊔ max 1 κ₂ := by positivity
  generalize max κ₁ 1 ⊔ max 1 κ₂ = C at lift hC
  -- Split a fraction `x` near `y`, and lift the remainder `y - x`, which is as small as needed.
  obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt y
    (show 0 < min (min κ₁ κ₂) 1 / (C + 1) * ‖y‖ by positivity)
  obtain ⟨p, hp, hpx⟩ := controlled_closure_range_of_complete NormedAddCommGroup.norm_toCompl hC
    one_pos lift (y - x) (NormedAddCommGroup.denseRange_toCompl _)
  rw [dist_eq_norm, div_mul_eq_mul_div, lt_div_iff₀' (by positivity)] at hx
  have hp' : ‖p‖ ≤ min (min κ₁ κ₂) 1 * ‖y‖ := hpx.trans hx.le
  have hxy : ‖x‖ ≤ ‖y‖ := by
    rw [← Completion.norm_coe]
    refine IsUltrametricDist.norm_le_of_norm_sub_le le_rfl ((norm_sub_rev _ _).trans_le ?_)
    refine (le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans (hx.le.trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg y) (min_le_right _ _)
  obtain ⟨a, b, h, ha, hb, ha', hb'⟩ := split x
  -- Both summands satisfy each of the bounds.
  have add_le {E : Type _} [SeminormedAddCommGroup E] [IsUltrametricDist E] {u v : E} {κ : ℝ}
      (hu : ‖u‖ ≤ κ * ‖x‖) (hv : ‖v‖ ≤ ‖p‖) (hκ : min (min κ₁ κ₂) 1 ≤ κ) :
      ‖u + v‖ ≤ κ * ‖y‖ := by
    have : 0 ≤ κ := le_trans (by positivity) hκ
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hu.trans (by gcongr)) (hv.trans (hp'.trans (by gcongr))))
  refine ⟨a + p.1, b + p.2, ?_, ?_, ?_, add_le ha' (norm_fst_le p) (by simp),
    add_le hb' (norm_snd_le p) (by simp)⟩
  · rw [hg] at hp
    rw [map_add, map_add, add_add_add_comm, h, hp, add_sub_cancel]
  · rw [map_add]
    exact add_le ha ((norm_boundaryRestrict_le _).trans (norm_fst_le p)) (by simp)
  · rw [map_add]
    exact add_le hb ((norm_boundaryFrobenius_le _).trans (norm_snd_le p)) (by simp)

/-! ### Three circles across the Frobenius -/

/-- **The three circles theorem across the Frobenius.** If `φ x = ρ z` for functions `x` and `z` on
the fundamental annulus, then the norm of this function on the boundary circle is at most the
geometric mean of the norms of `ρ x` and `φ z`, with weights `q / (q + 1)` and `1 / (q + 1)`.

The functions `x` and `Frobenius⁻¹ z` glue to a function on the annulus with exponents in
`[r, q² r]`, and `q r` is the mean of `r` and `q² r` with these weights. -/
theorem norm_boundaryFrobenius_le_rpow_mul_rpow {x z : B₁}
    (h : boundaryFrobenius hpow hπ hc hr x = boundaryRestrict hpow hπ hc hr z) :
    ‖boundaryFrobenius hpow hπ hc hr x‖ ≤
      ‖boundaryRestrict hpow hπ hc hr x‖ ^ (q / (q + 1) : ℝ) *
        ‖boundaryFrobenius hpow hπ hc hr z‖ ^ (1 / (q + 1) : ℝ) := by
  have h₀ : 0 < q * r := mul_pos (Nat.cast_pos.2 Nat.card_pos) hr
  have h₁ : 0 < q * (q * r) := mul_pos (Nat.cast_pos.2 Nat.card_pos) h₀
  have h₂ := r≤qr
  have h₃ : q * r ≤ q * (q * r) := by gcongr
  -- The three circles theorem for the exponents `r`, `q r` and `q² r`.
  have key (X : IntervalRing hpow hπ hc hr h₁) :
      ‖intervalRingRestrict hpow hπ hc hr h₁ h₂ le_rfl h₃ X‖ ≤
        ‖intervalRingRestrict hpow hπ hc hr h₁ le_rfl le_rfl (h₂.trans h₃) X‖ ^
            (q / (q + 1) : ℝ) *
          ‖intervalRingRestrict hpow hπ hc hr h₁ (h₂.trans h₃) le_rfl le_rfl X‖ ^
            (1 / (q + 1) : ℝ) := by
    induction X using Completion.induction_on with
    | hp =>
      refine isClosed_le (by fun_prop) (.mul ?_ ?_)
      · exact .rpow_const (by fun_prop) fun _ ↦ .inr (by positivity)
      · exact .rpow_const (by fun_prop) fun _ ↦ .inr (by positivity)
    | ih X =>
      obtain ⟨x, ⟨_, n, rfl⟩, rfl⟩ :=
        IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) X
      have hbdd {ρ : ℝ} (hρ : 0 < ρ) := hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ x.property
        hc.1.le hc.2.le hρ.le
      have hcn := pow_pos hc.1 n
      have h0 {ρ : ℝ} := gaussNorm_nonneg (c := c) (ρ := ρ) (apply_nonneg f) (x : W A)
      have hab : (q / (q + 1) + 1 / (q + 1) : ℝ) = 1 := by field_simp
      simp only [intervalRingRestrict_coe_mk', Completion.norm_coe, IntervalLocalization.norm_mk',
        max_self]
      rw [Real.div_rpow h0 hcn.le, Real.div_rpow h0 hcn.le, div_mul_div_comm, ← Real.rpow_add hcn,
        hab, Real.rpow_one]
      gcongr
      have := gaussNorm_le_rpow_mul_rpow_of_add_eq_one (apply_nonneg f) hc.1.le hr.le h₁.le
        (by positivity) (by positivity) hab (hbdd hr) (hbdd h₁)
      rwa [show (q / (q + 1) * r + 1 / (q + 1) * (q * (q * r)) : ℝ) = q * r by field_simp; ring]
        at this
  -- `z` gives a function on the annulus with exponents in `[q r, q² r]`, which glues with `x`.
  obtain ⟨z, rfl⟩ := (intervalRingFrobeniusEquiv hpow hπ hc hr h₀).surjective z
  simp only [boundaryFrobenius_apply, boundaryRestrict_apply, intervalRingFrobeniusEquiv_apply,
    intervalRingRestrict_intervalRingFrobenius, norm_intervalRingFrobenius] at h ⊢
  obtain ⟨X, ⟨rfl, rfl⟩, -⟩ := existsUnique_intervalRingRestrict_eq (hr := hr) h₂ le_rfl h₃
    ((intervalRingFrobeniusEquiv hpow hπ hc hr hr).injective
      (by simpa only [intervalRingFrobeniusEquiv_apply] using h))
  simpa only [intervalRingRestrict_intervalRingRestrict] using key X

/-! ### Functoriality in the coefficient algebra -/

section Map

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'} {hπ' : algebraMap O A' π = 0}
  {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a)

/-- Restriction to the boundary circle commutes with changes of the coefficient algebra. -/
theorem intervalRingMap_boundaryRestrict (x : B₁) :
    intervalRingMap hpow hπ hc hr hr hpow' hπ' g hg (boundaryRestrict hpow hπ hc hr x) =
      boundaryRestrict hpow' hπ' hc hr (intervalRingMap hpow hπ hc hr _ hpow' hπ' g hg x) := by
  simp only [boundaryRestrict_apply, intervalRingMap_intervalRingRestrict]

/-- The Frobenius to the boundary circle commutes with changes of the coefficient algebra. -/
theorem intervalRingMap_boundaryFrobenius (x : B₁) :
    intervalRingMap hpow hπ hc hr hr hpow' hπ' g hg (boundaryFrobenius hpow hπ hc hr x) =
      boundaryFrobenius hpow' hπ' hc hr (intervalRingMap hpow hπ hc hr _ hpow' hπ' g hg x) := by
  simp only [boundaryFrobenius_apply, intervalRingMap_intervalRingRestrict,
    intervalRingMap_intervalRingFrobenius]

end Map

end TauCeti.RamifiedWittVector
