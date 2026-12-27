/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.CyclicDifference
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import Mathlib.Analysis.Normed.Group.ControlledClosure
import Mathlib.Analysis.Normed.Group.HomCompletion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Normed.Group.TwistedDifference
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Cohomology of the standard bundles of nonzero slope

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`. The Frobenius multiplies exponents by the
cardinality `q` of the residue field of `O`, so the closed annulus with exponents in `[r, q r]` is a
fundamental domain, whose two boundary circles are glued by the Frobenius. This gives two maps
`B_[r,q r] → B_[r,r]`: the restriction `ρ` to the inner circle, and the composite `φ` of the
restriction to the outer circle and the Frobenius.

The standard bundle `𝒪(d / (n + 1))` of rank `n + 1` and degree `d` has on the fundamental annulus a
basis on which the Frobenius acts by a cyclic permutation matrix with one entry replaced by
`π ^ (-d)`. Its cohomology is the kernel and the cokernel of the map `F - 1 : B_[r,q r] ^ (n + 1) →
B_[r,r] ^ (n + 1)`, where `F x = (π ^ (-d) φ (x n), φ (x 0), …, φ (x (n - 1)))`. This file shows
that `F - 1` is surjective for `d > 0` and injective for `d < 0`. These are the statements
`H¹(X_S, 𝒪(λ)) = 0` for `λ > 0` and `H⁰(X_S, 𝒪(λ)) = 0` for `λ < 0`, for all slopes
`λ = d / (n + 1)`, in terms of the Banach rings of the annuli. The identification with the
cohomology of a vector bundle on the relative curve is not proved here.

## Proofs

Give the component of index `i` the weight `w ^ i`, where `w ^ (n + 1) = c ^ d` is the norm of
`π ^ d`.

* If `d > 0`, then `w < 1`. An element of `B_[r,r]` is a sum `φ a + ρ b`, where `a` comes
  from the large and `b` from the small coordinates of a ramified Witt vector. For a suitable
  threshold between the two, `ρ a` and `φ b` are so small that successive approximation applies
  (`AddMonoidHom.exists_forall_apply_eq_norm_le_of_cyclic`).
* If `d < 0`, then `w > 1`. If `φ x = ρ z`, then `x` and the preimage of `z` under the Frobenius
  glue to a function on the annulus with exponents in `[r, q² r]`, and the three circles theorem
  bounds `φ x` by `ρ x` and `φ z`. For the components of an element of the kernel, these bounds
  strictly improve every bound for the weighted norms on the boundary circle, so the element is
  zero.

The algebra `A` need not be perfect.

## Main definitions

* `TauCeti.RamifiedWittVector.boundaryRestrict`, `TauCeti.RamifiedWittVector.boundaryFrobenius`: the
  maps `ρ` and `φ`.
* `TauCeti.RamifiedWittVector.standardDifference`: the map `F - 1` for the standard bundle of rank
  `n + 1` and degree `d`.

## Main results

* `TauCeti.RamifiedWittVector.norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius`: the norm of
  `B_[r,q r]` in terms of `ρ` and `φ`.
* `TauCeti.RamifiedWittVector.exists_boundaryFrobenius_add_boundaryRestrict_eq_norm_le`: the
  splitting of a function on the boundary circle.
* `TauCeti.RamifiedWittVector.norm_boundaryFrobenius_le_rpow_mul_rpow`: the three circles theorem
  across the Frobenius.
* `TauCeti.RamifiedWittVector.standardDifference_surjective_of_pos`: `F - 1` is surjective for
  `d > 0`; `TauCeti.RamifiedWittVector.exists_forall_standardDifference_eq_norm_le_of_pos` bounds
  the preimages.
* `TauCeti.RamifiedWittVector.ker_standardDifference_eq_bot_of_neg`: `F - 1` is injective for
  `d < 0`.
* `TauCeti.RamifiedWittVector.boundaryFrobenius_sub_smul_boundaryRestrict_surjective`,
  `TauCeti.RamifiedWittVector.eq_zero_of_smul_boundaryFrobenius_eq_boundaryRestrict`: the two
  statements for the line bundles `𝒪(m)` and `𝒪(-m)` with `m > 0`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.5, for the statements.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 5.2.9, for the splitting by the size of the coordinates.
* The analogue in equal characteristic, for series over the punctured open unit disc, is in
  `TauCeti.RingTheory.Robba.PuncturedDisc.StandardCohomology`.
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
  refine le_antisymm ?_ (max_le (norm_boundaryRestrict_le x) (norm_boundaryFrobenius_le x))
  simp only [boundaryRestrict_apply, boundaryFrobenius_apply, norm_intervalRingFrobenius]
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨x, ⟨_, n, rfl⟩, rfl⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) x
    simp only [intervalRingRestrict_coe_mk', Completion.norm_coe, IntervalLocalization.norm_mk',
      max_self]
    rw [max_div_div_right (pow_pos hc.1 n).le]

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
  rw [boundaryFrobenius_apply, boundaryRestrict_apply, intervalRingFrobeniusEquiv_apply,
    intervalRingRestrict_intervalRingFrobenius, ← intervalRingFrobeniusEquiv_apply,
    ← intervalRingFrobeniusEquiv_apply] at h
  obtain ⟨X, ⟨hx, hz⟩, -⟩ := existsUnique_intervalRingRestrict_eq (hr := hr) h₂ le_rfl h₃
    ((intervalRingFrobeniusEquiv hpow hπ hc hr hr).injective h)
  rw [boundaryFrobenius_apply, boundaryRestrict_apply, boundaryFrobenius_apply,
    intervalRingFrobeniusEquiv_apply, intervalRingRestrict_intervalRingFrobenius,
    norm_intervalRingFrobenius, norm_intervalRingFrobenius, norm_intervalRingFrobenius, ← hx, ← hz,
    intervalRingRestrict_intervalRingRestrict, intervalRingRestrict_intervalRingRestrict,
    intervalRingRestrict_intervalRingRestrict]
  exact key X

/-! ### The Frobenius of the standard bundles -/

variable (hpow hπ hc hr) in
/-- **The map `F - 1` for the standard bundle `𝒪(d / (n + 1))`** of rank `n + 1` and degree `d`,
from functions on the fundamental annulus to functions on its boundary circle. It sends `x` to
`(π ^ (-d) φ (x n) - ρ (x 0), φ (x 0) - ρ (x 1), …, φ (x (n - 1)) - ρ (x n))`, where `φ` is
`boundaryFrobenius` and `ρ` is `boundaryRestrict`. -/
noncomputable def standardDifference (n : ℕ) (d : ℤ) :
    (Fin (n + 1) → B₁) →ₗ[O] (Fin (n + 1) → B₀) :=
  ((Module.End.cyclicDifference (1 : Module.End B₀ B₀)
      ((intervalRingUniformizer hpow hπ hc hr hr ^ (-d) : B₀ˣ) : B₀) n).restrictScalars O) ∘ₗ
      (boundaryFrobenius hpow hπ hc hr).toLinearMap.compLeft (Fin (n + 1)) -
    (boundaryRestrict hpow hπ hc hr).toLinearMap.compLeft (Fin (n + 1))

variable {n : ℕ} {d : ℤ}

@[simp]
theorem standardDifference_apply_zero (x : Fin (n + 1) → B₁) :
    standardDifference hpow hπ hc hr n d x 0 =
      ((intervalRingUniformizer hpow hπ hc hr hr ^ (-d) : B₀ˣ) : B₀) *
        boundaryFrobenius hpow hπ hc hr (x (Fin.last n)) -
          boundaryRestrict hpow hπ hc hr (x 0) := by
  simp [standardDifference]

@[simp]
theorem standardDifference_apply_succ (x : Fin (n + 1) → B₁) (i : Fin n) :
    standardDifference hpow hπ hc hr n d x i.succ =
      boundaryFrobenius hpow hπ hc hr (x i.castSucc) -
        boundaryRestrict hpow hπ hc hr (x i.succ) := by
  simp [standardDifference]

/-- The equations `F x = x` in components. -/
theorem mem_ker_standardDifference_iff {x : Fin (n + 1) → B₁} :
    x ∈ LinearMap.ker (standardDifference hpow hπ hc hr n d) ↔
      ((intervalRingUniformizer hpow hπ hc hr hr ^ (-d) : B₀ˣ) : B₀) *
          boundaryFrobenius hpow hπ hc hr (x (Fin.last n)) =
        boundaryRestrict hpow hπ hc hr (x 0) ∧
      ∀ i : Fin n, boundaryFrobenius hpow hπ hc hr (x i.castSucc) =
        boundaryRestrict hpow hπ hc hr (x i.succ) := by
  simp only [LinearMap.mem_ker, funext_iff, Fin.forall_fin_succ, Pi.zero_apply,
    standardDifference_apply_zero, standardDifference_apply_succ, sub_eq_zero]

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

/-- The map `F - 1` commutes with changes of the coefficient algebra. -/
theorem intervalRingMap_standardDifference (x : Fin (n + 1) → B₁) (i : Fin (n + 1)) :
    intervalRingMap hpow hπ hc hr hr hpow' hπ' g hg (standardDifference hpow hπ hc hr n d x i) =
      standardDifference hpow' hπ' hc hr n d
        (fun j ↦ intervalRingMap hpow hπ hc hr _ hpow' hπ' g hg (x j)) i := by
  induction i using Fin.cases <;>
    simp only [standardDifference_apply_zero, standardDifference_apply_succ, map_sub, map_mul,
      map_intervalRingUniformizer_zpow, intervalRingMap_boundaryRestrict,
      intervalRingMap_boundaryFrobenius]

end Map

/-! ### Positive slope -/

/-- The weight `w = c ^ (d / m)`, an `m`-th root of the norm of `πᵈ`. -/
private theorem exists_pow_eq_zpow {m : ℕ} (hm : m ≠ 0) (hc : c ∈ Set.Ioo 0 1) (d : ℤ) :
    ∃ w : ℝ, 0 < w ∧ w ^ m = c ^ d ∧ (0 < d → w < 1) ∧ (d < 0 → 1 < w) := by
  have hcd : 0 < c ^ d := zpow_pos hc.1 d
  exact ⟨(c ^ d) ^ (m : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hcd.le hm,
    fun hd ↦ Real.rpow_lt_one hcd.le (zpow_lt_one₀ hc.1 hc.2 hd) (by positivity),
    fun hd ↦ Real.one_lt_rpow (one_lt_zpow_of_neg₀ hc.1 hc.2 hd) (by positivity)⟩

/-- The choice of the threshold `δ` for the splitting of functions on the boundary circle. -/
private theorem exists_rpow_le {p w : ℝ} (hp : 1 < p) (hr : 0 < r) (hw : 0 < w) (hw1 : w < 1) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ w * δ ^ (r / p - r) ≤ θ ∧ δ ^ (p * r - r) ≤ θ * w := by
  have : 0 < p := one_pos.trans hp
  have : 0 < p - 1 := sub_pos.2 hp
  refine ⟨w ^ ((p + 1) / (2 * (p - 1)) / r), w ^ ((p - 1) / (2 * p)), by positivity, by positivity,
    Real.rpow_lt_one hw.le hw1 (by positivity), le_of_eq ?_, ?_⟩
  · have h1 : (p + 1) / (2 * (p - 1)) / r * (r / p - r) = (p - 1) / (2 * p) - 1 := by
      field_simp
      ring
    rw [← Real.rpow_mul hw.le, h1, Real.rpow_sub_one hw.ne', mul_div_cancel₀ _ hw.ne']
  · rw [← Real.rpow_mul hw.le, ← Real.rpow_add_one hw.ne']
    refine Real.rpow_le_rpow_of_exponent_ge hw hw1.le ?_
    have h1 : (p + 1) / (2 * (p - 1)) / r * (p * r - r) = (p - 1) / 2 + 1 := by
      field_simp
      ring
    rw [h1]
    gcongr
    linarith

/-- For `d > 0`, every vector on the boundary circle has a preimage under `F - 1` of norm at most a
fixed multiple of its norm. -/
theorem exists_forall_standardDifference_eq_norm_le_of_pos (n : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ y : Fin (n + 1) → B₀, ∃ x : Fin (n + 1) → B₁,
      standardDifference hpow hπ hc hr n d x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  have hcd : 0 < c ^ d := zpow_pos hc.1 d
  obtain ⟨w, hw, hwn, hw1, -⟩ := exists_pow_eq_zpow n.succ_ne_zero hc d
  obtain ⟨δ, θ, hδ, hθ0, hθ, h₁, h₂⟩ := exists_rpow_le
    (Nat.one_lt_cast.2 (Finite.one_lt_card (α := ResidueField O))) hr hw (hw1 hd)
  lift w to NNReal using hw.le
  lift θ to NNReal using hθ0.le
  lift δ to NNReal using hδ.le
  let π₁ := intervalRingUniformizer hpow hπ hc hr (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr :
    0 < q * r)
  refine AddMonoidHom.exists_forall_apply_eq_norm_le_of_cyclic
    (φ := (boundaryFrobenius hpow hπ hc hr : B₁ →+ B₀))
    (ρ := (boundaryRestrict hpow hπ hc hr : B₁ →+ B₀)) (μ := fun x ↦ ((π₁ ^ d : B₁ˣ) : B₁) * x)
    (ν := .mulLeft ((intervalRingUniformizer hpow hπ hc hr hr ^ (-d) : B₀ˣ) : B₀))
    (T := (standardDifference hpow hπ hc hr n d).toAddMonoidHom)
    (w := w) (θ := θ) (D := max (δ ^ (r / q - r)) 1 ⊔ max 1 (δ ^ (q * r - r)))
    (K := ⟨c ^ d, hcd.le⟩) continuous_boundaryFrobenius continuous_boundaryRestrict
    (fun x ↦ by simp) (fun x i ↦ by simp)
    (by exact_mod_cast hθ) (fun x ↦ ?_) (fun y ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ ?_) fun y ↦ ?_
  · simp [π₁, ← mul_assoc, ← Units.val_mul]
  · rw [AddMonoidHom.coe_mulLeft, norm_intervalRingUniformizer_zpow_mul, zpow_neg, ← hwn]
    simp
  · simp [hwn, π₁]
  · exact (norm_intervalRingUniformizer_zpow_mul ..).le
  · obtain ⟨a, b, h, ha, hb, ha', hb'⟩ :=
      exists_boundaryFrobenius_add_boundaryRestrict_eq_norm_le hδ y
    refine ⟨a, b, by simpa [← h] using by positivity, ?_, hb.trans (by gcongr), ha'.trans ?_,
      hb'.trans ?_⟩
    · refine ha.trans ?_
      gcongr
      rwa [NNReal.coe_inv, ← div_eq_mul_inv, le_div_iff₀' hw]
    · gcongr
      push_cast
      exact le_max_left _ _
    · gcongr
      push_cast
      exact le_max_right _ _

/-- **Vanishing of `H¹` in positive slope.** For `d > 0`, the map `F - 1` of the standard bundle
`𝒪(d / (n + 1))` is surjective. -/
theorem standardDifference_surjective_of_pos (hd : 0 < d) :
    Function.Surjective (standardDifference hpow hπ hc hr n d) := fun y ↦
  let ⟨_, hC⟩ := exists_forall_standardDifference_eq_norm_le_of_pos n hd
  let ⟨x, hx, _⟩ := hC y
  ⟨x, hx⟩

/-- **Vanishing of `H¹` for the line bundle `𝒪(m)`** with `m > 0`: every function on the boundary
circle is `φ x - π ^ m ρ x` for a function `x` on the fundamental annulus. -/
theorem boundaryFrobenius_sub_smul_boundaryRestrict_surjective {m : ℕ} (hm : 0 < m) :
    Function.Surjective fun x ↦
      boundaryFrobenius hpow hπ hc hr x - π ^ m • boundaryRestrict hpow hπ hc hr x := by
  intro y
  obtain ⟨x, hx⟩ := standardDifference_surjective_of_pos (n := 0) (Nat.cast_pos.2 hm)
    fun _ ↦ ((intervalRingUniformizer hpow hπ hc hr hr ^ (-m : ℤ) : B₀ˣ) : B₀) * y
  have h := congr(((intervalRingUniformizer hpow hπ hc hr hr ^ (m : ℤ) : B₀ˣ) : B₀) * $hx 0)
  refine ⟨x 0, ?_⟩
  rw [standardDifference_apply_zero, mul_sub, ← mul_assoc, ← mul_assoc, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul, one_mul] at h
  simpa [Algebra.smul_def] using h

/-! ### Negative slope -/

private theorem mul_pow_rpow_mul_mul_pow_rpow {M w a b : ℝ} (hM : 0 ≤ M) (hw : 0 < w) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (k : ℕ) :
    (M * w ^ k) ^ a * (M * w ^ (k + 2)) ^ b = w ^ (2 * b - 1) * M * w ^ (k + 1) := by
  have h : w ^ (2 * b) = (w ^ 2) ^ b := by rw [Real.rpow_mul hw.le]; norm_cast
  rw [pow_add, ← mul_assoc, Real.mul_rpow (y := w ^ 2) (by positivity) (by positivity), ← mul_assoc,
    ← Real.rpow_add_of_nonneg (by positivity) ha hb, hab, Real.rpow_one,
    Real.rpow_sub_one hw.ne', h]
  field_simp
  ring

/-- A cyclic system of log-convexity inequalities with a weight `w > 1` has only the zero solution.
-/
private theorem eq_zero_of_cyclic_le_rpow_mul_rpow {N P : Fin (n + 1) → ℝ} {w a b : ℝ}
    (hN : ∀ i, 0 ≤ N i) (hw : 1 < w) (hb : 0 ≤ b) (hab : a + b = 1) (hb2 : 2 * b < 1)
    (h0 : P (Fin.last n) = w ^ (n + 1) * N 0)
    (hs : ∀ i : Fin n, P i.castSucc = N i.succ)
    (h0' : P (Fin.last n) ≤ N (Fin.last n) ^ a * (w ^ (n + 1) * P 0) ^ b)
    (hs' : ∀ i : Fin n, P i.castSucc ≤ N i.castSucc ^ a * P i.succ ^ b) (i : Fin (n + 1)) :
    N i = 0 := by
  have hw0 : 0 < w := one_pos.trans hw
  have ha : 0 ≤ a := by linarith
  have hP (i : Fin (n + 1)) : 0 ≤ P i := by
    induction i using Fin.lastCases with
    | last => exact h0 ▸ mul_nonneg (by positivity) (hN 0)
    | cast i => exact hs i ▸ hN _
  -- If `N i ≤ M wⁱ` for all `i`, then the same holds with `M` replaced by `w ^ (2 b - 1) M`.
  have key {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, N i ≤ M * w ^ (i : ℕ)) (i : Fin (n + 1)) :
      N i ≤ w ^ (2 * b - 1) * M * w ^ (i : ℕ) := by
    have hPle (i : Fin (n + 1)) : P i ≤ M * w ^ ((i : ℕ) + 1) := by
      induction i using Fin.lastCases with
      | last =>
        rw [h0, mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa using h 0) (by positivity)
      | cast i => simpa [hs] using h i.succ
    have hPle' (i : Fin (n + 1)) : P i ≤ w ^ (2 * b - 1) * M * w ^ ((i : ℕ) + 1) := by
      rw [← mul_pow_rpow_mul_mul_pow_rpow hM hw0 ha hb hab]
      induction i using Fin.lastCases with
      | last =>
        have : w ^ (n + 1) * P 0 ≤ M * w ^ (n + 2) :=
          (mul_le_mul_of_nonneg_left (hPle 0) (by positivity)).trans_eq (by simp; ring)
        exact h0'.trans (mul_le_mul (Real.rpow_le_rpow (hN _) (h _) ha)
          (Real.rpow_le_rpow (mul_nonneg (by positivity) (hP 0)) this hb)
          (Real.rpow_nonneg (mul_nonneg (by positivity) (hP 0)) _) (by positivity))
      | cast i =>
        exact (hs' i).trans (mul_le_mul (Real.rpow_le_rpow (hN _) (h _) ha)
          (Real.rpow_le_rpow (hP _) (by simpa [add_assoc] using hPle i.succ) hb)
          (Real.rpow_nonneg (hP _) _) (by positivity))
    induction i using Fin.cases with
    | zero =>
      refine le_of_mul_le_mul_left ?_ (pow_pos hw0 (n + 1))
      rw [← h0]
      exact (hPle' _).trans_eq (by simp; ring)
    | succ i => simpa [← hs] using hPle' i.castSucc
  -- Apply this to the least such `M`.
  obtain ⟨j, hj⟩ := Finite.exists_max fun i ↦ N i / w ^ (i : ℕ)
  have hM : 0 ≤ N j / w ^ (j : ℕ) := div_nonneg (hN j) (by positivity)
  have hj' := key hM (fun i ↦ (div_le_iff₀ (by positivity)).1 (hj i)) j
  rw [← div_le_iff₀ (by positivity)] at hj'
  have hβ : w ^ (2 * b - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hw (by linarith)
  have hj0 : N j / w ^ (j : ℕ) = 0 := by nlinarith
  refine (hN i).antisymm' ?_
  simpa [hj0] using (div_le_iff₀ (by positivity)).1 (hj i)

/-- **Vanishing of `H⁰` in negative slope.** For `d < 0`, the map `F - 1` of the standard bundle
`𝒪(d / (n + 1))` is injective. -/
theorem ker_standardDifference_eq_bot_of_neg (hd : d < 0) :
    LinearMap.ker (standardDifference hpow hπ hc hr n d) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨h0, hs⟩ := mem_ker_standardDifference_iff.1 hx
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  obtain ⟨w, -, hwn, -, hw⟩ := exists_pow_eq_zpow n.succ_ne_zero hc d
  let π₁ := intervalRingUniformizer hpow hπ hc hr (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr :
    0 < q * r)
  have h0' : boundaryFrobenius hpow hπ hc hr (x (Fin.last n)) =
      boundaryRestrict hpow hπ hc hr (((π₁ ^ d : B₁ˣ) : B₁) * x 0) := by
    rw [map_mul, ← h0]
    simp [π₁, ← mul_assoc, ← Units.val_mul]
  have hN := eq_zero_of_cyclic_le_rpow_mul_rpow
    (N := fun i ↦ ‖boundaryRestrict hpow hπ hc hr (x i)‖)
    (P := fun i ↦ ‖boundaryFrobenius hpow hπ hc hr (x i)‖) (fun _ ↦ norm_nonneg _)
    (hw hd) (a := q / (q + 1)) (b := 1 / (q + 1)) (by positivity) (by field_simp)
    (by rw [mul_one_div, div_lt_one (by positivity)]; linarith)
    (by simp [h0', hwn, π₁]) (fun i ↦ by simp [hs])
    (by simpa [hwn, π₁] using norm_boundaryFrobenius_le_rpow_mul_rpow h0')
    (fun i ↦ norm_boundaryFrobenius_le_rpow_mul_rpow (hs i))
  replace hN (i : Fin (n + 1)) : boundaryRestrict hpow hπ hc hr (x i) = 0 := norm_eq_zero.1 (hN i)
  funext i
  rw [Pi.zero_apply, ← norm_eq_zero, norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius, hN,
    norm_zero, max_eq_left_iff, norm_le_zero_iff]
  induction i using Fin.lastCases with
  | last => simp [h0', hN]
  | cast i => rw [hs, hN]

/-- **Vanishing of `H⁰` for the line bundle `𝒪(-m)`** with `m > 0`: the equation `π ^ m φ x = ρ x`
for a function `x` on the fundamental annulus has only the zero solution. -/
theorem eq_zero_of_smul_boundaryFrobenius_eq_boundaryRestrict {m : ℕ} (hm : 0 < m) {x : B₁}
    (h : π ^ m • boundaryFrobenius hpow hπ hc hr x = boundaryRestrict hpow hπ hc hr x) :
    x = 0 := by
  have hx : (fun _ ↦ x) ∈ LinearMap.ker (standardDifference hpow hπ hc hr 0 (-m)) :=
    mem_ker_standardDifference_iff.2 ⟨by simpa [Algebra.smul_def] using h, fun i ↦ i.elim0⟩
  rw [ker_standardDifference_eq_bot_of_neg (by simpa using hm), Submodule.mem_bot] at hx
  exact congrFun hx 0

end TauCeti.RamifiedWittVector
