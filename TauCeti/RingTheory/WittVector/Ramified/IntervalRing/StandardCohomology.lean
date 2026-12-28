/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.CyclicDifference
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Algebra.Group.TwistedPeriodic
import TauCeti.Analysis.Convex.Sequence.LogConvex
import TauCeti.Analysis.Normed.Group.TwistedDifference
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Vanishing of the cohomology of cyclic Frobenius modules of nonzero slope

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`. The closed annulus with exponents in `[r, q r]`
is a fundamental domain for the Frobenius, where `q` is the cardinality of the residue field of `O`.
Let `ρ, φ : B_[r,q r] → B_[r,r]` be the restriction to the inner boundary circle and the Frobenius
on the outer one (`TauCeti.RamifiedWittVector.boundaryRestrict`,
`TauCeti.RamifiedWittVector.boundaryFrobenius`).

The *cyclic Frobenius module* of rank `n + 1` and degree `d` has on the fundamental annulus a basis
on which the Frobenius acts by a cyclic permutation matrix with one entry replaced by `π ^ (-d)`.
Its cohomology is the kernel and the cokernel of the map `F - 1 : B_[r,q r] ^ (n + 1) →
B_[r,r] ^ (n + 1)`, where `F x = (π ^ (-d) φ (x n), φ (x 0), …, φ (x (n - 1)))`. This file shows
that `F - 1` is surjective for `d > 0` and injective for `d < 0`, for every rank.

If `(A, A⁺)` is a perfectoid Tate pair, `S = Spa(A, A⁺)` and `d` and `n + 1` are coprime, then the
cyclic module is the one of the standard bundle `𝒪(λ)` of slope `λ = d / (n + 1)` on the relative
Fargues–Fontaine curve `X_S`, and these are the statements `H¹(X_S, 𝒪(λ)) = 0` for `λ > 0` and
`H⁰(X_S, 𝒪(λ)) = 0` for `λ < 0` in terms of the Banach rings of the annuli. Without coprimality the
rank of the cyclic module is a proper multiple of the rank of `𝒪(λ)`. The results below hold for
every `A` as above, for which there need not be a curve. The identification with the cohomology of a
vector bundle on the relative curve is not proved here.

## Proofs

* If `d > 0`, give the component of index `i` the weight `w ^ i`, where `w ^ (n + 1) = c ^ d` is the
  norm of `π ^ d`. Then `w < 1`. An element of `B_[r,r]` is a sum `φ a + ρ b`, where `a` comes
  from the large and `b` from the small coordinates of a ramified Witt vector. For a suitable
  threshold between the two, `ρ a` and `φ b` are so small that successive approximation applies
  (`AddMonoidHom.exists_forall_apply_eq_norm_le_of_cyclic`).
* If `d < 0`, an element `x` of the kernel extends to a sequence `X` in `B_[r,q r]` with
  `X (k + n + 1) = π ^ d X k` and `φ (X k) = ρ (X (k + 1))`. By the three circles theorem
  (`TauCeti.RamifiedWittVector.norm_boundaryFrobenius_le_rpow_mul_rpow`), the norms of `ρ (X k)`
  satisfy a weighted log-convexity condition. They are multiplied by `c ^ d > 1` over a period, so
  they are zero (`TauCeti.eq_zero_of_le_rpow_mul_rpow_of_add_eq_mul`).

The algebra `A` need not be perfect.

## Main definitions

* `TauCeti.RamifiedWittVector.standardDifference`: the map `F - 1` for the cyclic Frobenius module
  of rank `n + 1` and degree `d`.

## Main results

* `TauCeti.RamifiedWittVector.standardDifference_surjective_of_pos`: `F - 1` is surjective for
  `d > 0`; `TauCeti.RamifiedWittVector.exists_forall_standardDifference_eq_norm_le_of_pos` bounds
  the preimages.
* `TauCeti.RamifiedWittVector.ker_standardDifference_eq_bot_of_neg`: `F - 1` is injective for
  `d < 0`.
* `TauCeti.RamifiedWittVector.boundaryFrobenius_sub_smul_boundaryRestrict_surjective`,
  `TauCeti.RamifiedWittVector.eq_zero_of_smul_boundaryFrobenius_eq_boundaryRestrict`: the two
  statements for rank one and the degrees `m` and `-m` with `m > 0`, which correspond to the line
  bundles `𝒪(m)` and `𝒪(-m)`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.5, for the statements.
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

/-- The functions on the circle with exponent `r`. -/
local notation "B₀" => IntervalRing hpow hπ hc hr hr

/-- The functions on the fundamental annulus with exponents in `[r, q r]`. -/
local notation "B₁" => IntervalRing hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

/-! ### The Frobenius of the cyclic modules -/

/-- **The map `F - 1` for the cyclic Frobenius module of rank `n + 1` and degree `d`**, from
functions on the fundamental annulus to functions on its boundary circle. It sends `x` to
`(π ^ (-d) φ (x n) - ρ (x 0), φ (x 0) - ρ (x 1), …, φ (x (n - 1)) - ρ (x n))`, where `φ` is
`boundaryFrobenius` and `ρ` is `boundaryRestrict`. If `(A, A⁺)` is a perfectoid Tate pair and `d`
and `n + 1` are coprime, this is the module of the standard bundle `𝒪(d / (n + 1))` on the relative
Fargues–Fontaine curve of `Spa(A, A⁺)`. -/
noncomputable def standardDifference (n : ℕ) (d : ℤ) :
    (Fin (n + 1) → B₁) →ₗ[O] (Fin (n + 1) → B₀) :=
  ((Module.End.cyclicDifference (1 : Module.End B₀ B₀)
      ((intervalRingUniformizer hpow hπ hc hr hr ^ (-d) : B₀ˣ) : B₀) n).restrictScalars O) ∘ₗ
      (boundaryFrobenius hpow hπ hc hr).toLinearMap.compLeft (Fin (n + 1)) -
    (boundaryRestrict hpow hπ hc hr).toLinearMap.compLeft (Fin (n + 1))

variable {hpow hπ hc hr} {n : ℕ} {d : ℤ}

/-- The map `F - 1` in terms of `Module.End.cyclicDifference` on the boundary circle. -/
theorem standardDifference_def :
    standardDifference hpow hπ hc hr n d =
      ((Module.End.cyclicDifference (1 : Module.End B₀ B₀)
          ((intervalRingUniformizer hpow hπ hc hr hr ^ (-d) : B₀ˣ) : B₀) n).restrictScalars O) ∘ₗ
          (boundaryFrobenius hpow hπ hc hr).toLinearMap.compLeft (Fin (n + 1)) -
        (boundaryRestrict hpow hπ hc hr).toLinearMap.compLeft (Fin (n + 1)) :=
  (rfl)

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

@[fun_prop]
theorem continuous_standardDifference : Continuous (standardDifference hpow hπ hc hr n d) := by
  refine continuous_pi fun i ↦ ?_
  induction i using Fin.cases <;>
    simp only [standardDifference_apply_zero, standardDifference_apply_succ] <;> fun_prop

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
private theorem exists_pow_eq_zpow {m : ℕ} (hm : m ≠ 0) (hc : c ∈ Set.Ioo 0 1) (hd : 0 < d) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ w ^ m = c ^ d := by
  have hcd : 0 < c ^ d := zpow_pos hc.1 d
  exact ⟨(c ^ d) ^ (m : ℝ)⁻¹, by positivity,
    Real.rpow_lt_one hcd.le (zpow_lt_one₀ hc.1 hc.2 hd) (by positivity),
    Real.rpow_inv_natCast_pow hcd.le hm⟩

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
  obtain ⟨w, hw, hw1, hwn⟩ := exists_pow_eq_zpow n.succ_ne_zero hc hd
  obtain ⟨δ, θ, hδ, hθ0, hθ, h₁, h₂⟩ := exists_rpow_le
    (Nat.one_lt_cast.2 (Finite.one_lt_card (α := ResidueField O))) hr hw hw1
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
    (K := ⟨c ^ d, hcd.le⟩) continuous_standardDifference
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

/-- **Vanishing of `H¹` in positive slope.** For `d > 0`, the map `F - 1` of the cyclic Frobenius
module of rank `n + 1` and degree `d` is surjective. -/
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
  simp only [standardDifference_apply_zero, mul_sub, zpow_neg, Units.mul_inv_cancel_left] at h
  simpa [Algebra.smul_def] using h

/-! ### Negative slope -/

/-- The components of an element of the kernel of `F - 1` extend to a sequence `X` which satisfies
`φ (X k) = ρ (X (k + 1))` for all `k` and is multiplied by `π ^ d` over a period `n + 1`. -/
private theorem exists_seq_of_mem_ker_standardDifference {x : Fin (n + 1) → B₁}
    (hx : x ∈ LinearMap.ker (standardDifference hpow hπ hc hr n d)) : ∃ X : ℕ → B₁,
      (∀ i : Fin (n + 1), X i = x i) ∧
      (∀ k, X (k + (n + 1)) = ((intervalRingUniformizer hpow hπ hc hr
        (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r) ^ d : B₁ˣ) : B₁) * X k) ∧
      ∀ k, boundaryFrobenius hpow hπ hc hr (X k) = boundaryRestrict hpow hπ hc hr (X (k + 1)) := by
  let θ₁ := DistribMulAction.toAddEquiv B₁ (intervalRingUniformizer hpow hπ hc hr
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r) ^ (-d))
  let θ₀ := DistribMulAction.toAddEquiv B₀ (intervalRingUniformizer hpow hπ hc hr hr ^ (-d))
  -- `O`-algebra maps `B₁ → B₀` intertwine the multiplications by `π ^ (-d)`.
  have hθ (g : B₁ →ₐ[O] B₀) (y : B₁) : θ₀ (g y) = g (θ₁ y) := by
    simp only [θ₀, θ₁, DistribMulAction.toAddEquiv_apply, Units.smul_def, smul_eq_mul, map_mul,
      map_intervalRingUniformizer_zpow]
  -- Extend `x` to a sequence `X` indexed by `ℤ` with `π ^ (-d) X (k + (n + 1)) = X k`.
  obtain ⟨⟨X, hX⟩, rfl⟩ := (θ₁.twistedPeriodicEquiv (n + 1)).surjective x
  rw [AddEquiv.mem_twistedPeriodic_iff] at hX
  obtain ⟨h0, hs⟩ := mem_ker_standardDifference_iff.1 hx
  simp only [AddEquiv.twistedPeriodicEquiv_apply] at h0 hs ⊢
  -- The two sequences on the boundary circle agree, because they do so over one period.
  have hφρ : (⟨fun k ↦ boundaryFrobenius hpow hπ hc hr (X k), AddEquiv.mem_twistedPeriodic_iff.2
        fun k ↦ by rw [hθ, hX]⟩ : θ₀.twistedPeriodic (n + 1)) =
      ⟨fun k ↦ boundaryRestrict hpow hπ hc hr (X (k + 1)), AddEquiv.mem_twistedPeriodic_iff.2
        fun k ↦ by rw [hθ, add_right_comm, hX]⟩ := by
    refine (θ₀.twistedPeriodicEquiv (n + 1)).injective (funext fun i ↦ ?_)
    simp only [AddEquiv.twistedPeriodicEquiv_apply]
    induction i using Fin.lastCases with
    | last =>
      have h := hX 0
      rw [zero_add, Nat.cast_add_one] at h
      refine θ₀.injective ?_
      rw [Fin.val_last, hθ (boundaryRestrict hpow hπ hc hr), h]
      simpa [θ₀, Units.smul_def] using h0
    | cast i => simpa using hs i
  refine ⟨fun k ↦ X k, fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ by
    simpa using congrFun (congrArg Subtype.val hφρ) (k : ℤ)⟩
  have h := hX k
  rw [DistribMulAction.toAddEquiv_apply, zpow_neg, inv_smul_eq_iff, Units.smul_def,
    smul_eq_mul] at h
  exact_mod_cast h

/-- **Vanishing of `H⁰` in negative slope.** For `d < 0`, the map `F - 1` of the cyclic Frobenius
module of rank `n + 1` and degree `d` is injective. -/
theorem ker_standardDifference_eq_bot_of_neg (hd : d < 0) :
    LinearMap.ker (standardDifference hpow hπ hc hr n d) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨X, hXx, hper, hX⟩ := exists_seq_of_mem_ker_standardDifference hx
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hN (k : ℕ) : ‖boundaryRestrict hpow hπ hc hr (X k)‖ = 0 :=
    eq_zero_of_le_rpow_mul_rpow_of_add_eq_mul (x := fun k ↦ ‖boundaryRestrict hpow hπ hc hr (X k)‖)
      (m := n + 1) (a := q / (q + 1)) (b := 1 / (q + 1)) (fun _ ↦ norm_nonneg _)
      (one_lt_zpow_of_neg₀ hc.1 hc.2 hd) (by field_simp)
      (one_div_lt_one_div_of_lt two_pos (by linarith))
      (fun k ↦ by
        have h := norm_boundaryFrobenius_le_rpow_mul_rpow (hX k)
        rwa [hX k, hX (k + 1)] at h)
      (fun k ↦ by simp [hper]) k
  funext i
  rw [Pi.zero_apply, ← norm_eq_zero, ← hXx,
    norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius, hX, hN, hN, max_self]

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
