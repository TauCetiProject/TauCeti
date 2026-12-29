/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.RationalPowers
public import TauCeti.RingTheory.Perfectoid.Sousperfectoid
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.PrimePower
import TauCeti.RingTheory.Perfect.Basic

/-!
# The ramified interval rings are sousperfectoid

Let `A` be a perfect algebra over the residue field of `O`, with a power-multiplicative seminorm
`f`, and let `B_[r,s]` be the interval ring of the ramified Witt vectors of `A`. The ring `B_[r,s]`
itself is not perfectoid, since `π` has no `p`-th root in it. This file proves that the ring
`B_[r,s]⟨π ^ ℚ⟩` obtained by adjoining all rational powers of `π`
(`TauCeti.RationalPowersCompletion`) is perfectoid. The coefficient of `π ^ 0` is a continuous
`B_[r,s]`-linear retraction of it onto `B_[r,s]`, which is therefore sousperfectoid. The ring `O`
may have mixed or equal characteristic, and `A` need be neither complete nor a field.

The proof uses that the finite sums `∑ [aᵢ] π ^ e(i)`, with distinct rational exponents `e(i)`, are
dense, and that there is no cancellation in them: the norm of such a sum is the largest norm of its
terms. For integral exponents this holds because the coordinates of the Witt vector `∑ πⁿ [aₙ]` are
the `aₙ ^ qⁿ`, and it is the coefficient maps that reduce rational exponents to integral ones.
Modulo `p`, which is a multiple of `π`, the `p`-th power of such a sum is the sum of the
`[aᵢ ^ p] π ^ (p e(i))`. Hence the norm is power-multiplicative, and every element of the unit ball
is a `p`-th power up to a multiple of `π`.

## Main definitions

* `TauCeti.RamifiedWittVector.PerfectoidIntervalRing`: the ring `B_[r,s]⟨π ^ ℚ⟩`.

## Main results

* `TauCeti.RamifiedWittVector.isPerfectoidTateRing_perfectoidIntervalRing`: `B_[r,s]⟨π ^ ℚ⟩` is a
  perfectoid Tate ring.
* `TauCeti.RamifiedWittVector.isSousperfectoid_intervalRing`: `B_[r,s]` is sousperfectoid.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.1.1.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.3.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace TauCeti.Huber TauCeti.Perfectoid

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s)

local notation "W" => RamifiedWittVector π

local notation "q" => Nat.card (ResidueField O)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

local notation "B" => IntervalRing hpow hπ hc hr hs

/-! ### Finite sums of Teichmüller representatives -/

/-- The Teichmüller representatives in `B_[r,s]`. -/
private noncomputable def teich : A →* B :=
  (algebraMap Wᵇ B : Wᵇ →* B).comp (boundedTeichmuller _ _ hπ)

local notation "τ" => teich hpow hπ hc hr hs

private theorem norm_teich (a : A) : ‖τ a‖ = max (f a ^ r) (f a ^ s) :=
  norm_teichmuller_intervalRing hpow hπ hc hr hs a

private theorem norm_teich_pow (a : A) {n : ℕ} (hn : 1 ≤ n) : ‖τ (a ^ n)‖ = ‖τ a‖ ^ n := by
  rw [map_pow]
  exact isPowMul_norm_intervalRing hpow hπ hc hr hs _ hn

private theorem teich_zero : τ 0 = 0 := by
  rw [← norm_eq_zero, norm_teich, map_zero, Real.zero_rpow hr.ne', Real.zero_rpow hs.ne', max_self]

/-- `πⁱ [a] = Vⁱ [a ^ qⁱ]`. -/
private theorem algebraMap_pow_mul_teich (i : ℕ) (a : A) :
    algebraMap O B π ^ i * τ a = algebraMap Wᵇ B
      ((boundedVerschiebung _ _ hπ ^ i) (boundedTeichmuller _ _ hπ (a ^ q ^ i))) := by
  have h : (boundedVerschiebung _ _ hπ ^ i) (boundedTeichmuller _ _ hπ (a ^ q ^ i)) =
      algebraMap O Wᵇ π ^ i * boundedTeichmuller _ _ hπ a := Subtype.ext <| by
    rw [coe_boundedVerschiebung_pow, coe_boundedTeichmuller, ← frobenius_pow_teichmuller,
      verschiebung_pow_frobenius_pow hπ]
    simp
  rw [h, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  rfl

/-- In a finite sum `∑ πⁱ [aᵢ]`, no term is larger than the sum. -/
private theorem norm_term_le_norm_sum_range (n : ℕ) (a : ℕ → A) {m : ℕ} (hm : m < n) :
    ‖algebraMap O B π ^ m * τ (a m)‖ ≤ ‖∑ i ∈ Finset.range n, algebraMap O B π ^ i * τ (a i)‖ := by
  set y : Wᵇ := ∑ i ∈ Finset.range n,
    (boundedVerschiebung _ _ hπ ^ i) (boundedTeichmuller _ _ hπ (a i ^ q ^ i)) with hy
  have hsum : ∑ i ∈ Finset.range n, algebraMap O B π ^ i * τ (a i) = algebraMap Wᵇ B y := by
    simp_rw [algebraMap_pow_mul_teich, hy, map_sum]
  have hcoeff : (y : W A).coeff m = a m ^ q ^ m := by
    have h := sum_verschiebung_pow_teichmuller_add
      (mk fun i ↦ if i < n then a i ^ q ^ i else 0 : W A) n
    have h0 : (mk fun i ↦ (mk fun i ↦ if i < n then a i ^ q ^ i else 0 : W A).coeff (n + i) :
        W A) = 0 := by
      ext; simp
    have h1 : (y : W A) = mk fun i ↦ if i < n then a i ^ q ^ i else 0 := by
      rw [h0, map_zero, add_zero] at h
      rw [← h, hy, ← Subalgebra.coe_val, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [Finset.mem_range.mp hi]
    simp [h1, hm]
  have hterm {ρ : ℝ} (hρ : 0 < ρ) :
      c ^ m * f (a m ^ q ^ m) ^ (ρ / (q : ℝ) ^ m) ≤ gaussNorm f c ρ (y : W A) := by
    rw [mul_comm, ← hcoeff, ← gaussTerm_def]
    exact (hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ y.property hc.1.le hc.2.le
      hρ.le).gaussTerm_le m
  rw [hsum, algebraMap_pow_mul_teich, norm_verschiebung_pow_teichmuller_intervalRing,
    norm_algebraMap_intervalRing, mul_max_of_nonneg _ _ (pow_nonneg hc.1.le m)]
  exact max_le_max (hterm hr) (hterm hs)

/-- In a finite sum `∑ π ^ e(i) [aᵢ]` with distinct integral exponents, no term is larger than the
sum. -/
private theorem norm_term_le_norm_sum_zpow {ι : Type*} (t : Finset ι) (e : ι → ℤ)
    (he : Set.InjOn e t) (a : ι → A) {j : ι} (hj : j ∈ t) :
    ‖((intervalRingUniformizer hpow hπ hc hr hs ^ e j : Bˣ) : B) * τ (a j)‖ ≤
      ‖∑ i ∈ t, ((intervalRingUniformizer hpow hπ hc hr hs ^ e i : Bˣ) : B) * τ (a i)‖ := by
  classical
  have : Nonempty ι := ⟨j⟩
  -- multiply by a power of `π` which makes all exponents natural numbers
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ t, 0 ≤ e i + N := by
    refine ⟨∑ i ∈ t, (e i).natAbs, fun i hi ↦ ?_⟩
    have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (e i).natAbs) hi
    omega
  let m (i : ι) : ℕ := (e i + N).toNat
  have hm (i : ι) (hi : i ∈ t) : (m i : ℤ) = e i + N := Int.toNat_of_nonneg (hN i hi)
  have hminj : Set.InjOn m t := fun i hi i' hi' h ↦ he hi hi' <| by
    have h1 := hm i hi
    have h2 := hm i' hi'
    rw [h] at h1
    omega
  let b (l : ℕ) : A := if l ∈ t.image m then a (Function.invFunOn m t l) else 0
  have hb (i : ι) (hi : i ∈ t) : b (m i) = a i := by
    simp only [b, Finset.mem_image_of_mem m hi, ite_true]
    rw [hminj.leftInvOn_invFunOn hi]
  have hb0 (l : ℕ) (hl : l ∉ t.image m) : b l = 0 := ite_eq_right hl
  obtain ⟨n, hn⟩ := (t.image m).exists_nat_subset_range
  have hmul (i : ι) (hi : i ∈ t) (x : B) :
      ((intervalRingUniformizer hpow hπ hc hr hs ^ (N : ℤ) : Bˣ) : B) *
        (((intervalRingUniformizer hpow hπ hc hr hs ^ e i : Bˣ) : B) * x) =
        algebraMap O B π ^ m i * x := by
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm, ← hm i hi, zpow_natCast,
      Units.val_pow_eq_pow_val, coe_intervalRingUniformizer]
  have hsum : ∑ l ∈ Finset.range n, algebraMap O B π ^ l * τ (b l) =
      ((intervalRingUniformizer hpow hπ hc hr hs ^ (N : ℤ) : Bˣ) : B) *
        ∑ i ∈ t, ((intervalRingUniformizer hpow hπ hc hr hs ^ e i : Bˣ) : B) * τ (a i) := by
    rw [← Finset.sum_subset hn fun l _ hl ↦ by rw [hb0 l hl, teich_zero, mul_zero],
      Finset.sum_image hminj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hb i hi, hmul i hi]
  have h := norm_term_le_norm_sum_range hpow hπ hc hr hs n b
    (Finset.mem_range.mp (hn (Finset.mem_image_of_mem m hj)))
  rw [hsum, hb j hj, ← hmul j hj, norm_intervalRingUniformizer_zpow_mul _ _ _ _ _ N,
    norm_intervalRingUniformizer_zpow_mul _ _ _ _ _ N] at h
  exact le_of_mul_le_mul_left h (zpow_pos hc.1 _)

/-- **Finite expansions are dense in `B_[r,s]`**: if `A` is perfect, then every element is
arbitrarily close to a finite sum `∑ πⁱ⁻ᴺ [aᵢ]`. -/
private theorem exists_norm_sub_sum_zpow_lt [PerfectRing A q] (x : B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n N : ℕ) (a : ℕ → A), ‖x - ∑ i ∈ Finset.range n,
      ((intervalRingUniformizer hpow hπ hc hr hs ^ ((i : ℤ) - N) : Bˣ) : B) * τ (a i)‖ < ε := by
  let u := intervalRingUniformizer hpow hπ hc hr hs
  -- approximate `x` by a fraction `w / π ^ N`
  obtain ⟨l, hl⟩ := Completion.denseRange_coe.exists_dist_lt x hε
  obtain ⟨⟨w, ⟨_, N, rfl⟩⟩, hw⟩ :=
    IsLocalization.surj (Submonoid.powers (algebraMap O Wᵇ π)) l
  have hlw : (l : B) = ((u ^ (-(N : ℤ)) : Bˣ) : B) * algebraMap Wᵇ B w := by
    have h := congrArg ((↑) : IntervalLocalization hpow hπ hc hr hs → B) hw
    rw [zpow_neg, zpow_natCast, Units.eq_inv_mul_iff_mul_eq, Units.val_pow_eq_pow_val,
      coe_intervalRingUniformizer, Completion.algebraMap_def, Completion.algebraMap_def, ← h,
      mul_comm]
    simp only [map_pow, Completion.coe_mul,
      IsScalarTower.algebraMap_apply O Wᵇ (IntervalLocalization hpow hπ hc hr hs)]
    exact congrArg _ (map_pow Completion.coeRingHom _ N).symm
  -- expand `w` up to a remainder which is small for large `n`
  set M := max (gaussNorm f 1 r (w : W A)) (gaussNorm f 1 s (w : W A))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c ^ (-(N : ℤ)) * (c ^ n * M) < ε := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).mul_const M).const_mul
      (c ^ (-(N : ℤ)))
    rw [zero_mul, mul_zero] at h
    exact (h.eventually_lt_const hε).exists
  obtain ⟨y, hwy, hy⟩ := exists_sum_boundedVerschiebung_pow_add_eq _ _ hπ w n
  have hroot (i : ℕ) : ∃ a : A, a ^ q ^ i = (w : W A).coeff i :=
    (PerfectRing.bijective_frobenius (R := A) (p := q ^ i)).surjective _
  choose a ha using hroot
  refine ⟨n, N, a, ?_⟩
  have hsum : ∑ i ∈ Finset.range n, ((u ^ ((i : ℤ) - N) : Bˣ) : B) * τ (a i) =
      ((u ^ (-(N : ℤ)) : Bˣ) : B) * algebraMap Wᵇ B (w - y) := by
    rw [← eq_sub_of_add_eq hwy, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ha, ← algebraMap_pow_mul_teich, ← mul_assoc, sub_eq_neg_add, zpow_add, zpow_natCast,
      Units.val_mul, Units.val_pow_eq_pow_val, coe_intervalRingUniformizer]
  have hly : ‖(l : B) - ∑ i ∈ Finset.range n, ((u ^ ((i : ℤ) - N) : Bˣ) : B) * τ (a i)‖ < ε := by
    rw [hsum, hlw, ← mul_sub, ← map_sub, sub_sub_cancel,
      norm_intervalRingUniformizer_zpow_mul hpow hπ hc hr hs (-(N : ℤ)),
      norm_algebraMap_intervalRing]
    refine lt_of_le_of_lt ?_ hn
    gcongr
    · exact zpow_nonneg hc.1.le _
    · rw [mul_max_of_nonneg _ _ (pow_nonneg hc.1.le n)]
      exact max_le_max (hy hc.1.le hc.2.le hr) (hy hc.1.le hc.2.le hs)
  rw [← sub_add_sub_cancel x (l : B)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [← dist_eq_norm]) hly)

/-! ### Adjoining the rational powers of `π` -/

/-- **The perfectoid extension of `B_[r,s]`**, obtained by adjoining all rational powers of `π`. -/
abbrev PerfectoidIntervalRing : Type _ :=
  RationalPowersCompletion (u := intervalRingUniformizer hpow hπ hc hr hs) hc.1
    (norm_intervalRingUniformizer_mul hpow hπ hc hr hs)

local notation "D" => PerfectoidIntervalRing hpow hπ hc hr hs

/-- The power `π ^ j` in the extension. -/
private noncomputable def piPow (j : ℚ) : D := RationalPowersCompletion.power _ _ j

local notation "ϖ" => piPow hpow hπ hc hr hs

private theorem norm_algebraMap_mul_power (b : B) (j : ℚ) :
    ‖algebraMap B D b * ϖ j‖ = c ^ (j : ℝ) * ‖b‖ := by
  rw [mul_comm, piPow, RationalPowersCompletion.norm_power_mul,
    RationalPowersCompletion.norm_algebraMap]

/-- In a finite sum `∑ [aᵢ] π ^ e(i)` with distinct rational exponents, no term is larger than the
sum. -/
private theorem norm_term_le_norm_sum_power {ι : Type*} (t : Finset ι) (e : ι → ℚ)
    (he : Set.InjOn e t) (a : ι → A) {j : ι} (hj : j ∈ t) :
    ‖algebraMap B D (τ (a j)) * ϖ (e j)‖ ≤ ‖∑ i ∈ t, algebraMap B D (τ (a i)) * ϖ (e i)‖ := by
  classical
  have hcoeff : RationalPowersCompletion.coeff hc.1
      (norm_intervalRingUniformizer_mul hpow hπ hc hr hs) (e j)
      (∑ i ∈ t, algebraMap B D (τ (a i)) * ϖ (e i)) =
      ∑ i ∈ t with Int.fract (e i - e j) = 0,
        ((intervalRingUniformizer hpow hπ hc hr hs ^ ⌊e i - e j⌋ : Bˣ) : B) * τ (a i) := by
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [piPow, RationalPowersCompletion.coeff_algebraMap_mul]
    split_ifs with h
    · obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.mp h
      rw [← hn, Int.floor_intCast, mul_comm, eq_add_of_sub_eq' hn.symm,
        RationalPowersCompletion.coeff_power_intCast_add]
    · rw [RationalPowersCompletion.coeff_power_of_fract_ne_zero _ _ h, mul_zero]
  have h := norm_term_le_norm_sum_zpow hpow hπ hc hr hs
    (t.filter fun i ↦ Int.fract (e i - e j) = 0) (fun i ↦ ⌊e i - e j⌋) (fun i hi i' hi' h ↦ by
      obtain ⟨hi, hi0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      obtain ⟨hi', hi0'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi')
      refine he hi hi' (sub_left_injective (b := e j) ?_)
      have h1 := Int.floor_add_fract (e i - e j)
      have h2 := Int.floor_add_fract (e i' - e j)
      simp only at h ⊢
      rw [← h1, ← h2, hi0, hi0', h]) a (j := j) (by simp [hj])
  rw [← hcoeff] at h
  rw [norm_algebraMap_mul_power]
  refine le_trans ?_ (RationalPowersCompletion.rpow_mul_norm_coeff_le hc.1
    (norm_intervalRingUniformizer_mul hpow hπ hc hr hs) (e j) _)
  exact mul_le_mul_of_nonneg_left (by simpa using h) (Real.rpow_nonneg hc.1.le _)

private theorem piPow_add (i j : ℚ) : ϖ (i + j) = ϖ i * ϖ j :=
  RationalPowersCompletion.power_add _ _ i j

/-- The `n`-th power of the monomial `[a] π ^ j`. -/
private theorem term_pow (a : A) (j : ℚ) (n : ℕ) :
    (algebraMap B D (τ a) * ϖ j) ^ n = algebraMap B D (τ (a ^ n)) * ϖ (n * j) := by
  rw [mul_pow, piPow, piPow, RationalPowersCompletion.power_nsmul, map_pow, map_pow]

private theorem norm_term_pow (a : A) (j : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(algebraMap B D (τ a) * ϖ j) ^ n‖ = ‖algebraMap B D (τ a) * ϖ j‖ ^ n := by
  rw [term_pow, norm_algebraMap_mul_power, norm_algebraMap_mul_power,
    norm_teich_pow hpow hπ hc hr hs a hn, mul_pow, ← Real.rpow_natCast (c ^ (j : ℝ)),
    ← Real.rpow_mul hc.1.le]
  congr 2
  push_cast
  ring

/-- If `A` is perfect, then the finite sums `∑ [aᵢ] π ^ e(i)` with distinct rational exponents are
dense. -/
private theorem exists_norm_sub_sum_power_lt [PerfectRing A q] (x : D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset (Σ _ : ℚ, ℕ)) (e : (Σ _ : ℚ, ℕ) → ℚ) (a : (Σ _ : ℚ, ℕ) → A), Set.InjOn e t ∧
      ‖x - ∑ i ∈ t, algebraMap B D (τ (a i)) * ϖ (e i)‖ < ε := by
  obtain ⟨K, b, hK, hx⟩ := RationalPowersCompletion.exists_norm_sub_sum_lt hc.1
    (norm_intervalRingUniformizer_mul hpow hπ hc hr hs) x (half_pos hε)
  choose n N a h using fun k ↦
    exists_norm_sub_sum_zpow_lt hpow hπ hc hr hs (b k) (half_pos hε)
  let e (i : Σ _ : ℚ, ℕ) : ℚ := ((i.2 - N i.1 : ℤ) : ℚ) + i.1
  refine ⟨K.sigma fun k ↦ Finset.range (n k), e, fun i ↦ a i.1 i.2, ?_, ?_⟩
  · rintro ⟨k, i⟩ hi ⟨k', i'⟩ hi' hee
    have hk := hK k (Finset.mem_sigma.mp (Finset.mem_coe.mp hi)).1
    have hk' := hK k' (Finset.mem_sigma.mp (Finset.mem_coe.mp hi')).1
    have hkk : k = k' := by
      simpa only [e, Int.fract_intCast_add, hk, hk'] using congrArg Int.fract hee
    subst hkk
    simp only [e, add_left_inj, Int.cast_inj, sub_left_inj, Nat.cast_inj] at hee
    rw [hee]
  · have hsum : ∑ i ∈ K.sigma fun k ↦ Finset.range (n k),
        algebraMap B D (τ (a i.1 i.2)) * ϖ (e i) = ∑ k ∈ K, algebraMap B D
          (∑ i ∈ Finset.range (n k), ((intervalRingUniformizer hpow hπ hc hr hs ^
            ((i : ℤ) - N k) : Bˣ) : B) * τ (a k i)) * ϖ k := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [e]
      rw [piPow_add, piPow, RationalPowersCompletion.power_intCast, map_mul]
      ring
    rw [hsum, ← sub_add_sub_cancel x (∑ k ∈ K, algebraMap B D (b k) * ϖ k),
      ← Finset.sum_sub_distrib]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hx.trans (half_lt_self hε))
      (lt_of_le_of_lt ?_ (half_lt_self hε)))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun k hk ↦ ?_
    rw [← sub_mul, ← map_sub, norm_algebraMap_mul_power]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hc.1.le hc.2.le ?_)).trans
      (h k).le
    exact_mod_cast hK k hk ▸ Int.fract_nonneg k

/-! ### The extension is perfectoid -/

variable {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]

omit [Fact p.Prime] in
/-- Multiplication by the residue characteristic `p` multiplies the norm by at most `c`. -/
private theorem norm_natCast_mul_le (x : D) : ‖(p : D) * x‖ ≤ c * ‖x‖ := by
  obtain ⟨v, hv⟩ : π ∣ (p : O) := by
    rw [← Ideal.mem_span_singleton, ← Fact.out (p := maximalIdeal O = Ideal.span {π}),
      ← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hv1 : ‖algebraMap O B v‖ ≤ 1 := by
    -- `v` is the image of a Witt vector over the image of `O` in `A`, on which `f ≤ 1`
    have h := algebraMap_mapBounded_mem_powerBoundedSubring_intervalRing hpow hπ hc hr hs
      (A' := ⊥) (fun a ha ↦ by
        obtain ⟨o, rfl⟩ := Algebra.mem_bot.mp ha
        exact hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ o)
      (algebraMap O _ v)
    rwa [AlgHom.commutes, ← IsScalarTower.algebraMap_apply, mem_powerBoundedSubring,
      isPowerBounded_iff_norm_le_one_intervalRing] at h
  have hpD : (p : D) = algebraMap B D (algebraMap O B π * algebraMap O B v) := by
    rw [← map_mul, ← hv, map_natCast, map_natCast]
  have hc0 := hc.1.le
  grw [hpD, norm_mul_le, RationalPowersCompletion.norm_algebraMap,
    norm_algebraMap_self_mul_intervalRing, hv1, mul_one]

/-- The norm of the `p`-th power of a finite sum of monomials is the `p`-th power of its norm. -/
private theorem norm_sum_pow_prime {ι : Type*} (t : Finset ι) (e : ι → ℚ) (he : Set.InjOn e t)
    (a : ι → A) : ‖(∑ i ∈ t, algebraMap B D (τ (a i)) * ϖ (e i)) ^ p‖ =
      ‖∑ i ∈ t, algebraMap B D (τ (a i)) * ϖ (e i)‖ ^ p := by
  have hp : p.Prime := Fact.out
  have he' : Set.InjOn (fun i ↦ (p : ℚ) * e i) t := fun i hi j hj h ↦
    he hi hj (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h)
  refine IsUltrametricDist.norm_sum_pow_prime_of_forall_le hp hc.2
    (norm_natCast_mul_le hpow hπ hc hr hs) t (fun i ↦ algebraMap B D (τ (a i)) * ϖ (e i))
    fun i hi ↦ ?_
  rw [← norm_term_pow hpow hπ hc hr hs (a i) (e i) hp.one_le]
  simp_rw [term_pow]
  exact norm_term_le_norm_sum_power hpow hπ hc hr hs t _ he' (fun i ↦ a i ^ p) hi

variable (p) in
/-- The norm of a `p`-th power is the `p`-th power of the norm. By continuity it suffices to
consider finite sums of monomials. -/
private theorem norm_pow_prime [PerfectRing A q] (x : D) : ‖x ^ p‖ = ‖x‖ ^ p := by
  have hclosed : IsClosed {x : D | ‖x ^ p‖ = ‖x‖ ^ p} := isClosed_eq (by fun_prop) (by fun_prop)
  have hmem : x ∈ closure {x : D | ‖x ^ p‖ = ‖x‖ ^ p} := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨t, e, a, he, hx⟩ := exists_norm_sub_sum_power_lt hpow hπ hc hr hs x hε
    exact ⟨_, norm_sum_pow_prime hpow hπ hc hr hs t e he a, (dist_eq_norm x _).trans_lt hx⟩
  exact hclosed.closure_eq.subset hmem

variable (p) in
include p in
/-- The norm of the extension is power-multiplicative. -/
private theorem isPowMul_norm_extension [PerfectRing A q] : IsPowMul (‖·‖ : D → ℝ) :=
  .of_forall_map_pow (μ := normRingSeminorm D) (Nat.Prime.one_lt Fact.out)
    (norm_pow_prime hpow hπ hc hr hs p)

private theorem norm_piPow_lt_one (h1 : ‖(1 : D)‖ ≤ 1) {j : ℚ} (hj : 0 < j) : ‖ϖ j‖ < 1 := by
  rw [← mul_one (ϖ j), piPow, RationalPowersCompletion.norm_power_mul]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg hc.1.le _) h1).trans_lt
    (Real.rpow_lt_one hc.1.le hc.2 (by exact_mod_cast hj))

/-- The extension is a Tate ring with pseudouniformizer `π`. -/
instance isTateRing_perfectoidIntervalRing : IsTateRing D :=
  .of_isUnit_norm_lt_one
    ((isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs).isUnit.map
      (algebraMap B D)) (by
      rw [RationalPowersCompletion.norm_algebraMap, ← mul_one (algebraMap O B π),
        norm_algebraMap_self_mul_intervalRing]
      exact (mul_le_of_le_one_right hc.1.le
        (isPowMul_norm_intervalRing hpow hπ hc hr hs).map_one_le_one).trans_lt hc.2)

/-- Every element of the unit ball is a `p`-th power up to an element of norm at most `c`. -/
private theorem exists_norm_sub_pow_le [PerfectRing A q] {x : D} (hx : ‖x‖ ≤ 1) :
    ∃ y : D, ‖y‖ ≤ 1 ∧ ‖x - y ^ p‖ ≤ c := by
  have hp : p.Prime := Fact.out
  have hpq : p ∣ q := by
    have := Fintype.ofFinite (ResidueField O)
    rw [Nat.card_eq_fintype_card, ← CharP.cast_eq_zero_iff (ResidueField O) p]
    exact Nat.cast_card_eq_zero _
  have : PerfectRing A p := .of_dvd hpq
  obtain ⟨t, e, a, he, hxt⟩ := exists_norm_sub_sum_power_lt hpow hπ hc hr hs x hc.1
  choose b hb using fun i ↦ (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective (a i)
  let y (i : Σ _ : ℚ, ℕ) : D := algebraMap B D (τ (b i)) * ϖ (e i / p)
  have hy (i) : y i ^ p = algebraMap B D (τ (a i)) * ϖ (e i) := by
    rw [← hb i, term_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  have hS : ‖∑ i ∈ t, algebraMap B D (τ (a i)) * ϖ (e i)‖ ≤ 1 := by
    rw [← sub_sub_cancel x (∑ i ∈ t, _)]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hx (hxt.le.trans hc.2.le))
  have hy1 (i) (hi : i ∈ t) : ‖y i‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero,
      ← norm_term_pow hpow hπ hc hr hs (b i) _ hp.one_le, hy]
    exact (norm_term_le_norm_sum_power hpow hπ hc hr hs t e he a hi).trans hS
  refine ⟨∑ i ∈ t, y i, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one hy1, ?_⟩
  have h := IsUltrametricDist.norm_sum_pow_prime_sub_sum_pow_le hp hc.1.le
    (norm_natCast_mul_le hpow hπ hc hr hs) t zero_le_one hy1
  simp_rw [hy, one_pow, mul_one] at h
  rw [← sub_add_sub_cancel x (∑ i ∈ t, algebraMap B D (τ (a i)) * ϖ (e i))]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxt.le ?_)
  rwa [norm_sub_rev]

variable (p) in
/-- **The extension of `B_[r,s]` by all rational powers of `π` is perfectoid**, if `A` is perfect.
The pseudouniformizer is `π ^ (1 / p)`. -/
theorem isPerfectoidTateRing_perfectoidIntervalRing [PerfectRing A q] :
    IsPerfectoidTateRing p D := by
  have hp : p.Prime := Fact.out
  have hpm := isPowMul_norm_extension hpow hπ hc hr hs p
  have hϖ1 := norm_piPow_lt_one hpow hπ hc hr hs hpm.map_one_le_one
    (j := 1 / p) (by simpa using hp.pos)
  have hϖ : IsPseudoUniformizer (ϖ (1 / p)) :=
    .of_norm_lt_one (RationalPowersCompletion.isUnit_power _ _ _) hϖ1
  have hpb {x : D} : IsPowerBounded x ↔ ‖x‖ ≤ 1 := hϖ.isPowerBounded_iff_norm_le_one hpm
  have : IsUniform D := .of_isPowMul hϖ hpm
  have : NeZero p := ⟨hp.ne_zero⟩
  let ϖ₀ : powerBoundedSubring D := ⟨_, mem_powerBoundedSubring.mpr (hpb.mpr hϖ1.le)⟩
  have hϖ₀ : ((ϖ₀ ^ p : powerBoundedSubring D) : D) = ϖ 1 := by
    change ϖ (1 / p) ^ p = ϖ 1
    rw [piPow, piPow, ← RationalPowersCompletion.power_nsmul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  -- the elements of norm at most `c` are the multiples of `π`
  have hdvd (x : powerBoundedSubring D) (hx : ‖(x : D)‖ ≤ c) : ϖ₀ ^ p ∣ x := by
    refine ⟨⟨ϖ (-1) * x, mem_powerBoundedSubring.mpr (hpb.mpr ?_)⟩, Subtype.ext ?_⟩
    · rw [piPow, RationalPowersCompletion.norm_power_mul]
      push_cast
      rw [Real.rpow_neg_one, inv_mul_le_iff₀ hc.1, mul_one]
      exact hx
    · rw [Subring.coe_mul, hϖ₀, ← mul_assoc, ← piPow_add, add_neg_cancel, piPow,
        RationalPowersCompletion.power_zero, one_mul]
  refine .of_surjective ϖ₀ hϖ (hdvd _ ?_) fun x ↦ ?_
  · have h := norm_natCast_mul_le hpow hπ hc hr hs (p := p) 1
    rw [mul_one] at h
    exact h.trans (mul_le_of_le_one_right hc.1.le hpm.map_one_le_one)
  · obtain ⟨y, hy, hxy⟩ := exists_norm_sub_pow_le hpow hπ hc hr hs (p := p)
      (hpb.mp (mem_powerBoundedSubring.mp x.property))
    exact ⟨⟨y, mem_powerBoundedSubring.mpr (hpb.mpr hy)⟩, hdvd _ hxy⟩

variable (p) in
/-- **`B_[r,s]` is sousperfectoid**, if `A` is perfect: the coefficient of `π ^ 0` is a retraction
of the perfectoid extension. -/
theorem isSousperfectoid_intervalRing [PerfectRing A q] : IsSousperfectoid p B :=
  have := isPerfectoidTateRing_perfectoidIntervalRing hpow hπ hc hr hs p
  PerfectoidFrame.isSousperfectoid
    { Rt := D
      ι := algebraMap B D
      continuous_ι := (AddMonoidHomClass.isometry_of_norm (algebraMap B D)
        (RationalPowersCompletion.norm_algebraMap _ _)).continuous
      σ := RationalPowersCompletion.coeff _ _ 0
      continuous_σ := RationalPowersCompletion.continuous_coeff _ _ 0
      σ_mul := RationalPowersCompletion.coeff_algebraMap_mul _ _ 0
      σ_ι := RationalPowersCompletion.coeff_zero_algebraMap _ _ }

end TauCeti.RamifiedWittVector
