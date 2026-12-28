/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.WittVector.Ramified.Teichmuller
public import TauCeti.RingTheory.WittVector.Ramified.Truncated
public import TauCeti.RingTheory.WittVector.Ramified.Verschiebung
import TauCeti.RingTheory.AdicCompletion.Coordinates
import TauCeti.RingTheory.Ideal.Span.Pair

/-!
# The `(π, [ϖ])`-adic topology on ramified Witt vectors

Let `A` be an `O`-algebra in which `π` vanishes and whose `q`-power map is surjective, for
instance a perfect `𝔽_q`-algebra, and let `ϖ ∈ A`. A ramified Witt vector `x` lies in the ideal
`(π ^ n, [ϖ] ^ m)` exactly when `ϖ ^ (m * q ^ i)` divides the coordinate `x_i` for all `i < n`.
It follows that the `(π, [ϖ])`-adic topology is the product topology of the coordinates, each with
the `ϖ`-adic topology, and that `W_O(A)` is `(π, [ϖ])`-adically complete when `A` is
`ϖ`-adically complete.

## Main results

* `TauCeti.RamifiedWittVector.mem_span_algebraMap_self_pow_teichmuller_pow_iff`: membership in
  `(π ^ n, [ϖ] ^ m)`.
* `TauCeti.RamifiedWittVector.mem_span_algebraMap_self_teichmuller_pow_of_forall_dvd`: a criterion
  for membership in `(π, [ϖ]) ^ n`.
* `TauCeti.RamifiedWittVector.isHausdorff_span_algebraMap_self_teichmuller`: `W_O(A)` is
  `(π, [ϖ])`-adically Hausdorff.
* `TauCeti.RamifiedWittVector.isAdicComplete_span_algebraMap_self_teichmuller`: `W_O(A)` is
  `(π, [ϖ])`-adically complete.
* `TauCeti.RamifiedWittVector.isAdicComplete_span_algebraMap_self`: `W_O(A)` is `π`-adically
  complete. This needs no condition on the `q`-power map of `A`.
* `TauCeti.RamifiedWittVector.adicTopology_span_algebraMap_self_teichmuller_eq_induced_coeff`: the
  `(π, [ϖ])`-adic topology is the product topology on coordinates.

## References

* [L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge
  p-adique*][farguesfontaine2018], Proposition 1.4.11.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Ideal
open scoped Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {A : Type*} [CommRing A] [Algebra O A]

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- If `π = 0` in `A` and a ramified Witt vector `x` lies in `(π ^ n, [ϖ] ^ m)`, then
`ϖ ^ (m * q ^ i)` divides its `i`-th coordinate for all `i < n`. -/
theorem pow_dvd_coeff_of_mem_span_algebraMap_self_pow_teichmuller_pow (hπ : algebraMap O A π = 0)
    {ϖ : A} {x : W A} {n m : ℕ} (hx : x ∈ span {algebraMap O (W A) π ^ n, teichmuller ϖ ^ m})
    {i : ℕ} (hi : i < n) : ϖ ^ (m * q ^ i) ∣ x.coeff i := by
  obtain ⟨a, b, rfl⟩ := mem_span_pair.1 hx
  have h0 : truncate n (a * algebraMap O (W A) π ^ n) = 0 := by
    rw [mul_comm, truncate_algebraMap_self_pow_mul hπ]
  have htr : truncate n (a * algebraMap O (W A) π ^ n + b * teichmuller ϖ ^ m) =
      truncate n (teichmuller ϖ ^ m * b) := by
    rw [mul_comm b, map_add, h0, zero_add]
  have hc := congrArg (fun z ↦ z.coeff ⟨i, hi⟩) htr
  have hcoeff : (teichmuller ϖ ^ m * b).coeff i = ϖ ^ (m * q ^ i) * b.coeff i := by
    rw [← map_pow, coeff_teichmuller_mul, ← pow_mul]
  simp only [coeff_truncate, hcoeff] at hc
  exact hc ▸ dvd_mul_right _ _

/-- If `π = 0` in `A` and the `q`-power map of `A` is surjective, a ramified Witt vector lies in
`(π ^ n, [ϖ] ^ m)` if and only if `ϖ ^ (m * q ^ i)` divides its `i`-th coordinate for all `i < n`.
-/
theorem mem_span_algebraMap_self_pow_teichmuller_pow_iff (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) {ϖ : A} {x : W A} {n m : ℕ} :
    x ∈ span {algebraMap O (W A) π ^ n, teichmuller ϖ ^ m} ↔
      ∀ i < n, ϖ ^ (m * q ^ i) ∣ x.coeff i := by
  have hcoeff (b : W A) (i : ℕ) :
      (teichmuller ϖ ^ m * b).coeff i = ϖ ^ (m * q ^ i) * b.coeff i := by
    rw [← map_pow, coeff_teichmuller_mul, ← pow_mul]
  refine ⟨fun hx i ↦ pow_dvd_coeff_of_mem_span_algebraMap_self_pow_teichmuller_pow hπ hx,
    fun hx ↦ ?_⟩
  rw [mem_span_pair]
  have hdvd (i : ℕ) : ∃ c, i < n → x.coeff i = ϖ ^ (m * q ^ i) * c := by
    by_cases hi : i < n
    · obtain ⟨c, hc⟩ := hx i hi
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose b hb using hdvd
  have htr : truncate n (x - teichmuller ϖ ^ m * mk b) = 0 := by
    rw [map_sub, sub_eq_zero]
    ext i
    rw [coeff_truncate, coeff_truncate, hcoeff, coeff_mk, ← hb i i.isLt]
  have hz := (mem_ker_truncate _).1 (RingHom.mem_ker.2 htr)
  -- The difference has vanishing first `n` coordinates, hence is a multiple of `π ^ n`.
  have hroot : Function.Surjective fun a : A ↦ a ^ q ^ n := by
    simpa only [pow_iterate] using hA.iterate n
  choose a ha using fun i ↦ hroot ((x - teichmuller ϖ ^ m * mk b).coeff (i + n))
  refine ⟨mk a, mk b, ?_⟩
  rw [mul_comm (mk a), mul_comm (mk b), ← eq_sub_iff_add_eq]
  ext i
  rw [coeff_algebraMap_pow_mul hπ]
  split
  · exact (hz i ‹_›).symm
  · rw [coeff_mk]
    exact (ha _).trans (by rw [Nat.sub_add_cancel (by omega : n ≤ i)])

/-- **A criterion for membership in `(π, [ϖ]) ^ n`.** If `π = 0` in `A` and the `q`-power map of `A`
is surjective, a ramified Witt vector `x` lies in `(π, [ϖ]) ^ n` as soon as `ϖ ^ ((n - i) * q ^ i)`
divides its `i`-th coordinate for all `i < n`: then `V ^ i [x_i]` is a multiple of
`π ^ i [ϖ] ^ (n - i)`. -/
theorem mem_span_algebraMap_self_teichmuller_pow_of_forall_dvd (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) {ϖ : A} {x : W A} {n : ℕ}
    (hx : ∀ i < n, ϖ ^ ((n - i) * q ^ i) ∣ x.coeff i) :
    x ∈ span {algebraMap O (W A) π, teichmuller ϖ} ^ n := by
  set I := span {algebraMap O (W A) π, teichmuller ϖ}
  have hroot (i : ℕ) : Function.Surjective fun a : A ↦ a ^ q ^ i := by
    simpa only [pow_iterate] using hA.iterate i
  have hπI (i : ℕ) : algebraMap O (W A) π ^ i ∈ I ^ i :=
    pow_mem_pow (subset_span (by simp)) i
  rw [← sum_verschiebung_pow_teichmuller_add x n]
  refine add_mem (sum_mem fun i hi ↦ ?_) ?_
  · have hi := Finset.mem_range.1 hi
    obtain ⟨b, hb⟩ := hx i hi
    obtain ⟨a, rfl⟩ := hroot i b
    have h : (verschiebung ^ i) (teichmuller (x.coeff i)) =
        algebraMap O (W A) π ^ i * teichmuller ϖ ^ (n - i) * teichmuller a := by
      rw [hb, pow_mul, map_mul, ← teichmuller_mul_verschiebung_pow, ← frobenius_pow_teichmuller,
        verschiebung_pow_frobenius_pow hπ, map_pow]
      ring
    rw [h, ← Nat.add_sub_cancel' hi.le, pow_add, Nat.add_sub_cancel_left]
    exact mul_mem_right _ _ (mul_mem_mul (hπI i) (pow_mem_pow (subset_span (by simp)) _))
  · refine mem_of_dvd _ ((pow_dvd_iff_truncate_eq_zero hπ hA n _).2 ?_) (hπI n)
    exact truncate_verschiebung_pow n _

/-- The first `m` coordinates of an element of `(π, [ϖ]) ^ (m + n)` are divisible by `ϖ ^ n`. -/
private theorem pow_dvd_coeff_of_mem_pow (hπ : algebraMap O A π = 0)
    {ϖ : A} {x : W A} {m n : ℕ}
    (hx : x ∈ span {algebraMap O (W A) π, teichmuller ϖ} ^ (m + n)) {i : ℕ} (hi : i < m) :
    ϖ ^ n ∣ x.coeff i :=
  (pow_dvd_pow ϖ (Nat.le_mul_of_pos_right n (pow_pos Nat.card_pos i))).trans
    (pow_dvd_coeff_of_mem_span_algebraMap_self_pow_teichmuller_pow hπ
      (span_pair_pow_add_le_span_pow_pair _ _ m n hx) hi)

/-- If `π = 0` in `A` and `A` is `ϖ`-adically Hausdorff, then `W_O(A)` is `(π, [ϖ])`-adically
Hausdorff. -/
theorem isHausdorff_span_algebraMap_self_teichmuller (hπ : algebraMap O A π = 0) (ϖ : A)
    [IsHausdorff (span {ϖ}) A] :
    IsHausdorff (span {algebraMap O (W A) π, teichmuller ϖ}) (W A) where
  haus' x hx := by
    simp only [smul_eq_mul, mul_top, SModEq.zero] at hx
    ext i
    rw [zero_coeff]
    refine IsHausdorff.haus (inferInstance : IsHausdorff (span {ϖ}) A) _ fun m ↦ ?_
    simp only [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton]
    exact pow_dvd_coeff_of_mem_pow hπ (hx (i + 1 + m)) (Nat.lt_succ_self i)

/-- If `π = 0` in `A`, the `q`-power map of `A` is surjective and `A` is `ϖ`-adically complete,
then `W_O(A)` is `(π, [ϖ])`-adically complete. -/
theorem isAdicComplete_span_algebraMap_self_teichmuller (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) (ϖ : A) [IsAdicComplete (span {ϖ}) A] :
    IsAdicComplete (span {algebraMap O (W A) π, teichmuller ϖ}) (W A) where
  toIsHausdorff := isHausdorff_span_algebraMap_self_teichmuller hπ ϖ
  toIsPrecomplete := .of_coeff_mem_pow (span {ϖ}) RamifiedWittVector.coeff mk (coeff_mk ·)
    (fun x y m n ↦ forall_coeff_sub_mem_iff x y (span {ϖ} ^ m) n)
    (fun _ _ _ hx _ hi ↦ by
      simpa only [span_singleton_pow, mem_span_singleton] using pow_dvd_coeff_of_mem_pow hπ hx hi)
    fun n ↦ ⟨n * q ^ n, fun _ hx ↦ span_pow_pair_le_span_pair_pow _ _ n <|
      (mem_span_algebraMap_self_pow_teichmuller_pow_iff hπ hA).2 fun i hi ↦
        (pow_dvd_pow ϖ (Nat.mul_le_mul_left n
          (Nat.pow_le_pow_right Nat.card_pos hi.le))).trans
          (by simpa only [span_singleton_pow, mem_span_singleton] using hx i hi)⟩

/-- If `π = 0` in `A`, then `W_O(A)` is `π`-adically complete. The `q`-power map of `A` need not be
surjective: the first `n` coordinates of `π ^ n x` vanish, so a series `∑ π ^ n zₙ` can be summed
coordinatewise, and so can its tails after division by a power of `π`. -/
theorem isAdicComplete_span_algebraMap_self (hπ : algebraMap O A π = 0) :
    IsAdicComplete (span {algebraMap O (W A) π}) (W A) where
  haus' x hx := ext_truncate fun k ↦ by
    have h := hx k
    rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton] at h
    obtain ⟨y, rfl⟩ := h
    rw [truncate_algebraMap_self_pow_mul hπ, map_zero]
  prec' f hf := by
    have hdvd (n : ℕ) : ∃ z, f (n + 1) - f n = algebraMap O (W A) π ^ n * z := by
      have h := (hf n.le_succ).symm
      rwa [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton] at h
    choose z hz using hdvd
    -- `y m` is the sum of the `π ^ i z (m + i)`
    choose y hy using fun m ↦ exists_forall_truncate_eq (π := π)
      (u := fun k ↦ ∑ i ∈ Finset.range k, algebraMap O (W A) π ^ i * z (m + i)) fun k ↦ by
        rw [Finset.sum_range_succ, map_add, truncate_algebraMap_self_pow_mul hπ, add_zero]
    have hstep (m : ℕ) : y m = z m + algebraMap O (W A) π * y (m + 1) := ext_truncate fun k ↦ by
      rw [hy, map_add, map_mul, hy, ← map_mul, ← map_add, Finset.mul_sum]
      have h := Finset.sum_range_succ' (fun i ↦ algebraMap O (W A) π ^ i * z (m + i)) k
      rw [Finset.sum_range_succ] at h
      replace h := congrArg (truncate k) h
      rw [map_add, truncate_algebraMap_self_pow_mul hπ, add_zero] at h
      rw [h, add_comm (z m)]
      simp only [pow_zero, one_mul, add_zero, pow_succ', mul_assoc, add_assoc, add_comm 1]
    have hlim (m : ℕ) : f 0 + y 0 = f m + algebraMap O (W A) π ^ m * y m := by
      induction m with
      | zero => rw [pow_zero, one_mul]
      | succ m ih =>
        rw [ih, hstep m]
        linear_combination -hz m
    refine ⟨f 0 + y 0, fun m ↦ SModEq.symm ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton, hlim m,
      add_sub_cancel_left]
    exact dvd_mul_right _ _

/-- If `π = 0` in `A` and the `q`-power map of `A` is surjective, the `(π, [ϖ])`-adic topology
on `W_O(A)` is the product topology of the coordinates, each with the `ϖ`-adic topology. -/
theorem adicTopology_span_algebraMap_self_teichmuller_eq_induced_coeff (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) (ϖ : A) :
    (span {algebraMap O (W A) π, teichmuller ϖ}).adicTopology =
      TopologicalSpace.induced RamifiedWittVector.coeff
        (@Pi.topologicalSpace ℕ (fun _ ↦ A) fun _ ↦ (span {ϖ}).adicTopology) := by
  let : TopologicalSpace A := (span {ϖ}).adicTopology
  let I := span {algebraMap O (W A) π, teichmuller ϖ}
  refine TopologicalSpace.ext_nhds fun x ↦ le_antisymm ?_ ?_
  · let : TopologicalSpace (W A) := I.adicTopology
    rw [nhds_induced, ← Filter.tendsto_iff_comap, tendsto_pi_nhds]
    refine fun i ↦ (hasBasis_nhds_adic (span {ϖ}) _).tendsto_right_iff.2 fun m _ ↦ ?_
    refine (hasBasis_nhds_adic I x).eventually_iff.2 ⟨i + 1 + m, trivial, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(x + z).coeff i - x.coeff i, ?_, add_sub_cancel _ _⟩
    rw [SetLike.mem_coe, span_singleton_pow, mem_span_singleton]
    refine mem_span_singleton.1 <| (forall_coeff_sub_mem_iff (x + z) x _ (i + 1)).1
      (fun j hj ↦ mem_span_singleton.2 <|
        pow_dvd_coeff_of_mem_pow hπ (m := i + 1) (by simpa using hz) hj) i (Nat.lt_succ_self i)
  · refine (@hasBasis_nhds_adic (W A) _ I x).ge_iff.2 fun N _ ↦ ?_
    let : TopologicalSpace (W A) := .induced RamifiedWittVector.coeff inferInstance
    set M := N * q ^ N
    have hmem : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, y.coeff i - x.coeff i ∈ span {ϖ ^ M} := by
      refine (Finset.eventually_all _).2 fun i _ ↦ ?_
      have hi : Filter.Tendsto (fun y : W A ↦ y.coeff i) (𝓝 x) (𝓝 (x.coeff i)) :=
        ((continuous_apply i).comp continuous_induced_dom).tendsto x
      refine (((hasBasis_nhds_adic (span {ϖ}) _).tendsto_right_iff.1 hi) M trivial).mono ?_
      rintro y ⟨c, hc, hcy⟩
      rwa [← hcy, add_sub_cancel_left, ← span_singleton_pow]
    refine hmem.mono fun y hy ↦ ⟨y - x, span_pow_pair_le_span_pair_pow _ _ N ?_, add_sub_cancel _ _⟩
    refine (mem_span_algebraMap_self_pow_teichmuller_pow_iff hπ hA).2 fun i hi ↦ ?_
    refine (pow_dvd_pow ϖ (Nat.mul_le_mul_left N (Nat.pow_le_pow_right Nat.card_pos hi.le))).trans
      (mem_span_singleton.1 <| (forall_coeff_sub_mem_iff y x _ N).2
        (fun j hj ↦ hy j (Finset.mem_range.2 hj)) i hi)

end TauCeti.RamifiedWittVector
