/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.WittVector.Ramified.Teichmuller
public import TauCeti.RingTheory.WittVector.Ramified.Truncated
public import TauCeti.RingTheory.WittVector.Ramified.Verschiebung
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Coordinates
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Ideal.Span.Pair
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# The `(π, [ϖ])`-adic topology on ramified Witt vectors

Let `A` be a commutative `O`-algebra and let `ϖ ∈ A`. Give `W_O(A)` the `(π, [ϖ])`-adic
topology and `A` the `ϖ`-adic topology. For any `A`, each neighbourhood of zero in `W_O(A)`
contains a power of the kernel of the zeroth ghost component.

If `π = 0` in `A`, each coordinate is continuous and the reduction `W_O(A) → A` is an open
quotient map. The zeroth coordinate detects topological nilpotence.

Assume also that the `q`-power map on `A` is surjective. A ramified Witt vector `x` lies in
`(π ^ n, [ϖ] ^ m)` exactly when `ϖ ^ (m * q ^ i)` divides `x_i` for all `i < n`.
This criterion gives the reverse topology inequality, so the `(π, [ϖ])`-adic topology is the
product topology on coordinates. If `A` is `ϖ`-adically complete, then `W_O(A)` is
`(π, [ϖ])`-adically complete.

## Main results

* `TauCeti.RamifiedWittVector.mem_span_algebraMap_self_pow_teichmuller_pow_iff`: the membership
  criterion above when `π = 0` in `A` and the `q`-power map is surjective.
* `TauCeti.RamifiedWittVector.mem_span_algebraMap_self_teichmuller_pow_of_forall_dvd`: a criterion
  for membership in `(π, [ϖ]) ^ n`.
* `TauCeti.RamifiedWittVector.isHausdorff_span_algebraMap_self_teichmuller`: if `π = 0` in `A`
  and `A` is `ϖ`-adically Hausdorff, then `W_O(A)` is `(π, [ϖ])`-adically Hausdorff.
* `TauCeti.RamifiedWittVector.isAdicComplete_span_algebraMap_self_teichmuller`: the completeness
  result above under the hypotheses of the membership criterion and completeness of `A`.
* `TauCeti.RamifiedWittVector.isAdicComplete_span_algebraMap_self`: if `π = 0` in `A`, then `W_O(A)`
  is `π`-adically complete. This needs no condition on the `q`-power map of `A`.
* `TauCeti.RamifiedWittVector.adicTopology_span_algebraMap_self_teichmuller_eq_induced_coeff`: the
  topology equality under the hypotheses of the membership criterion.
* `TauCeti.RamifiedWittVector.continuous_coeff`: each coordinate is continuous if `π = 0` in `A`.
* `TauCeti.RamifiedWittVector.ghostComponentZeroContinuousAlgHom`: the zeroth ghost component
  `W_O(A) → A`, which is the zeroth coordinate, as a continuous `O`-algebra map when `π = 0` in `A`.
* `TauCeti.RamifiedWittVector.exists_ker_ghostComponent_zero_pow_subset`: the kernel estimate
  above for any coefficient algebra.
* `TauCeti.RamifiedWittVector.isOpenQuotientMap_ghostComponent_zero`: if `π = 0` in `A`,
  the reduction `W_O(A) → A` is an open quotient map.
* `TauCeti.RamifiedWittVector.isTopologicallyNilpotent_iff_coeff_zero`: if `π = 0` in `A`,
  topological nilpotence is detected by the zeroth coordinate.
* `TauCeti.RamifiedWittVector.isAdicComplete_verschiebungIdeal`: if `π = 0` in `A`, then `W_O(A)`
  is complete for the Verschiebung ideal.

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
divides its `i`-th coordinate for all `i < n`. -/
theorem mem_span_algebraMap_self_teichmuller_pow_of_forall_dvd (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) {ϖ : A} {x : W A} {n : ℕ}
    (hx : ∀ i < n, ϖ ^ ((n - i) * q ^ i) ∣ x.coeff i) :
    x ∈ span {algebraMap O (W A) π, teichmuller ϖ} ^ n := by
  set I := span {algebraMap O (W A) π, teichmuller ϖ}
  have hV (i : ℕ) (y : W A) : (verschiebung ^ i) y ∈ I ^ i :=
    mem_of_dvd _ ((pow_dvd_iff_truncate_eq_zero hπ hA i _).2 (truncate_verschiebung_pow i y))
      (pow_mem_pow (subset_span (by simp)) i)
  rw [← sum_verschiebung_pow_teichmuller_add x n]
  refine add_mem (sum_mem fun i hi ↦ ?_) (hV n _)
  -- `V ^ i [x_i]` is a multiple `[ϖ] ^ (n - i) V ^ i [b]`
  have hi := Finset.mem_range.1 hi
  obtain ⟨b, hb⟩ := hx i hi
  rw [hb, pow_mul, map_mul, ← teichmuller_mul_verschiebung_pow, map_pow,
    ← Nat.sub_add_cancel hi.le, pow_add, Nat.add_sub_cancel]
  exact mul_mem_mul (pow_mem_pow (subset_span (by simp)) _) (hV i _)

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
surjective. -/
theorem isAdicComplete_span_algebraMap_self (hπ : algebraMap O A π = 0) :
    IsAdicComplete (span {algebraMap O (W A) π}) (W A) := by
  have hH : IsHausdorff (span {algebraMap O (W A) π}) (W A) :=
    IsHausdorff.span_singleton_iff_forall_pow_dvd.2 fun x hx ↦ ext_truncate fun k ↦ by
      obtain ⟨y, rfl⟩ := hx k
      rw [truncate_algebraMap_self_pow_mul hπ, map_zero]
  refine (isAdicComplete_iff_isDerivedComplete_and_isHausdorff (Submodule.fg_span_singleton _)).2
    ⟨isDerivedComplete_span_singleton_iff.2 ⟨telescope_injective_of_isHausdorff, fun z ↦ ?_⟩, hH⟩
  -- the first `n` coordinates of `π ^ n x` vanish, so the series
  -- `y m = ∑ i, π ^ i z (m + i)` can be summed coordinatewise
  choose y hy using fun m ↦ exists_forall_truncate_eq (π := π)
    (u := fun k ↦ ∑ i ∈ Finset.range k, algebraMap O (W A) π ^ i * z (m + i)) fun k ↦ by
      rw [Finset.sum_range_succ, map_add, truncate_algebraMap_self_pow_mul hπ, add_zero]
  refine ⟨y, funext fun m ↦ ext_truncate fun k ↦ ?_⟩
  have h := congrArg (truncate k)
    (congrFun (telescope_sum_range_pow_smul (algebraMap O (W A) π) z k) m)
  simpa only [telescope_apply, smul_eq_mul, map_sub, map_mul, ← hy,
    truncate_algebraMap_self_pow_mul hπ, sub_zero] using h

/-- If π vanishes in A, the adic topology is finer than the product topology on coordinates. -/
theorem adicTopology_span_algebraMap_self_teichmuller_le_induced_coeff (hπ : algebraMap O A π = 0)
    (ϖ : A) :
    (span {algebraMap O (W A) π, teichmuller ϖ}).adicTopology ≤
      TopologicalSpace.induced RamifiedWittVector.coeff
        (@Pi.topologicalSpace ℕ (fun _ ↦ A) fun _ ↦ (span {ϖ}).adicTopology) := by
  let : TopologicalSpace A := (span {ϖ}).adicTopology
  let I := span {algebraMap O (W A) π, teichmuller ϖ}
  refine le_of_nhds_le_nhds fun x ↦ ?_
  let : TopologicalSpace (W A) := I.adicTopology
  rw [nhds_induced, ← Filter.tendsto_iff_comap, tendsto_pi_nhds]
  refine fun i ↦ (hasBasis_nhds_adic (span {ϖ}) _).tendsto_right_iff.2 fun m _ ↦ ?_
  refine (hasBasis_nhds_adic I x).eventually_iff.2 ⟨i + 1 + m, trivial, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(x + z).coeff i - x.coeff i, ?_, add_sub_cancel _ _⟩
  rw [SetLike.mem_coe, span_singleton_pow, mem_span_singleton]
  refine mem_span_singleton.1 <| (forall_coeff_sub_mem_iff (x + z) x _ (i + 1)).1
    (fun j hj ↦ mem_span_singleton.2 <|
      pow_dvd_coeff_of_mem_pow hπ (m := i + 1) (by simpa using hz) hj) i (Nat.lt_succ_self i)

/-- If `π = 0` in `A` and the `q`-power map of `A` is surjective, the `(π, [ϖ])`-adic topology
on `W_O(A)` is the product topology of the coordinates, each with the `ϖ`-adic topology. -/
theorem adicTopology_span_algebraMap_self_teichmuller_eq_induced_coeff (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) (ϖ : A) :
    (span {algebraMap O (W A) π, teichmuller ϖ}).adicTopology =
      TopologicalSpace.induced RamifiedWittVector.coeff
        (@Pi.topologicalSpace ℕ (fun _ ↦ A) fun _ ↦ (span {ϖ}).adicTopology) := by
  let : TopologicalSpace A := (span {ϖ}).adicTopology
  let I := span {algebraMap O (W A) π, teichmuller ϖ}
  refine le_antisymm (adicTopology_span_algebraMap_self_teichmuller_le_induced_coeff hπ ϖ) ?_
  refine le_of_nhds_le_nhds fun x ↦ ?_
  refine (@hasBasis_nhds_adic (W A) _ I x).ge_iff.2 fun N _ ↦ ?_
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

section Topology

variable [TopologicalSpace A] [TopologicalSpace (RamifiedWittVector π A)] {ϖ : A}
  (hI : IsAdic (span {algebraMap O (RamifiedWittVector π A) π, teichmuller ϖ}))
  (hϖ : IsAdic (span {ϖ}))

include hI hϖ

/-- If π vanishes in A, every Witt coordinate is continuous for the adic topologies. -/
theorem continuous_coeff (hπ : algebraMap O A π = 0) (n : ℕ) :
    Continuous fun x : W A ↦ x.coeff n := by
  rw [IsAdic] at hI hϖ
  have h := hI.le.trans (adicTopology_span_algebraMap_self_teichmuller_le_induced_coeff hπ ϖ)
  rw [← hϖ] at h
  exact (continuous_apply n).comp (continuous_iff_le_induced.2 h)

/-- The zeroth ghost component, which is the zeroth coordinate, is an open quotient map
from the `(π, [ϖ])`-adic to the `ϖ`-adic topology when `π = 0` in `A`. -/
theorem isOpenQuotientMap_ghostComponent_zero (hπ : algebraMap O A π = 0) :
    IsOpenQuotientMap (ghostComponent 0 : W A →ₐ[O] A) := by
  let f := ((ghostComponent 0 : W A →ₐ[O] A) : W A →+* A)
  have hsurj : Function.Surjective f :=
    fun x ↦ ⟨teichmuller x, by rw [RingHom.coe_coe, ghostComponent_zero, coeff_zero_teichmuller]⟩
  have hmap : (span {algebraMap O (W A) π, teichmuller ϖ}).map f = span {ϖ} := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    simp [f, AlgHomClass.commutes, hπ]
  exact hI.isOpenQuotientMap_of_surjective hsurj (hmap ▸ hϖ)

omit [TopologicalSpace A] hϖ in
/-- For any coefficient algebra, powers of the zeroth ghost kernel tend to zero in the
`(π, [ϖ])`-adic topology. -/
theorem exists_ker_ghostComponent_zero_pow_subset {U : Set (W A)} (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ,
      ((RingHom.ker ((ghostComponent 0 : W A →ₐ[O] A) : W A →+* A) ^ n : Ideal (W A)) :
        Set (W A)) ⊆ U := by
  obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.1 hU
  refine ⟨2 * n, ?_⟩
  rw [ker_ghostComponent_zero, pow_mul]
  exact (SetLike.coe_subset_coe.2 (pow_right_mono (verschiebungIdeal_sq_le.trans
    (span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))) n)).trans hn

/-- If `π = 0` in `A`, a ramified Witt vector is topologically nilpotent for the
`(π, [ϖ])`-adic topology exactly when its zeroth coordinate is topologically nilpotent for
the `ϖ`-adic topology. -/
theorem isTopologicallyNilpotent_iff_coeff_zero (hπ : algebraMap O A π = 0) {x : W A} :
    IsTopologicallyNilpotent x ↔ IsTopologicallyNilpotent (x.coeff 0) := by
  have hf := isOpenQuotientMap_ghostComponent_zero hI hϖ hπ
  rw [← ghostComponent_zero]
  refine ⟨fun h ↦ h.map hf.continuous, fun h ↦ ?_⟩
  let _ := hI.isLinearTopology
  exact IsLinearTopology.isTopologicallyNilpotent_of_map
    (f := ((ghostComponent 0 : W A →ₐ[O] A) : W A →+* A)) hf.isOpenMap
    (fun _ ↦ Ideal.isTopologicallyNilpotent_of_mem
      (fun _ hU ↦ exists_ker_ghostComponent_zero_pow_subset hI hU)) h

omit hI hϖ

/-- The zeroth ghost component as a continuous algebra map. -/
noncomputable def ghostComponentZeroContinuousAlgHom
    (hI : IsAdic (span {algebraMap O (W A) π, teichmuller ϖ})) (hϖ : IsAdic (span {ϖ}))
    (hπA : algebraMap O A π = 0) :
    W A →A[O] A :=
  ⟨ghostComponent 0, (continuous_coeff hI hϖ hπA 0).congr fun x ↦ (ghostComponent_zero x).symm⟩

/-- The continuous reduction takes the zeroth Witt coordinate. -/
@[simp]
theorem ghostComponentZeroContinuousAlgHom_apply
    (hI : IsAdic (span {algebraMap O (W A) π, teichmuller ϖ})) (hϖ : IsAdic (span {ϖ}))
    (hπA : algebraMap O A π = 0)
    (x : W A) :
    ghostComponentZeroContinuousAlgHom hI hϖ hπA x = x.coeff 0 :=
  ghostComponent_zero x

/-- The underlying ring homomorphism of continuous reduction is the zeroth ghost component. -/
@[simp]
theorem coe_ghostComponentZeroContinuousAlgHom
    (hI : IsAdic (span {algebraMap O (W A) π, teichmuller ϖ})) (hϖ : IsAdic (span {ϖ}))
    (hπA : algebraMap O A π = 0) :
    (ghostComponentZeroContinuousAlgHom hI hϖ hπA : W A →+* A) =
      ((ghostComponent 0 : W A →ₐ[O] A) : W A →+* A) := by
  ext x
  rw [RingHom.coe_coe, RingHom.coe_coe, ghostComponentZeroContinuousAlgHom_apply,
    ghostComponent_zero]

end Topology

/-- If `π = 0` in `A`, then `W_O(A)` is complete for the Verschiebung ideal, the kernel of the
zeroth coordinate. The square of this ideal lies in `(π)`, so its adic topology is the `π`-adic
one. -/
theorem isAdicComplete_verschiebungIdeal (hπ : algebraMap O A π = 0) :
    IsAdicComplete (verschiebungIdeal π A) (W A) := by
  have := isAdicComplete_span_algebraMap_self (O := O) hπ
  refine .of_pow_le_of_pow_le (I := span {algebraMap O (W A) π}) (k := 2) (l := 1)
    verschiebungIdeal_sq_le ?_
  rw [pow_one, span_singleton_le_iff_mem, mem_verschiebungIdeal_iff, ← ghostComponent_zero,
    AlgHom.commutes, hπ]

end TauCeti.RamifiedWittVector
