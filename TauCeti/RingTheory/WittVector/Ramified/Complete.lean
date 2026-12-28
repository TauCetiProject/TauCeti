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
import TauCeti.RingTheory.AdicCompletion.Coordinates
import TauCeti.RingTheory.Ideal.Span.Pair
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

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
* `TauCeti.RamifiedWittVector.isHausdorff_span_algebraMap_self_teichmuller`: `W_O(A)` is
  `(π, [ϖ])`-adically Hausdorff.
* `TauCeti.RamifiedWittVector.isAdicComplete_span_algebraMap_self_teichmuller`: `W_O(A)` is
  `(π, [ϖ])`-adically complete.
* `TauCeti.RamifiedWittVector.adicTopology_span_algebraMap_self_teichmuller_eq_induced_coeff`: the
  `(π, [ϖ])`-adic topology is the product topology on coordinates.
* `TauCeti.RamifiedWittVector.continuous_coeff`: each coordinate is continuous.
* `TauCeti.RamifiedWittVector.ghostComponentZeroContinuousAlgHom`: the continuous reduction.
  Its zeroth coordinate is the reduction, and the Teichmüller representatives prove surjectivity.
* `TauCeti.RamifiedWittVector.exists_ker_ghostComponent_zero_pow_subset`: the kernel powers
  tend to zero.
* `TauCeti.RamifiedWittVector.isOpenMap_ghostComponent_zero`: the reduction `W_O(A) → A` is open.
* `TauCeti.RamifiedWittVector.isTopologicallyNilpotent_iff_coeff_zero`: topological nilpotence is
  detected by the zeroth coordinate.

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
  have h0 : truncate n (a * algebraMap O (W A) π ^ n) = 0 :=
    RingHom.mem_ker.1 <| (mem_ker_truncate _).2 fun j hj ↦ by
      rw [mul_comm, coeff_algebraMap_pow_mul hπ, ite_eq_left hj]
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

/-- Reduction modulo an ideal kills a Witt vector exactly when it kills every coordinate. -/
theorem mem_ker_map_quotient_mkₐ_iff (J : Ideal A) (z : W A) :
    z ∈ RingHom.ker
      ((RamifiedWittVector.map (Ideal.Quotient.mkₐ O J) : W A →ₐ[O] W (A ⧸ J)) :
        W A →+* W (A ⧸ J)) ↔
      ∀ m, z.coeff m ∈ J := by
  simp [RingHom.mem_ker, RamifiedWittVector.ext_iff, funext_iff, Ideal.Quotient.eq_zero_iff_mem]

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

/-- The zeroth ghost component, which is the zeroth coordinate, is open from the `(π, [ϖ])`-adic to
the `ϖ`-adic topology when `π = 0` in `A`. -/
theorem isOpenMap_ghostComponent_zero (hπ : algebraMap O A π = 0) :
    IsOpenMap (ghostComponent 0 : W A →ₐ[O] A) := by
  let f := ((ghostComponent 0 : W A →ₐ[O] A) : W A →+* A)
  have hsurj : Function.Surjective f :=
    fun x ↦ ⟨teichmuller x, by rw [RingHom.coe_coe, ghostComponent_zero, coeff_zero_teichmuller]⟩
  have hmap : (span {algebraMap O (W A) π, teichmuller ϖ}).map f = span {ϖ} := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    simp [f, AlgHomClass.commutes, hπ]
  exact (hI.isOpenQuotientMap_of_surjective hsurj (hmap ▸ hϖ)).isOpenMap

omit [TopologicalSpace A] hϖ in
/-- Every neighbourhood of zero in `W_O(A)` contains a power of the kernel of the zeroth ghost
component, if `π = 0` in `A` and the `q`-power map of `A` is surjective. -/
theorem exists_ker_ghostComponent_zero_pow_subset (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) {U : Set (W A)} (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ,
      ((RingHom.ker ((ghostComponent 0 : W A →ₐ[O] A) : W A →+* A) ^ n : Ideal (W A)) :
        Set (W A)) ⊆ U := by
  obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.1 hU
  refine ⟨n, (SetLike.coe_subset_coe.2 (pow_right_mono (fun x hx ↦ ?_) n)).trans hn⟩
  rw [RingHom.mem_ker, RingHom.coe_coe, ghostComponent_zero] at hx
  have h := mem_span_algebraMap_self_pow_teichmuller_pow_iff hπ hA
    (ϖ := ϖ) (x := x) (n := 1) (m := 1)
  rw [pow_one, pow_one] at h
  refine h.2 fun i hi ↦ ?_
  rw [Nat.lt_one_iff.1 hi, hx]
  exact dvd_zero _

/-- If `π = 0` in `A` and the `q`-power map of `A` is surjective, a ramified Witt vector is
topologically nilpotent for the `(π, [ϖ])`-adic topology exactly when its zeroth coordinate is
topologically nilpotent for the `ϖ`-adic topology. -/
theorem isTopologicallyNilpotent_iff_coeff_zero (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) {x : W A} :
    IsTopologicallyNilpotent x ↔ IsTopologicallyNilpotent (x.coeff 0) := by
  rw [hI.isTopologicallyNilpotent_iff_mem_radical, hϖ.isTopologicallyNilpotent_iff_mem_radical,
    Ideal.mem_radical_iff, Ideal.mem_radical_iff]
  refine exists_congr fun k ↦ ?_
  have h := mem_span_algebraMap_self_pow_teichmuller_pow_iff hπ hA
    (ϖ := ϖ) (x := x ^ k) (n := 1) (m := 1)
  simp only [pow_one, Nat.lt_one_iff, forall_eq, pow_zero, one_mul] at h
  rw [h, mem_span_singleton, ← ghostComponent_zero, map_pow, ghostComponent_zero]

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

/-- The Teichmüller representatives show that the continuous reduction is surjective. -/
theorem ghostComponentZeroContinuousAlgHom_surjective
    (hI : IsAdic (span {algebraMap O (W A) π, teichmuller ϖ})) (hϖ : IsAdic (span {ϖ}))
    (hπA : algebraMap O A π = 0) :
    Function.Surjective (ghostComponentZeroContinuousAlgHom hI hϖ hπA) :=
  fun x ↦ ⟨teichmuller x, by simp⟩

/-- The uniformizer reduces to zero. -/
theorem isTopologicallyNilpotent_reduction_algebraMap
    (hI : IsAdic (span {algebraMap O (W A) π, teichmuller ϖ})) (hϖ : IsAdic (span {ϖ}))
    (hπA : algebraMap O A π = 0) :
    IsTopologicallyNilpotent
      (ghostComponentZeroContinuousAlgHom hI hϖ hπA
        (algebraMap O (W A) (algebraMap O O π))) := by
  rw [Algebra.algebraMap_self_apply, AlgHomClass.commutes, hπA]
  exact .zero

end Topology

end TauCeti.RamifiedWittVector
