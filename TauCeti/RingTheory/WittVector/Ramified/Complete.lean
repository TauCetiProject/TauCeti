/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.RingTheory.WittVector.Ramified.Teichmuller
public import TauCeti.RingTheory.WittVector.Ramified.Truncated
public import TauCeti.RingTheory.WittVector.Ramified.Verschiebung

/-!
# The `(π, [ϖ])`-adic topology on ramified Witt vectors

Let `A` be an `O`-algebra in which `π` vanishes and whose `q`-power map is surjective, for
instance a perfect `𝔽_q`-algebra, and let `ϖ ∈ A`. A ramified Witt vector `x` lies in the ideal
`(π ^ n, [ϖ] ^ m)` exactly when `ϖ ^ (m * q ^ i)` divides the coordinate `x_i` for all `i < n`.
It follows that the `(π, [ϖ])`-adic topology is the product topology of the coordinates, each with
the `ϖ`-adic topology, and that `W_O(A)` is `(π, [ϖ])`-adically complete when `A` is
`ϖ`-adically complete.

## Main results

* `TauCeti.RamifiedWittVector.mem_span_pow_teichmuller_pow_iff`: membership in
  `(π ^ n, [ϖ] ^ m)`.
* `TauCeti.RamifiedWittVector.isAdicComplete_span_teichmuller`: `W_O(A)` is
  `(π, [ϖ])`-adically complete.
* `TauCeti.RamifiedWittVector.adicTopology_span_teichmuller_eq_induced_coeff`: the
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

/-- When `π = 0` in `A`, multiplication by `π ^ n` shifts the coordinates by `n` and raises them
to the power `q ^ n`. -/
private theorem coeff_pow_mul (hπ : algebraMap O A π = 0) (n : ℕ) (x : W A) (i : ℕ) :
    (algebraMap O (W A) π ^ n * x).coeff i = if i < n then 0 else x.coeff (i - n) ^ q ^ n := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← verschiebung_frobenius hπ]
    cases i with
    | zero => simp
    | succ i =>
      rw [verschiebung_coeff_succ, coeff_frobenius_of_algebraMap_eq_zero hπ, ih]
      simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
      split
      · exact zero_pow (Nat.card_pos (α := ResidueField O)).ne'
      · rw [← pow_mul, ← pow_succ]

/-- The first `n` coordinates of `x - y` lie in `J` if and only if those of `x` and `y` agree
modulo `J`. -/
private theorem forall_coeff_sub_mem_iff (x y : W A) (J : Ideal A) (n : ℕ) :
    (∀ i < n, (x - y).coeff i ∈ J) ↔ ∀ i < n, x.coeff i - y.coeff i ∈ J := by
  let f : A →ₐ[O] A ⧸ J := Ideal.Quotient.mkₐ O J
  have hf (a : A) : f a = 0 ↔ a ∈ J := Ideal.Quotient.eq_zero_iff_mem
  have h₁ : truncate n (map f (x - y)) = 0 ↔ ∀ i < n, f ((x - y).coeff i) = 0 := by
    simp only [TruncatedRamifiedWittVector.ext_iff, funext_iff, coeff_truncate,
      TruncatedRamifiedWittVector.zero_coeff, coeff_map, Fin.forall_iff]
  have h₂ : truncate n (map f x) = truncate n (map f y) ↔
      ∀ i < n, f (x.coeff i) = f (y.coeff i) := by
    simp only [TruncatedRamifiedWittVector.ext_iff, funext_iff, coeff_truncate, coeff_map,
      Fin.forall_iff]
  simp only [← hf, map_sub f (x.coeff _), sub_eq_zero]
  rw [← h₁, ← h₂, map_sub, map_sub, sub_eq_zero]

/-- If `π = 0` in `A` and the `q`-power map of `A` is surjective, a ramified Witt vector lies in
`(π ^ n, [ϖ] ^ m)` if and only if `ϖ ^ (m * q ^ i)` divides its `i`-th coordinate for all `i < n`.
-/
theorem mem_span_pow_teichmuller_pow_iff (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) {ϖ : A} {x : W A} {n m : ℕ} :
    x ∈ span {algebraMap O (W A) π ^ n, teichmuller ϖ ^ m} ↔
      ∀ i < n, ϖ ^ (m * q ^ i) ∣ x.coeff i := by
  have h0 (a : W A) : truncate n (algebraMap O (W A) π ^ n * a) = 0 :=
    RingHom.mem_ker.1 <| (mem_ker_truncate _).2 fun j hj ↦ by rw [coeff_pow_mul hπ, ite_eq_left hj]
  have hcoeff (b : W A) (i : ℕ) :
      (teichmuller ϖ ^ m * b).coeff i = ϖ ^ (m * q ^ i) * b.coeff i := by
    rw [← map_pow, coeff_teichmuller_mul, ← pow_mul]
  rw [mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩ i hi
    have htr : truncate n (a * algebraMap O (W A) π ^ n + b * teichmuller ϖ ^ m) =
        truncate n (teichmuller ϖ ^ m * b) := by
      rw [mul_comm a, mul_comm b, map_add, h0, zero_add]
    have hc := congrArg (fun z ↦ z.coeff ⟨i, hi⟩) htr
    simp only [coeff_truncate, hcoeff] at hc
    exact hc ▸ dvd_mul_right _ _
  · intro hx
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
    rw [coeff_pow_mul hπ]
    split
    · exact (hz i ‹_›).symm
    · rw [coeff_mk]
      exact (ha _).trans (by rw [Nat.sub_add_cancel (by omega : n ≤ i)])

/-- If `x - y` lies in `(π ^ n, [ϖ] ^ m)`, the first `n` coordinates of `x` and `y` agree modulo
`ϖ ^ m`. -/
private theorem pow_dvd_coeff_sub_coeff (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) {ϖ : A} {x y : W A} {n m : ℕ}
    (h : x - y ∈ span {algebraMap O (W A) π ^ n, teichmuller ϖ ^ m}) {i : ℕ} (hi : i < n) :
    ϖ ^ m ∣ x.coeff i - y.coeff i :=
  mem_span_singleton.1 <| (forall_coeff_sub_mem_iff x y _ n).1
    (fun j hj ↦ mem_span_singleton.2 <|
      (pow_dvd_pow ϖ (Nat.le_mul_of_pos_right m (pow_pos Nat.card_pos j))).trans
        ((mem_span_pow_teichmuller_pow_iff hπ hA).1 h j hj)) i hi

/-- The power `(π, [ϖ]) ^ (n + m)` is contained in `(π ^ n, [ϖ] ^ m)`. -/
private theorem span_teichmuller_pow_add_le (ϖ : A) (n m : ℕ) :
    span {algebraMap O (W A) π, teichmuller ϖ} ^ (n + m) ≤
      span {algebraMap O (W A) π ^ n, teichmuller ϖ ^ m} := by
  rw [span_insert, span_insert, ← span_singleton_pow, ← span_singleton_pow]
  exact sup_pow_add_le_pow_sup_pow

/-- The ideal `(π ^ n, [ϖ] ^ n)` is contained in `(π, [ϖ]) ^ n`. -/
private theorem span_pow_teichmuller_pow_le (ϖ : A) (n : ℕ) :
    span {algebraMap O (W A) π ^ n, teichmuller ϖ ^ n} ≤
      span {algebraMap O (W A) π, teichmuller ϖ} ^ n := by
  rw [span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨pow_mem_pow (subset_span (Set.mem_insert _ _)) n,
    pow_mem_pow (subset_span (Set.mem_insert_of_mem _ rfl)) n⟩

/-- If `π = 0` in `A`, the `q`-power map of `A` is surjective and `A` is `ϖ`-adically complete,
then `W_O(A)` is `(π, [ϖ])`-adically complete. -/
theorem isAdicComplete_span_teichmuller (hπ : algebraMap O A π = 0)
    (hA : Function.Surjective fun a : A ↦ a ^ q) (ϖ : A) [IsAdicComplete (span {ϖ}) A] :
    IsAdicComplete (span {algebraMap O (W A) π, teichmuller ϖ}) (W A) where
  haus' x hx := by
    simp only [smul_eq_mul, mul_top, SModEq.zero] at hx
    ext i
    rw [zero_coeff]
    refine IsHausdorff.haus (inferInstance : IsHausdorff (span {ϖ}) A) _ fun m ↦ ?_
    simp only [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton]
    simpa using pow_dvd_coeff_sub_coeff hπ hA (y := 0)
      (by simpa using span_teichmuller_pow_add_le ϖ (i + 1) m (hx _)) (Nat.lt_succ_self i)
  prec' f hf := by
    simp only [smul_eq_mul, mul_top, SModEq.sub_mem] at hf ⊢
    -- The coordinates of `f (k + k)` and `f (l + l)` below `k` agree modulo `ϖ ^ k`.
    have key {k l : ℕ} (hkl : k ≤ l) {i : ℕ} (hi : i < k) :
        ϖ ^ k ∣ (f (k + k)).coeff i - (f (l + l)).coeff i :=
      pow_dvd_coeff_sub_coeff hπ hA (span_teichmuller_pow_add_le ϖ k k (hf (by omega))) hi
    choose L hL using fun i ↦ IsPrecomplete.prec (inferInstance : IsPrecomplete (span {ϖ}) A)
      (f := fun k ↦ (f (k + i + 1 + (k + i + 1))).coeff i) fun {k l} hkl ↦ by
        simp only [smul_eq_mul, mul_top, SModEq.sub_mem, span_singleton_pow, mem_span_singleton]
        exact (pow_dvd_pow ϖ (by omega)).trans (key (by omega) (by omega))
    simp only [smul_eq_mul, mul_top, SModEq.sub_mem, span_singleton_pow,
      mem_span_singleton] at hL
    refine ⟨mk L, fun n ↦ ?_⟩
    set M := n * q ^ n
    set N := M + n + (M + n)
    have hn : n ≤ N := by omega
    rw [← sub_add_sub_cancel _ (f N)]
    refine add_mem (hf hn) (span_pow_teichmuller_pow_le ϖ n <|
      (mem_span_pow_teichmuller_pow_iff hπ hA).2 fun i hi ↦ ?_)
    have hM : n * q ^ i ≤ M := Nat.mul_le_mul_left n (Nat.pow_le_pow_right Nat.card_pos hi.le)
    refine (pow_dvd_pow ϖ hM).trans (mem_span_singleton.1 <|
      (forall_coeff_sub_mem_iff (f N) (mk L) (span {ϖ ^ M}) n).2 (fun j hj ↦ ?_) i hi)
    rw [mem_span_singleton, coeff_mk,
      ← sub_add_sub_cancel _ ((f (M + j + 1 + (M + j + 1))).coeff j)]
    refine dvd_add ?_ (hL j M)
    rw [dvd_sub_comm]
    exact (pow_dvd_pow ϖ (by omega)).trans (key (by omega) (by omega))

/-- If `π = 0` in `A` and the `q`-power map of `A` is surjective, the `(π, [ϖ])`-adic topology
on `W_O(A)` is the product topology of the coordinates, each with the `ϖ`-adic topology. -/
theorem adicTopology_span_teichmuller_eq_induced_coeff (hπ : algebraMap O A π = 0)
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
    refine pow_dvd_coeff_sub_coeff hπ hA ?_ (Nat.lt_succ_self i)
    simpa using span_teichmuller_pow_add_le ϖ (i + 1) m hz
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
    refine hmem.mono fun y hy ↦ ⟨y - x, span_pow_teichmuller_pow_le ϖ N ?_, add_sub_cancel _ _⟩
    refine (mem_span_pow_teichmuller_pow_iff hπ hA).2 fun i hi ↦ ?_
    refine (pow_dvd_pow ϖ (Nat.mul_le_mul_left N (Nat.pow_le_pow_right Nat.card_pos hi.le))).trans
      (mem_span_singleton.1 <| (forall_coeff_sub_mem_iff y x _ N).2
        (fun j hj ↦ hy j (Finset.mem_range.2 hj)) i hi)

end TauCeti.RamifiedWittVector
