/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.RingTheory.LaurentSeries.Basic
import Mathlib.Data.Fintype.Order
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Weighted lattices of Laurent series

A coefficient in degree `k` of component `i` has weight `k + w i`. The filtration by
lower bounds on these weights is complete along every positive arithmetic progression.
On each lattice `1 - T` is bijective when `T` raises weights by a uniform positive amount.
For a negative shift, use the inverse to compute the precise target lattice.

The coefficients form an additive commutative group with semiring action. The index type
can be infinite, and the weights lie in an Archimedean ordered floor ring. Permutations,
degree shifts and argument rescalings transport the filtration by the common weight change.
-/

public section

open HahnSeries Submodule
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {Γ : Type*} [Ring Γ] [LinearOrder Γ] [IsStrictOrderedRing Γ] [FloorRing Γ]
variable (S : Type*) [Semiring S]
variable {ι V : Type*} [AddCommGroup V] [Module S V] (w : ι → Γ) (c : Γ)

/-- Series of weight at least `c`, with weight `k + w i` in degree `k` of component `i`. -/
def weightedLattice : Submodule S (ι → HahnSeries ℤ V) :=
  Submodule.pi Set.univ (fun i ↦ lattice S V ⌈c - w i⌉)

/-- The weighted lattice is cut out by vanishing of the coefficients below the cutoff. -/
theorem mem_weightedLattice_iff (x : ι → HahnSeries ℤ V) :
    x ∈ weightedLattice S w c ↔ ∀ i (k : ℤ), (k : Γ) + w i < c → (x i).coeff k = 0 := by
  simp only [weightedLattice, Submodule.mem_pi, Set.mem_univ, forall_true_left,
    mem_lattice_iff, Int.lt_ceil, lt_sub_iff_add_lt]

variable {S c w}
/-- Raising the cutoff shrinks the weighted lattice. -/
theorem weightedLattice_antitone : Antitone (weightedLattice S (V := V) w) := by
  intro a b hab x hx
  exact (mem_weightedLattice_iff S w a x).mpr fun i k hk ↦
    (mem_weightedLattice_iff S w b x).mp hx i k (hk.trans_le hab)

/-- The filtration is exhaustive for finite tuples. -/
theorem exists_mem_weightedLattice [Finite ι] (S : Type*) [Semiring S] [Module S V]
    (w : ι → Γ) (x : ι → HahnSeries ℤ V) : ∃ c, x ∈ weightedLattice S w c := by
  obtain ⟨c, hc⟩ := Finite.bddBelow_range (fun i ↦ ((x i).order : Γ) + w i)
  refine ⟨c, (mem_weightedLattice_iff _ _ _ _).mpr ?_⟩
  intro i k hk
  by_contra hn
  exact hk.not_ge ((hc (Set.mem_range_self i)).trans
    (add_le_add_left (by exact_mod_cast order_le_of_coeff_ne_zero hn) _))

/-- Weighted lattices are closed under subtraction even for a semiring of scalars. -/
theorem sub_mem_weightedLattice {x y : ι → HahnSeries ℤ V}
    (hx : x ∈ weightedLattice S w c) (hy : y ∈ weightedLattice S w c) :
    x - y ∈ weightedLattice S w c := by
  simp only [mem_weightedLattice_iff] at hx hy ⊢
  intro i k hk
  rw [Pi.sub_apply, coeff_sub, hx i k hk, hy i k hk, sub_zero]

/-- A bijection on each filtration step with a fixed offset is globally bijective
when the index type is finite. -/
theorem bijective_of_bijOn_weightedLattice [Finite ι] {d : Γ}
    {f : (ι → HahnSeries ℤ V) → ι → HahnSeries ℤ V}
    (h : ∀ c, Set.BijOn f (weightedLattice S (V := V) w c)
      (weightedLattice S (V := V) w (c + d))) :
    Function.Bijective f := by
  constructor
  · intro x y he
    obtain ⟨a, ha⟩ := exists_mem_weightedLattice S w x
    obtain ⟨b, hb⟩ := exists_mem_weightedLattice S w y
    exact (h (min a b)).injOn (weightedLattice_antitone (min_le_left a b) ha)
      (weightedLattice_antitone (min_le_right a b) hb) he
  · intro y
    obtain ⟨c, hc⟩ := exists_mem_weightedLattice S w y
    obtain ⟨x, _, hx⟩ := (h (c - d)).surjOn (a := y) (by rwa [sub_add_cancel])
    exact ⟨x, hx⟩

variable {d : Γ}
variable [Archimedean Γ]

omit [FloorRing Γ] in
private theorem exists_weight_bound (hd : 0 < d) (c y : Γ) :
    ∃ n : ℕ, y < c + n * d := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul hd (y - c)
  exact ⟨n, by simpa only [nsmul_eq_mul, sub_lt_iff_lt_add'] using hn⟩

/-- When successive differences gain a fixed positive weight, the coefficients stabilize.
The limit agrees with the `n`-th approximation below weight `c + n * d`. -/
theorem exists_weightedLattice_limit (hd : 0 < d) (x : ℕ → ι → HahnSeries ℤ V)
    (hx : ∀ n : ℕ, x (n + 1) - x n ∈ weightedLattice S w (c + n * d)) :
    ∃ y, ∀ n : ℕ, y - x n ∈ weightedLattice S w (c + n * d) := by
  have hs (i : ι) (k : ℤ) (n m : ℕ) (hn : (k : Γ) + w i < c + n * d) (hm : n ≤ m) :
      (x m i).coeff k = (x n i).coeff k := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have h := (mem_weightedLattice_iff S _ _ _).mp (hx m) i k (hn.trans_le
        (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hd.le) _))
      rw [Pi.sub_apply, coeff_sub, sub_eq_zero] at h
      exact h.trans ih
  choose N hN using fun (i : ι) (k : ℤ) ↦ exists_weight_bound hd c ((k : Γ) + w i)
  let f (i : ι) (k : ℤ) := (x (N i k) i).coeff k
  have he (i : ι) (k : ℤ) (n : ℕ) (hn : (k : Γ) + w i < c + n * d) :
      f i k = (x n i).coeff k := by
    rcases le_total (N i k) n with h|h
    · exact (hs i k _ _ (hN i k) h).symm
    · exact hs i k _ _ hn h
  have hb (i : ι) : BddBelow (Function.support (f i)) := by
    refine ⟨min (x 0 i).order ⌈c - w i⌉, fun k hk ↦ ?_⟩
    by_cases h : k < ⌈c - w i⌉
    · apply min_le_of_left_le
      apply order_le_of_coeff_ne_zero
      rw [← he i k 0 (by simpa using
        (lt_sub_iff_add_lt.mp (Int.lt_ceil.mp h)))]
      exact hk
    · exact min_le_of_right_le (le_of_not_gt h)
  refine ⟨fun i ↦ HahnSeries.ofSuppBddBelow (f i) (hb i), fun n ↦ ?_⟩
  rw [mem_weightedLattice_iff]
  intro i k hk
  rw [Pi.sub_apply, coeff_sub, coeff_ofSuppBddBelow, he i k n hk, sub_self]

/-- The intersection of the lattices along any positive arithmetic progression is zero. -/
theorem eq_zero_of_mem_weightedLattice (hd : 0 < d) {x : ι → HahnSeries ℤ V}
    (hx : ∀ n : ℕ, x ∈ weightedLattice S w (c + n * d)) : x = 0 := by
  ext i k
  obtain ⟨n, hn⟩ := exists_weight_bound hd c ((k : Γ) + w i)
  exact (mem_weightedLattice_iff S _ _ _).mp (hx n) i k hn

variable (T : Module.End S (ι → HahnSeries ℤ V))
    (hT : ∀ a : Γ, ∀ x ∈ weightedLattice S w a, T x ∈ weightedLattice S w (a + d))

include hT in
/-- Subtracting a strictly weight-raising operator from the identity is bijective on
every weighted lattice, with no finiteness assumption on the index type. -/
theorem bijOn_one_sub_weightedLattice_of_pos (hd : 0 < d) (c : Γ) :
    Set.BijOn (fun x ↦ x - T x) (weightedLattice S (V := V) w c : Set (ι → HahnSeries ℤ V))
      (weightedLattice S (V := V) w c) := by
  have hc : ∀ x ∈ weightedLattice S w c, T x ∈ weightedLattice S w c :=
    fun x hx ↦ weightedLattice_antitone (le_add_of_nonneg_right hd.le) (hT c x hx)
  refine ⟨fun x hx ↦ sub_mem_weightedLattice hx (hc x hx), ?_, ?_⟩
  · intro x hx y hy he
    change x - T x = y - T y at he
    have hh : T (x - y) = x - y := by
      rw [map_sub, eq_comm, sub_eq_sub_iff_add_eq_add, add_comm (T x)]
      exact sub_eq_sub_iff_add_eq_add.mp he
    apply sub_eq_zero.mp
    apply eq_zero_of_mem_weightedLattice (S := S) (w := w) (c := c) hd
    intro n
    induction n with
    | zero => simpa using sub_mem_weightedLattice hx hy
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact hh ▸ hT _ _ ih
  · intro x hx
    let s (n : ℕ) := (fun z ↦ x + T z)^[n] 0
    have hs (n : ℕ) : s (n + 1) = x + T (s n) := Function.iterate_succ_apply' _ _ _
    have ht (n : ℕ) : s (n + 1) - s n ∈ weightedLattice S w (c + n * d) := by
      induction n with
      | zero => simpa [s] using hx
      | succ n ih =>
        rw [hs, hs n, add_sub_add_left_eq_sub, ← map_sub, Nat.cast_succ, add_mul,
          one_mul, ← add_assoc]
        exact hT _ _ ih
    obtain ⟨y, hy⟩ := exists_weightedLattice_limit hd s ht
    refine ⟨y, by simpa [s] using hy 0, ?_⟩
    change y - T y = x
    apply sub_eq_zero.mp
    apply eq_zero_of_mem_weightedLattice (S := S) (w := w) (c := c) hd
    intro n
    have h := hT _ _ (hy n)
    have h' := hy (n + 1)
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hs] at h'
    rw [map_sub] at h
    convert weightedLattice_antitone (le_add_of_nonneg_right hd.le)
      (sub_mem_weightedLattice h' h) using 1
    abel

/-- For an invertible negative shift, the difference maps each lattice bijectively to
the shifted lattice. -/
theorem bijOn_one_sub_weightedLattice_of_neg
    (U : (ι → HahnSeries ℤ V) ≃ₗ[S] (ι → HahnSeries ℤ V)) (hd : d < 0)
    (hu : ∀ a : Γ, Set.BijOn U (weightedLattice S (V := V) w a)
      (weightedLattice S (V := V) w (a + d))) (c : Γ) :
    Set.BijOn (fun x ↦ x - U x) (weightedLattice S (V := V) w c)
      (weightedLattice S (V := V) w (c + d)) := by
  have ht (a : Γ) (x : ι → HahnSeries ℤ V) (hx : x ∈ weightedLattice S w a) :
      U.symm x ∈ weightedLattice S w (a + -d) := by
    obtain ⟨y, hy, rfl⟩ := (hu (a + -d)).surjOn (a := x) (by
      rw [neg_add_cancel_right]; exact hx)
    rwa [LinearEquiv.symm_apply_apply]
  have hv := bijOn_one_sub_weightedLattice_of_pos U.symm.toLinearMap ht (neg_pos.mpr hd) (c + d)
  have hn : Set.BijOn (fun x : ι → HahnSeries ℤ V ↦ -x) (weightedLattice S (V := V) w (c + d))
      (weightedLattice S (V := V) w (c + d)) :=
    (Equiv.neg _).bijOn fun x ↦ by
      simp [mem_weightedLattice_iff]
  convert hn.comp (hv.comp (hu c)) using 1
  funext x
  simp

omit [Archimedean Γ] in
/-- A permutation of components and translation of degrees preserving coefficient vanishing
transports each lattice by the resulting change of weight. -/
theorem bijOn_weightedLattice_of_coeff
    (U : (ι → HahnSeries ℤ V) ≃ₗ[S] (ι → HahnSeries ℤ V))
    (σ : Equiv.Perm ι) (e : ι → ℤ)
    (hw : ∀ i, (e i : Γ) + w (σ i) = w i + d)
    (hu : ∀ x i k, (U x (σ i)).coeff (k + e i) = 0 ↔ (x i).coeff k = 0)
    (c : Γ) :
    Set.BijOn U (weightedLattice S (V := V) w c) (weightedLattice S (V := V) w (c + d)) := by
  have he (x : ι → HahnSeries ℤ V) :
      U x ∈ weightedLattice S w (c + d) ↔ x ∈ weightedLattice S w c := by
    rw [mem_weightedLattice_iff, mem_weightedLattice_iff, σ.surjective.forall]
    apply forall_congr'
    intro i
    rw [(Equiv.addRight (e i)).surjective.forall]
    apply forall_congr'
    intro k
    rw [Equiv.coe_addRight, Int.cast_add, add_assoc, hw, ← add_assoc, add_lt_add_iff_right, hu]
  exact U.toEquiv.bijOn he

/-- For a nonzero weight shift, the difference from the identity is bijective onto the
lattice with cutoff shifted by the negative part of the change in weight. -/
theorem bijOn_one_sub_weightedLattice_of_ne_zero
    (U : (ι → HahnSeries ℤ V) ≃ₗ[S] (ι → HahnSeries ℤ V)) (hd : d ≠ 0)
    (hu : ∀ a : Γ, Set.BijOn U (weightedLattice S (V := V) w a)
      (weightedLattice S (V := V) w (a + d))) (c : Γ) :
    Set.BijOn (fun x ↦ x - U x) (weightedLattice S (V := V) w c)
      (weightedLattice S (V := V) w (c + min 0 d)) := by
  rcases hd.lt_or_gt with h|h
  · rw [min_eq_right h.le]
    exact bijOn_one_sub_weightedLattice_of_neg U h hu c
  rw [min_eq_left h.le, add_zero]
  exact bijOn_one_sub_weightedLattice_of_pos U.toLinearMap (fun a _ hx ↦ (hu a).mapsTo hx) h c

/-- With finitely many components a nonzero uniform weight shift gives a bijective
difference operator on the full product. -/
theorem one_sub_bijective_of_weightedLattice_shift [Finite ι]
    (U : (ι → HahnSeries ℤ V) ≃ₗ[S] (ι → HahnSeries ℤ V)) (hd : d ≠ 0)
    (hu : ∀ a : Γ, Set.BijOn U (weightedLattice S (V := V) w a)
      (weightedLattice S (V := V) w (a + d))) :
    Function.Bijective (fun x ↦ x - U x) :=
  bijective_of_bijOn_weightedLattice (bijOn_one_sub_weightedLattice_of_ne_zero U hd hu)

variable {R : Type*} [CommRing R]

/-- Rescale each argument, multiply each component by a monomial unit, and permute. -/
noncomputable def monomialRescalePerm (σ : Equiv.Perm ι) (e : ι → ℤ) (a q : ι → Rˣ) :
    (ι → R⸨X⸩) ≃ₗ[R] (ι → R⸨X⸩) :=
  (LinearEquiv.piCongrRight fun i ↦
    (rescale (q i)).toLinearEquiv.trans
      ((LinearEquiv.smulOfUnit (M := R⸨X⸩) (Units.map
        (C : R →+* R⸨X⸩).toMonoidHom (a i) * unitX ^ e i)).restrictScalars R)).trans
        (LinearEquiv.piCongrLeft' R (fun _ ↦ R⸨X⸩) σ)

/-- The output at the permuted index uses the monomial and dilation of the input index. -/
theorem monomialRescalePerm_apply (σ : Equiv.Perm ι) (e : ι → ℤ) (a q : ι → Rˣ)
    (x : ι → R⸨X⸩) (i : ι) :
    monomialRescalePerm σ e a q x (σ i) =
      single (e i) (a i : R) * rescale (q i) (x i) := by
  simp [monomialRescalePerm, LinearEquiv.piCongrLeft'_apply, LinearEquiv.piCongrRight_apply,
    LinearEquiv.smulOfUnit, Units.smul_def, val_unitX_zpow, C_apply, single_mul_single]

omit [Archimedean Γ] in
/-- Monomial rescaling and permutation shift the filtration by the common weight change. -/
theorem bijOn_monomialRescalePerm (σ : Equiv.Perm ι) (e : ι → ℤ) (a q : ι → Rˣ)
    (hw : ∀ i, (e i : Γ) + w (σ i) = w i + d) (c : Γ) :
    Set.BijOn (monomialRescalePerm σ e a q) (weightedLattice R (V := R) w c)
      (weightedLattice R (V := R) w (c + d)) := by
  apply bijOn_weightedLattice_of_coeff _ σ e hw
  intro x i k
  rw [monomialRescalePerm_apply, coeff_single_mul, add_sub_cancel_right, coeff_rescale,
    (a i).isUnit.mul_right_eq_zero, (q i ^ k).isUnit.mul_right_eq_zero]


end TauCeti.LaurentSeries
