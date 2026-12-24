/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
import Mathlib.Data.Fintype.Order
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Weighted lattices of Laurent series

A coefficient in degree `k` of component `i` has weight `k + w i`. The filtration by
lower bounds on these weights is complete along every positive arithmetic progression.
On each lattice `1 - T` is bijective when `T` raises weights by a uniform positive amount.
If an invertible operator shifts cutoffs by a fixed nonzero `d`, its difference from the
identity maps cutoff `c` bijectively to cutoff `c + min 0 d`. For a finite index type
this difference is also bijective on the whole space.

The coefficients form an additive commutative monoid with semiring action.
Subtraction and convergence of successive differences use an additive group. The index type
can be infinite, and the weights lie in an Archimedean ordered floor ring. Permutations,
degree shifts and argument rescalings transport the filtration by the common weight change.
-/

public section

open HahnSeries Submodule
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {Γ : Type*} [Ring Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [FloorRing Γ]
variable (S : Type*) [Semiring S]
variable {ι V : Type*} {d : Γ}

section Monoid
variable [AddCommMonoid V] [Module S V] (w : ι → Γ) (c : Γ)

/-- Series of weight at least `c`, with weight `k + w i` in degree `k` of component `i`. -/
def weightedLattice : Submodule S (ι → HahnSeries ℤ V) :=
  Submodule.pi Set.univ (fun i ↦ lattice S V ⌈c - w i⌉)

omit [IsOrderedAddMonoid Γ] in
/-- Each component belongs to the ordinary lattice at its shifted cutoff. -/
theorem mem_weightedLattice_iff_forall_mem_lattice (x : ι → HahnSeries ℤ V) :
    x ∈ weightedLattice S w c ↔ ∀ i, x i ∈ lattice S V ⌈c - w i⌉ := by
  simp only [weightedLattice, Submodule.mem_pi, Set.mem_univ, forall_true_left]

/-- The weighted lattice is cut out by vanishing of the coefficients below the cutoff. -/
theorem mem_weightedLattice_iff (x : ι → HahnSeries ℤ V) :
    x ∈ weightedLattice S w c ↔ ∀ i (k : ℤ), (k : Γ) + w i < c → (x i).coeff k = 0 := by
  simp only [mem_weightedLattice_iff_forall_mem_lattice, mem_lattice_iff, Int.lt_ceil,
    lt_sub_iff_add_lt]

omit [IsOrderedAddMonoid Γ] in
/-- The underlying set of a weighted lattice is independent of the scalar semiring. -/
theorem coe_weightedLattice_eq (A : Type*) [Semiring A] [Module A V] :
    (weightedLattice S (V := V) w c : Set (ι → HahnSeries ℤ V)) =
      (weightedLattice A (V := V) w c : Set (ι → HahnSeries ℤ V)) := by
  ext
  simp only [SetLike.mem_coe, mem_weightedLattice_iff_forall_mem_lattice, mem_lattice_iff]

variable {S c w}
/-- Raising the cutoff shrinks the weighted lattice. -/
theorem weightedLattice_antitone : Antitone (weightedLattice S (V := V) w) := by
  intro a b hab x hx
  simp only [mem_weightedLattice_iff] at hx ⊢
  exact fun i k hk ↦ hx i k (hk.trans_le hab)

/-- The filtration is exhaustive for finite tuples. -/
theorem exists_mem_weightedLattice [Finite ι] (S : Type*) [Semiring S] [Module S V]
    (w : ι → Γ) (x : ι → HahnSeries ℤ V) : ∃ c, x ∈ weightedLattice S w c := by
  obtain ⟨a, ha⟩ := exists_forall_mem_lattice S x
  obtain ⟨b, hb⟩ := Finite.bddBelow_range w
  refine ⟨(a : Γ) + b, (mem_weightedLattice_iff_forall_mem_lattice ..).mpr fun i ↦ ?_⟩
  apply lattice_antitone _ (ha i)
  apply Int.ceil_le.mpr
  rw [sub_le_iff_le_add, add_le_add_iff_left]
  exact hb (Set.mem_range_self i)

/-- A bijection on each filtration step with a fixed offset is globally bijective
when the index type is finite. -/
theorem bijective_of_bijOn_weightedLattice [Finite ι] {d : Γ}
    {f : (ι → HahnSeries ℤ V) → ι → HahnSeries ℤ V}
    (h : ∀ c, Set.BijOn f (weightedLattice S (V := V) w c)
      (weightedLattice S (V := V) w (c + d))) :
    Function.Bijective f := by
  let L := fun a ↦ (weightedLattice S (V := V) w a : Set (ι → HahnSeries ℤ V))
  have hd : Directed (· ⊆ ·) L :=
    (show Antitone L from fun _ _ hab ↦
      weightedLattice_antitone (S := S) (V := V) (w := w) hab).directed_le
  have he : (⋃ a, L a) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (exists_mem_weightedLattice S w x)
  have ht := Set.bijOn_iUnion_of_directed (t := fun i ↦ L (Equiv.addRight d i)) hd h
  rwa [(Equiv.addRight d).surjective.iUnion_comp, he, Set.bijOn_univ] at ht

variable [Archimedean Γ]

omit [Archimedean Γ] in
/-- A reindexing of components and translation of degrees preserving coefficient vanishing
transports each lattice by the resulting change of weight. -/
theorem _root_.Equiv.bijOn_weightedLattice_of_coeff
    {κ : Type*} {w' : κ → Γ} (U : (ι → HahnSeries ℤ V) ≃ (κ → HahnSeries ℤ V))
    (σ : ι ≃ κ) (e : ι → ℤ)
    (hw : ∀ i, (e i : Γ) + w' (σ i) = w i + d)
    (hu : ∀ x i k, (U x (σ i)).coeff (k + e i) = 0 ↔ (x i).coeff k = 0)
    (c : Γ) :
    Set.BijOn U (weightedLattice S (V := V) w c) (weightedLattice S (V := V) w' (c + d)) := by
  have he (x : ι → HahnSeries ℤ V) :
      U x ∈ weightedLattice S w' (c + d) ↔ x ∈ weightedLattice S w c := by
    rw [mem_weightedLattice_iff, mem_weightedLattice_iff, σ.surjective.forall]
    apply forall_congr'
    intro i
    rw [(Equiv.addRight (e i)).surjective.forall]
    apply forall_congr'
    intro k
    have bound : ((k + e i : ℤ) : Γ) + w' (σ i) < c + d ↔ (k : Γ) + w i < c := by
      push_cast
      have shift : (k : Γ) + e i + w' (σ i) = (k : Γ) + w i + d := by
        rw [add_assoc, hw i, ← add_assoc]
      rw [shift, add_lt_add_iff_right]
    rw [Equiv.coe_addRight, bound, hu]
  exact U.bijOn he

end Monoid

variable {S} {c : Γ} {w : ι → Γ} [AddCommGroup V] [Module S V]

variable [Archimedean Γ]

/-- The filtration on a single series is complete along positive progressions of cutoffs. -/
theorem isCompleteFiltration_lattice_progression {A : Type*} [Ring A] [Module A V]
    (hd : 0 < d) (w c : Γ) :
    TauCeti.IsCompleteFiltration (fun n : ℕ ↦ lattice A V ⌈c + n * d - w⌉) := by
  let L (k : ℤ) (n : ℕ) : Submodule A V := if (k : Γ) + w < c + n * d then ⊥ else ⊤
  have hL (k : ℤ) : TauCeti.IsCompleteFiltration (L k) := by
    obtain ⟨n, hn⟩ := exists_lt_nsmul hd ((k : Γ) + w - c)
    rw [nsmul_eq_mul, sub_lt_iff_lt_add'] at hn
    refine TauCeti.IsCompleteFiltration.of_eq_bot ?_ (N := n) (ite_eq_left hn)
    intro a b hab
    have h : c + a * d ≤ c + b * d := by
      rw [add_le_add_iff_left, ← nsmul_eq_mul, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_left hd.le hab
    by_cases ha : (k : Γ) + w < c + a * d
    · simp [L, ha, ha.trans_le h]
    · simp [L, ha]
  let f : HahnSeries ℤ V →ₗ[A] (ℤ → V) := LinearMap.pi fun k ↦ coeff.linearMap k
  have hcoeff : ⇑f = HahnSeries.coeff := by
    funext x k
    simp [f]
  have hf : Function.Injective f := by
    rw [hcoeff]
    exact HahnSeries.coeff_injective
  have hr : Submodule.pi Set.univ (fun k ↦ L k 0) ≤ LinearMap.range f := by
    intro g hg
    have hb : BddBelow (Function.support g) := by
      refine ⟨⌈c - w⌉, fun k hk ↦ le_of_not_gt fun h ↦ hk ?_⟩
      have hh := Submodule.mem_pi.mp hg k trivial
      simpa [L, lt_sub_iff_add_lt.mp (Int.lt_ceil.mp h)] using hh
    refine ⟨HahnSeries.ofSuppBddBelow g hb, ?_⟩
    rw [hcoeff, coeff_ofSuppBddBelow]
  convert (TauCeti.IsCompleteFiltration.pi hL).comap f hf hr using 1
  funext n
  ext x
  simp only [mem_lattice_iff, Int.lt_ceil, lt_sub_iff_add_lt, mem_comap, mem_pi, Set.mem_univ,
    forall_const, L, f, LinearMap.pi_apply, coeff.linearMap_apply]
  exact forall_congr' fun k ↦ by split <;> rename_i h <;> simp [h]

/-- Any positive arithmetic progression of cutoffs gives a complete filtration. -/
theorem isCompleteFiltration_weightedLattice {A : Type*} [Ring A] [Module A V]
    (hd : 0 < d) (w : ι → Γ) (c : Γ) :
    TauCeti.IsCompleteFiltration (fun n : ℕ ↦ weightedLattice A (V := V) w (c + n * d)) := by
  unfold weightedLattice
  apply TauCeti.IsCompleteFiltration.pi
  intro i
  exact isCompleteFiltration_lattice_progression hd (w i) c

variable (T : (ι → HahnSeries ℤ V) →+ (ι → HahnSeries ℤ V))
    (hT : ∀ a : Γ, ∀ x ∈ weightedLattice S w a, T x ∈ weightedLattice S w (a + d))

include hT in
/-- If `T` raises every cutoff by at least the same `d > 0`, then `1 - T` is bijective on
each weighted lattice, even for an infinite index type. -/
theorem _root_.AddMonoidHom.bijOn_one_sub_weightedLattice_of_pos (hd : 0 < d) (c : Γ) :
    Set.BijOn (fun x ↦ x - T x) (weightedLattice S (V := V) w c : Set (ι → HahnSeries ℤ V))
      (weightedLattice S (V := V) w c) := by
  let L := fun n : ℕ ↦ weightedLattice ℤ (V := V) w (c + n * d)
  let A := T.toIntLinearMap
  have he : ⇑A = ⇑T := by simp [A]
  have hL : TauCeti.IsCompleteFiltration L := isCompleteFiltration_weightedLattice hd w c
  have hA (n : ℕ) : (L n).map A ≤ L (n + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [he, L, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh := hT (c + n * d) x
    simp only [← SetLike.mem_coe, coe_weightedLattice_eq S _ _ ℤ] at hh
    exact hh hx
  have hzero : (L 0 : Set (ι → HahnSeries ℤ V)) =
      (weightedLattice S (V := V) w c : Set (ι → HahnSeries ℤ V)) := by
    simp only [L, Nat.cast_zero, zero_mul, add_zero]
    exact coe_weightedLattice_eq ℤ w c S
  rw [← hzero]
  have hsub : (fun x ↦ x - T x) = ⇑(1 - A) := by
    funext x
    rw [LinearMap.sub_apply, one_apply_eq_self, he]
  rw [hsub]
  exact hL.bijOn_one_sub hA

/-- For an invertible negative shift, the difference maps each lattice bijectively to
the shifted lattice. -/
theorem _root_.AddEquiv.bijOn_one_sub_weightedLattice_of_neg
    (U : (ι → HahnSeries ℤ V) ≃+ (ι → HahnSeries ℤ V)) (hd : d < 0)
    (hu : ∀ a : Γ, Set.BijOn U (weightedLattice S (V := V) w a)
      (weightedLattice S (V := V) w (a + d))) (c : Γ) :
    Set.BijOn (fun x ↦ x - U x) (weightedLattice S (V := V) w c)
      (weightedLattice S (V := V) w (c + d)) := by
  have ht (a : Γ) (x : ι → HahnSeries ℤ V) (hx : x ∈ weightedLattice S w a) :
      U.symm x ∈ weightedLattice S w (a + -d) := by
    have he : Set.BijOn U.toEquiv (weightedLattice S (V := V) w (a + -d))
        (weightedLattice S (V := V) w a) := by
      simpa only [neg_add_cancel_right, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv] using
        hu (a + -d)
    exact he.equiv_symm.mapsTo hx
  have hv := AddMonoidHom.bijOn_one_sub_weightedLattice_of_pos U.symm.toAddMonoidHom ht
    (neg_pos.mpr hd) (c + d)
  have hn : Set.BijOn (fun x : ι → HahnSeries ℤ V ↦ -x) (weightedLattice S (V := V) w (c + d))
      (weightedLattice S (V := V) w (c + d)) :=
    (Equiv.neg _).bijOn fun x ↦ by
      simp [mem_weightedLattice_iff]
  convert hn.comp (hv.comp (hu c)) using 1
  funext x
  simp

/-- For a nonzero weight shift, the difference from the identity is bijective onto the
lattice with cutoff `c + min 0 d`. -/
theorem _root_.AddEquiv.bijOn_one_sub_weightedLattice_of_ne_zero
    (U : (ι → HahnSeries ℤ V) ≃+ (ι → HahnSeries ℤ V)) (hd : d ≠ 0)
    (hu : ∀ a : Γ, Set.BijOn U (weightedLattice S (V := V) w a)
      (weightedLattice S (V := V) w (a + d))) (c : Γ) :
    Set.BijOn (fun x ↦ x - U x) (weightedLattice S (V := V) w c)
      (weightedLattice S (V := V) w (c + min 0 d)) := by
  rcases hd.lt_or_gt with h|h
  · rw [min_eq_right h.le]
    exact AddEquiv.bijOn_one_sub_weightedLattice_of_neg U h hu c
  rw [min_eq_left h.le, add_zero]
  exact AddMonoidHom.bijOn_one_sub_weightedLattice_of_pos U.toAddMonoidHom
    (fun a _ hx ↦ (hu a).mapsTo hx) h c

/-- With finitely many components a nonzero uniform weight shift gives a bijective
difference operator on the full product. -/
theorem _root_.AddEquiv.one_sub_bijective_of_weightedLattice_shift [Finite ι]
    (U : (ι → HahnSeries ℤ V) ≃+ (ι → HahnSeries ℤ V)) (hd : d ≠ 0)
    (hu : ∀ a : Γ, Set.BijOn U (weightedLattice S (V := V) w a)
      (weightedLattice S (V := V) w (a + d))) :
    Function.Bijective (fun x ↦ x - U x) :=
  bijective_of_bijOn_weightedLattice (AddEquiv.bijOn_one_sub_weightedLattice_of_ne_zero U hd hu)

variable {R : Type*} [CommSemiring R]

open Equiv

omit [Archimedean Γ] in
/-- Monomial rescaling and reindexing shift the filtration by the common weight change. -/
theorem _root_.Equiv.bijOn_monomialRescaleEquiv {κ : Type*} {w' : κ → Γ}
    (σ : ι ≃ κ) (e : ι → ℤ) (a q : ι → Rˣ)
    (hw : ∀ i, (e i : Γ) + w' (σ i) = w i + d) (c : Γ) :
    Set.BijOn (monomialRescaleEquiv σ e a q) (weightedLattice R (V := R) w c)
      (weightedLattice R (V := R) w' (c + d)) := by
  apply bijOn_weightedLattice_of_coeff (monomialRescaleEquiv σ e a q).toEquiv σ e hw
  intro x i k
  rw [LinearEquiv.coe_toEquiv, monomialRescaleEquiv_apply_apply, coeff_single_mul,
    add_sub_cancel_right,
    coeff_rescale, (a i).isUnit.mul_right_eq_zero, (q i ^ k).isUnit.mul_right_eq_zero]


end TauCeti.LaurentSeries
