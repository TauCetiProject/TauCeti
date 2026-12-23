/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.DerivationIdeal
public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Derivation.Ideal

/-!
# Critical ideals of normal crossings

For a product of coordinates times a unit, the partial derivatives generate the ideal
of products omitting one coordinate if the coordinates lie in the Jacobson radical.
In particular, at a surface node the two derivatives alone cut out the reduced point
when the two parameters generate the maximal ideal.
-/

public section

open Derivation

namespace TauCeti

section Semiring

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] {x : ι → A} {u : A}

variable (D : ι → Derivation R A A) (hD : ∀ i j, D i (x j) = if j = i then 1 else 0)

include hD in
/-- The critical ideal in dual coordinates, without adjoining the equation. -/
theorem span_range_apply_mul_prod_of_isUnit
    (hu : ∀ i, IsUnit (u + x i * D i u)) :
    Ideal.span (Set.range fun i ↦ D i (u * ∏ j, x j)) =
      Ideal.span (Set.range fun i ↦ ∏ j ∈ Finset.univ.erase i, x j) := by
  rw [Ideal.span_range_eq_iSup, Ideal.span_range_eq_iSup]
  exact iSup_congr fun i ↦ by
    rw [apply_mul_prod_of_apply_eq _ i (hD i), Ideal.span_singleton_mul_left_unit (hu i)]

include hD in
/-- The critical ideal using all derivations, computed without adjoining the equation. -/
theorem span_range_derivation_mul_prod_of_isUnit [Nonempty ι]
    (hu : ∀ i, IsUnit (u + x i * D i u)) :
    Ideal.span (Set.range fun δ : Derivation R A A ↦ δ (u * ∏ j, x j)) =
      Ideal.span (Set.range fun i ↦ ∏ j ∈ Finset.univ.erase i, x j) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨δ, rfl⟩
    exact apply_mul_prod_mem_span δ u x
  · rw [← span_range_apply_mul_prod_of_isUnit D hD hu]
    exact Ideal.span_mono (Set.range_comp_subset_range D
      (fun δ : Derivation R A A ↦ δ (u * ∏ j, x j)))

include hD in
/-- In a prime containing the critical ideal at least two coordinates vanish.
Conversely every pairwise intersection is critical. -/
theorem span_range_derivation_mul_prod_le_iff_of_isUnit [Nonempty ι]
    (hu : ∀ i, IsUnit (u + x i * D i u)) (P : Ideal A) [P.IsPrime] :
    Ideal.span (Set.range fun δ : Derivation R A A ↦ δ (u * ∏ j, x j)) ≤ P ↔
      {i | x i ∈ P}.Nontrivial := by
  rw [span_range_derivation_mul_prod_of_isUnit D hD hu, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, Ideal.IsPrime.prod_mem_iff, Finset.mem_erase, Finset.mem_univ,
    and_true]
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨j, _, hj⟩ := h i
    obtain ⟨k, hk, hkp⟩ := h j
    exact ⟨k, hkp, j, hj, hk⟩
  · intro hs i
    obtain ⟨j, hj, hji⟩ := hs.exists_ne i
    exact ⟨j, hji, hj⟩

include hD in
/-- Adjoining the equation permits a global computation with no radical hypotheses. -/
theorem derivativeIdeal_span_singleton_mul_prod [Nonempty ι] (hu : IsUnit u) :
    (Ideal.span {u * ∏ j, x j}).derivativeIdeal R =
      Ideal.span (Set.range fun i ↦ ∏ j ∈ Finset.univ.erase i, x j) := by
  rw [Ideal.span_singleton_mul_left_unit hu, Ideal.derivativeIdeal_span]
  refine le_antisymm (Ideal.span_le.mpr (Set.union_subset ?_ ?_)) ?_
  · obtain ⟨i⟩ := ‹Nonempty ι›
    apply Set.singleton_subset_iff.mpr
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · apply Set.iUnion_subset
    intro δ
    rw [Set.image_singleton]
    apply Set.singleton_subset_iff.mpr
    simpa only [SetLike.mem_coe, one_mul] using apply_mul_prod_mem_span δ 1 x
  · rw [← span_range_apply_mul_prod_of_isUnit D hD (u := 1) (by simp)]
    simp only [one_mul]
    apply Ideal.span_mono
    rintro _ ⟨i, rfl⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨D i, Set.mem_image_of_mem _ rfl⟩)

end Semiring

section Ring

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] {x : ι → A} {u : A}

variable (D : ι → Derivation R A A) (hD : ∀ i j, D i (x j) = if j = i then 1 else 0)

include hD in
/-- A unit coefficient does not change the critical ideal along the crossing. -/
theorem span_range_apply_mul_prod (hu : IsUnit u) (hx : ∀ i, x i ∈ Ring.jacobson A) :
    Ideal.span (Set.range fun i ↦ D i (u * ∏ j, x j)) =
      Ideal.span (Set.range fun i ↦ ∏ j ∈ Finset.univ.erase i, x j) := by
  exact span_range_apply_mul_prod_of_isUnit D hD fun i ↦
    (Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right (D i u) _ (hx i))).2 hu

include hD in
/-- The critical ideal using all derivations, computed without adjoining the equation. -/
theorem span_range_derivation_mul_prod [Nonempty ι] (hu : IsUnit u)
    (hx : ∀ i, x i ∈ Ring.jacobson A) :
    Ideal.span (Set.range fun δ : Derivation R A A ↦ δ (u * ∏ j, x j)) =
      Ideal.span (Set.range fun i ↦ ∏ j ∈ Finset.univ.erase i, x j) := by
  exact span_range_derivation_mul_prod_of_isUnit D hD fun i ↦
    (Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right (D i u) _ (hx i))).2 hu

include hD in
/-- In a prime containing the critical ideal at least two coordinates vanish.
Conversely every pairwise intersection is critical. -/
theorem span_range_derivation_mul_prod_le_iff [Nonempty ι] (hu : IsUnit u)
    (hx : ∀ i, x i ∈ Ring.jacobson A) (P : Ideal A) [P.IsPrime] :
    Ideal.span (Set.range fun δ : Derivation R A A ↦ δ (u * ∏ j, x j)) ≤ P ↔
      {i | x i ∈ P}.Nontrivial := by
  exact span_range_derivation_mul_prod_le_iff_of_isUnit D hD (fun i ↦
    (Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right (D i u) _ (hx i))).2 hu) P

end Ring

end TauCeti

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {u : A}

/-- At a node with coordinates x and y the derivatives alone cut out the ideal (x,y). -/
theorem span_range_derivation_node {a b : A} (Da Db : Derivation R A A)
    (haa : Da a = 1) (hab : Da b = 0) (hba : Db a = 0) (hbb : Db b = 1)
    (hu : IsUnit u) (ha : a ∈ Ring.jacobson A) (hb : b ∈ Ring.jacobson A) :
    Ideal.span (Set.range fun δ : Derivation R A A ↦ δ (u * (a * b))) =
      Ideal.span {a, b} := by
  have h := TauCeti.span_range_derivation_mul_prod (x := ![a, b]) ![Da, Db]
    (by simp [Fin.forall_fin_two, haa, hab, hba, hbb]) hu
    (by simp [Fin.forall_fin_two, ha, hb])
  have he : Set.range (fun i : Fin 2 ↦ ∏ j ∈ Finset.univ.erase i, ![a,b] j) = {a,b} := by
    ext z
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simp [Fin.exists_fin_two, he1, he0, eq_comm, or_comm]
  rw [he] at h
  simpa [Finset.univ_fin2] using h

end Derivation
