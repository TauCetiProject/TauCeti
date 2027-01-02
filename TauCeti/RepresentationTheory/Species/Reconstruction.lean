/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.AdjointReflection
import Mathlib.Algebra.Order.Monoid.Prod
import TauCeti.Logic.Equiv.Set

/-!
# Reconstructing representations by successive reflections

At each step a left adjoint describes the next arrow. The list records
the dimension multipliers of the successive functors. For a list of length
`m` only `m - 1` adjunctions are needed. At the final step the dimension
inequality alone detects the exceptional simple.

For any such list, an indecomposable whose final numerical vector is outside
the nonnegative cone must reach a sink simple. Conversely any vector reaching that simple through
nonnegative vectors comes from a unique indecomposable up to isomorphism.
For a dimension sequence this gives all branches and all indecomposables.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §§1–2, pp. 233–236.
-/

public section

open CategoryTheory Limits Comma TauCeti.DimensionSequence

universe u

namespace TauCeti.Species

open FGModuleCat

/-- A nonempty list of dimension multipliers along successive left adjoints.
The last functor need not admit a left adjoint. -/
inductive IsReflectionSequence : {D E : Type u} → [DivisionRing D] → [DivisionRing E] →
    (F : FGModuleCat.{u} D ⥤ FGModuleCat.{u} E) → [F.Additive] → List ℕ → Prop where
  /-- A single coefficient `a` such that `F` multiplies dimension by `a`. -/
  | single {D E : Type u} [DivisionRing D] [DivisionRing E]
      {F : FGModuleCat.{u} D ⥤ FGModuleCat.{u} E} [F.Additive] {a : ℕ}
      (rank : ∀ X, Module.finrank E (F.obj X) = a * Module.finrank D X) :
      IsReflectionSequence F [a]
  /-- Prepend a coefficient when the next functor is left adjoint to the current one. -/
  | cons {D E : Type u} [DivisionRing D] [DivisionRing E]
      {F : FGModuleCat.{u} D ⥤ FGModuleCat.{u} E} {G : FGModuleCat.{u} E ⥤ FGModuleCat.{u} D}
      [F.Additive] [G.Additive] {a : ℕ} {l : List ℕ}
      (rank : ∀ X, Module.finrank E (F.obj X) = a * Module.finrank D X)
      (adj : G ⊣ F) (tail : IsReflectionSequence G l) : IsReflectionSequence F (a :: l)

namespace IsReflectionSequence

variable {D E : Type u} [DivisionRing D] [DivisionRing E]
    {F : FGModuleCat.{u} D ⥤ FGModuleCat.{u} E} [F.Additive] {l : List ℕ}

/-- A nonempty initial segment of an adjoint sequence is an adjoint sequence. -/
theorem take (h : IsReflectionSequence F l) {i : ℕ} (hi : 0 < i) :
    IsReflectionSequence F (l.take i) := by
  induction h generalizing i with
  | single rank =>
    cases i with
    | zero => contradiction
    | succ i => simpa using IsReflectionSequence.single rank
  | cons rank adj _ ih =>
    match i with
    | 0 => contradiction
    | 1 => exact .single rank
    | i + 2 => exact .cons rank adj (ih (Nat.succ_pos i))

/-- An indecomposable that would acquire a negative coordinate reaches the sink
simple at a proper prefix. -/
theorem mem_branchSystem_of_not_nonneg (h : IsReflectionSequence F l)
    {X : Comma F (𝟭 _)} (hX : Indecomposable X)
    (hout : ¬ 0 ≤ sinkReflections l X.dimensionVector) :
    X.dimensionVector ∈ branchSystem l := by
  rw [mem_branchSystem_iff_exists]
  induction h with
  | single rank =>
    refine ⟨0, by simp, ?_⟩
    simp only [List.take_zero, sinkReflections_nil]
    by_contra hn
    have := hX.epi_of_dimensionVector_ne hn
    apply hout
    rw [sinkReflections_cons, sinkReflections_nil,
      ← X.dimensionVector_kernelFunctor_obj_eq_sinkReflection (rank X.left)]
    exact ⟨by simp, by simp⟩
  | cons rank adj _ ih =>
    by_cases hn : X.dimensionVector = (0, 1)
    · exact ⟨0, by simp, by simpa using hn⟩
    have := hX.epi_of_dimensionVector_ne hn
    have he := adj.dimensionVector_commaSinkReflection_obj X (rank _)
    rw [sinkReflections_cons, ← he] at hout
    obtain ⟨i, hi, hit⟩ := ih (adj.indecomposable_commaSinkReflection_obj_of_epi hX) hout
    exact ⟨i + 1, by simpa using hi, by simpa [he] using hit⟩

/-- Indecomposables of the same dimension are isomorphic if that dimension
is a branch. This does not require the full sequence to act by negation. -/
theorem nonempty_iso_of_mem_branchSystem (h : IsReflectionSequence F l)
    {X Y : Comma F (𝟭 _)} (hX : Indecomposable X) (hY : Indecomposable Y)
    (he : X.dimensionVector = Y.dimensionVector)
    (hv : X.dimensionVector ∈ branchSystem l) : Nonempty (X ≅ Y) := by
  obtain ⟨i, hi, hit⟩ := (mem_branchSystem_iff_exists _ _).mp hv
  clear hv
  induction h generalizing i with
  | single _ =>
    have : i = 0 := by simpa using hi
    simp only [this, List.take_zero, sinkReflections_nil] at hit
    exact X.nonempty_iso_of_dimensionVector_eq_sink hit (he.symm.trans hit)
  | cons rank adj _ ih =>
    by_cases hn : X.dimensionVector = (0, 1)
    · exact X.nonempty_iso_of_dimensionVector_eq_sink hn (he.symm.trans hn)
    have := hX.epi_of_dimensionVector_ne hn
    have := hY.epi_of_dimensionVector_ne (he ▸ hn)
    let := normalEpiOfEpi X.hom
    let := normalEpiOfEpi Y.hom
    apply adj.nonempty_iso_commaSinkReflection_obj_iff.mp
    cases i with
    | zero => exact (hn (by simpa using hit)).elim
    | succ i =>
      have hi' := Nat.lt_of_succ_lt_succ hi
      have hx := adj.dimensionVector_commaSinkReflection_obj X (rank _)
      rw [List.take_succ_cons, sinkReflections_cons, ← hx] at hit
      exact ih (adj.indecomposable_commaSinkReflection_obj_of_epi hX)
        (adj.indecomposable_commaSinkReflection_obj_of_epi hY)
        (by rw [hx, adj.dimensionVector_commaSinkReflection_obj Y (rank _), he])
        i hi' hit

/-- If the first `i < l.length` sink reflections take `v` to `(0, 1)` through nonnegative
vectors, then `v` is the dimension vector of an indecomposable. -/
theorem exists_indecomposable_of_sinkReflections_take_eq (h : IsReflectionSequence F l)
    {v : ℤ × ℤ} {i : ℕ} (hi : i < l.length)
    (hit : sinkReflections (l.take i) v = (0, 1))
    (hpos : ∀ j ≤ i, 0 ≤ sinkReflections (l.take j) v) :
    ∃ X : Comma F (𝟭 _), Indecomposable X ∧ X.dimensionVector = v := by
  induction h generalizing i v with
  | @single D E _ _ F _ a _ =>
    have : i = 0 := by simpa using hi
    simp only [this, List.take_zero, sinkReflections_nil] at hit
    exact ⟨_, indecomposable_atSink (F := F), dimensionVector_atSink.trans hit.symm⟩
  | @cons D E _ _ F G _ _ a l rank adj _ ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, sinkReflections_nil] at hit
      exact ⟨_, indecomposable_atSink (F := F), dimensionVector_atSink.trans hit.symm⟩
    | succ i =>
      have hp : 0 ≤ v := by simpa using hpos 0 (Nat.zero_le _)
      simp only [List.take_succ_cons, sinkReflections_cons] at hit
      obtain ⟨Y, hY, he⟩ := ih (Nat.lt_of_succ_lt_succ hi) hit fun j hj ↦ by
        simpa using hpos (j + 1) (Nat.succ_le_succ hj)
      have hn : Y.dimensionVector ≠ (1, 0) := by
        intro e
        have hv : v = (0, -1) := sinkReflection_injective a (by rw [← he, e]; simp [sinkReflection])
        rw [hv] at hp
        exact (by decide : ¬ (0 : ℤ) ≤ -1) hp.2
      have := adj.mono_transpose_of_dimensionVector_ne hY hn
      refine ⟨_, adj.indecomposable_commaSourceReflection_obj_of_mono hY, ?_⟩
      rw [adj.dimensionVector_commaSourceReflection_obj Y (rank _), he]
      simp

/-- All indecomposables occur in the branch system of a dimension sequence. -/
theorem dimensionVector_mem_branchSystem (h : IsReflectionSequence F l)
    (hl : IsDimensionSequence l) {X : Comma F (𝟭 _)} (hX : Indecomposable X) :
    X.dimensionVector ∈ branchSystem l :=
  h.mem_branchSystem_of_not_nonneg hX
    (hl.not_nonneg_sinkReflections ⟨by simp, by simp⟩ (X.dimensionVector_ne_zero hX))

/-- Each branch is the dimension vector of an indecomposable. -/
theorem exists_indecomposable (h : IsReflectionSequence F l) (hl : IsDimensionSequence l)
    {v : ℤ × ℤ} (hv : v ∈ branchSystem l) :
    ∃ X : Comma F (𝟭 _), Indecomposable X ∧ X.dimensionVector = v := by
  obtain ⟨i, hi, hit⟩ := (mem_branchSystem_iff_exists l v).mp hv
  exact h.exists_indecomposable_of_sinkReflections_take_eq hi hit fun j hj ↦
    ((hl.rotate j).nonneg_and_ne_zero_of_mem
      (sinkReflections_take_mem_branchSystem_rotate hi hj hit)).1

/-- Dimension vectors distinguish indecomposables for a dimension sequence. -/
theorem nonempty_iso_iff (h : IsReflectionSequence F l) (hl : IsDimensionSequence l)
    {X Y : Comma F (𝟭 _)} (hX : Indecomposable X) (hY : Indecomposable Y) :
    Nonempty (X ≅ Y) ↔ X.dimensionVector = Y.dimensionVector :=
  ⟨fun ⟨e⟩ ↦ dimensionVector_eq_of_iso e, fun he ↦ h.nonempty_iso_of_mem_branchSystem hX hY he
    (h.dimensionVector_mem_branchSystem hl hX)⟩

/-- The dimension-vector bijection from isomorphism classes of indecomposables
to the branches of the dimension sequence. -/
noncomputable def branchEquiv (h : IsReflectionSequence F l) (hl : IsDimensionSequence l) :
    Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Comma F (𝟭 _)))) ≃
      ↥(branchSystem l) := by
  let P : ObjectProperty (Comma F (𝟭 _)) := Indecomposable
  let f : P.FullSubcategory → ↥(branchSystem l) := fun X ↦
    ⟨X.obj.dimensionVector, h.dimensionVector_mem_branchSystem hl X.property⟩
  have hf : ∀ X Y : P.FullSubcategory, Nonempty (X.obj ≅ Y.obj) → f X = f Y :=
    fun _ _ ⟨e⟩ ↦ Subtype.ext (dimensionVector_eq_of_iso e)
  refine Equiv.ofBijective (P.skeletonLift f hf) ⟨?_, ?_⟩
  · intro x y he
    rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y] at he ⊢
    simp only [ObjectProperty.skeletonLift_toSkeleton] at he
    exact (P.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _).mpr
      ((h.nonempty_iso_iff hl ((fromSkeleton _).obj x).property
        ((fromSkeleton _).obj y).property).mpr (congrArg Subtype.val he))
  · intro v
    obtain ⟨X, hX, he⟩ := h.exists_indecomposable hl v.property
    refine ⟨toSkeleton (⟨X, hX⟩ : P.FullSubcategory), ?_⟩
    rw [ObjectProperty.skeletonLift_toSkeleton]
    exact Subtype.ext he

/-- On the class of a representation the equivalence reads its two dimensions. -/
@[simp]
theorem branchEquiv_apply (h : IsReflectionSequence F l) (hl : IsDimensionSequence l)
    (X : ObjectProperty.FullSubcategory (Indecomposable (C := Comma F (𝟭 _)))) :
    (h.branchEquiv hl (toSkeleton X)).val = X.obj.dimensionVector := by
  simp [branchEquiv, Equiv.ofBijective]

/-- The dimension vector of a representative gives a bijection from the isomorphism
classes of indecomposables to the branches of the dimension sequence. -/
theorem bijOn_dimensionVector (h : IsReflectionSequence F l) (hl : IsDimensionSequence l) :
    Set.BijOn (fun X : Skeleton (ObjectProperty.FullSubcategory
        (Indecomposable (C := Comma F (𝟭 _)))) ↦ ((fromSkeleton _).obj X).obj.dimensionVector)
      Set.univ ↑(branchSystem l) := by
  let e := h.branchEquiv hl
  refine Equiv.bijOn_of_coe_eq ((Equiv.Set.univ _).trans e) fun X ↦ ?_
  rw [Equiv.trans_apply, Equiv.Set.coe_univ]
  exact (congrArg (fun Y ↦ (e Y).val) (toSkeleton_fromSkeleton_obj X.val).symm).trans
    (h.branchEquiv_apply hl _)

/-- The number of indecomposable isomorphism classes is the sequence length. -/
theorem card_indecomposable (h : IsReflectionSequence F l) (hl : IsDimensionSequence l) :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory
      (Indecomposable (C := Comma F (𝟭 _))))) = l.length := by
  rw [Nat.card_congr (h.branchEquiv hl), Nat.card_eq_fintype_card, Fintype.card_coe,
    hl.card_branchSystem]

end IsReflectionSequence

end TauCeti.Species
