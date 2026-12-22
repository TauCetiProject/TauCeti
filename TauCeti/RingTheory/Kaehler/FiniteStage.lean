/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Locus

/-!
# Finite witnesses for a relation on differentials

The vanishing of a multiple of a differential uses only finitely many additions,
multiplications and scalar relations in the presentation of the differential module.
Clearing a denominator and collecting these witnesses allows the vanishing of a
localized differential to descend to finite stages.
-/

public section

namespace KaehlerDifferential

open Finsupp

variable {R : Type*} {A : Type*} {B : Type*} [CommRing R] [CommRing A] [CommRing B]

private noncomputable def liftRelation (f : A →+* B) : (A →₀ A) →+ (B →₀ B) :=
  (mapDomain.addMonoidHom f).comp (mapRange.addMonoidHom f.toAddMonoidHom)

private theorem liftRelation_single (f : A →+* B) (x y : A) :
    liftRelation f (single x y) = single (f x) (f y) := by
  simp [liftRelation]

private theorem liftRelation_smul (f : A →+* B) (x : A) (s : A →₀ A) :
    liftRelation f (x • s) = f x • liftRelation f s := by
  have h : Finsupp.mapRange f (map_zero f) (x • s) =
      f x • Finsupp.mapRange f (map_zero f) s := by
    ext i
    simp
  exact (congrArg (mapDomain f) h).trans (mapDomain_smul _ _)

universe u

private theorem exists_finset_kerTotal [Algebra R B] (s : B →₀ B) (hs : s ∈ kerTotal R B) :
    ∃ t : Finset B, ∀ (A : Type u) [CommRing A] [Algebra R A] (f : A →ₐ[R] B),
      ↑t ⊆ Set.range f → ∃ r ∈ kerTotal R A, liftRelation f.toRingHom r = s := by
  classical
  induction hs using Submodule.span_induction with
  | mem z hz =>
    rcases hz with h | ⟨x, rfl⟩
    · rcases h with ⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
      all_goals
        refine ⟨{x, y}, fun A _ _ f h ↦ ?_⟩
        obtain ⟨a, rfl⟩ := h (show x ∈ ({x, y} : Finset B) by simp)
        obtain ⟨b, rfl⟩ := h (show y ∈ ({f a, y} : Finset B) by simp)
      · refine ⟨_, Submodule.subset_span (Or.inl (Or.inl ⟨(a, b), rfl⟩)), ?_⟩
        simp [liftRelation_single]
      · refine ⟨_, Submodule.subset_span (Or.inl (Or.inr ⟨(a, b), rfl⟩)), ?_⟩
        simp [liftRelation_single]
    · refine ⟨∅, fun A _ _ f _ ↦ ⟨_, Submodule.subset_span (Or.inr ⟨x, rfl⟩), ?_⟩⟩
      simp [liftRelation_single]
  | zero => exact ⟨∅, fun A _ _ f _ ↦ ⟨0, Submodule.zero_mem _, map_zero _⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨u, hu⟩ := hy
    refine ⟨t ∪ u, fun A _ _ f h ↦ ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at h
    obtain ⟨a, ha, rfl⟩ := ht A f h.1
    obtain ⟨b, hb, rfl⟩ := hu A f h.2
    exact ⟨a + b, Submodule.add_mem _ ha hb, map_add _ _ _⟩
  | smul x y _ hy =>
    obtain ⟨t, ht⟩ := hy
    refine ⟨insert x t, fun A _ _ f h ↦ ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff] at h
    obtain ⟨a, rfl⟩ := h.1
    obtain ⟨b, hb, rfl⟩ := ht A f h.2
    exact ⟨a • b, Submodule.smul_mem _ a hb, liftRelation_smul _ _ _⟩

/-- A vanishing relation `y dx = 0` holds already in any subalgebra containing a suitable
finite set of witnesses, including any isomorphic copy embedded in the ambient algebra. -/
theorem exists_finset_smul_D_eq_zero [Algebra R B] (x y : B) (h : y • D R B x = 0) :
    ∃ t : Finset B, ∀ (A : Type u) [CommRing A] [Algebra R A] (f : A →ₐ[R] B),
      Function.Injective f → ↑t ⊆ Set.range f →
      ∀ a b : A, f a = x → f b = y → b • D R A a = 0 := by
  have hs : single x y ∈ kerTotal R B := by
    rw [← kerTotal_eq, LinearMap.mem_ker, linearCombination_single, h]
  obtain ⟨t, ht⟩ := exists_finset_kerTotal.{u} _ hs
  refine ⟨t, fun A _ _ f hf hsub a b ha hb ↦ ?_⟩
  obtain ⟨r, hr, he⟩ := ht A f hsub
  have hi : Function.Injective (liftRelation f.toRingHom) :=
    (mapDomain_injective hf).comp (mapRange_injective f (map_zero f) hf)
  have heq : r = single a b := hi (by rw [he, liftRelation_single]; simp [ha, hb])
  rwa [heq, ← kerTotal_eq, LinearMap.mem_ker, linearCombination_single] at hr

/-- If a differential vanishes locally at a prime, it vanishes in the localization of every
subalgebra containing finitely many witnesses and the element itself. -/
theorem exists_finset_D_eq_zero_at (R : Type*) [CommRing R] [Algebra R B]
    (P : Ideal B) [P.IsPrime] (x : B)
    (hx : D R (Localization.AtPrime P) (algebraMap B _ x) = 0) :
    ∃ t : Finset B, ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra A B] [IsScalarTower R A B],
      Function.Injective (algebraMap A B) → ↑t ⊆ Set.range (algebraMap A B) →
      ∀ a : A, algebraMap A B a = x →
        D R (Localization.AtPrime (P.under A)) (algebraMap A _ a) = 0 := by
  classical
  have hz : KaehlerDifferential.map R R B (Localization.AtPrime P) (D R B x) = 0 :=
    (map_D R R B (Localization.AtPrime P) x).trans hx
  obtain ⟨y, hy⟩ := (IsLocalizedModule.eq_zero_iff P.primeCompl _).mp hz
  obtain ⟨s, hs⟩ := exists_finset_smul_D_eq_zero.{u} x (y : B) hy
  refine ⟨insert (y : B) s, fun A _ _ _ _ hf ht a ha ↦ ?_⟩
  rw [Finset.coe_insert, Set.insert_subset_iff] at ht
  obtain ⟨b, hb⟩ := ht.1
  have hn : b ∉ P.under A := by
    rw [Ideal.mem_under, hb]
    exact Ideal.mem_primeCompl_iff.mp y.property
  have hd := hs A (IsScalarTower.toAlgHom R A B) hf ht.2 a b ha hb
  let Q := P.under A
  rw [← map_D R R A (Localization.AtPrime Q)]
  exact (IsLocalizedModule.eq_zero_iff Q.primeCompl _).mpr
    ⟨⟨b, Ideal.mem_primeCompl_iff.mpr hn⟩, hd⟩

end KaehlerDifferential
