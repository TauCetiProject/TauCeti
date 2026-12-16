/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Finite generators in a localization away from an element

Finite-type algebras that are localizations admit finite sets of numerators controlling
surjectivity of ring maps into them. In particular, if `R[f⁻¹]` is of finite type over `k`, then
`A[f⁻¹] → R[f⁻¹]` is bijective for every `k`-subalgebra `A` of `R` containing `f` and finitely
many fixed elements of `R`
(`Localization.exists_finset_bijective_awayMap_val_of_finiteType`).

## References

* The Stacks Project, Lemma 32.5.1 (Tag 01Z7), where this is the algebraic step.
-/

public section

namespace IsLocalization.Away

/-- A finite-type map into `A[r⁻¹]` admits finitely many numerators in `A` such that a ring map
into `A[r⁻¹]` is surjective whenever its range contains the base ring and these numerators,
and the inverse of `r`. The base ring need not act on `A` or on the source of the ring map. -/
lemma exists_finset_surjective_of_finiteType
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra A B] (r : A) [IsLocalization.Away r B]
    (φ : R →+* B) (hφ : φ.FiniteType) :
    ∃ s : Finset A, ∀ {C : Type*} [CommRing C] (g : C →+* B),
      (∀ x, φ x ∈ g.range) →
      (∀ a ∈ s, algebraMap A B a ∈ g.range) →
      (IsLocalization.Away.invSelf r : B) ∈ g.range → Function.Surjective g := by
  classical
  let := φ.toAlgebra
  obtain ⟨t, ht⟩ := hφ.out
  refine ⟨t.image (fun b ↦ (IsLocalization.Away.sec r b).1), ?_⟩
  intro C _ g hR hs ⟨c, hc⟩
  let D : Subalgebra R B := { g.range with algebraMap_mem' := hR }
  have htD : Algebra.adjoin R (t : Set B) ≤ D := by
    refine Algebra.adjoin_le ?_
    intro b hb
    obtain ⟨a, ha⟩ := hs _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    let n := (IsLocalization.Away.sec r b).2
    refine ⟨a * c ^ n, ?_⟩
    calc
      g (a * c ^ n) = algebraMap A B (IsLocalization.Away.sec r b).1 *
          IsLocalization.Away.invSelf r ^ n := by rw [map_mul, map_pow, ha, hc]
      _ = b * (algebraMap A B r * IsLocalization.Away.invSelf r) ^ n := by
        rw [← IsLocalization.Away.sec_spec r b, map_pow, mul_assoc, mul_pow]
      _ = b := by simp only [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  exact Algebra.eq_top_iff.mp (top_unique (ht ▸ htD))

end IsLocalization.Away

namespace Localization

/-- If `R[f⁻¹]` is of finite type over `k`, then there is a finite set `s ⊆ R` such that for
every `k`-subalgebra `A` of `R` containing `f` and `s`, the map `A[f⁻¹] → R[f⁻¹]` induced by the
inclusion is bijective. This is the algebraic step of Stacks, Lemma 32.5.1 (01Z7). -/
lemma exists_finset_bijective_awayMap_val_of_finiteType {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] (f : R) [Algebra.FiniteType k (Away f)] :
    ∃ s : Finset R, ∀ (A : Subalgebra k R) (hf : f ∈ A), (s : Set R) ⊆ A →
      Function.Bijective (awayMap (A.val : A →+* R) ⟨f, hf⟩) := by
  obtain ⟨s, hs⟩ := IsLocalization.Away.exists_finset_surjective_of_finiteType f
    (algebraMap k (Away f)) (RingHom.finiteType_algebraMap.mpr inferInstance)
  refine ⟨s, fun A hf hsA ↦ ⟨?_, ?_⟩⟩
  · rw [awayMap_injective_iff]
    exact fun a ha ↦ ⟨0, by simpa using Subtype.ext ha⟩
  · -- The codomain `Away (A.val ⟨f, hf⟩)` of `awayMap` is `Away f` up to unfolding `A.val`.
    let g : Away (⟨f, hf⟩ : A) →+* Away f := awayMap (A.val : A →+* R) ⟨f, hf⟩
    have hg (a : A) : g (algebraMap A _ a) = algebraMap R (Away f) a :=
      IsLocalization.map_eq (S := Away (⟨f, hf⟩ : A))
        (Q := Away ((A.val : A →+* R) ⟨f, hf⟩)) _ _
    refine hs g (fun c ↦ ⟨algebraMap A _ (algebraMap k A c), ?_⟩)
      (fun a ha ↦ ⟨_, hg ⟨a, hsA ha⟩⟩) ⟨IsLocalization.Away.invSelf (⟨f, hf⟩ : A), ?_⟩
    · rw [hg, Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]
    · -- `g` sends `f⁻¹` to an inverse of `f`, which is `IsLocalization.Away.invSelf f`.
      have h := congrArg g
        (IsLocalization.Away.mul_invSelf (S := Away (⟨f, hf⟩ : A)) (⟨f, hf⟩ : A))
      rw [map_mul, hg, map_one] at h
      exact (IsLocalization.Away.algebraMap_isUnit (S := Away f) f).mul_left_cancel
        (h.trans (IsLocalization.Away.mul_invSelf f).symm)

end Localization
