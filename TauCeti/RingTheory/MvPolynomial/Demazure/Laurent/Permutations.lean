/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Laurent.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.Laurent.Regular
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Recovering permutation operators from the Demazure–Lusztig action

The Laurent span of the image of a monoid homomorphism containing the adjacent
Demazure–Lusztig operators contains a regular Laurent multiple of every permutation
operator. This gives a criterion for independence of a family indexed by the permutations.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, 2003, §4.3, for recovering permutation operators from the polynomial action.
* This argument is extracted from `TauCeti.Algebra.TypeAHeckeAlgebra.Faithful`.
-/

public section

namespace TauCeti.LaurentRing

open BraidGroup

variable {R : Type*} [CommRing R] {n : ℕ}

/-- If the image of a monoid homomorphism `f` over a commutative ring contains the adjacent
Demazure–Lusztig operators at parameter `a`, its Laurent span contains a regular
Laurent multiple of the renaming operator for every permutation `w`. -/
theorem exists_isRegular_smul_rename_mem_span_range {A : Type*} [Monoid A]
    (a : R) (f : A →* Module.End R (LaurentRing R (Fin n)))
    (hT : ∀ i : Fin (n - 1), demazureLusztig a (strand_ne_strandSucc i) ∈ Set.range f)
    (w : Equiv.Perm (Fin n)) :
    ∃ d : LaurentRing R (Fin n), IsRegular d ∧
      d • (rename (R := R) w).toLinearMap ∈
        Submodule.span (LaurentRing R (Fin n)) (Set.range f) := by
  let S := Submodule.span (LaurentRing R (Fin n)) (Set.range f)
  have hMul (i : Fin (n - 1)) (B : Module.End R (LaurentRing R (Fin n))) (hB : B ∈ S) :
      B * demazureLusztig a (strand_ne_strandSucc i) ∈ S := by
    obtain ⟨b, hb⟩ := hT i
    rw [← hb]
    refine (Submodule.map_span_le (LinearMap.mulRight (LaurentRing R (Fin n)) (f b)) _ _).2
      ?_ (Submodule.mem_map_of_mem hB)
    rintro _ ⟨c, rfl⟩
    exact Submodule.subset_span ⟨c * b, map_mul f c b⟩
  induction w using (permCoxeterSystem n).simple_induction_right with
  | one =>
    have hId : (rename (R := R) (1 : Equiv.Perm (Fin n))).toLinearMap = 1 :=
      LinearMap.ext fun f ↦ by simp
    exact ⟨1, isRegular_one, by
      rw [hId, one_smul]
      exact Submodule.subset_span ⟨1, map_one f⟩⟩
  | mul_simple_right w i ih =>
    obtain ⟨d, hd, hmem⟩ := ih
    let x : LaurentRing R (Fin n) := X (strand i)
    let y : LaurentRing R (Fin n) := X (strandSucc i)
    let t := algebraMap R (LaurentRing R (Fin n)) a
    have hreg : IsRegular (t * x - y) := by
      simpa only [t, x, y, neg_one_mul, neg_sub] using
        (isUnit_neg_one (α := LaurentRing R (Fin n))).isRegular.mul
          (isRegular_X_sub_algebraMap_mul_X (strand_ne_strandSucc i).symm a)
    refine ⟨d * rename w (t * x - y), hd.mul ((isRegular_rename_iff w.injective).mpr hreg), ?_⟩
    have hmul := hMul i _ hmem
    have hsum := Submodule.add_mem _
      (Submodule.smul_mem _ (rename w (x - y)) hmul)
      (Submodule.smul_mem _ (rename w ((t - 1) * y)) hmem)
    convert hsum using 1
    refine LinearMap.ext fun g ↦ ?_
    rw [permCoxeterSystem_simple, transposition_eq_swap]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      AlgHom.toLinearMap_apply, smul_eq_mul, Equiv.Perm.coe_mul, ← rename_rename]
    have h := congrArg (rename w) (LaurentRing.X_sub_X_mul_demazureLusztig a
      (strand_ne_strandSucc i) g)
    dsimp only [x, y, t]
    simp only [map_mul, map_sub, map_add, map_one] at h ⊢
    linear_combination -d * h

/-- Over a commutative ring, a family `u` of Laurent operators indexed by the permutations is
independent over the Laurent ring if its span contains a regular Laurent multiple of every
renaming operator. -/
theorem linearIndependent_of_exists_isRegular_smul_rename_mem_span_range
    (u : Equiv.Perm (Fin n) → Module.End R (LaurentRing R (Fin n)))
    (h : ∀ w : Equiv.Perm (Fin n), ∃ d : LaurentRing R (Fin n), IsRegular d ∧
      d • (rename (R := R) w).toLinearMap ∈
        Submodule.span (LaurentRing R (Fin n)) (Set.range u)) :
    LinearIndependent (LaurentRing R (Fin n)) u := by
  cases subsingleton_or_nontrivial R with
  | inl hR => exact linearIndependent_of_subsingleton
  | inr hR =>
    choose d hd hmem using h
    have hli := (linearIndependent_rename_toLinearMap R (Fin n) (Fin n)).comp
      (fun w : Equiv.Perm (Fin n) ↦ (w : Fin n → Fin n)) Equiv.coe_fn_injective
    rw [linearIndependent_iff_card_le_finrank_span]
    have := Module.Finite.span_of_finite (LaurentRing R (Fin n)) (Set.finite_range u)
    exact (finrank_span_eq_card (hli.smul_of_isRightRegular
      (w := d) fun w ↦ (hd w).right)).symm.le.trans
        (Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)))

end TauCeti.LaurentRing
