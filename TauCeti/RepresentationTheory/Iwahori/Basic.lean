/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.GroupTheory.Perm.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Basic lemmas for representations of `GL_m(K)` at pro-`p` Iwahori level

Let `K` be a field with valuation subring `A`, `m` a finite linear order, and
`I₁ ⊆ GL_m(K)` the image of the pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m A`.

## Main results

* `Representation.transvectionUnit_apply_permutationGL_inv_eq`: for an `I₁`-invariant vector `x`
  and a permutation `σ : Equiv.Perm m`, `ρ (permutationGL σ⁻¹) x` is fixed by any transvection
  `x_{ab}(r)` whose parameter satisfies `A.valuation r < 1`, or `A.valuation r ≤ 1` and
  `σ a < σ b`.
* `Representation.transvectionUnit_apply_permutationGL_mul_swap_inv_eq`: if in addition
  `permutationGL (swap (σ i) (σ j))` scales `x`, then `ρ (permutationGL (σ * swap i j)⁻¹) x` is
  fixed by any transvection `x_{ab}(r)` with `A.valuation r < 1`, or with `A.valuation r ≤ 1` and
  `σ a < σ b` or `(σ * swap i j) a < (σ * swap i j) b`.
* `Representation.apply_diagGL_mulSingle_neg_inv_mul_mulSingle_eq_of_sub_lt_one`:
  `ρ (diag(-u⁻¹, u)) v` on `V^{I₁}` depends only on the residue class of `u ∈ Aˣ`.
* `Representation.apply_permutationGL_addRight_inv_mul_diagGL_mem_invariants` and
  `Representation.apply_permutationGL_addRight_inv_mul_diagGL_inv_mem_invariants`:
  `ρ (permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a)` and its inverse preserve `V^{I₁}`.
* `Representation.transvectionUnit_apply_permutationGL_mul_swap_inv_eq`: if `x` is `I₁`-invariant
  and `permutationGL (swap (σ i) (σ j))` scales `x`, then `ρ (permutationGL (σ * swap i j)⁻¹) x`
  is fixed by every integral transvection `x_{ab}(r)` when `σ a < σ b` or
  `(σ * swap i j) a < (σ * swap i j) b`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean`
  (`New.transvectionGL_apply_permGL_inv`) and `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.transvectionGL_apply_permGL_swap_inv_eq`) in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix

namespace Representation

variable {R K V m : Type*} [CommRing R] [Field K] [AddCommGroup V] [Module R V]
  [Fintype m] [LinearOrder m]

/-- If `x` is fixed by the pro-`p` Iwahori subgroup `I₁` for a valuation subring `A`, then
`ρ (permutationGL σ⁻¹) x` is fixed by every transvection `x_{ab}(r)` with `A.valuation r < 1`, or
with `A.valuation r ≤ 1` and `σ a < σ b`. -/
theorem transvectionUnit_apply_permutationGL_inv_eq (ρ : Representation R (GL m K) V)
    {A : ValuationSubring K} {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subtype))
    {σ : Equiv.Perm m} {a b : m} (hab : a ≠ b) {r : K}
    (hr : A.valuation r < 1 ∨ (A.valuation r ≤ 1 ∧ σ a < σ b)) :
    ρ (TauCeti.transvectionUnit hab r) (ρ (TauCeti.permutationGL σ⁻¹) x) =
      ρ (TauCeti.permutationGL σ⁻¹) x := by
  have hmem := TauCeti.transvectionUnit_mem_map_iwahoriOne (A := A) (σ.injective.ne hab) hr
  have hfix : ρ (TauCeti.transvectionUnit (σ.injective.ne hab) r) x = x := hx ⟨_, hmem⟩
  rw [← mul_apply_eq_comp, ← map_mul, TauCeti.transvectionUnit_mul_permutationGL_inv, map_mul,
    mul_apply_eq_comp, hfix]

/-- If `x ∈ V^{I₁}` and `permutationGL (swap (σ i) (σ j))` scales `x` by `c`, then
`ρ (permutationGL (σ * swap i j)⁻¹) x` is fixed by every transvection `x_{ab}(r)` (`r ∈ K`) with
`A.valuation r < 1`, or with `A.valuation r ≤ 1` and `σ a < σ b` or
`(σ * swap i j) a < (σ * swap i j) b`. -/
theorem transvectionUnit_apply_permutationGL_mul_swap_inv_eq (ρ : Representation R (GL m K) V)
    {A : ValuationSubring K} {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subtype))
    {i j a b : m} (hab : a ≠ b) {σ : Equiv.Perm m} {c : R}
    (hc : ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x) {r : K}
    (hr : A.valuation r < 1 ∨
      (A.valuation r ≤ 1 ∧ (σ a < σ b ∨ (σ * Equiv.swap i j) a < (σ * Equiv.swap i j) b))) :
    ρ (TauCeti.transvectionUnit hab r) (ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x) =
      ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x := by
  rcases hr with hlt | ⟨hle, h₁ | h₂⟩
  · exact transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (Or.inl hlt)
  · have hperm : (σ * Equiv.swap i j)⁻¹ = σ⁻¹ * Equiv.swap (σ i) (σ j) := by
      rw [Equiv.mul_swap_eq_swap_mul, _root_.mul_inv_rev, Equiv.swap_inv]
    rw [hperm, map_mul, map_mul, mul_apply_eq_comp, hc, map_smul, map_smul,
      transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (Or.inr ⟨hle, h₁⟩)]
  · exact transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (Or.inr ⟨hle, h₂⟩)

/-- The operator `ρ (diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u))` on `V^{I₁}` depends only
on the residue class of `u ∈ Aˣ`. -/
theorem apply_diagGL_mulSingle_neg_inv_mul_mulSingle_eq_of_sub_lt_one
    (ρ : Representation R (GL m K) V) {A : ValuationSubring K} {a b : m} {v : V}
    (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subtype))
    {u u' : Kˣ} (hu : A.valuation (u : K) = 1)
    (hsub : A.valuation ((u : K) - (u' : K)) < 1) :
    ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) v =
      ρ (TauCeti.diagGL (Pi.mulSingle a (-u'⁻¹) * Pi.mulSingle b u')) v := by
  by_cases hab : a = b
  · subst hab
    have hmul (x : Kˣ) : Pi.mulSingle (M := fun _ : m ↦ Kˣ) a (-x⁻¹) * Pi.mulSingle a x =
        Pi.mulSingle a (-1) := by
      ext i; by_cases hi : i = a <;> simp [hi]
    rw [hmul u, hmul u']
  have hu' : A.valuation (u' : K) = 1 := by
    simpa [sub_sub_cancel, hu] using
      Valuation.map_sub_eq_of_lt_left A.valuation (x := (u : K)) (y := (u : K) - u') (by rwa [hu])
  let I₁ := (TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))
  let d (x : Kˣ) : GL m K := TauCeti.diagGL (Pi.mulSingle a (-x⁻¹) * Pi.mulSingle b x)
  have hmem : (d u')⁻¹ * d u ∈ I₁ := by
    have hd_eq : (d u')⁻¹ * d u = TauCeti.diagGL
        ((Pi.mulSingle a (-u'⁻¹) * Pi.mulSingle b u')⁻¹ *
          (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) := by simp [d]
    rw [hd_eq, TauCeti.diagGL_mem_map_iwahoriOne_iff]
    intro i
    by_cases hia : i = a
    · subst hia
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_of_ne hab, mul_one, inv_neg, inv_inv, neg_mul_neg,
        Units.val_mul, Units.val_inv_eq_inv_val]
      have hne : (u : K) ≠ 0 := u.ne_zero
      have hsub_eq : (u' : K) * (u : K)⁻¹ - 1 = -((u : K) - (u' : K)) * (u : K)⁻¹ := by
        field_simp; ring
      rw [hsub_eq, map_mul, Valuation.map_neg, map_inv₀, hu, inv_one, mul_one]; exact hsub
    · by_cases hib : i = b
      · subst hib
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same,
          Pi.mulSingle_eq_of_ne (Ne.symm hab), one_mul, Units.val_mul, Units.val_inv_eq_inv_val]
        have hne : (u' : K) ≠ 0 := u'.ne_zero
        have hsub_eq : (u' : K)⁻¹ * (u : K) - 1 = (u' : K)⁻¹ * ((u : K) - (u' : K)) := by field_simp
        rw [hsub_eq, map_mul, map_inv₀, hu', inv_one, one_mul]; exact hsub
      · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hia,
          Pi.mulSingle_eq_of_ne hib, mul_one, inv_one, Units.val_one, sub_self, map_zero,
          zero_lt_one]
  have hfix : ρ ((d u')⁻¹ * d u) v = v := hv ⟨_, hmem⟩
  calc ρ (d u) v = ρ (d u' * ((d u')⁻¹ * d u)) v := by simp
    _ = ρ (d u') v := by rw [map_mul, mul_apply_eq_comp, hfix]

/-- The shift-diagonal normaliser `n_a = permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a`
preserves `V^{I₁}`. -/
theorem apply_permutationGL_addRight_inv_mul_diagGL_mem_invariants {N : ℕ} [NeZero N]
    (ρ : Representation R (GL (Fin N) K) V) {A : ValuationSubring K}
    {ϖ : Kˣ} (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K))
    (a : Fin N) {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K))).subtype)) :
    ρ (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1)) x ∈
      invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) A).map
        (GeneralLinearGroup.map (algebraMap A K))).subtype) := by
  let I₁ := (TauCeti.iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K))
  let n : GL (Fin N) K := TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
    TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1)
  have hle : I₁ ≤ I₁.map (MulAut.conj n) := fun c hc ↦ by
    rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    exact A.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne hϖ hϖ_max a hc
  have hmem : ρ n x ∈ invariants (ρ.comp (I₁.map (MulAut.conj n)).subtype) := by
    simpa only [invariantsConjLinearEquiv_apply] using
      (ρ.invariantsConjLinearEquiv I₁ n ⟨x, hx⟩).property
  exact invariants_comp_subtype_antitone hle hmem

/-- The inverse of the shift-diagonal normaliser
`n_a = permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a` preserves `V^{I₁}`. -/
theorem apply_permutationGL_addRight_inv_mul_diagGL_inv_mem_invariants {N : ℕ} [NeZero N]
    (ρ : Representation R (GL (Fin N) K) V) {A : ValuationSubring K}
    {ϖ : Kˣ} (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K))
    (a : Fin N) {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K))).subtype)) :
    ρ (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ x ∈
      invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) A).map
        (GeneralLinearGroup.map (algebraMap A K))).subtype) := by
  let I₁ := (TauCeti.iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K))
  have hscalar_norm : TauCeti.diagGL (fun _ : Fin N ↦ ϖ) ∈ Subgroup.normalizer (I₁ : Set _) := by
    rw [TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff]
    intro _ _; rfl
  by_cases ha0 : a = 0
  · have hinv0 : (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ =
        TauCeti.diagGL (fun _ : Fin N ↦ ϖ) := by
      have hs0 : (fun i : Fin N ↦ if (0 : Fin N) ≤ i then ϖ⁻¹ else 1) = fun _ ↦ ϖ⁻¹ := by
        ext i; simp
      rw [ha0, Equiv.addRight_zero, inv_one, map_one, one_mul, hs0, ← map_inv]
      simp [Pi.inv_def]
    rw [hinv0]; exact apply_mem_invariants_of_mem_normalizer hscalar_norm hx
  · let n' : GL (Fin N) K := TauCeti.permutationGL (Equiv.addRight (-a))⁻¹ *
      TauCeti.diagGL (fun i : Fin N ↦ if (-a : Fin N) ≤ i then ϖ⁻¹ else 1)
    have hn'_inv :=
      apply_permutationGL_addRight_inv_mul_diagGL_mem_invariants ρ hϖ hϖ_max (-a) hx
    have hinv_eq : (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ =
        TauCeti.diagGL (fun _ : Fin N ↦ ϖ) * n' := by
      apply mul_right_cancel (b := TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))
      rw [inv_mul_cancel, mul_assoc,
        TauCeti.permutationGL_addRight_neg_inv_mul_diagGL_mul_permutationGL_addRight_inv_mul_diagGL
          ϖ ha0,
        ← map_mul]
      have : (fun _ : Fin N ↦ ϖ) * (fun _ : Fin N ↦ ϖ⁻¹) = 1 := by ext i; simp
      rw [this, map_one]
    rw [hinv_eq, map_mul, mul_apply_eq_comp]
    exact apply_mem_invariants_of_mem_normalizer hscalar_norm hn'_inv

/-- If `x` is `I₁`-fixed for a valuation subring `A` and `permutationGL (swap (σ i) (σ j))` scales
`x`, then `ρ (permutationGL (σ * swap i j)⁻¹) x` is fixed by every integral transvection
`transvectionUnit hab r` when `σ a < σ b` or `(σ * swap i j) a < (σ * swap i j) b`. -/
theorem transvectionUnit_apply_permutationGL_mul_swap_inv_eq (ρ : Representation R (GL m K) V)
    {A : ValuationSubring K} {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subtype))
    {σ : Equiv.Perm m} {i j : m} {c : R}
    (hc : ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x)
    {a b : m} (hab : a ≠ b) (r : A)
    (hlt : σ a < σ b ∨ (σ * Equiv.swap i j) a < (σ * Equiv.swap i j) b) :
    ρ (TauCeti.transvectionUnit hab (r : K))
      (ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x) =
      ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x := by
  rcases hlt with hσlt | hπlt
  · have hcomm_p : TauCeti.permutationGL (k := K) (σ * Equiv.swap i j)⁻¹ =
        TauCeti.permutationGL σ⁻¹ * TauCeti.permutationGL (Equiv.swap (σ i) (σ j)) := by
      rw [Equiv.Perm.mul_swap_inv, map_mul]
    rw [hcomm_p, map_mul, mul_apply_eq_comp, hc, map_smul, map_smul,
      transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (.inr ⟨A.valuation_le_one r, hσlt⟩)]
  · exact transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (.inr ⟨A.valuation_le_one r, hπlt⟩)

end Representation
