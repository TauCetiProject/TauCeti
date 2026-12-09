/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-!
# Skew Schur polynomials and the cells of a skew shape

The skew Schur polynomial `s_{λ/μ}` of `TauCeti.skewSchurPoly` is the weight generating function
of the semistandard tableaux of shape `λ / μ`, the fillings of the cells of `λ` outside `μ` that
weakly increase along each row and strictly increase down each column. These conditions compare
two cells only when they lie in a common row or a common column, and only through the order of
their coordinates. So `s_{λ/μ}` is determined by the cell set `λ \ μ` as a set of points of the
plane, up to a translation, and it factors when that set is made of two pieces with no row and no
column in common.

To compare the cells of different diagrams, the cells `(i, j)` are placed at the integer points
`(i, j)` of `ℤ × ℤ`, where translations and half turns act. For skew shapes `μ ≤ λ`, `μ' ≤ λ'`,
`μ₁ ≤ λ₁` and `μ₂ ≤ λ₂` and polynomials in the alphabet `Fin N`:

* if `λ' \ μ'` is the translate of `λ \ μ` by a vector of `ℤ × ℤ`, then
  `s_{λ'/μ'} = s_{λ/μ}`;
* if `λ \ μ` is the union of a translate of `λ₁ \ μ₁` and a translate of `λ₂ \ μ₂`, no cell of
  the first sharing a row or a column with a cell of the second, then
  `s_{λ/μ} = s_{λ₁/μ₁} · s_{λ₂/μ₂}`;
* if `λ' \ μ'` is the image of `λ \ μ` under a half turn `c ↦ v - c` of the plane, then
  `s_{λ'/μ'}` is obtained from `s_{λ/μ}` by the reversal `x_k ↦ x_{N-1-k}` of the variables. A
  half turn reverses the order of both coordinates, and reversing the alphabet as well makes a
  rotated semistandard filling semistandard again.

The containments `μ ≤ λ` are needed: without one, there is no tableau, while the cell set
`λ \ μ` may be the same as that of a genuine skew shape.

## Main results

* `TauCeti.skewSchurPoly_eq_mul_of_image_add`: the skew Schur polynomial of a union of
  translates with no common row or column is the product.
* `TauCeti.skewSchurPoly_eq_of_image_add`: skew Schur polynomials are invariant under
  translation of the cell set.
* `TauCeti.skewSchurPoly_eq_rename_rev_of_image_sub`: a half turn of the cell set reverses the
  alphabet.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I, §5.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, §7.10.
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-! ### Semistandard fillings of a finite set of cells -/

section Filling

variable {N : ℕ} {ι κ ι' κ' : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder ι']
  [LinearOrder κ']

variable (N) (R : Type*) [CommSemiring R]

/-- The weight generating function of the semistandard fillings of a finite set of cells. -/
private noncomputable def fillingPoly (C : Finset (ι × κ)) : MvPolynomial (Fin N) R :=
  ∑ f : C → Fin N, if IsSemistandardFilling C f then ∏ c, X (f c) else 0

variable {N R}

/-- Fillings of two cell sets that correspond through a bijection of the cells and a bijection of
the letters have generating functions related by renaming the variables. -/
private theorem fillingPoly_eq_rename {C : Finset (ι × κ)} {C' : Finset (ι' × κ')} (e : C ≃ C')
    (g : Fin N ≃ Fin N)
    (h : ∀ f : C → Fin N, IsSemistandardFilling C' (g ∘ f ∘ e.symm) ↔ IsSemistandardFilling C f) :
    fillingPoly N R C' = rename g (fillingPoly N R C) := by
  rw [fillingPoly, fillingPoly, map_sum]
  refine (Fintype.sum_equiv (e.arrowCongr g) _ _ fun f => ?_).symm
  have hF : e.arrowCongr g f = g ∘ f ∘ e.symm := funext fun _ => Equiv.arrowCongr_apply _ _ _ _
  simp only [hF, h, apply_ite (rename g), map_zero, map_prod, rename_X, Function.comp_apply]
  congr 1
  exact (e.symm.prod_comp fun c => X (g (f c))).symm

/-- Moving the cells by a map `(i, j) ↦ (φ i, ψ j)` with injective coordinates renames the
variables of the generating function of the semistandard fillings by a bijection `g` of the
letters, provided `g` matches the semistandardness conditions read through the move. -/
private theorem fillingPoly_image_eq_rename (C : Finset (ι × κ)) {φ : ι → ι'} {ψ : κ → κ'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (g : Fin N ≃ Fin N)
    (h : ∀ f : C → Fin N,
      (∀ c d : C, (c.val.1 = d.val.1 → ψ c.val.2 < ψ d.val.2 → g (f c) ≤ g (f d)) ∧
        (c.val.2 = d.val.2 → φ c.val.1 < φ d.val.1 → g (f c) < g (f d))) ↔
      IsSemistandardFilling C f) :
    fillingPoly N R (C.image fun c => (φ c.1, ψ c.2)) = rename g (fillingPoly N R C) := by
  -- The cells of `C` correspond to their images under the embedding `Prod.map φ ψ`.
  let e : C ≃ C.image fun c => (φ c.1, ψ c.2) :=
    (C.equivMap ((Function.Embedding.mk φ hφ).prodMap ⟨ψ, hψ⟩)).trans
      (Equiv.subtypeEquivRight fun _ => by
        rw [map_eq_image, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
          Function.Embedding.coeFn_mk, Prod.map_def])
  have he : ∀ c, (e c : ι' × κ') = (φ c.val.1, ψ c.val.2) := fun c => by
    simp only [e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply, equivMap_apply_coe,
      Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_def]
  exact fillingPoly_eq_rename e g fun f =>
    (isSemistandardFilling_comp_symm_iff hφ hψ e he g f).trans (h f)

/-- Moving the cells by a map that is strictly increasing in each coordinate preserves the
generating function of the semistandard fillings. -/
private theorem fillingPoly_image_of_strictMono (C : Finset (ι × κ)) {φ : ι → ι'} {ψ : κ → κ'}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    fillingPoly N R (C.image fun c => (φ c.1, ψ c.2)) = fillingPoly N R C := by
  rw [fillingPoly_image_eq_rename C hφ.injective hψ.injective (Equiv.refl _), Equiv.coe_refl,
    rename_id_apply]
  intro f
  simp only [isSemistandardFilling_iff, Equiv.refl_apply, hφ.lt_iff_lt, hψ.lt_iff_lt]

/-- Moving the cells by a map that is strictly decreasing in each coordinate reverses the
alphabet in the generating function of the semistandard fillings. -/
private theorem fillingPoly_image_of_strictAnti (C : Finset (ι × κ)) {φ : ι → ι'} {ψ : κ → κ'}
    (hφ : StrictAnti φ) (hψ : StrictAnti ψ) :
    fillingPoly N R (C.image fun c => (φ c.1, ψ c.2)) = rename Fin.rev (fillingPoly N R C) := by
  have hrev : (Fin.revPerm : Fin N → Fin N) = Fin.rev := funext Fin.revPerm_apply
  rw [fillingPoly_image_eq_rename C hφ.injective hψ.injective Fin.revPerm, hrev]
  intro f
  simp only [isSemistandardFilling_iff, Fin.revPerm_apply, hφ.lt_iff_gt, hψ.lt_iff_gt,
    Fin.rev_le_rev, Fin.rev_lt_rev]
  -- The half turn exchanges the roles of the two cells being compared.
  exact ⟨fun H c d => by simpa only [eq_comm] using H d c,
    fun H c d => by simpa only [eq_comm] using H d c⟩

/-- The generating function of the semistandard fillings of two cell sets with no row and no
column in common is the product of theirs. -/
private theorem fillingPoly_union {A B : Finset (ι × κ)} (hrow : ∀ a ∈ A, ∀ b ∈ B, a.1 ≠ b.1)
    (hcol : ∀ a ∈ A, ∀ b ∈ B, a.2 ≠ b.2) :
    fillingPoly N R (A ∪ B) = fillingPoly N R A * fillingPoly N R B := by
  have hd : Disjoint A B := disjoint_left.2 fun a ha hb => hrow a ha a hb rfl
  set e := Equiv.Finset.union A B hd
  rw [fillingPoly, fillingPoly, fillingPoly, sum_mul_sum, ← Fintype.sum_prod_type']
  -- A filling of `A ∪ B` is a pair of fillings of `A` and of `B`, through `Equiv.piFinsetUnion`;
  -- its cells are read on `A` and on `B` through `e : A ⊕ B ≃ A ∪ B`.
  refine (Fintype.sum_equiv (Equiv.piFinsetUnion (fun _ => Fin N) hd) _ _ fun p => ?_).symm
  obtain ⟨f, g⟩ := p
  have hss : IsSemistandardFilling (A ∪ B) (Equiv.piFinsetUnion (fun _ => Fin N) hd (f, g)) ↔
      IsSemistandardFilling A f ∧ IsSemistandardFilling B g := by
    simp only [isSemistandardFilling_iff, ← e.forall_congr_right, Sum.forall, e,
      Equiv.Finset.union_inl, Equiv.Finset.union_inr, Equiv.piFinsetUnion_left,
      Equiv.piFinsetUnion_right, Finset.coe_mem]
    refine ⟨fun H => ⟨fun a a' => (H.1 a).1 a', fun b b' => (H.2 b).2 b'⟩,
      fun H => ⟨fun a => ⟨H.1 a, fun b => ⟨?_, ?_⟩⟩, fun b => ⟨fun a => ⟨?_, ?_⟩, H.2 b⟩⟩⟩
    · exact fun h => absurd h (hrow a a.property b b.property)
    · exact fun h => absurd h (hcol a a.property b b.property)
    · exact fun h => absurd h.symm (hrow a a.property b b.property)
    · exact fun h => absurd h.symm (hcol a a.property b b.property)
  have hprod : ∏ c, X (Equiv.piFinsetUnion (fun _ => Fin N) hd (f, g) c) =
      (∏ a, X (f a)) * ∏ b, (X (g b) : MvPolynomial (Fin N) R) := by
    rw [← e.prod_comp, Fintype.prod_sum_type]
    simp only [e, Equiv.Finset.union_inl, Equiv.Finset.union_inr, Equiv.piFinsetUnion_left,
      Equiv.piFinsetUnion_right, Finset.coe_mem]
  simp only [hss, hprod, ite_zero_mul_ite_zero]

end Filling

/-! ### Skew tableaux as fillings of the skew cells -/

section Tableau

variable {N : ℕ} {inner outer : YoungDiagram}

variable (N) (R : Type*) [CommSemiring R]

/-- A skew Schur polynomial is the generating function of the semistandard fillings of the skew
cells. -/
private theorem skewSchurPoly_eq_fillingPoly (hle : inner ≤ outer) :
    skewSchurPoly N R inner outer = fillingPoly N R (outer.cells \ inner.cells) := by
  rw [skewSchurPoly_eq_sum, fillingPoly, ← sum_filter, sum_subtype _ mem_filter_univ]
  refine Fintype.sum_equiv (BoundedSkewSSYT.equivFilling hle) _ _ fun T => ?_
  rw [T.monomial_weight_eq_prod_X, BoundedSkewSSYT.coe_equivFilling_apply]
  exact prod_congr rfl fun c _ => congrArg X (Fin.ext (BoundedSkewSSYT.coe_toFilling T c).symm)

/-- A skew Schur polynomial is the generating function of the semistandard fillings of the skew
cells, placed at the integer points of the plane. -/
private theorem skewSchurPoly_eq_fillingPoly_int (hle : inner ≤ outer) :
    skewSchurPoly N R inner outer =
      fillingPoly N R ((outer.cells \ inner.cells).image fun c => ((c.1 : ℤ), (c.2 : ℤ))) := by
  rw [skewSchurPoly_eq_fillingPoly N R hle]
  exact (fillingPoly_image_of_strictMono _ Nat.strictMono_cast Nat.strictMono_cast).symm

end Tableau

/-! ### Translations, half turns and separated unions -/

variable {N : ℕ} {R : Type*} [CommSemiring R]

/-- If the cells of the skew shape `outer / inner`, placed in `ℤ × ℤ`, are the union of the cells
of `outer₁ / inner₁` translated by `v₁` and those of `outer₂ / inner₂` translated by `v₂`, and no
cell of the first translate lies in the same row or column as a cell of the second, then the skew
Schur polynomial of `outer / inner` is the product of the other two. -/
theorem skewSchurPoly_eq_mul_of_image_add {inner outer inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (hle : inner ≤ outer) (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂) (v₁ v₂ : ℤ × ℤ)
    (h : (outer.cells \ inner.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer₁.cells \ inner₁.cells).image (fun c => ((c.1 : ℤ) + v₁.1, (c.2 : ℤ) + v₁.2)) ∪
        (outer₂.cells \ inner₂.cells).image (fun c => ((c.1 : ℤ) + v₂.1, (c.2 : ℤ) + v₂.2)))
    (hrow : ∀ c₁ ∈ outer₁.cells \ inner₁.cells, ∀ c₂ ∈ outer₂.cells \ inner₂.cells,
      (c₁.1 : ℤ) + v₁.1 ≠ c₂.1 + v₂.1)
    (hcol : ∀ c₁ ∈ outer₁.cells \ inner₁.cells, ∀ c₂ ∈ outer₂.cells \ inner₂.cells,
      (c₁.2 : ℤ) + v₁.2 ≠ c₂.2 + v₂.2) :
    skewSchurPoly N R inner outer =
      skewSchurPoly N R inner₁ outer₁ * skewSchurPoly N R inner₂ outer₂ := by
  have translate : ∀ {inner' outer' : YoungDiagram} (v : ℤ × ℤ), inner' ≤ outer' →
      fillingPoly N R ((outer'.cells \ inner'.cells).image
        fun c => ((c.1 : ℤ) + v.1, (c.2 : ℤ) + v.2)) = skewSchurPoly N R inner' outer' :=
    fun v hle' => (fillingPoly_image_of_strictMono (φ := fun i : ℕ => (i : ℤ) + v.1)
      (ψ := fun j : ℕ => (j : ℤ) + v.2) _ (Nat.strictMono_cast.add_const v.1)
      (Nat.strictMono_cast.add_const v.2)).trans (skewSchurPoly_eq_fillingPoly N R hle').symm
  rw [skewSchurPoly_eq_fillingPoly_int N R hle, h, fillingPoly_union, translate v₁ hle₁,
    translate v₂ hle₂]
  all_goals
    simp only [mem_image]
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩
  exacts [hrow c₁ hc₁ c₂ hc₂, hcol c₁ hc₁ c₂ hc₂]

/-- Skew Schur polynomials are invariant under translation of the cell set: if the cells of
`outer' / inner'`, placed in `ℤ × ℤ`, are those of `outer / inner` translated by `v`, the two skew
Schur polynomials are equal. -/
theorem skewSchurPoly_eq_of_image_add {inner outer inner' outer' : YoungDiagram}
    (hle : inner ≤ outer) (hle' : inner' ≤ outer') (v : ℤ × ℤ)
    (h : (outer'.cells \ inner'.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer.cells \ inner.cells).image (fun c => ((c.1 : ℤ) + v.1, (c.2 : ℤ) + v.2))) :
    skewSchurPoly N R inner' outer' = skewSchurPoly N R inner outer := by
  simpa [skewSchurPoly_self] using skewSchurPoly_eq_mul_of_image_add (R := R) (N := N) hle' hle
    (le_refl ⊥) v 0 (by simpa using h) (by simp) (by simp)

/-- A half turn of the cell set reverses the alphabet: if the cells of `outer' / inner'`, placed
in `ℤ × ℤ`, are the images of those of `outer / inner` under the half turn `c ↦ v - c`, then the
skew Schur polynomial of `outer' / inner'` is that of `outer / inner` with the variable `x_k`
replaced by `x_{N-1-k}`. -/
theorem skewSchurPoly_eq_rename_rev_of_image_sub {inner outer inner' outer' : YoungDiagram}
    (hle : inner ≤ outer) (hle' : inner' ≤ outer') (v : ℤ × ℤ)
    (h : (outer'.cells \ inner'.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer.cells \ inner.cells).image (fun c => (v.1 - c.1, v.2 - c.2))) :
    skewSchurPoly N R inner' outer' = rename Fin.rev (skewSchurPoly N R inner outer) := by
  rw [skewSchurPoly_eq_fillingPoly_int N R hle', h, skewSchurPoly_eq_fillingPoly N R hle]
  exact fillingPoly_image_of_strictAnti (φ := fun i : ℕ => v.1 - i) (ψ := fun j : ℕ => v.2 - j) _
    (fun _ _ hab => sub_lt_sub_left (Nat.cast_lt.2 hab) _)
    (fun _ _ hab => sub_lt_sub_left (Nat.cast_lt.2 hab) _)

end TauCeti
