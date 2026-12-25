/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.DeterminantLine.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Subquotient

/-!
# Wedge sections of the determinant line of a filtration

Let `F` be an `I`-filtration `N 0 ⊇ N 1 ⊇ ⋯` of an `A`-module with finite projective graded pieces.
Vectors `y₁, …, y_r` of `N i` have a wedge `y₁ ∧ ⋯ ∧ y_r` in the determinant of the graded piece
`N i ⧸ N (i + 1)` (`Ideal.Filtration.gradedWedge`), cut down to the locus where this piece has rank
`r`. The tensor product of such wedges over the steps `i < h` is an element of the determinant line
`⨂ i < h, det (N i ⧸ N (i + 1))` (`Ideal.Filtration.detLineWedge`).

This file shows when elements of this kind generate the line. Let the graded pieces have constant
ranks `r i`, and let `S i ⊆ N i` be sets of vectors. The wedges of vectors from `S i` generate the
determinant of the `i`-th graded piece exactly when `N i = span (S i) + N (i + 1)`, and the tensor
products of wedges generate the determinant line exactly when this holds for every `i < h`. If
`N h = 0`, and the spans of the sets `S i` decrease with `i`, this says that `N i` is the span of
`S i` for every `i < h`. So the locus where the filtration is the one spanned by the sets `S i` is
the locus where the corresponding sections of the determinant line have no common zero.

## Main definitions

* `Ideal.Filtration.gradedWedge`: the wedge of vectors of `N i` in the determinant of
  `N i ⧸ N (i + 1)`.
* `Ideal.Filtration.detLineWedge`: the tensor product of wedges in the determinant line.

## Main results

* `Ideal.Filtration.span_gradedWedge_eq_top_iff`, `Ideal.Filtration.span_detLineWedge_eq_top_iff`:
  when wedges of vectors from given sets generate the determinant of a graded piece, and the
  determinant line.
* `Ideal.Filtration.span_detLineWedge_eq_top_iff_forall_N_eq`: the same for sets with decreasing
  spans, when the filtration ends at zero.
* `Ideal.Filtration.detLineCongr_detLineWedge`,
  `Ideal.Filtration.detLineBaseChangeEquiv_detLineWedge`: wedges commute with isomorphisms and with
  base change.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §8.
-/

public section

open Module TauCeti TensorProduct

namespace Ideal.Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.Filtration M) {h i : ℕ}

/-! ### Generators of the graded pieces -/

variable {F} in
/-- The classes of vectors from a set `s ⊆ N i` span the reduced graded piece `N i ⧸ N (i + 1)` over
`A ⧸ I` exactly when `N i ≤ span s + N (i + 1)`. -/
theorem span_one_tmul_mk_eq_top_iff {s : Set M} (hs : s ⊆ F.N i) :
    Submodule.span (A ⧸ I)
        ((fun x : F.N i ↦ (1 ⊗ₜ Submodule.Quotient.mk x : F.ReducedSubquotient i (i + 1))) ''
          (Subtype.val ⁻¹' s)) = ⊤ ↔
      F.N i ≤ Submodule.span A s ⊔ F.N (i + 1) := by
  -- Inside `N i`, the vectors from `s` generate modulo `N (i + 1)` exactly under this condition.
  have hsup : Submodule.span A (Subtype.val ⁻¹' s) ⊔ (F.N (i + 1)).comap (F.N i).subtype = ⊤ ↔
      F.N i ≤ Submodule.span A s ⊔ F.N (i + 1) := by
    have hspan : Submodule.span A (Subtype.val ⁻¹' s) =
        (Submodule.span A s).comap (F.N i).subtype := by
      rw [← Submodule.comap_map_eq_of_injective (F.N i).injective_subtype (Submodule.span A _),
        Submodule.map_span, Submodule.coe_subtype,
        Set.image_preimage_eq_of_subset (by simpa using hs)]
    rw [hspan, ← Submodule.comap_sup_of_injective (F.N i).injective_subtype
      (by simpa using Submodule.span_le.2 hs) (by simpa using F.mono i),
      Submodule.comap_subtype_eq_top]
  -- The graded piece is its own reduction, so the span over `A ⧸ I` is the span over `A`.
  let e := LinearEquiv.ofBijective _ (Submodule.mk_one_subquotient_bijective (F.smul_le i))
  let q := ((F.N (i + 1)).comap (F.N i).subtype).mkQ
  have h : Submodule.span A ((fun x : F.N i ↦ (1 ⊗ₜ Submodule.Quotient.mk x :
      F.ReducedSubquotient i (i + 1))) '' (Subtype.val ⁻¹' s)) =
        ((Submodule.span A (Subtype.val ⁻¹' s)).map q).map e.toLinearMap := by
    rw [Submodule.map_span, Submodule.map_span, Set.image_image]
    -- By definition, `e (q x)` is `1 ⊗ [x]`.
    rfl
  rw [← Submodule.restrictScalars_eq_top_iff A,
    Submodule.restrictScalars_span _ _ Ideal.Quotient.mk_surjective, h, Submodule.map_eq_top_iff,
    Submodule.map_mkQ_eq_top, sup_comm, hsup]

/-! ### Wedges in the determinants of the graded pieces -/

section Wedge

variable [F.HasFiniteProjectiveGradedPieces]

/-- The wedge `y₁ ∧ ⋯ ∧ y_r` of the classes of `r` vectors of `N i`, in the determinant of the
graded piece `N i ⧸ N (i + 1)`, cut down to the locus where the piece has rank `r` by
`TauCeti.projectiveDeterminantOfExteriorPower`. -/
noncomputable def gradedWedge (i : ℕ) {r : ℕ} (y : Fin r → F.N i) :
    projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient i (i + 1)) :=
  projectiveDeterminantOfExteriorPower r
    (exteriorPower.ιMulti (A ⧸ I) r fun k ↦ 1 ⊗ₜ Submodule.Quotient.mk (y k))

/-- `Ideal.Filtration.gradedWedge` is the image of the wedge of classes in the exterior power. -/
theorem gradedWedge_def (i : ℕ) {r : ℕ} (y : Fin r → F.N i) :
    F.gradedWedge i y = projectiveDeterminantOfExteriorPower r
      (exteriorPower.ιMulti (A ⧸ I) r fun k ↦ 1 ⊗ₜ Submodule.Quotient.mk (y k)) :=
  (rfl)

/-- The tensor product `⨂ i, (y i 1 ∧ ⋯ ∧ y i (r i))` of wedges of vectors `y i k ∈ N i`, in the
determinant line of the first `h` steps. -/
noncomputable def detLineWedge {r : Fin h → ℕ} (y : ∀ i : Fin h, Fin (r i) → F.N i) :
    F.detLine h :=
  PiTensorProduct.tprod (A ⧸ I) fun i : Fin h ↦ F.gradedWedge i (y i)

/-- `Ideal.Filtration.detLineWedge` is the pure tensor of the wedges in the graded pieces. -/
theorem detLineWedge_def {r : Fin h → ℕ} (y : ∀ i : Fin h, Fin (r i) → F.N i) :
    F.detLineWedge y = PiTensorProduct.tprod (A ⧸ I) fun i : Fin h ↦ F.gradedWedge i (y i) :=
  (rfl)

variable {F}

/-- **Generators of the determinant of a graded piece.** If `N i ⧸ N (i + 1)` has constant rank `r`,
the wedges of vectors from a set `s ⊆ N i` generate its determinant exactly when
`N i ≤ span s + N (i + 1)`. -/
theorem span_gradedWedge_eq_top_iff {r : ℕ}
    (hr : ∀ 𝔭, rankAtStalk (R := A ⧸ I) (F.ReducedSubquotient i (i + 1)) 𝔭 = r) {s : Set M}
    (hs : s ⊆ F.N i) :
    Submodule.span (A ⧸ I) (F.gradedWedge i '' {y : Fin r → F.N i | ∀ k, (y k : M) ∈ s}) = ⊤ ↔
      F.N i ≤ Submodule.span A s ⊔ F.N (i + 1) := by
  rw [← span_one_tmul_mk_eq_top_iff hs,
    ← span_image_projectiveDeterminantOfExteriorPower_ιMulti_eq_top_iff hr]
  -- A family of classes of vectors from `s` lifts to a family of vectors from `s`.
  refine iff_of_eq (congrArg (Submodule.span (A ⧸ I) · = ⊤) (Set.ext fun w ↦ ⟨?_, ?_⟩))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Set.range_subset_iff.2 fun k ↦ ⟨y k, hy k, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    choose y hy hyv using Set.range_subset_iff.1 hv
    exact ⟨y, hy, congrArg (fun v ↦ projectiveDeterminantOfExteriorPower r
      (exteriorPower.ιMulti (A ⧸ I) r v)) (funext hyv)⟩

/-- **Generators of the determinant line.** Let the graded pieces `N i ⧸ N (i + 1)` have constant
ranks `r i` for `i < h`. The tensor products of wedges of vectors from sets `S i ⊆ N i` generate the
determinant line of `h` steps exactly when `N i ≤ span (S i) + N (i + 1)` for every `i < h`. -/
theorem span_detLineWedge_eq_top_iff {r : Fin h → ℕ}
    (hr : ∀ (i : Fin h) 𝔭, rankAtStalk (R := A ⧸ I) (F.ReducedSubquotient i (i + 1)) 𝔭 = r i)
    {S : Fin h → Set M} (hS : ∀ i, S i ⊆ F.N i) :
    Submodule.span (A ⧸ I)
        (F.detLineWedge '' {y : ∀ i, Fin (r i) → F.N i | ∀ i k, (y i k : M) ∈ S i}) = ⊤ ↔
      ∀ i : Fin h, F.N i ≤ Submodule.span A (S i) ⊔ F.N (i + 1) := by
  simp_rw [← span_gradedWedge_eq_top_iff (hr _) (hS _)]
  rw [← Module.Invertible.span_image_tprod_eq_top_iff]
  refine iff_of_eq (congrArg (Submodule.span (A ⧸ I) · = ⊤) (Set.ext fun w ↦ ⟨?_, ?_⟩))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i : Fin h ↦ F.gradedWedge i (y i), fun i _ ↦ ⟨y i, hy i, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    choose y hy hyv using fun i ↦ hv i trivial
    exact ⟨y, hy, congrArg (PiTensorProduct.tprod (A ⧸ I)) (funext hyv)⟩

/-- **The filtration spanned by given sets.** Let `N h = 0`, let the graded pieces have constant
ranks `r i` for `i < h`, and let `S i ⊆ N i` be sets whose spans decrease with `i`. The tensor
products of wedges of vectors from the sets `S i` generate the determinant line of `h` steps exactly
when `N i` is the span of `S i` for every `i < h`. -/
theorem span_detLineWedge_eq_top_iff_forall_N_eq {r : Fin h → ℕ}
    (hr : ∀ (i : Fin h) 𝔭, rankAtStalk (R := A ⧸ I) (F.ReducedSubquotient i (i + 1)) 𝔭 = r i)
    (hh : F.N h = ⊥) {S : ℕ → Set M} (hS : ∀ i < h, S i ⊆ F.N i)
    (hanti : ∀ i, i + 1 < h → Submodule.span A (S (i + 1)) ≤ Submodule.span A (S i)) :
    Submodule.span (A ⧸ I)
        (F.detLineWedge '' {y : ∀ i, Fin (r i) → F.N i | ∀ (i : Fin h) k, (y i k : M) ∈ S i}) = ⊤ ↔
      ∀ i < h, F.N i = Submodule.span A (S i) := by
  rw [span_detLineWedge_eq_top_iff hr fun i ↦ hS i i.isLt]
  refine ⟨fun H i hi ↦ le_antisymm ?_ (Submodule.span_le.2 (hS i hi)),
    fun H i ↦ (H i i.isLt).le.trans le_sup_left⟩
  -- Descending induction from `N h = 0`.
  refine Nat.decreasingInduction (motive := fun j _ ↦ F.N j ≤ Submodule.span A (S j))
    (fun j hj ih ↦ (H ⟨j, hj⟩).trans (sup_le le_rfl ?_)) (hh.trans_le bot_le) hi.le
  obtain hj' | hj' := (Nat.succ_le_of_lt hj).eq_or_lt
  · exact ((congrArg F.N hj').trans hh).trans_le bot_le
  · exact ih.trans (hanti j hj')

/-! ### Isomorphisms and base change -/

section Congr

variable {M' : Type*} [AddCommGroup M'] [Module A M'] {G : I.Filtration M'}
  [G.HasFiniteProjectiveGradedPieces]

/-- The transport of the determinant line along `e : M ≃ M'` sends the wedges of vectors `y i k` to
those of the vectors `e (y i k)`. -/
@[simp]
theorem detLineCongr_detLineWedge (e : M ≃ₗ[A] M')
    (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) {r : Fin h → ℕ}
    (y : ∀ i : Fin h, Fin (r i) → F.N i) :
    detLineCongr e hG (F.detLineWedge y) = G.detLineWedge fun i k ↦
      ⟨e (y i k), hG i i.isLt.le ▸ Submodule.mem_map_of_mem (y i k).property⟩ := by
  rw [detLineWedge_def, detLineCongr_tprod, detLineWedge_def]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [gradedWedge_def, gradedWedge_def, LinearEquiv.projectiveDeterminantCongr_ofExteriorPower,
    exteriorPower.map_apply_ιMulti]
  simp [Function.comp_def]

end Congr

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']
  {G : J.Filtration M'} [G.HasFiniteProjectiveGradedPieces] (e : A' ⊗[A] M ≃ₗ[A'] M')

/-- **Wedges commute with base change**: the base change of the determinant line sends the tensor
product of the wedges of vectors `y i k` to that of the wedges of the vectors `e (1 ⊗ y i k)`. -/
@[simp]
theorem detLineBaseChangeEquiv_detLineWedge
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A')) {r : Fin h → ℕ}
    (y : ∀ i : Fin h, Fin (r i) → F.N i) :
    detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ F.detLineWedge y) = G.detLineWedge fun i k ↦
      ⟨e (1 ⊗ₜ y i k), hG i i.isLt.le ▸ Submodule.mem_map_of_mem
        (Submodule.tmul_mem_baseChange_of_mem 1 (y i k).property)⟩ := by
  rw [detLineWedge_def, detLineBaseChangeEquiv_tmul_tprod, one_smul, detLineWedge_def]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [detSubquotientBaseChangeEquiv_apply, gradedWedge_def, gradedWedge_def,
    projectiveDeterminantBaseChangeEquiv_tmul_ofExteriorPower,
    LinearEquiv.projectiveDeterminantCongr_ofExteriorPower,
    exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul, exteriorPower.map_apply_ιMulti]
  simp [Function.comp_def]

end BaseChange

end Wedge

end Ideal.Filtration
