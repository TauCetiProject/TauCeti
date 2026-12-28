/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.RingTheory.Idempotents.Corner.Grading
import TauCeti.Data.Set.Pi

/-!
# Degrees under restriction of KLR colours

Restriction to an embedded colour set preserves coloured word degrees when the Cartan matrix
and symmetrizer agree on retained colours. It is surjective on each word-degree piece, even
for nonhomogeneous parameters. For homogeneous parameters it is a graded algebra map and
commutes with homogeneous projections.

The inverse on the range corner provides homogeneous lifts; no basis theorem or faithfulness
of the polynomial representation is needed.

## References

* R. Rouquier, *2-Kac–Moody algebras*, §3.2, for reduction to finitely many colours.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for coloured generator degrees.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing k] {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {n : ℕ}
  (f : J ↪ I) (hA : ∀ i j, A.cartan (f i) (f j) = A'.cartan i j)
  (hd : ∀ i, A.symmetrizer (f i) = A'.symmetrizer i)
  (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j)

include hA hd

/-- Colour restriction preserves each coloured word-degree piece, without a homogeneity
assumption on the parameters. -/
theorem restrictColors_mem_gradedPiece {d : ℤ} {x : QuiverHeckeAlgebra P n}
    (hx : x ∈ gradedPiece P n d) : restrictColors f hQ x ∈ gradedPiece P' n d := by
  rw [gradedPiece_def] at hx
  apply TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (restrictColors f hQ)
    (AddMonoidHom.id ℤ) (fun s => ?_) hx
  obtain ⟨g, i⟩ := s
  refine Function.forall_of_comp_of_exists_notMem_range f
    (p := fun i => restrictColors f hQ (coloredGenerator P (g, i)) ∈
      gradedPiece P' n (generatorDegree A n (g, i))) (fun j => ?_) (fun i hi => ?_) i
  · cases g with
    | idempotent l =>
      rw [generatorDegree_idempotent]
      refine Function.forall_of_comp_of_exists_notMem_range f
        (p := fun l => restrictColors f hQ (coloredGenerator P (.idempotent l, f ∘ j)) ∈
          gradedPiece P' n 0) (fun l' => ?_) (fun l hl => ?_) l
      · simpa only [coloredGenerator_idempotent, map_mul, restrictColors_e_comp,
          generatorDegree_idempotent, AddMonoidHom.id_apply, zero_add] using
          SetLike.mul_mem_graded (e_mem_gradedPiece P' l') (e_mem_gradedPiece P' j)
      · simp only [coloredGenerator_idempotent, map_mul,
          restrictColors_e_eq_zero f hQ (by simpa using hl), zero_mul, zero_mem]
    | dot r => simpa [hd] using y_mul_e_mem_gradedPiece P' r j
    | crossing r =>
      simpa [SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, hd, hA]
        using psi_mul_e_mem_gradedPiece P' r j
  · cases g <;> simp only [coloredGenerator_idempotent, coloredGenerator_dot,
      coloredGenerator_crossing, map_mul,
      restrictColors_e_eq_zero f hQ (by simpa using hi), mul_zero, zero_mem]

omit hA hd hQ [Fintype J] [DecidableEq J] in
/-- The projector onto sequences in the embedded colour set has degree zero. -/
theorem rangeIdempotent_mem_gradedPiece :
    rangeIdempotent P (n := n) f ∈ gradedPiece P n 0 := by
  classical
  let := Fintype.ofInjective f f.injective
  rw [rangeIdempotent_eq_sum]
  exact Submodule.sum_mem _ fun j _ => e_mem_gradedPiece P (f ∘ j)

/-- The inverse range-corner equivalence lifts every word-degree piece to the same degree
in the original algebra. -/
theorem val_rangeCornerEquiv_symm_mem_gradedPiece {d : ℤ} {x : QuiverHeckeAlgebra P' n}
    (hx : x ∈ gradedPiece P' n d) :
    ((rangeCornerEquiv f hQ).symm x).val ∈ gradedPiece P n d := by
  let he := isIdempotentElem_rangeIdempotent P (n := n) f
  let ℛ := he.grading (gradedPiece P n)
  let : SetLike.GradedMonoid ℛ :=
    he.gradedMonoid (gradedPiece P n) (rangeIdempotent_mem_gradedPiece f)
  rw [← he.mem_grading_iff (gradedPiece P n)]
  rw [gradedPiece_def] at hx
  apply TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (rangeCornerEquiv f hQ).symm
    (AddMonoidHom.id ℤ) (ℬ := ℛ) (fun s => ?_) hx
  obtain ⟨g, i⟩ := s
  rw [IsIdempotentElem.mem_grading_iff]
  cases g with
  | idempotent j =>
    simpa only [coloredGenerator_idempotent, map_mul, IsIdempotentElem.Corner.val_mul,
      val_rangeCornerEquiv_symm_e, generatorDegree_idempotent, AddMonoidHom.id_apply,
      zero_add] using SetLike.mul_mem_graded
        (e_mem_gradedPiece P (f ∘ j)) (e_mem_gradedPiece P (f ∘ i))
  | dot r =>
    simpa [hd, mul_assoc] using SetLike.mul_mem_graded
      (rangeIdempotent_mem_gradedPiece (P := P) (n := n) f)
      (y_mul_e_mem_gradedPiece P r (f ∘ i))
  | crossing r =>
    simpa [SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, hd, hA,
      mul_assoc] using SetLike.mul_mem_graded
      (rangeIdempotent_mem_gradedPiece (P := P) (n := n) f)
      (psi_mul_e_mem_gradedPiece P r (f ∘ i))

/-- Colour restriction is onto in every word degree, including for nonhomogeneous parameters. -/
theorem exists_gradedPiece_restrictColors_eq {d : ℤ} {x : QuiverHeckeAlgebra P' n}
    (hx : x ∈ gradedPiece P' n d) :
    ∃ y ∈ gradedPiece P n d, restrictColors f hQ y = x :=
  ⟨((rangeCornerEquiv f hQ).symm x).val,
    val_rangeCornerEquiv_symm_mem_gradedPiece f hA hd hQ hx, by
      rw [← rangeCornerEquiv_apply, AlgEquiv.apply_symm_apply]⟩

/-- Restriction carries every word-degree piece onto its counterpart. -/
@[simp]
theorem map_gradedPiece_restrictColors (d : ℤ) :
    (gradedPiece P n d).map (restrictColors f hQ).toLinearMap = gradedPiece P' n d := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact restrictColors_mem_gradedPiece f hA hd hQ hx
  · intro x hx
    exact exists_gradedPiece_restrictColors_eq f hA hd hQ hx

variable [Fact P.IsHomogeneous] [Fact P'.IsHomogeneous]

/-- Restriction to retained colours as a graded algebra map. -/
def restrictColorsGradedAlgHom : gradedPiece P n →ₐᵍ[k] gradedPiece P' n where
  toAlgHom := restrictColors f hQ
  map_mem := fun hx => restrictColors_mem_gradedPiece f hA hd hQ hx

/-- Forgetting degrees recovers the original colour restriction. -/
@[simp]
theorem restrictColorsGradedAlgHom_toAlgHom :
    (restrictColorsGradedAlgHom f hA hd hQ (n := n)).toAlgHom = restrictColors f hQ := (rfl)

/-- The underlying function of graded colour restriction is colour restriction. -/
@[simp]
theorem coe_restrictColorsGradedAlgHom :
    ⇑(restrictColorsGradedAlgHom f hA hd hQ (n := n)) = restrictColors f hQ := (rfl)

/-- Restriction commutes with homogeneous projection. -/
theorem restrictColors_decompose (d : ℤ) (x : QuiverHeckeAlgebra P n) :
    restrictColors f hQ (DirectSum.decompose (gradedPiece P n) x d : QuiverHeckeAlgebra P n) =
      (DirectSum.decompose (gradedPiece P' n) (restrictColors f hQ x) d :
        QuiverHeckeAlgebra P' n) :=
  map_directSumDecompose (gradedPiece P n) (gradedPiece P' n)
    (restrictColorsGradedAlgHom f hA hd hQ)

end TauCeti.KLR.QuiverHeckeAlgebra
