/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Content.Spanning
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Spanning

/-!
# Degree straightening in fixed-content quiver Hecke algebras

The degree filtration on a content block `R(ν)` is induced from the coloured degree
filtration on `Rₙ`. Compression is surjective in every filtration degree. For filtered
parameters and every choice of reduced expressions, its stage of degree `d` is spanned
by the normal forms `ψ_w y^a e(i)` of content `ν` and degree at most `d`.
This supplies the filtered spanning statement for the degree associated graded of `R(ν)`.

For homogeneous parameters, filtration membership is equivalent to the vanishing of the
homogeneous components above the bound, and the filtration is separated. All constructions
include zero coefficient rings, zero strands and contents of the wrong height. For arbitrary
colour sets they apply to the finite-support corner defining `ContentQuiverHeckeAlgebra`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for the filtered
  presentation and the reduced-crossing normal forms.
-/

public section

open Sym (content)

noncomputable section

open MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The degree filtration on the fixed-content algebra `R(ν)`, induced from `Rₙ`. -/
abbrev contentDegreeFiltration (ν : I →₀ ℕ) (d : ℤ) :
    Submodule k (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  (isIdempotentElem_contentIdempotent ν).grading (degreeFiltration P n) d

/-- The content idempotent lies in filtration degree zero. -/
theorem contentIdempotent_mem_degreeFiltration (ν : I →₀ ℕ) :
    contentIdempotent (P := P) (n := n) ν ∈ degreeFiltration P n 0 :=
  gradedPiece_le_degreeFiltration P n 0 (contentIdempotent_mem_gradedPiece P ν)

/-- The content idempotent lies in filtration degree zero, as an instance for the associated
graded of the corresponding corner. -/
instance (ν : I →₀ ℕ) :
    Fact (contentIdempotent (P := P) (n := n) ν ∈ degreeFiltration P n 0) :=
  ⟨contentIdempotent_mem_degreeFiltration ν⟩

/-- The fixed-content degree filtration is increasing. -/
theorem contentDegreeFiltration_mono (ν : I →₀ ℕ) :
    Monotone (contentDegreeFiltration (P := P) (n := n) ν) :=
  fun _ _ h _ hx => (IsIdempotentElem.mem_grading_iff _ _ _ _).mpr
    (degreeFiltration_mono P n h ((IsIdempotentElem.mem_grading_iff _ _ _ _).mp hx))

/-- The fixed-content degree filtration is multiplicative, with unit in degree zero. -/
instance (ν : I →₀ ℕ) :
    SetLike.GradedMonoid (contentDegreeFiltration (P := P) (n := n) ν) :=
  (isIdempotentElem_contentIdempotent ν).gradedMonoid
    (degreeFiltration P n) (contentIdempotent_mem_degreeFiltration ν)

/-- The unit of a content block belongs to degree at most one. -/
theorem one_mem_contentDegreeFiltration_one (ν : I →₀ ℕ) :
    1 ∈ contentDegreeFiltration (P := P) (n := n) ν 1 :=
  contentDegreeFiltration_mono ν zero_le_one (SetLike.one_mem_graded _)

/-- The induced degree filtration is an integer-indexed ring filtration. -/
instance (ν : I →₀ ℕ) : IsRingFiltration
    (contentDegreeFiltration (P := P) (n := n) ν)
    (fun d => contentDegreeFiltration (P := P) (n := n) ν (d - 1)) :=
  IsRingFiltration.mk_int _ (contentDegreeFiltration_mono ν)

/-- Compression onto a content block preserves the filtration bound. -/
theorem compress_mem_contentDegreeFiltration (ν : I →₀ ℕ) {d : ℤ}
    {x : QuiverHeckeAlgebra P n} (hx : x ∈ degreeFiltration P n d) :
    (isIdempotentElem_contentIdempotent ν).compress x ∈ contentDegreeFiltration ν d :=
  IsIdempotentElem.compress_mem_grading _ _ (contentIdempotent_mem_degreeFiltration ν) hx

/-- Every filtration stage of a content block is the image of the ambient stage under
compression. -/
theorem map_degreeFiltration_compressLinearMap (ν : I →₀ ℕ) (d : ℤ) :
    (degreeFiltration P n d).map
      (isIdempotentElem_contentIdempotent ν).compressLinearMap =
      contentDegreeFiltration (P := P) ν d := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [IsIdempotentElem.compressLinearMap_apply]
    exact compress_mem_contentDegreeFiltration ν hx
  · intro x hx
    refine ⟨x.val, (IsIdempotentElem.mem_grading_iff _ _ _ _).mp hx, ?_⟩
    rw [IsIdempotentElem.compressLinearMap_apply, IsIdempotentElem.compress_val]

/-- The degree filtration on a content block is exhaustive, for all parameters. -/
theorem iSup_contentDegreeFiltration (ν : I →₀ ℕ) :
    ⨆ d, contentDegreeFiltration (P := P) (n := n) ν d = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨d, hd⟩ := exists_mem_degreeFiltration x.val
  exact Submodule.mem_iSup_of_mem d ((IsIdempotentElem.mem_grading_iff _ _ _ _).mpr hd)

/-- A fixed-content normal form has the degree assigned by its coloured crossing word and
its dot monomial. Reducedness and filteredness are not needed for this upper bound. -/
theorem contentNormalForm_mem_contentDegreeFiltration (ν : I →₀ ℕ)
    (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : {i : Fin n → I // content i = ν}) :
    contentNormalForm (P := P) ν τ a i ∈ contentDegreeFiltration ν
      (A.wordDegree τ i.val + Finsupp.weight (fun r => 2 * A.symmetrizer (i.val r)) a) := by
  rw [IsIdempotentElem.mem_grading_iff, val_contentNormalForm]
  exact gradedPiece_le_degreeFiltration P n _
    (psi_prod_mul_monomial_mul_e_mem_gradedPiece P τ a i.val)

/-- **Fixed-content degree straightening.** For filtered parameters, the stage of degree `d`
is spanned by the reduced normal forms of content `ν` whose coloured degree is at most `d`. -/
theorem contentDegreeFiltration_eq_span (hP : P.IsFiltered) (ν : I →₀ ℕ)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    contentDegreeFiltration (P := P) ν d = Submodule.span k
      {z | ∃ (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ)
        (i : {i : Fin n → I // content i = ν}),
        A.permutationDegree w i.val + Finsupp.weight (fun r => 2 * A.symmetrizer (i.val r)) a ≤ d ∧
          contentNormalForm ν (ω w) a i = z} := by
  apply le_antisymm
  · intro x hx
    have hx' := (IsIdempotentElem.mem_grading_iff _ _ _ _).mp hx
    rw [degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω hω hprod d] at hx'
    have h := Submodule.apply_mem_span_image_of_mem_span
      (isIdempotentElem_contentIdempotent ν).compressLinearMap hx'
    rw [IsIdempotentElem.compressLinearMap_apply, IsIdempotentElem.compress_val] at h
    refine (Submodule.span_le.mpr ?_) h
    rintro _ ⟨z, ⟨w, a, i, hd, rfl⟩, rfl⟩
    by_cases hi : content i = ν
    · apply Submodule.subset_span
      refine ⟨w, a, ⟨i, hi⟩, hd, ?_⟩
      rw [IsIdempotentElem.compressLinearMap_apply]
      apply Subtype.ext
      rw [val_contentNormalForm, val_compress_psi_prod_mul_orderedProdEval_mul_e,
        ite_eq_left hi]
    · have hz : (isIdempotentElem_contentIdempotent (P := P) ν).compress
          (((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) = 0 := by
        apply Subtype.ext
        rw [val_compress_psi_prod_mul_orderedProdEval_mul_e, ite_eq_right hi,
          IsIdempotentElem.Corner.val_zero]
      rw [IsIdempotentElem.compressLinearMap_apply, hz]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, a, i, hd, rfl⟩
    apply contentDegreeFiltration_mono ν hd
    have h := contentNormalForm_mem_contentDegreeFiltration (P := P) ν (ω w) a i
    rwa [A.wordDegree_eq_permutationDegree _ (hω w), hprod] at h

/-- For homogeneous parameters, a content-block element has filtration degree at most `d`
exactly when its homogeneous components above `d` vanish. -/
theorem mem_contentDegreeFiltration_iff_decompose [Fact P.IsHomogeneous]
    (ν : I →₀ ℕ) (d : ℤ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    x ∈ contentDegreeFiltration ν d ↔ ∀ c, d < c →
      (DirectSum.decompose (contentGradedPiece P ν) x c :
        (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) = 0 := by
  rw [IsIdempotentElem.mem_grading_iff, mem_degreeFiltration_iff_decompose]
  constructor
  · intro h c hc
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_zero, val_decompose_contentGradedPiece]
    exact h c hc
  · intro h c hc
    have hz := congrArg Subtype.val (h c hc)
    rwa [IsIdempotentElem.Corner.val_zero, val_decompose_contentGradedPiece] at hz

/-- For homogeneous parameters, the degree filtration of a content block is separated. -/
@[simp]
theorem iInf_contentDegreeFiltration [Fact P.IsHomogeneous] (ν : I →₀ ℕ) :
    ⨅ d, contentDegreeFiltration (P := P) (n := n) ν d = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have h : x.val ∈ ⨅ d, degreeFiltration P n d := by
    simp only [Submodule.mem_iInf] at hx ⊢
    exact fun d => (IsIdempotentElem.mem_grading_iff _ _ _ _).mp (hx d)
  rw [iInf_degreeFiltration, Submodule.mem_bot] at h
  rw [Submodule.mem_bot]
  apply Subtype.ext
  rw [IsIdempotentElem.Corner.val_zero]
  exact h

end TauCeti.KLR.QuiverHeckeAlgebra
