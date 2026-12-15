/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Spanning

/-!
# Crossing straightening in fixed-content quiver Hecke algebras

The crossing filtration on `R(ν)` is the restriction of the crossing filtration on `Rₙ`.
For any choice of reduced words, its piece of degree `m` is spanned by the normal forms
`ψ_w y^a e(i)` with `content i = ν` and `ℓ(w) ≤ m`. Thus straightening respects both the
content decomposition and the number of crossings. In particular, these normal forms span
`R(ν)` over every commutative coefficient ring, for all parameters.

The results are stated for the corner of the finite-colour algebra at any content and any
strand count, including contents of the wrong height, whose corner is zero. They also apply
to `ContentQuiverHeckeAlgebra P ν` for arbitrary colour sets by using the parameters restricted
to the finite support of `ν`, as in its definition. Linear independence of these spanning
families is a separate assertion.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The content idempotent has crossing degree zero. -/
theorem contentIdempotent_mem_crossingFiltration (ν : I →₀ ℕ) :
    contentIdempotent (P := P) (n := n) ν ∈ crossingFiltration P n 0 := by
  rw [contentIdempotent_def]
  exact Submodule.sum_mem _ fun i _ => e_mem_crossingFiltration i

/-- The crossing filtration on the fixed-content algebra `R(ν)`, induced from `Rₙ`. -/
def contentCrossingFiltration (ν : I →₀ ℕ) (m : ℕ) :
    Submodule k (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  (crossingFiltration P n m).comap
    (isIdempotentElem_contentIdempotent ν).cornerValLinearMap

/-- Membership in the fixed-content crossing filtration is measured in the ambient algebra. -/
@[simp]
theorem mem_contentCrossingFiltration {ν : I →₀ ℕ} {m : ℕ}
    {x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner} :
    x ∈ contentCrossingFiltration ν m ↔ x.val ∈ crossingFiltration P n m := by
  rw [contentCrossingFiltration, Submodule.mem_comap,
    IsIdempotentElem.cornerValLinearMap_apply]

/-- The pieces of the fixed-content crossing filtration increase. -/
theorem contentCrossingFiltration_mono (ν : I →₀ ℕ) :
    Monotone (contentCrossingFiltration (P := P) (n := n) ν) :=
  fun _ _ h _ hx => mem_contentCrossingFiltration.mpr
    (crossingFiltration_mono h (mem_contentCrossingFiltration.mp hx))

/-- The fixed-content crossing filtration is multiplicative and contains the unit in degree zero. -/
instance (ν : I →₀ ℕ) :
    SetLike.GradedMonoid (contentCrossingFiltration (P := P) (n := n) ν) where
  one_mem := by
    rw [mem_contentCrossingFiltration, IsIdempotentElem.Corner.val_one]
    exact contentIdempotent_mem_crossingFiltration ν
  mul_mem _ _ _ _ ha hb := by
    rw [mem_contentCrossingFiltration, IsIdempotentElem.Corner.val_mul]
    exact mul_mem_crossingFiltration (mem_contentCrossingFiltration.mp ha)
      (mem_contentCrossingFiltration.mp hb)

/-- The fixed-content crossing filtration is a ring filtration. -/
instance (ν : I →₀ ℕ) : IsRingFiltration
    (contentCrossingFiltration (P := P) (n := n) ν)
    (fun m => ⨆ j < m, contentCrossingFiltration (P := P) (n := n) ν j) where
  mono := contentCrossingFiltration_mono ν
  is_le h := le_iSup₂_of_le _ h le_rfl
  is_sup _ _ h := iSup₂_le h

/-- Compression to a content summand does not increase the number of crossings. -/
theorem compress_mem_contentCrossingFiltration (ν : I →₀ ℕ) {m : ℕ}
    {x : QuiverHeckeAlgebra P n} (hx : x ∈ crossingFiltration P n m) :
    (isIdempotentElem_contentIdempotent ν).compress x ∈ contentCrossingFiltration ν m := by
  rw [mem_contentCrossingFiltration, IsIdempotentElem.val_compress]
  simpa using mul_mem_crossingFiltration
    (mul_mem_crossingFiltration (contentIdempotent_mem_crossingFiltration ν) hx)
    (contentIdempotent_mem_crossingFiltration ν)

/-- The fixed-content filtration is exactly the image of the ambient filtration under
compression, so compression is surjective in every filtration degree. -/
theorem map_crossingFiltration_compressLinearMap (ν : I →₀ ℕ) (m : ℕ) :
    (crossingFiltration P n m).map
      (isIdempotentElem_contentIdempotent ν).compressLinearMap =
      contentCrossingFiltration (P := P) ν m := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [IsIdempotentElem.compressLinearMap_apply]
    exact compress_mem_contentCrossingFiltration ν hx
  · intro x hx
    refine ⟨x.val, mem_contentCrossingFiltration.mp hx, ?_⟩
    rw [IsIdempotentElem.compressLinearMap_apply, IsIdempotentElem.compress_val]

/-- Every element of a fixed-content algebra has finite crossing filtration degree. -/
theorem iSup_contentCrossingFiltration (ν : I →₀ ℕ) :
    ⨆ m, contentCrossingFiltration (P := P) (n := n) ν m = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have hx : x.val ∈ ⨆ m, crossingFiltration P n m := by rw [iSup_crossingFiltration]; trivial
  obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed
    _ (crossingFiltration_mono.directed_le)).mp hx
  exact Submodule.mem_iSup_of_mem m (mem_contentCrossingFiltration.mpr hm)

/-- Compression of a normal-form word retains precisely the sequences of the chosen content. -/
theorem val_compress_psi_prod_mul_orderedProdEval_mul_e (ν : I →₀ ℕ)
    (τ : List (Fin (n - 1))) (p : MvPolynomial (Fin n) k) (i : Fin n → I) :
    ((isIdempotentElem_contentIdempotent ν).compress
      ((τ.map (psi (P := P))).prod * orderedProdEval y p * e i)).val =
      if content i = ν then (τ.map psi).prod * orderedProdEval y p * e i else 0 := by
  rw [(isIdempotentElem_contentIdempotent ν).val_compress_of_commute
    ((isMulCentral_contentIdempotent ν).comm _),
    (isMulCentral_contentIdempotent ν).comm]
  simp only [mul_assoc, e_mul_contentIdempotent]
  split_ifs <;> simp

/-- A normal form in `R(ν)`: a crossing word, followed by a dot monomial and an idempotent
of content `ν`. No reducedness is needed to define it. -/
def contentNormalForm (ν : I →₀ ℕ) (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : {i : Fin n → I // content i = ν}) :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  (isIdempotentElem_contentIdempotent ν).compress
    ((τ.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i.val)

/-- The ambient value of a fixed-content normal form is its usual crossing-dot-idempotent word. -/
@[simp]
theorem val_contentNormalForm (ν : I →₀ ℕ) (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : {i : Fin n → I // content i = ν}) :
    (contentNormalForm (P := P) ν τ a i).val =
      (τ.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i.val := by
  rw [contentNormalForm, val_compress_psi_prod_mul_orderedProdEval_mul_e, ite_eq_left i.property]

/-- A fixed-content normal form has at most as many crossings as its crossing word. -/
theorem contentNormalForm_mem_contentCrossingFiltration (ν : I →₀ ℕ)
    (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : {i : Fin n → I // content i = ν}) :
    contentNormalForm (P := P) ν τ a i ∈ contentCrossingFiltration ν τ.length := by
  rw [mem_contentCrossingFiltration, val_contentNormalForm]
  exact psi_prod_mul_orderedProdEval_mul_e_mem_crossingFiltration τ _ i.val

/-- **Fixed-content straightening.** For any choice of reduced words, the piece with at most
`m` crossings is spanned by the normal forms with content `ν` and permutation length at most `m`. -/
theorem contentCrossingFiltration_eq_span (ν : I →₀ ℕ)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (m : ℕ) :
    contentCrossingFiltration (P := P) ν m = Submodule.span k
      {z | ∃ w : Equiv.Perm (Fin n), (permCoxeterSystem n).length w ≤ m ∧
        ∃ (a : Fin n →₀ ℕ) (i : {i : Fin n → I // content i = ν}),
          contentNormalForm ν (ω w) a i = z} := by
  apply le_antisymm
  · intro x hx
    have hx' := mem_contentCrossingFiltration.mp hx
    rw [crossingFiltration_eq_span ω hω hprod m] at hx'
    have h := Submodule.apply_mem_span_image_of_mem_span
      (isIdempotentElem_contentIdempotent ν).compressLinearMap hx'
    rw [IsIdempotentElem.compressLinearMap_apply, IsIdempotentElem.compress_val] at h
    refine (Submodule.span_le.mpr ?_) h
    rintro _ ⟨z, ⟨w, hw, a, i, rfl⟩, rfl⟩
    by_cases hi : content i = ν
    · apply Submodule.subset_span
      refine ⟨w, hw, a, ⟨i, hi⟩, ?_⟩
      rw [IsIdempotentElem.compressLinearMap_apply, contentNormalForm]
    · have hz : (isIdempotentElem_contentIdempotent (P := P) ν).compress
          (((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) = 0 := by
        apply Subtype.ext
        rw [val_compress_psi_prod_mul_orderedProdEval_mul_e, ite_eq_right hi,
          IsIdempotentElem.Corner.val_zero]
      rw [IsIdempotentElem.compressLinearMap_apply, hz]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, a, i, rfl⟩
    apply contentCrossingFiltration_mono ν _
      (contentNormalForm_mem_contentCrossingFiltration ν (ω w) a i)
    rwa [← (hω w).eq, hprod w]

/-- For any choice of reduced words, the normal forms of content `ν` span `R(ν)`. -/
theorem span_range_contentNormalForm_eq_top (ν : I →₀ ℕ)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) :
    Submodule.span k (Set.range fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) ×
      {i : Fin n → I // content i = ν} =>
        contentNormalForm (P := P) ν (ω x.1) x.2.1 x.2.2) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← iSup_contentCrossingFiltration ν]
  apply iSup_le
  intro m
  rw [contentCrossingFiltration_eq_span ν ω hω hprod m]
  exact Submodule.span_mono fun _ ⟨w, _, a, i, h⟩ => ⟨(w, a, i), h⟩

end TauCeti.KLR.QuiverHeckeAlgebra
