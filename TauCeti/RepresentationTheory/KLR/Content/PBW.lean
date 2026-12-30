/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Basis
public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.PBW
public import TauCeti.RepresentationTheory.KLR.PolynomialNilCoxeter.Support
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Map

/-!
# The crossing-associated graded of fixed-content quiver Hecke algebras

The polynomial–nilCoxeter algebra on sequences of content `ν` identifies with the
associated graded of the crossing filtration on the content corner. Compression
of strand-algebra symbols corresponds to restriction of polynomial–nilCoxeter
coefficients to that content. The comparison uses the basis of crossing-dot words
and works over any commutative ring and for all crossing parameters. Restricting the
colour type to the support of `ν` gives the result for arbitrary colour sets.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

open Sym (content content_comp_perm)

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial TauCeti.laurentCoeffSubalgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (m : ℕ) (ν : I →₀ ℕ)

section Compression

local notation "eμ" => isIdempotentElem_contentIdempotent (P := P) (n := m) ν
local notation "compμ" => IsIdempotentElem.compressAlgHom eμ k (isMulCentral_contentIdempotent ν)

/-- The integer crossing filtration on the content corner is induced from the strand algebra. -/
abbrev contentCrossingFiltrationInt (d : ℤ) : Submodule k (eμ).Corner :=
  (eμ).grading (crossingFiltrationInt P m) d

/-- In natural degrees the induced integer filtration is the content crossing filtration. -/
@[simp]
theorem contentCrossingFiltrationInt_natCast (d : ℕ) :
    contentCrossingFiltrationInt P m ν (d : ℤ) = contentCrossingFiltration ν d := by
  ext x
  rw [IsIdempotentElem.mem_grading_iff, mem_contentCrossingFiltration,
    crossingFiltrationInt_natCast]

/-- The content crossing filtration vanishes in negative degrees. -/
theorem contentCrossingFiltrationInt_of_neg {d : ℤ} (hd : d < 0) :
    contentCrossingFiltrationInt P m ν d = ⊥ := by
  ext x
  rw [IsIdempotentElem.mem_grading_iff, crossingFiltrationInt_of_neg hd,
    Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun h => Subtype.ext (h.trans IsIdempotentElem.Corner.val_zero.symm),
    fun h => h ▸ IsIdempotentElem.Corner.val_zero⟩

private theorem contentIdempotent_mem_crossingFiltrationInt :
    contentIdempotent (P := P) (n := m) ν ∈ crossingFiltrationInt P m 0 :=
  (crossingFiltrationInt_natCast (P := P) (n := m) 0).symm ▸
    contentIdempotent_mem_crossingFiltration ν

instance : SetLike.GradedMonoid (contentCrossingFiltrationInt P m ν) :=
  (eμ).gradedMonoid _ (contentIdempotent_mem_crossingFiltrationInt P m ν)

/-- The unit of the content corner belongs to filtration degree one. -/
theorem one_mem_contentCrossingFiltrationInt_one :
    (1 : (eμ).Corner) ∈ contentCrossingFiltrationInt P m ν 1 := by
  rw [IsIdempotentElem.mem_grading_iff, IsIdempotentElem.Corner.val_one]
  exact mem_crossingFiltrationInt_of_mem (m := 0) (by decide)
    (contentIdempotent_mem_crossingFiltration ν)

/-- The associated graded algebra for crossing number on the fixed-content corner. -/
abbrev ContentCrossingAssociatedGraded :=
  AssociatedGraded (contentCrossingFiltrationInt P m ν)
    (one_mem_contentCrossingFiltrationInt_one P m ν)

private theorem compress_mem_crossingFiltrationInt (d : ℤ) (x : QuiverHeckeAlgebra P m)
    (hx : x ∈ crossingFiltrationInt P m d) :
    compμ x ∈ contentCrossingFiltrationInt P m ν d := by
  rw [IsIdempotentElem.compressAlgHom_apply]
  exact (eμ).compress_mem_grading _ (contentIdempotent_mem_crossingFiltrationInt P m ν) hx

/-- The map on crossing-associated gradeds induced by compression to one content. -/
def compressCrossingAssociatedGraded :
    CrossingAssociatedGraded P m →ₐ[k] ContentCrossingAssociatedGraded P m ν :=
  (compμ).mapAssociatedGraded (compress_mem_crossingFiltrationInt P m ν)
    one_mem_crossingFiltrationInt_one (one_mem_contentCrossingFiltrationInt_one P m ν)

/-- Compression sends the symbol of a filtered element to the symbol of its compression. -/
theorem compressCrossingAssociatedGraded_totalSymbol {d : ℤ}
    {x : QuiverHeckeAlgebra P m} (hx : x ∈ crossingFiltrationInt P m d) :
    compressCrossingAssociatedGraded P m ν
      (totalSymbol _ one_mem_crossingFiltrationInt_one d x) =
    totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P m ν) d (compμ x) := by
  rw [totalSymbol_of_mem _ hx,
    totalSymbol_of_mem _ (compress_mem_crossingFiltrationInt P m ν d x hx),
    compressCrossingAssociatedGraded, AlgHom.mapAssociatedGraded_symbol]

/-- Compression onto the content corner is surjective on crossing-associated gradeds. -/
theorem compressCrossingAssociatedGraded_surjective :
    Function.Surjective (compressCrossingAssociatedGraded P m ν) := by
  unfold compressCrossingAssociatedGraded
  apply AlgHom.mapAssociatedGraded_surjective
  intro d x hx
  apply Submodule.mem_sup_left
  refine ⟨x.val, ((eμ).mem_grading_iff _ d x).mp hx, ?_⟩
  rw [AlgHom.toLinearMap_apply, IsIdempotentElem.compressAlgHom_apply,
    IsIdempotentElem.compress_val]

end Compression

local notation "N" => ν.degree
local notation "W" => Equiv.Perm (Fin N)
local notation "S" => permCoxeterSystem N
local notation "eν" => isIdempotentElem_contentIdempotent (P := P) (n := N) ν
local notation "compress" =>
  IsIdempotentElem.compressAlgHom eν k (isMulCentral_contentIdempotent ν)

private abbrev cornerBasis :=
  contentBasisOfReducedWords P N ν (S).reducedWord
    (S).isReduced_reducedWord (S).wordProd_reducedWord

private theorem span_cornerBasis_eq (d : ℤ) :
    Submodule.span k (cornerBasis P ν '' {x | ((S).length x.1 : ℤ) ≤ d}) =
      contentCrossingFiltrationInt P N ν d := by
  rcases lt_or_ge d 0 with hd | hd
  · refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨x, hx, -⟩
      simp only [Set.mem_ofPred_eq] at hx
      omega
    · rw [contentCrossingFiltrationInt_of_neg P N ν hd]
      exact bot_le
  lift d to ℕ using hd
  rw [contentCrossingFiltrationInt_natCast, contentCrossingFiltration_eq_span ν (S).reducedWord
    (S).isReduced_reducedWord (S).wordProd_reducedWord d]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Nat.cast_le,
    contentBasisOfReducedWords_apply]
  aesop

private abbrev modelBasis :=
  polynomialNilCoxeterBasis k (Seq ν) N (MulAction.toPermHom _ _)

private def cornerIndexEquiv :
    (W × (Fin N →₀ ℕ) × {i : Fin N → I // content i = ν}) ≃
      (Σ _ : Seq ν, Fin N →₀ ℕ) × W :=
  (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) Seq.equivSubtypeContent.symm)).trans
    (polynomialNilCoxeterBasisIndexEquiv N (MulAction.toPermHom _ _))

private def compareLinear :
    contentPolynomialNilCoxeterAlgebra ν k →ₗ[k] ContentCrossingAssociatedGraded P N ν :=
  ((modelBasis (k := k) ν).reindex (cornerIndexEquiv ν).symm).constr k fun x =>
    totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P N ν) ((S).length x.1)
      (cornerBasis P ν x)

private theorem compareLinear_basis (w : W) (a : Fin N →₀ ℕ) (i : Seq ν) :
    compareLinear P ν (modelBasis ν ⟨⟨w • i, Finsupp.domCongr w a⟩, w⟩) =
      totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P N ν) ((S).length w)
        (cornerBasis P ν (w, a, Seq.equivSubtypeContent i)) := by
  simpa only [compareLinear, Module.Basis.reindex_apply, Equiv.symm_symm, cornerIndexEquiv,
    polynomialNilCoxeterBasisIndexEquiv_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_apply, Equiv.symm_apply_apply,
    MulAction.toPermHom_apply, MulAction.toPerm_apply] using
    (((modelBasis (k := k) ν).reindex (cornerIndexEquiv ν).symm).constr_basis k
      (fun x => totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P N ν)
        ((S).length x.1) (cornerBasis P ν x)) (w, a, Seq.equivSubtypeContent i))

private theorem compareLinear_injective : Function.Injective (compareLinear P ν) :=
  Module.Basis.injective_constr_of_linearIndependent
    ((modelBasis (k := k) ν).reindex (cornerIndexEquiv ν).symm)
    (linearIndependent_totalSymbol _ (cornerBasis P ν).linearIndependent
      (fun x => ((S).length x.1 : ℤ)) (span_cornerBasis_eq P ν))

private theorem compareLinear_comp_restrict :
    (compareLinear P ν).comp ((restrictPolynomialNilCoxeter ν k).comp
      (crossingAssociatedGradedEquiv P N).symm.toAlgHom).toLinearMap =
      (compressCrossingAssociatedGraded P N ν).toLinearMap := by
  apply (crossingAssociatedGradedBasis P N).ext
  rintro ⟨w, a, i⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]
  rw [crossingAssociatedGradedEquiv_symm_crossingAssociatedGradedBasis,
    crossingAssociatedGradedBasis_apply, basisOfReducedWords_apply, polynomialNilCoxeterBasis_apply]
  have hw := (S).length_reducedWord w
  rw [compressCrossingAssociatedGraded_totalSymbol P N ν (mem_crossingFiltrationInt_of_mem
    (by rw [hw]) (psi_prod_mul_orderedProdEval_mul_e_mem_crossingFiltration _ _ _))]
  by_cases hi : content i = ν
  · let j : Seq ν := Seq.equivSubtypeContent.symm ⟨i, hi⟩
    have hj : ((w • j : Seq ν) : Fin N → I) = sequenceLabelAction N I w i := by
      funext r
      simp [Seq.smul_apply, sequenceLabelAction_apply, j]
    rw [← hj, restrictPolynomialNilCoxeter_polynomialNilCoxeterTerm,
      ← polynomialNilCoxeterBasis_apply, compareLinear_basis,
      contentBasisOfReducedWords_apply]
    simp only [j, Equiv.apply_symm_apply, IsIdempotentElem.compressAlgHom_apply]
    congr 1
    apply Subtype.ext
    exact (val_contentNormalForm ν ((S).reducedWord w) a ⟨i, hi⟩).trans
      ((val_compress_psi_prod_mul_orderedProdEval_mul_e (P := P) ν
        ((S).reducedWord w) (monomial a (1 : k)) i).trans (ite_eq_left hi)).symm
  · have hj : (List.ofFn (sequenceLabelAction N I w i) : Multiset I) ≠ ν.toMultiset := by
      intro h
      apply hi
      rw [← content_comp_perm i w⁻¹]
      have hseq : ((Seq.mk (sequenceLabelAction N I w i) h : Seq ν) : Fin N → I) =
          i ∘ ⇑(w⁻¹ : W) := by
        funext r
        rw [Seq.mk_apply, sequenceLabelAction_apply]
      simpa only [hseq] using Seq.content_coe (Seq.mk (sequenceLabelAction N I w i) h)
    rw [restrictPolynomialNilCoxeter_polynomialNilCoxeterTerm_of_content_ne _ _ _ _ _ hj, map_zero]
    have hz : compress (((((S).reducedWord w).map (psi (P := P))).prod *
        orderedProdEval y (monomial a (1 : k))) * e i) = 0 := by
      apply Subtype.ext
      rw [IsIdempotentElem.compressAlgHom_apply, IsIdempotentElem.Corner.val_zero]
      exact (val_compress_psi_prod_mul_orderedProdEval_mul_e (P := P) ν
        ((S).reducedWord w) (monomial a (1 : k)) i).trans (ite_eq_right hi)
    rw [hz, totalSymbol_zero]

private theorem compareLinear_restrictPolynomialNilCoxeter (x : polynomialNilCoxeterAlgebra k I N) :
    compareLinear P ν (restrictPolynomialNilCoxeter ν k x) =
      compressCrossingAssociatedGraded P N ν (toCrossingAssociatedGraded P N x) := by
  have h := LinearMap.congr_fun (compareLinear_comp_restrict P ν)
    (crossingAssociatedGradedEquiv P N x)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom] at h
  rw [AlgEquiv.symm_apply_apply, crossingAssociatedGradedEquiv_apply] at h
  exact h

private def compareAlgHom :
    contentPolynomialNilCoxeterAlgebra ν k →ₐ[k] ContentCrossingAssociatedGraded P N ν :=
  AlgHom.ofLinearMap (compareLinear P ν)
    (by simpa only [map_one] using compareLinear_restrictPolynomialNilCoxeter P ν 1)
    (fun x y => by
      obtain ⟨u, rfl⟩ := restrictPolynomialNilCoxeter_surjective ν k x
      obtain ⟨v, rfl⟩ := restrictPolynomialNilCoxeter_surjective ν k y
      rw [← map_mul, compareLinear_restrictPolynomialNilCoxeter, map_mul, map_mul,
        compareLinear_restrictPolynomialNilCoxeter, compareLinear_restrictPolynomialNilCoxeter])

/-- The fixed-content crossing-associated graded is the skew nilCoxeter algebra of the
polynomial families indexed by sequences of that content. -/
def contentCrossingAssociatedGradedEquiv :
    contentPolynomialNilCoxeterAlgebra ν k ≃ₐ[k] ContentCrossingAssociatedGraded P N ν :=
  AlgEquiv.ofBijective (compareAlgHom P ν)
    ⟨compareLinear_injective P ν, fun z => by
      obtain ⟨t, rfl⟩ := compressCrossingAssociatedGraded_surjective P N ν z
      exact ⟨restrictPolynomialNilCoxeter ν k ((crossingAssociatedGradedEquiv P N).symm t), by
        rw [compareAlgHom, AlgHom.ofLinearMap_apply, compareLinear_restrictPolynomialNilCoxeter,
          toCrossingAssociatedGraded_crossingAssociatedGradedEquiv_symm]⟩⟩

/-- Restricting polynomial–nilCoxeter coefficients to one content corresponds to compressing
the associated graded of the strand algebra to that content. -/
theorem contentCrossingAssociatedGradedEquiv_restrictPolynomialNilCoxeter
    (x : polynomialNilCoxeterAlgebra k I N) :
    contentCrossingAssociatedGradedEquiv P ν (restrictPolynomialNilCoxeter ν k x) =
      compressCrossingAssociatedGraded P N ν (crossingAssociatedGradedEquiv P N x) :=
  (compareLinear_restrictPolynomialNilCoxeter P ν x).trans
    (by rw [crossingAssociatedGradedEquiv_apply])

/-- A polynomial on a sequence followed by the nilCoxeter element of a permutation
corresponds to the symbol of that polynomial and idempotent followed by a reduced
crossing word for the permutation. -/
theorem contentCrossingAssociatedGradedEquiv_polynomialNilCoxeterTerm (i : Seq ν)
    {τ : List (Fin (N - 1))} (hτ : (S).IsReduced τ) (p : MvPolynomial (Fin N) k) :
    contentCrossingAssociatedGradedEquiv P ν
        (polynomialNilCoxeterTerm k (Seq ν) N (MulAction.toPermHom _ _) i ((S).wordProd τ) p) =
      totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P N ν) τ.length
        (compress (orderedProdEval y p * e i * (τ.map psi).prod)) := by
  rw [← restrictPolynomialNilCoxeter_polynomialNilCoxeterTerm (ν := ν) k i,
    contentCrossingAssociatedGradedEquiv_restrictPolynomialNilCoxeter,
    crossingAssociatedGradedEquiv_apply,
    toCrossingAssociatedGraded_polynomialNilCoxeterTerm _ hτ]
  have h₀ := mul_mem_crossingFiltration (orderedProdEval_y_mem_crossingFiltration (P := P) p)
    (e_mem_crossingFiltration (P := P) (i : Fin N → I))
  have hτ' := mul_mem_crossingFiltration h₀ (psi_prod_mem_crossingFiltration (P := P) τ)
  exact compressCrossingAssociatedGraded_totalSymbol P N ν
    (mem_crossingFiltrationInt_of_mem (m := τ.length) le_rfl
      (by simpa only [Nat.zero_add] using hτ'))

/-- Moving a dot monomial and its sequence idempotent through a reduced crossing word
gives the corresponding basis symbol in the content corner. -/
theorem contentCrossingAssociatedGradedEquiv_polynomialNilCoxeterBasis
    (w : W) (a : Fin N →₀ ℕ) (i : Seq ν) :
    contentCrossingAssociatedGradedEquiv P ν
      (polynomialNilCoxeterBasis k (Seq ν) N (MulAction.toPermHom _ _)
        ⟨⟨w • i, Finsupp.domCongr w a⟩, w⟩) =
      totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P N ν) ((S).length w)
        (contentNormalForm ν ((S).reducedWord w) a (Seq.equivSubtypeContent i)) := by
  exact (compareLinear_basis P ν w a i).trans (by rw [contentBasisOfReducedWords_apply])

private theorem cast_contentCrossingAssociatedGradedEquiv_polynomialNilCoxeterTerm
    (m : ℕ) (h : ν.degree = m) (i : Seq ν)
    {τ : List (Fin (m - 1))} (hτ : (permCoxeterSystem m).IsReduced τ)
    (q : MvPolynomial (Fin m) k) :
    AlgEquiv.cast (R := k) (A := fun n => ContentCrossingAssociatedGraded P n ν) h
      (contentCrossingAssociatedGradedEquiv P ν
        (polynomialNilCoxeterTerm k (Seq ν) ν.degree (MulAction.toPermHom _ _) i
          ((finCongr h.symm).permCongr ((permCoxeterSystem m).wordProd τ))
          (rename (finCongr h.symm) q))) =
      totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P m ν) τ.length
        (IsIdempotentElem.compressAlgHom
          (isIdempotentElem_contentIdempotent (P := P) (n := m) ν) k
          (isMulCentral_contentIdempotent ν)
          (orderedProdEval (y (P := P)) q * e (fun r => i (finCongr h.symm r)) *
            (τ.map psi).prod)) := by
  subst m
  simpa only [finCongr_refl, Equiv.permCongr_def, Equiv.refl_symm,
    Equiv.refl_trans, Equiv.trans_refl, Equiv.coe_refl, rename_id, AlgHom.id_apply,
    AlgEquiv.cast_apply, cast_eq, id_eq] using
    contentCrossingAssociatedGradedEquiv_polynomialNilCoxeterTerm P ν i hτ q

end TauCeti.KLR.QuiverHeckeAlgebra

namespace TauCeti.KLR.ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra _root_.MvPolynomial TauCeti.laurentCoeffSubalgebra

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)

local notation "P₀" => Parameters.restrict P (Function.Embedding.subtype (· ∈ ν.support))
local notation "μ" => Finsupp.subtypeDomain (· ∈ ν.support) ν

/-- The crossing filtration on the fixed-content algebra for an arbitrary colour type,
using its presentation on the finite support of the content. -/
abbrev crossingFiltrationInt (d : ℤ) : Submodule k (ContentQuiverHeckeAlgebra P ν) :=
  contentCrossingFiltrationInt P₀ ν.degree μ d

/-- The associated graded of the crossing filtration on the fixed-content algebra
for an arbitrary colour type. -/
abbrev CrossingAssociatedGraded :=
  ContentCrossingAssociatedGraded P₀ ν.degree μ

/-- The fixed-content polynomial–nilCoxeter algebra gives the crossing-associated
graded for every colour type. -/
def crossingAssociatedGradedEquiv :
    contentPolynomialNilCoxeterAlgebra ν k ≃ₐ[k] CrossingAssociatedGraded P ν :=
  (contentPolynomialNilCoxeterRestrictEquiv ν (· ∈ ν.support) (fun _ hc => hc)).trans
    ((contentCrossingAssociatedGradedEquiv P₀ μ).trans
      (AlgEquiv.cast (R := k) (A := fun m => ContentCrossingAssociatedGraded P₀ m μ)
        (ν.degree_subtypeDomain_of_support_subset (· ∈ ν.support) (fun _ hc => hc))))

/-- The arbitrary-colour comparison agrees with the finite-colour comparison after
restriction to the content's support and identification of the two strand counts. -/
theorem crossingAssociatedGradedEquiv_apply (x : contentPolynomialNilCoxeterAlgebra ν k) :
    crossingAssociatedGradedEquiv P ν x =
      AlgEquiv.cast (R := k) (A := fun m => ContentCrossingAssociatedGraded P₀ m μ)
        (ν.degree_subtypeDomain_of_support_subset (· ∈ ν.support) (fun _ hc => hc))
      (contentCrossingAssociatedGradedEquiv P₀ μ
        (contentPolynomialNilCoxeterRestrictEquiv ν (· ∈ ν.support) (fun _ hc => hc) x)) :=
  (rfl)

/-- A polynomial term maps to its crossing symbol on the restricted colour sequence.
The symbol is expressed on the original strand set, so no dependent cast remains. -/
theorem crossingAssociatedGradedEquiv_polynomialNilCoxeterTerm (i : Seq ν)
    {τ : List (Fin (ν.degree - 1))} (hτ : (permCoxeterSystem ν.degree).IsReduced τ)
    (q : MvPolynomial (Fin ν.degree) k) :
    crossingAssociatedGradedEquiv P ν
        (polynomialNilCoxeterTerm k (Seq ν) ν.degree (MulAction.toPermHom _ _)
          i ((permCoxeterSystem ν.degree).wordProd τ) q) =
      totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P₀ ν.degree μ) τ.length
        (IsIdempotentElem.compressAlgHom
          (isIdempotentElem_contentIdempotent (P := P₀) (n := ν.degree) μ) k
          (isMulCentral_contentIdempotent μ)
          (orderedProdEval (y (P := P₀)) q *
            e (fun r => Seq.restrictEquiv (· ∈ ν.support) (fun _ hc => hc) i
              (finCongr (ν.degree_subtypeDomain_of_support_subset
                (· ∈ ν.support) (fun _ hc => hc)).symm r)) * (τ.map psi).prod)) := by
  rw [crossingAssociatedGradedEquiv_apply,
    contentPolynomialNilCoxeterRestrictEquiv_polynomialNilCoxeterTerm]
  exact cast_contentCrossingAssociatedGradedEquiv_polynomialNilCoxeterTerm P₀ μ
    ν.degree _ _ hτ q

/-- A monomial basis vector maps to the symbol of its polynomial, sequence idempotent,
and the chosen reduced crossing word, after restricting colours to the content support. -/
theorem crossingAssociatedGradedEquiv_polynomialNilCoxeterBasis
    (i : Seq ν) (a : Fin ν.degree →₀ ℕ) (w : Equiv.Perm (Fin ν.degree)) :
    crossingAssociatedGradedEquiv P ν
        (polynomialNilCoxeterBasis k (Seq ν) ν.degree (MulAction.toPermHom _ _) (⟨i, a⟩, w)) =
      totalSymbol _ (one_mem_contentCrossingFiltrationInt_one P₀ ν.degree μ)
        ((permCoxeterSystem ν.degree).length w)
        (IsIdempotentElem.compressAlgHom
          (isIdempotentElem_contentIdempotent (P := P₀) (n := ν.degree) μ) k
          (isMulCentral_contentIdempotent μ)
          (orderedProdEval (y (P := P₀)) (monomial a (1 : k)) *
            e (fun r => Seq.restrictEquiv (· ∈ ν.support) (fun _ hc => hc) i
              (finCongr (ν.degree_subtypeDomain_of_support_subset
                (· ∈ ν.support) (fun _ hc => hc)).symm r)) *
            (((permCoxeterSystem ν.degree).reducedWord w).map psi).prod)) := by
  rw [polynomialNilCoxeterBasis_apply]
  have h := crossingAssociatedGradedEquiv_polynomialNilCoxeterTerm P ν i
    ((permCoxeterSystem ν.degree).isReduced_reducedWord w) (monomial a (1 : k))
  simpa only [CoxeterSystem.wordProd_reducedWord, CoxeterSystem.length_reducedWord] using h

end TauCeti.KLR.ContentQuiverHeckeAlgebra
