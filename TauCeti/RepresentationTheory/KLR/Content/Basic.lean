/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Relabel.Basic
public import TauCeti.RepresentationTheory.KLR.Sequence
public import TauCeti.RingTheory.Idempotents.Combination
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight

import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Fixed-content summands of quiver Hecke algebras

The content of a colour sequence `i : Fin n → I` is the finitely supported function
`KLR.content i : I →₀ ℕ` counting how often each colour occurs; it is an element of `Q⁺` of
height `n`, and it is invariant under permuting the positions. The relations of the quiver
Hecke algebra `Rₙ` only ever move a sequence idempotent `e(i)` to `e(w i)` for a permutation `w`
of the strands, so for `ν : I →₀ ℕ` the sum

  `e(ν) = ∑_{content i = ν} e(i)`

(`QuiverHeckeAlgebra.contentIdempotent`) is a central idempotent. These idempotents are pairwise
orthogonal and sum to one over the contents of height `n`, so `Rₙ` is the product of the corner
algebras `R(ν) = e(ν) Rₙ e(ν)` (`QuiverHeckeAlgebra.contentAlgEquiv`); these corners are the
fixed-content quiver Hecke algebras `R(ν)`, on which induction, restriction and the cyclotomic
quotients `R^Λ(ν)` are built. A relabelling of colours `σ` sends `e(ν)` to `e(σν)`, so it
restricts to an isomorphism `R(ν) ≃ₐ R(σν)` (`QuiverHeckeAlgebra.contentRelabelEquiv`).

Everything holds over every commutative ring, for all parameters, and uses only the
presentation.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the algebras `R(ν)` and the decomposition of `Rₙ`.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
-/

public section

noncomputable section

open Finset

namespace TauCeti.KLR

section Content

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {n : ℕ}

/-- The content of a colour sequence: `content i c` is the number of positions of `i` with
colour `c`. -/
def content (i : Fin n → I) : I →₀ ℕ :=
  (Finset.univ.val.map i).toFinsupp

/-- The content of a sequence counts the positions carrying a given colour. -/
theorem content_apply (i : Fin n → I) (c : I) : content i c = #{r | i r = c} := by
  rw [content, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

namespace Seq

variable {ν : I →₀ ℕ}

/-- The underlying colour sequence has the prescribed content. -/
@[simp]
theorem content_coe (i : Seq ν) : content (i : Fin ν.degree → I) = ν := by
  ext c
  rw [content_apply, i.card_filter_apply_eq]

/-- Construct a fixed-content sequence from its content equation. -/
def ofContent (i : Fin ν.degree → I) (h : content i = ν) : Seq ν :=
  ofCounts i fun c => by rw [← content_apply, h]

/-- Constructing a sequence from its content preserves its underlying function. -/
@[simp]
theorem coe_ofContent (i : Fin ν.degree → I) (h : content i = ν) :
    (ofContent i h : Fin ν.degree → I) = i :=
  funext fun r => ofCounts_apply _ _ r

/-- Fixed-content sequences are exactly the colour sequences of length `ν.degree` whose
content is `ν`. -/
def equivSubtypeContent : Seq ν ≃ {i : Fin ν.degree → I // content i = ν} where
  toFun i := ⟨i, i.content_coe⟩
  invFun i := ofContent i.val i.property
  left_inv i := ext fun r => by rw [coe_ofContent]
  right_inv i := Subtype.ext (coe_ofContent i.val i.property)

/-- The equivalence with the content subtype keeps the underlying colour sequence. -/
@[simp]
theorem coe_equivSubtypeContent_apply (i : Seq ν) :
    (equivSubtypeContent i : Fin ν.degree → I) = i := (rfl)

/-- The inverse equivalence with the content subtype keeps the underlying colour sequence. -/
@[simp]
theorem coe_equivSubtypeContent_symm_apply (i : {i : Fin ν.degree → I // content i = ν}) :
    (equivSubtypeContent.symm i : Fin ν.degree → I) = i.val :=
  coe_ofContent i.val i.property

end Seq

/-- The constant sequence has content `nα_c`. -/
@[simp]
theorem content_const (c : I) : content (fun _ : Fin n => c) = Finsupp.single c n := by
  ext d
  by_cases h : c = d
  · subst d
    simp [content_apply]
  · simp [content_apply, h, Ne.symm h]

/-- The colours occurring in a sequence form the support of its content. -/
@[simp]
theorem support_content (i : Fin n → I) : (content i).support = Finset.univ.image i := by
  ext c
  rw [Finsupp.mem_support_iff, content_apply, ← Nat.pos_iff_ne_zero, Finset.card_pos,
    Finset.filter_nonempty_iff]
  simp

/-- Summing a function of strand colours counts each colour with its content multiplicity. -/
theorem sum_comp_eq_weight_of_content_eq {M : Type*} [AddCommMonoid M]
    {β : I →₀ ℕ} {i : Fin n → I} (hi : content i = β) (f : I → M) :
    ∑ r, f (i r) = Finsupp.weight f β := by
  rw [← hi, content, Finsupp.weight_toFinsupp, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  rfl

/-- A sequence whose content is a multiple of `α_c` has all its entries equal to `c`. -/
theorem apply_eq_of_content_eq_single {i : Fin n → I} {c : I} {m : ℕ}
    (h : content i = Finsupp.single c m) (r : Fin n) : i r = c := by
  have hr : i r ∈ (content i).support := by simp
  rw [h] at hr
  exact Finset.mem_singleton.1 (Finsupp.support_single_subset hr)

/-- A sequence has content `nα_c` exactly when all its entries are `c`, including when
there are no strands. -/
@[simp]
theorem content_eq_single_iff (i : Fin n → I) (c : I) :
    content i = Finsupp.single c n ↔ i = fun _ => c := by
  refine ⟨fun h ↦ funext (apply_eq_of_content_eq_single h), ?_⟩
  rintro rfl
  exact content_const c

/-- Every sequence of content `mα_c + pα_c` starts with one of content `mα_c`. -/
theorem content_castAdd_eq_single (c : I) (m p : ℕ)
    (j : Fin ((Finsupp.single c m).degree + (Finsupp.single c p).degree) → I)
    (hj : content j = Finsupp.single c m + Finsupp.single c p) :
    content (fun r : Fin (Finsupp.single c m).degree ↦ j (Fin.castAdd _ r)) =
      Finsupp.single c m := by
  rw [← Finsupp.single_add] at hj
  simp only [apply_eq_of_content_eq_single hj, content_const, Finsupp.degree_single]

/-- The content of a sequence of length `n` has height `n`. -/
@[simp]
theorem degree_content (i : Fin n → I) : (content i).degree = n := by
  rw [Finsupp.degree_apply, support_content]
  simp_rw [content_apply]
  rw [← Finset.card_eq_sum_card_image, Finset.card_univ, Fintype.card_fin]

/-- A content is represented by a sequence of length `n` exactly when it has height `n`. -/
@[simp]
theorem exists_content_iff {ν : I →₀ ℕ} :
    (∃ i : Fin n → I, content i = ν) ↔ ν.degree = n := by
  constructor
  · rintro ⟨i, rfl⟩
    exact degree_content i
  · intro hν
    let l := ν.toMultiset.toList
    have hl : l.length = n := by
      simpa [l, Finsupp.card_toMultiset, Finsupp.sum, Finsupp.degree_apply] using hν
    rw [← hl]
    refine ⟨l.get, ?_⟩
    rw [content, Fin.univ_val_map, List.ofFn_get]
    simpa only [l, Multiset.coe_toList] using Finsupp.toMultiset_toFinsupp ν

/-- Concatenating colour sequences adds their contents. -/
@[simp]
theorem content_append {I : Type*} [DecidableEq I] {n m : ℕ}
    (i : Fin n → I) (j : Fin m → I) : content (Fin.append i j) = content i + content j := by
  ext c
  simp only [content_apply, add_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_add]
  simp

/-- The content of a block of `p + q` consecutive positions is the sum of the contents of its
first `p` and last `q` positions. -/
theorem content_block_add {N : ℕ} (l : Fin N → I) (a p q : ℕ) (h : a + (p + q) ≤ N) :
    content (fun r : Fin (p + q) ↦ l ⟨a + r, by omega⟩) =
      content (fun r : Fin p ↦ l ⟨a + r, by omega⟩) +
        content (fun r : Fin q ↦ l ⟨a + p + r, by omega⟩) := by
  rw [← content_append]
  congr 1
  rw [← Fin.append_castAdd_natAdd (f := fun r : Fin (p + q) ↦ l ⟨a + r, by omega⟩)]
  simp [Nat.add_assoc]

/-- The block conditions behind the transitivity of restriction: a sequence has contents `β`, `ν`
on its first two blocks and `β + ν`, `μ` on the first `n₁ + n₂` and last `n₃` positions exactly
when it has contents `β`, `ν + μ`, provided every sequence of content `ν + μ` starts with one of
content `ν`. -/
theorem content_blocks_iff {n₁ n₂ n₃ : ℕ} (β ν μ : I →₀ ℕ)
    (hνμ : ∀ j : Fin (n₂ + n₃) → I, content j = ν + μ →
      content (fun r : Fin n₂ ↦ j (Fin.castAdd n₃ r)) = ν) (l : Fin (n₁ + n₂ + n₃) → I) :
    ((content (fun r : Fin n₁ ↦ l ⟨r, by omega⟩) = β ∧
        content (fun r : Fin n₂ ↦ l ⟨n₁ + r, by omega⟩) = ν) ∧
      (content (fun r : Fin (n₁ + n₂) ↦ l ⟨r, by omega⟩) = β + ν ∧
        content (fun r : Fin n₃ ↦ l ⟨n₁ + n₂ + r, by omega⟩) = μ)) ↔
      content (fun r : Fin n₁ ↦ l ⟨r, by omega⟩) = β ∧
        content (fun r : Fin (n₂ + n₃) ↦ l ⟨n₁ + r, by omega⟩) = ν + μ := by
  have h12 := content_block_add l 0 n₁ n₂ (by omega)
  have h23 := content_block_add l n₁ n₂ n₃ (by omega)
  simp only [Nat.zero_add] at h12
  rw [h12, h23]
  constructor
  · rintro ⟨⟨hβ, hν⟩, -, hμ⟩
    exact ⟨hβ, by rw [hν, hμ]⟩
  · rintro ⟨hβ, hνμ'⟩
    have hν : content (fun r : Fin n₂ ↦ l ⟨n₁ + r, by omega⟩) = ν := by
      have := hνμ _ (h23 ▸ hνμ')
      simpa using this
    refine ⟨⟨hβ, hν⟩, by rw [hβ, hν], ?_⟩
    rw [hν] at hνμ'
    exact add_left_cancel hνμ'

/-- Permuting the positions of a sequence does not change its content. -/
@[simp]
theorem content_comp_perm (i : Fin n → I) (w : Equiv.Perm (Fin n)) :
    content (i ∘ w) = content i := by
  rw [content, content, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Two sequences have the same content exactly when they differ by a permutation of the
positions. -/
theorem content_eq_content_iff {i j : Fin n → I} :
    content i = content j ↔ ∃ w : Equiv.Perm (Fin n), i = j ∘ w := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ content_comp_perm j w⟩
  obtain ⟨w, hw⟩ := Function.exists_perm_of_map_univ_eq (u := i) (v := j)
    (Multiset.toFinsupp.injective h)
  exact ⟨w, hw.symm⟩

/-- Composing a colour sequence with a map of colours pushes its content forward. -/
theorem content_comp (g : I → J) (i : Fin n → I) :
    content (g ∘ i) = (content i).mapDomain g := by
  apply Multiset.toFinsupp.symm.injective
  simp only [Multiset.toFinsupp_symm_apply, ← Finsupp.toMultiset_map, content,
    Multiset.toFinsupp_toMultiset, Multiset.map_map]

namespace Seq

/-- Fixed-content sequences are equivalently sequences in their finite support with the
restricted multiplicities. Keep the original strand type to avoid casts in normal forms. -/
def supportSeqEquiv (ν : I →₀ ℕ) :
    Seq ν ≃ {i : Fin ν.degree → ν.support // content i = ν.subtypeDomain (· ∈ ν.support)} where
  toFun i := ⟨i.toSupport, by
    ext c
    simpa only [content_apply, Seq.coe_toSupport_apply, Finsupp.subtypeDomain_apply,
      Subtype.ext_iff] using
      i.card_filter_apply_eq c.val⟩
  invFun j := Seq.ofContent (Subtype.val ∘ j.val) (by
    have h := content_comp (Subtype.val : ν.support → I) j.val
    rw [j.property] at h
    exact h.trans (ν.mapDomain_subtypeDomain_of_support_subset _ (fun _ h => h)))
  left_inv i := by
    apply Seq.ext
    intro r
    simp only [Seq.coe_ofContent, Seq.coe_toSupport_apply, Function.comp_apply]
  right_inv j := by
    apply Subtype.ext
    funext r
    apply Subtype.ext
    simp only [Seq.coe_toSupport_apply, Seq.coe_ofContent, Function.comp_apply]

/-- Restricting a sequence to its support preserves its colours at each strand. -/
@[simp]
theorem val_supportSeqEquiv_apply (ν : I →₀ ℕ) (i : Seq ν) :
    ((supportSeqEquiv ν i).val : Fin ν.degree → ν.support) = i.toSupport := (rfl)

/-- Returning a support-valued sequence to the original colour type preserves each colour. -/
@[simp]
theorem supportSeqEquiv_symm_apply (ν : I →₀ ℕ)
    (j : {i : Fin ν.degree → ν.support // content i = ν.subtypeDomain (· ∈ ν.support)})
    (r : Fin ν.degree) :
    (supportSeqEquiv ν).symm j r = (j.val r : I) := by
  simp only [supportSeqEquiv, Equiv.symm_mk, Equiv.coe_fn_mk, Seq.coe_ofContent,
    Function.comp_apply]

/-- A sequence of content `ν`, read in the support of `ν`, has the restricted content. -/
@[simp]
theorem content_toSupport {ν : I →₀ ℕ} (i : Seq ν) :
    content i.toSupport = ν.subtypeDomain (· ∈ ν.support) :=
  (supportSeqEquiv ν i).property

/-- The support-valued sequences of the restricted content are those of content `ν`. -/
theorem exists_toSupport_eq_iff {ν : I →₀ ℕ} (j : Fin ν.degree → ν.support) :
    (∃ i : Seq ν, i.toSupport = j) ↔ content j = ν.subtypeDomain (· ∈ ν.support) :=
  ⟨fun ⟨i, hi⟩ => hi ▸ content_toSupport i, fun hj =>
    ⟨(supportSeqEquiv ν).symm ⟨j, hj⟩,
      congrArg Subtype.val ((supportSeqEquiv ν).apply_symm_apply ⟨j, hj⟩)⟩⟩

end Seq

/-- Composing a colour sequence with an embedding of colours pushes its content forward. -/
theorem content_comp_embedding (f : I ↪ J) (i : Fin n → I) :
    content (f ∘ i) = (content i).embDomain f := by
  rw [Finsupp.embDomain_eq_mapDomain, content_comp]

/-- Relabelling the colours of a sequence relabels its content. -/
theorem content_comp_equiv (σ : I ≃ J) (i : Fin n → I) :
    content (σ ∘ i) = (content i).equivMapDomain σ := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, content_comp]

/-- A sequence whose content is pushed forward along an embedding of colours factors through the
embedding, by a sequence of the original content. -/
theorem exists_comp_eq_of_content_eq_embDomain (f : J ↪ I) {i : Fin n → I} {ν : J →₀ ℕ}
    (h : content i = ν.embDomain f) : ∃ j : Fin n → J, f ∘ j = i ∧ content j = ν := by
  have hr : Set.range i ⊆ Set.range f := by
    rintro _ ⟨r, rfl⟩
    apply Finset.coe_map_subset_range f ν.support
    rw [← Finsupp.support_embDomain, ← h, support_content]
    exact Finset.mem_image_of_mem i (Finset.mem_univ r)
  obtain ⟨j, hj⟩ := Set.range_subset_range_iff_exists_comp.mp hr
  have hfj := hj.symm
  refine ⟨j, hfj, Finsupp.embDomain_injective f ?_⟩
  rw [← content_comp_embedding, hfj, h]

end Content

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The sequence idempotents form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_e :
    CompleteOrthogonalIdempotents (e (P := P) (n := n)) where
  idem i := by simp [IsIdempotentElem]
  ortho i j hij := by simp [hij]
  complete := sum_e

/-- The idempotent `e(ν)` of content `ν`: the sum of the sequence idempotents `e(i)` over the
sequences `i` of content `ν`. It is zero unless `ν` has height `n`. -/
def contentIdempotent (ν : I →₀ ℕ) : QuiverHeckeAlgebra P n :=
  ∑ i with content i = ν, e i

theorem contentIdempotent_def (ν : I →₀ ℕ) :
    contentIdempotent (P := P) (n := n) ν = ∑ i with content i = ν, e i := (rfl)

/-- The content idempotent at `nα_c` is the idempotent of the constant sequence. -/
@[simp]
theorem contentIdempotent_single (c : I) :
    contentIdempotent (P := P) (n := n) (Finsupp.single c n) = e (fun _ => c) := by
  classical
  simp only [contentIdempotent_def, content_eq_single_iff]
  rw [Finset.sum_eq_single (fun _ => c)] <;> simp_all

/-- The content idempotent of `mα_c` on `n` strands is the idempotent of the constant sequence
when `m = n`. This applies with `n` the height `(Finsupp.single c m).degree` of `mα_c`, the strand
count of the fixed-content algebra `R(mα_c)`. -/
theorem contentIdempotent_single_of_eq (c : I) {m : ℕ} (h : m = n) :
    contentIdempotent (P := P) (n := n) (Finsupp.single c m) = e (fun _ => c) := by
  subst h
  exact contentIdempotent_single c

/-- `e(ν) e(i)` is `e(i)` when `i` has content `ν`, and zero otherwise. -/
@[simp]
theorem contentIdempotent_mul_e (ν : I →₀ ℕ) (i : Fin n → I) :
    contentIdempotent (P := P) ν * e i = if content i = ν then e i else 0 := by
  simp [contentIdempotent_def, Finset.sum_mul]

/-- `e(i) e(ν)` is `e(i)` when `i` has content `ν`, and zero otherwise. -/
@[simp]
theorem e_mul_contentIdempotent (ν : I →₀ ℕ) (i : Fin n → I) :
    e i * contentIdempotent (P := P) ν = if content i = ν then e i else 0 := by
  simp [contentIdempotent_def, Finset.mul_sum, eq_comm]

/-- The content idempotents are pairwise orthogonal idempotents. -/
theorem orthogonalIdempotents_contentIdempotent :
    OrthogonalIdempotents (contentIdempotent (P := P) (n := n)) :=
  completeOrthogonalIdempotents_e.toOrthogonalIdempotents.sum_fiberwise content

/-- Each content idempotent `e(ν)` is idempotent; its corner is the algebra `R(ν)`. -/
theorem isIdempotentElem_contentIdempotent (ν : I →₀ ℕ) :
    IsIdempotentElem (contentIdempotent (P := P) (n := n) ν) :=
  orthogonalIdempotents_contentIdempotent.idem ν

/-- Content idempotents multiply as `e(ν) e(μ) = δ_{νμ} e(ν)`. -/
@[simp]
theorem contentIdempotent_mul_contentIdempotent (ν μ : I →₀ ℕ) :
    contentIdempotent (P := P) (n := n) ν * contentIdempotent μ =
      if ν = μ then contentIdempotent ν else 0 :=
  orthogonalIdempotents_contentIdempotent.mul_eq ν μ

/-- The idempotent of a content not of height `n` vanishes. -/
theorem contentIdempotent_eq_zero_of_degree_ne {ν : I →₀ ℕ} (hν : ν.degree ≠ n) :
    contentIdempotent (P := P) (n := n) ν = 0 :=
  Finset.sum_eq_zero fun i hi ↦
    absurd ((degree_content i).symm.trans (congrArg _ (Finset.mem_filter.mp hi).2)) hν.symm

/-- On zero strands the idempotent of the zero content is the unit: the empty sequence is the
only sequence, and it has content zero. -/
@[simp]
theorem contentIdempotent_zero_zeroStrand : contentIdempotent (P := P) (n := 0) 0 = 1 := by
  rw [contentIdempotent_def, ← sum_e (P := P) (n := 0)]
  refine Finset.sum_congr (Finset.filter_true_of_mem fun i _ ↦ ?_) fun _ _ ↦ rfl
  exact (Finsupp.degree_eq_zero_iff _).1 (degree_content i)

/-- The content idempotents, over the contents of the sequences of length `n`, form a complete
family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_contentIdempotent :
    CompleteOrthogonalIdempotents fun ν : Finset.univ.image (content (I := I) (n := n)) ↦
      contentIdempotent (P := P) (n := n) ν.val :=
  completeOrthogonalIdempotents_e.sum_fiberwise_of_maps_to fun i ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The content idempotents of the sequences of length `n` sum to one. -/
theorem sum_contentIdempotent :
    ∑ ν ∈ Finset.univ.image (content (I := I) (n := n)),
      contentIdempotent (P := P) (n := n) ν = 1 := by
  rw [← Finset.sum_coe_sort]
  exact completeOrthogonalIdempotents_contentIdempotent.complete

/-- The content idempotents are central, in the form used by Mathlib's product decomposition
`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`. -/
theorem isMulCentral_contentIdempotent (ν : I →₀ ℕ) :
    IsMulCentral (contentIdempotent (P := P) (n := n) ν) := by
  classical
  have h : contentIdempotent (P := P) (n := n) ν =
      diagonal (fun i => if content i = ν then (1 : k) else 0) := by
    simp [contentIdempotent_def, diagonal_def, Finset.sum_filter, ite_smul]
  rw [h]
  exact isMulCentral_diagonal _ fun i σ => by simp only [content_comp_perm]

/-- Compressing `z` to the content corner multiplies it by the content idempotent. -/
theorem val_compress_contentIdempotent (ν : I →₀ ℕ) (z : QuiverHeckeAlgebra P n) :
    ((isIdempotentElem_contentIdempotent ν).compress z).val = contentIdempotent ν * z :=
  (isIdempotentElem_contentIdempotent ν).val_compress_of_commute
    ((isMulCentral_contentIdempotent ν).comm z)

/-- Multiplying an element of `R(ν)` by the compression of `z` is multiplying it by `z`. -/
theorem val_compress_mul_corner (ν : I →₀ ℕ) (z : QuiverHeckeAlgebra P n)
    (y : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    ((isIdempotentElem_contentIdempotent ν).compress z * y).val = z * y.val := by
  rw [← IsIdempotentElem.compressAlgHom_apply _ ℕ (isMulCentral_contentIdempotent ν)]
  -- By definition of `cornerCompHomModule`, `z` acts on `R(ν)` through its compression.
  exact (isIdempotentElem_contentIdempotent ν).cornerCompHomModule_val_smul
    (isMulCentral_contentIdempotent ν) z y

/-- A sequence idempotent `e(i)`, compressed to `R(ν)`, is idempotent. -/
theorem isIdempotentElem_compress_e (ν : I →₀ ℕ) (i : Fin n → I) :
    IsIdempotentElem ((isIdempotentElem_contentIdempotent (P := P) ν).compress (e i)) := by
  simpa only [IsIdempotentElem.compressAlgHom_apply] using
    (isIdempotentElem_e P n i).map ((isIdempotentElem_contentIdempotent (P := P) ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν))

/-- Sequence idempotents of other contents vanish when compressed to the content corner. -/
@[simp]
theorem compress_e_eq_zero_of_content_ne {ν : I →₀ ℕ} (i : Fin n → I) (hi : content i ≠ ν) :
    (isIdempotentElem_contentIdempotent (P := P) ν).compress (e i) = 0 :=
  Subtype.ext (by
    rw [val_compress_contentIdempotent, contentIdempotent_mul_e, ite_eq_right hi,
      IsIdempotentElem.Corner.val_zero])

/-- Projecting a compressed element retains precisely the sequences of the chosen content. -/
theorem val_compress_contentIdempotent_mul_e (ν : I →₀ ℕ)
    (x : QuiverHeckeAlgebra P n) (i : Fin n → I) :
    ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
      (isMulCentral_contentIdempotent ν) x).val * e i =
        if content i = ν then x * e i else 0 := by
  rw [IsIdempotentElem.val_compressAlgHom,
    (isMulCentral_contentIdempotent ν).comm x |>.eq, mul_assoc, contentIdempotent_mul_e]
  split_ifs <;> simp

/-- A corner element has zero projection at every sequence of a different content. -/
theorem contentCorner_mul_e_eq_zero (ν : I →₀ ℕ)
    (a : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner)
    (i : Fin n → I) (hi : content i ≠ ν) : a.val * e i = 0 := by
  rw [← (isIdempotentElem_contentIdempotent ν).corner_val_mul a, mul_assoc,
    contentIdempotent_mul_e, ite_eq_right hi, mul_zero]

/-- Elements of the fixed-content corner are determined by their sequence projections. -/
theorem contentCorner_ext {ν : I →₀ ℕ}
    {a b : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner}
    (h : ∀ i : Fin n → I, content i = ν → a.val * e i = b.val * e i) : a = b := by
  apply Subtype.ext
  apply eq_of_forall_mul_e_eq
  intro i
  by_cases hi : content i = ν
  · exact h i hi
  · rw [contentCorner_mul_e_eq_zero ν a i hi, contentCorner_mul_e_eq_zero ν b i hi]

/-- Elements of the fixed-content corner are determined by projections indexed by `Seq ν`. -/
theorem contentCorner_ext_seq {ν : I →₀ ℕ}
    {a b : (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner}
    (h : ∀ i : Seq ν, a.val * e i = b.val * e i) : a = b :=
  contentCorner_ext fun i hi => by
    simpa only [Seq.coe_ofContent] using h (Seq.ofContent i hi)

/-- The content idempotents are central. -/
theorem contentIdempotent_mem_center (ν : I →₀ ℕ) :
    contentIdempotent (P := P) (n := n) ν ∈ Subalgebra.center k (QuiverHeckeAlgebra P n) :=
  Subalgebra.mem_center_iff.mpr (Semigroup.mem_center_iff.mp
    (isMulCentral_contentIdempotent ν))

/-- Content idempotents commute with sequence idempotents. -/
theorem commute_contentIdempotent_e (ν : I →₀ ℕ) (i : Fin n → I) :
    Commute (contentIdempotent (P := P) ν) (e i) :=
  (isMulCentral_contentIdempotent ν).comm _

/-- Content idempotents commute with dots. -/
theorem commute_contentIdempotent_y (ν : I →₀ ℕ) (r : Fin n) :
    Commute (contentIdempotent (P := P) ν) (y r) :=
  (isMulCentral_contentIdempotent ν).comm _

/-- A crossing permutes the sequences of each content among themselves, so it commutes with
the content idempotents. -/
theorem commute_contentIdempotent_psi (ν : I →₀ ℕ) (r : Fin (n - 1)) :
    Commute (contentIdempotent (P := P) ν) (psi r) :=
  (isMulCentral_contentIdempotent ν).comm _

variable (P n) in
/-- **The decomposition of `Rₙ` by content.** The quiver Hecke algebra on `n` strands is the
product of its fixed-content algebras `R(ν) = e(ν) Rₙ e(ν)`, over the contents `ν` of the
sequences of length `n`, by `x ↦ (e(ν) x)_ν`. -/
def contentAlgEquiv :
    QuiverHeckeAlgebra P n ≃ₐ[k] ∀ ν : Finset.univ.image (content (I := I) (n := n)),
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν.val).Corner :=
  completeOrthogonalIdempotents_contentIdempotent.algEquivOfIsMulCentral
    fun ν ↦ isMulCentral_contentIdempotent ν.val

/-- The component of `x` in `R(ν)` is `e(ν) x`. -/
@[simp]
theorem val_contentAlgEquiv_apply (x : QuiverHeckeAlgebra P n)
    (ν : Finset.univ.image (content (I := I) (n := n))) :
    (contentAlgEquiv P n x ν).val = contentIdempotent ν.val * x :=
  CompleteOrthogonalIdempotents.val_algEquivOfIsMulCentral_apply _ _ x ν

/-- A family of elements of the `R(ν)` corresponds to their sum in `Rₙ`. -/
@[simp]
theorem contentAlgEquiv_symm_apply
    (z : ∀ ν : Finset.univ.image (content (I := I) (n := n)),
      (isIdempotentElem_contentIdempotent (P := P) (n := n) ν.val).Corner) :
    (contentAlgEquiv P n).symm z = ∑ ν, (z ν).val :=
  CompleteOrthogonalIdempotents.algEquivOfIsMulCentral_symm_apply _ _ z

section Relabel

variable {J : Type*} [Fintype J] [DecidableEq J] {A' : SymmetrizableDatum J}
  {P' : Parameters A' k} {σ : I ≃ J} (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j)

/-- Relabelling colours along `σ` sends the idempotent of content `ν` to that of content `σν`. -/
@[simp]
theorem relabelEquiv_contentIdempotent (ν : I →₀ ℕ) :
    relabelEquiv (n := n) σ hQ (contentIdempotent ν) = contentIdempotent (ν.equivMapDomain σ) := by
  rw [contentIdempotent_def, contentIdempotent_def, map_sum]
  simp_rw [relabelEquiv_e]
  refine Finset.sum_nbij' (σ ∘ ·) (σ.symm ∘ ·) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i _ ↦ ?_)
    (fun j _ ↦ ?_) fun _ _ ↦ rfl
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by rw [content_comp_equiv, hi.2]⟩
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [content_comp_equiv, hj.2, ← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm,
      Finsupp.equivMapDomain_refl]
  · ext; simp
  · ext; simp

/-- **Relabelling the colours of a fixed-content algebra.** For a bijection of colours `σ`
matching the relation polynomials, `R(ν) ≃ₐ[k] R(σν)`; it sends `e(i)` to `e(σ ∘ i)` and fixes
dots and crossings. -/
def contentRelabelEquiv (ν : I →₀ ℕ) :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner ≃ₐ[k]
      (isIdempotentElem_contentIdempotent (P := P') (n := n) (ν.equivMapDomain σ)).Corner :=
  IsIdempotentElem.cornerAlgEquiv _ _ (relabelEquiv σ hQ) (relabelEquiv_contentIdempotent hQ ν)

@[simp]
theorem val_contentRelabelEquiv_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) :
    (contentRelabelEquiv hQ ν x).val = relabelEquiv σ hQ x.val :=
  IsIdempotentElem.val_cornerAlgEquiv_apply _ _ _ _ x

@[simp]
theorem val_contentRelabelEquiv_symm_apply (ν : I →₀ ℕ)
    (x : (isIdempotentElem_contentIdempotent (P := P') (n := n) (ν.equivMapDomain σ)).Corner) :
    ((contentRelabelEquiv hQ ν).symm x).val = (relabelEquiv σ hQ).symm x.val :=
  IsIdempotentElem.val_cornerAlgEquiv_symm_apply _ _ _ _ x

end Relabel

end QuiverHeckeAlgebra

end TauCeti.KLR
