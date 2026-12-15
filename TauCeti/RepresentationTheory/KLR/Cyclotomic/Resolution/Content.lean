/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Differential
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Concatenation

/-!
# Fixed-content presentations for cyclotomic induction

The partial cyclotomic modules carry commuting right actions of the cyclotomic block and
of disjoint blocks. Cutting these actions by content idempotents selects the presenting
modules for cyclotomic induction. Moving the first strand to the last transports the
projection with block contents `(c, β)` to the projection with block contents `(β, c)`.

The resolution differential intertwines these projections. Its image on the selected
summands is exactly the kernel of the projection to the cyclotomic induction module
`R^Λₙ₊₁ e(β,c)`, and that projection is onto. These are right exact presentations;
injectivity of the differential is a separate assertion. All results hold over arbitrary
commutative rings and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11).
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- Project a partial cyclotomic module onto prescribed contents of its cyclotomic block
and a disjoint block. The order of these two blocks is arbitrary. -/
def blockContentProjection (a n m : ℕ) (h : a + n ≤ m) (β : I →₀ ℕ)
    {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a) (ν : I →₀ ℕ) :
    Module.End (QuiverHeckeAlgebra P m) (BlockCyclotomicModule P Λ a n m h) :=
  (rightAction P Λ a n m h (MulOpposite.op
    (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β)))) *
      disjointBlockRight P Λ a n m h h' hab (contentIdempotent ν)

/-- On representatives, the content projection multiplies by the two placed content
idempotents on the right. -/
@[simp]
theorem blockContentProjection_mk (a n m : ℕ) (h : a + n ≤ m) (β : I →₀ ℕ)
    {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a) (ν : I →₀ ℕ)
    (x : QuiverHeckeAlgebra P m) :
    blockContentProjection P Λ a n m h β h' hab ν (mk P Λ a n m h x) =
      mk P Λ a n m h (x * (blockMap P b l m h' (contentIdempotent ν) *
        blockMap P a n m h (contentIdempotent β))) := by
  simp only [blockContentProjection, mul_apply_eq_comp, disjointBlockRight_mk,
    rightAction_mkAlgHom_mk, mul_assoc]

/-- Cutting the two right actions by content is an idempotent endomorphism. -/
theorem isIdempotentElem_blockContentProjection (a n m : ℕ) (h : a + n ≤ m) (β : I →₀ ℕ)
    {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a) (ν : I →₀ ℕ) :
    IsIdempotentElem (blockContentProjection P Λ a n m h β h' hab ν) := by
  have hc : Commute (blockMap P b l m h' (contentIdempotent ν))
      (blockMap P a n m h (contentIdempotent β)) := by
    rcases hab with hab | hab
    · exact (commute_blockMap h h' hab _ _).symm
    · exact commute_blockMap h' h hab _ _
  have he := ((isIdempotentElem_contentIdempotent ν).map (blockMap P b l m h')).mul_of_commute hc
    ((isIdempotentElem_contentIdempotent β).map (blockMap P a n m h))
  apply hom_ext
  intro x
  simp only [mul_apply_eq_comp, blockContentProjection_mk, mul_assoc, he.eq]

/-- The selected summand is stable under the right cyclotomic block action: its
projection commutes with every such scalar. -/
theorem commute_blockContentProjection_rightAction (a n m : ℕ) (h : a + n ≤ m)
    (β : I →₀ ℕ) {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a)
    (ν : I →₀ ℕ) (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :
    Commute (blockContentProjection P Λ a n m h β h' hab ν)
      (rightAction P Λ a n m h z) := by
  have hz : Commute (MulOpposite.op
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β))) z := by
    apply MulOpposite.unop_injective
    exact ((CyclotomicQuiverHeckeAlgebra.isMulCentral_mkAlgHom_contentIdempotent β).comm
      z.unop).symm.eq
  exact (hz.map (rightAction P Λ a n m h)).mul_left
    (commute_disjointBlockRight_rightAction P Λ a n m h h' hab (contentIdempotent ν) z)

/-- The differential transports the contents of the first strand and the remaining block
to the corresponding contents of the initial block and last strand. -/
@[simp]
theorem resolutionDifferential_blockContentProjection (n : ℕ) (β ν : I →₀ ℕ)
    (x : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :
    resolutionDifferential P Λ n
        (blockContentProjection P Λ 1 n (n + 1) (by omega) β
          (b := 0) (l := 1) (by omega) (.inr (by omega)) ν x) =
      blockContentProjection P Λ 0 n (n + 1) (by omega) β
        (b := n) (l := 1) (by omega) (.inl (by omega)) ν
        (resolutionDifferential P Λ n x) := by
  simp only [blockContentProjection, mul_apply_eq_comp]
  rw [← resolutionDifferential_disjointBlockRight]
  -- The right module action is induced by rightAction.
  exact resolutionDifferential_op_smul P Λ n _ _

/-- The target content projection maps to right multiplication by `e(β,ν)` in the full
cyclotomic quotient. Here the final block has one strand. -/
@[simp]
theorem toCyclotomic_blockContentProjection (n : ℕ) (β ν : I →₀ ℕ)
    (x : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    toCyclotomic P Λ (by omega)
        (blockContentProjection P Λ 0 n (n + 1) (by omega) β
          (b := n) (l := 1) (by omega) (.inl (by omega)) ν x) =
      toCyclotomic P Λ (by omega) x *
        CyclotomicQuiverHeckeAlgebra.concatIdempotent P Λ n 1 β ν := by
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 0 n (n + 1) _ x
  rw [blockContentProjection_mk, toCyclotomic_mk, toCyclotomic_mk,
    CyclotomicQuiverHeckeAlgebra.concatIdempotent_def,
    CyclotomicQuiverHeckeAlgebra.initialBlockMap_mkAlgHom,
    CyclotomicQuiverHeckeAlgebra.finalBlockMap_apply, map_mul, map_mul]
  have hc := commute_blockMap (P := P) (a := 0) (n := n) (m := n + 1)
    (b := n) (n' := 1) (by omega) (by omega) (by omega)
    (contentIdempotent β) (contentIdempotent ν)
  rw [← map_mul, hc.symm.eq, map_mul]

/-- Exactness of the cyclotomic presentation on each right content summand. Every element
of the target summand killed by the cyclotomic projection has a preimage in the corresponding
source summand. No injectivity of the differential is assumed. -/
theorem exists_resolutionDifferential_eq_iff (n : ℕ) (β ν : I →₀ ℕ)
    (x : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega))
    (hx : blockContentProjection P Λ 0 n (n + 1) (by omega) β
      (b := n) (l := 1) (by omega) (.inl (by omega)) ν x = x) :
    (∃ y : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega),
      blockContentProjection P Λ 1 n (n + 1) (by omega) β
        (b := 0) (l := 1) (by omega) (.inr (by omega)) ν y = y ∧
      resolutionDifferential P Λ n y = x) ↔
      toCyclotomic P Λ (by omega) x = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩
    exact toCyclotomic_resolutionDifferential P Λ n y
  · intro hπ
    have hr : x ∈ LinearMap.range (resolutionDifferential P Λ n) := by
      rw [range_resolutionDifferential]
      exact hπ
    obtain ⟨y, rfl⟩ := hr
    refine ⟨blockContentProjection P Λ 1 n (n + 1) (by omega) β
      (b := 0) (l := 1) (by omega) (.inr (by omega)) ν y, ?_, ?_⟩
    · have he := isIdempotentElem_blockContentProjection P Λ 1 n (n + 1) (by omega) β
        (b := 0) (l := 1) (by omega) (.inr (by omega)) ν
      exact DFunLike.congr_fun he.eq y
    · rw [resolutionDifferential_blockContentProjection, hx]

/-- The selected target summand maps onto the induction module `R^Λₙ₊₁ e(β,ν)`.
Together with `exists_resolutionDifferential_eq_iff` this gives its right exact
presentation by the two partial cyclotomic summands. -/
theorem exists_toCyclotomic_eq_iff (n : ℕ) (β ν : I →₀ ℕ)
    (z : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :
    (∃ x : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega),
      blockContentProjection P Λ 0 n (n + 1) (by omega) β
        (b := n) (l := 1) (by omega) (.inl (by omega)) ν x = x ∧
      toCyclotomic P Λ (by omega) x = z) ↔
      z * CyclotomicQuiverHeckeAlgebra.concatIdempotent P Λ n 1 β ν = z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← toCyclotomic_blockContentProjection, hx]
  · intro hz
    obtain ⟨x, rfl⟩ := toCyclotomic_surjective P Λ (n := n) (m := n + 1) (by omega) z
    refine ⟨blockContentProjection P Λ 0 n (n + 1) (by omega) β
      (b := n) (l := 1) (by omega) (.inl (by omega)) ν x, ?_, ?_⟩
    · have he := isIdempotentElem_blockContentProjection P Λ 0 n (n + 1) (by omega) β
        (b := n) (l := 1) (by omega) (.inl (by omega)) ν
      exact DFunLike.congr_fun he.eq x
    · rw [toCyclotomic_blockContentProjection, hz]

end TauCeti.KLR.BlockCyclotomicModule
