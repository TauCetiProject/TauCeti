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
open CyclotomicQuiverHeckeAlgebra
  (isIdempotentElem_mkAlgHom_contentIdempotent isMulCentral_mkAlgHom_contentIdempotent)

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

/-- The content projection is the product of the cyclotomic-block right action and the
disjoint-block right action of their respective content idempotents. -/
theorem blockContentProjection_def (a n m : ℕ) (h : a + n ≤ m) (β : I →₀ ℕ)
    {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a) (ν : I →₀ ℕ) :
    blockContentProjection P Λ a n m h β h' hab ν =
      rightAction P Λ a n m h (MulOpposite.op
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β))) *
          disjointBlockRight P Λ a n m h h' hab (contentIdempotent ν) := (rfl)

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

/-- Applying the content projection twice has the same effect as applying it once. -/
@[simp]
theorem blockContentProjection_blockContentProjection (a n m : ℕ) (h : a + n ≤ m)
    (β : I →₀ ℕ) {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a)
    (ν : I →₀ ℕ) (x : BlockCyclotomicModule P Λ a n m h) :
    blockContentProjection P Λ a n m h β h' hab ν
        (blockContentProjection P Λ a n m h β h' hab ν x) =
      blockContentProjection P Λ a n m h β h' hab ν x := by
  simpa only [mul_apply_eq_comp] using
    DFunLike.congr_fun (isIdempotentElem_blockContentProjection P Λ a n m h β h' hab ν).eq x

/-- The selected summand is stable under the right cyclotomic block action: its
projection commutes with every such scalar. -/
theorem commute_blockContentProjection_rightAction (a n m : ℕ) (h : a + n ≤ m)
    (β : I →₀ ℕ) {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a)
    (ν : I →₀ ℕ) (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :
    Commute (blockContentProjection P Λ a n m h β h' hab ν)
      (rightAction P Λ a n m h z) := by
  have hz : Commute (MulOpposite.op
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β))) z := by
    simpa only [MulOpposite.op_unop] using
      ((CyclotomicQuiverHeckeAlgebra.isMulCentral_mkAlgHom_contentIdempotent β).comm z.unop).op
  exact (hz.map (rightAction P Λ a n m h)).mul_left
    (commute_disjointBlockRight_rightAction P Λ a n m h h' hab (contentIdempotent ν) z)

/-- A cyclotomic coefficient whose compression to the block content is zero annihilates
the right action of that content idempotent. -/
theorem rightAction_mul_contentIdempotent_eq_zero (a n m : ℕ) (h : a + n ≤ m)
    (β : I →₀ ℕ) (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (hz : ((isIdempotentElem_mkAlgHom_contentIdempotent β).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent β)) z.unop = 0) :
    rightAction P Λ a n m h z * rightAction P Λ a n m h (MulOpposite.op
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β))) = 0 := by
  have hzero : CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β) * z.unop = 0 := by
    simpa only [IsIdempotentElem.val_compressAlgHom, IsIdempotentElem.Corner.val_zero] using
      congrArg Subtype.val hz
  rw [← map_mul]
  have hop : z * MulOpposite.op
      (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β)) = 0 := by
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero] using hzero
  rw [hop, map_zero]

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
  simp only [blockContentProjection_def, mul_apply_eq_comp]
  rw [← resolutionDifferential_disjointBlockRight]
  rw [rightAction_apply, rightAction_apply]
  exact resolutionDifferential_op_smul P Λ n _ _

/-- The target content projection maps to right multiplication by `e(β,ν)` in the full
cyclotomic quotient. -/
@[simp]
theorem toCyclotomic_blockContentProjection (n l : ℕ) (β ν : I →₀ ℕ)
    (x : BlockCyclotomicModule P Λ 0 n (n + l) (by omega)) :
    toCyclotomic P Λ (by omega)
        (blockContentProjection P Λ 0 n (n + l) (by omega) β
          (b := n) (l := l) (by omega) (.inl (by omega)) ν x) =
      toCyclotomic P Λ (by omega) x *
        CyclotomicQuiverHeckeAlgebra.concatIdempotent P Λ n l β ν := by
  simp only [blockContentProjection_def, mul_apply_eq_comp, rightAction_apply,
    CyclotomicQuiverHeckeAlgebra.concatIdempotent_def]
  rw [toCyclotomic_op_smul P Λ (n := n) (m := n + l) (by omega)]
  have hx : toCyclotomic P Λ (by omega)
      (disjointBlockRight P Λ 0 n (n + l) (by omega) (b := n) (l := l)
        (by omega) (.inl (by omega)) (contentIdempotent ν) x) =
      toCyclotomic P Λ (by omega) x *
        CyclotomicQuiverHeckeAlgebra.finalBlockMap P Λ n l (contentIdempotent ν) := by
    obtain ⟨x, rfl⟩ := mk_surjective P Λ 0 n (n + l) _ x
    rw [disjointBlockRight_mk, toCyclotomic_mk, toCyclotomic_mk, map_mul,
      CyclotomicQuiverHeckeAlgebra.finalBlockMap_apply]
  rw [hx, mul_assoc,
    (CyclotomicQuiverHeckeAlgebra.commute_initialBlockMap_finalBlockMap P Λ n l _ _).symm.eq]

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
      exact LinearMap.mem_ker.mpr hπ
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hr
    refine ⟨blockContentProjection P Λ 1 n (n + 1) (by omega) β
      (b := 0) (l := 1) (by omega) (.inr (by omega)) ν y, ?_, ?_⟩
    · exact blockContentProjection_blockContentProjection P Λ _ _ _ _ _ _ _ _ _
    · rw [resolutionDifferential_blockContentProjection, hx]

/-- The selected target summand maps onto the induction module `R^Λₙ₊ₗ e(β,ν)`.
For `l = 1`, together with `exists_resolutionDifferential_eq_iff` this gives its right exact
presentation by the two partial cyclotomic summands. -/
theorem exists_toCyclotomic_eq_iff (n l : ℕ) (β ν : I →₀ ℕ)
    (z : CyclotomicQuiverHeckeAlgebra P (n + l) Λ) :
    (∃ x : BlockCyclotomicModule P Λ 0 n (n + l) (by omega),
      blockContentProjection P Λ 0 n (n + l) (by omega) β
        (b := n) (l := l) (by omega) (.inl (by omega)) ν x = x ∧
      toCyclotomic P Λ (by omega) x = z) ↔
      z * CyclotomicQuiverHeckeAlgebra.concatIdempotent P Λ n l β ν = z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← toCyclotomic_blockContentProjection, hx]
  · intro hz
    obtain ⟨x, rfl⟩ := toCyclotomic_surjective P Λ (n := n) (m := n + l) (by omega) z
    refine ⟨blockContentProjection P Λ 0 n (n + l) (by omega) β
      (b := n) (l := l) (by omega) (.inl (by omega)) ν x, ?_, ?_⟩
    · exact blockContentProjection_blockContentProjection P Λ _ _ _ _ _ _ _ _ _
    · rw [toCyclotomic_blockContentProjection, hz]

end TauCeti.KLR.BlockCyclotomicModule
