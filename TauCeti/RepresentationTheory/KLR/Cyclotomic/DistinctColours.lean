/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Differential
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Symmetries.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.RepresentationTheory.KLR.OneStrand

/-!
# The cyclotomic ideal between distinct last colours

On `n + 1` strands let `e(n, i)` be the idempotent selecting the colour sequences whose last
colour is `i`, the placement of the one-strand idempotent `e(i)` on the last strand. Let
`I^Λₙ` be the cyclotomic ideal of `Rₙ`, placed on the first `n` strands of `Rₙ₊₁`. The left ideal
`Rₙ₊₁ I^Λₙ` and the right ideal `I^Λₙ Rₙ₊₁` that it generates are both contained in the cyclotomic
ideal `I^Λₙ₊₁`. For distinct colours `i ≠ j` the corner `e(n, i) I^Λₙ₊₁ e(n, j)` contains nothing
more: it is the corner of `Rₙ₊₁ I^Λₙ + I^Λₙ Rₙ₊₁`.

Thus the corner `e(n, i) R^Λₙ₊₁ e(n, j)` of the cyclotomic quotient, which computes the
composite `EᵢFⱼ R^Λₙ` of cyclotomic induction and restriction, is the quotient of
`e(n, i) Rₙ₊₁ e(n, j)` by the corner of `Rₙ₊₁ I^Λₙ + I^Λₙ Rₙ₊₁`. Kang and Kashiwara combine this
with the Mackey decomposition `e(n, i) Rₙ₊₁ e(n, j) ≅ Rₙ e(n - 1, j) ⊗_(Rₙ₋₁) e(n - 1, i) Rₙ`,
under which the same quotient computes `FⱼEᵢ R^Λₙ`, to obtain the isomorphism `FⱼEᵢ ≅ EᵢFⱼ` for
`i ≠ j`. The Mackey decomposition itself is not proved here.

The proof expands both sides over shuffles. Modulo the left ideal, the cyclotomic factor
`a^Λ(y₁)` times any element is `a^Λ(y₁) ψ₁ ⋯ ψₙ` times an element of the image of `Rₙ ⊗ R₁`
(`exists_cyclotomicFactor_mul_eq_add`). Reflecting by the anti-involution `ω`, any element times
`a^Λ(y₁)` is, modulo the right ideal, an element of that image times `ψₙ ⋯ ψ₁ a^Λ(y₁)`.
What remains is `ψₙ ⋯ ψ₁ a^Λ(y₁) ψ₁ ⋯ ψₙ`. The two crossing words move the last strand to the
first, so cutting down by `e(n, i)` and `e(n, j)` leaves the product of the first-strand
idempotents of colours `i` and `j`, which is zero.

Everything holds over every commutative coefficient ring and for all parameters.

## Main statements

* `TauCeti.KLR.QuiverHeckeAlgebra.blockMap_e_mul_mul_blockMap_e_mem_sup`: for `i ≠ j`,
  `e(n, i) z e(n, j)` lies in `Rₙ₊₁ I^Λₙ + I^Λₙ Rₙ₊₁` for every `z` in `I^Λₙ₊₁`.
* `TauCeti.KLR.QuiverHeckeAlgebra.mkAlgHom_blockMap_e_mul_mul_blockMap_e_eq_zero_iff`: for
  `i ≠ j`, an element of the corner `e(n, i) Rₙ₊₁ e(n, j)` vanishes in `R^Λₙ₊₁` exactly when it
  lies in `Rₙ₊₁ I^Λₙ + I^Λₙ Rₙ₊₁`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. **190** (2012), proof of Theorem 5.1,
  equation (5.2).
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open MulOpposite

open scoped TensorProduct

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ}

section Reflection

variable {a n m : ℕ} {h : a + n ≤ m}

/-- Horizontal reflection carries the left partial relations to the right ones. -/
theorem unop_reverseOpEquiv_mem_blockCyclotomicRightRelations {x : QuiverHeckeAlgebra P m}
    (hx : x ∈ blockCyclotomicRelations P Λ a n m h) :
    unop (reverseOpEquiv P m x) ∈ blockCyclotomicRightRelations P Λ a n m h := by
  rw [blockCyclotomicRelations_def] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    rw [unop_reverseOpEquiv_blockMap]
    exact blockMap_mem_blockCyclotomicRightRelations P Λ a n m h
      (unop_reverseOpEquiv_mem_cyclotomicIdeal hz)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, unop_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, unop_mul]
    exact mul_mem_blockCyclotomicRightRelations P Λ a n m h hx _

/-- Horizontal reflection carries the right partial relations to the left ones. -/
theorem unop_reverseOpEquiv_mem_blockCyclotomicRelations {x : QuiverHeckeAlgebra P m}
    (hx : x ∈ blockCyclotomicRightRelations P Λ a n m h) :
    unop (reverseOpEquiv P m x) ∈ blockCyclotomicRelations P Λ a n m h := by
  rw [blockCyclotomicRightRelations_def] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    rw [unop_reverseOpEquiv_blockMap]
    exact blockMap_mem_blockCyclotomicRelations P Λ a n m h
      (unop_reverseOpEquiv_mem_cyclotomicIdeal hz)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, unop_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [MulOpposite.smul_eq_mul_unop, map_mul, unop_mul]
    exact Submodule.smul_mem _ _ hx

/-- Left multiplication by a disjoint block preserves the right partial relations. -/
theorem disjoint_blockMap_mul_mem_blockCyclotomicRightRelations {x : QuiverHeckeAlgebra P m}
    (hx : x ∈ blockCyclotomicRightRelations P Λ a n m h)
    {b l : ℕ} (h' : b + l ≤ m) (hab : a + n ≤ b ∨ b + l ≤ a)
    (z : QuiverHeckeAlgebra P l) :
    blockMap P b l m h' z * x ∈ blockCyclotomicRightRelations P Λ a n m h := by
  have hl := mul_disjoint_blockMap_mem_blockCyclotomicRelations P Λ a n m h
    (unop_reverseOpEquiv_mem_blockCyclotomicRelations hx) h' hab
    (unop (reverseOpEquiv P l z))
  simpa using unop_reverseOpEquiv_mem_blockCyclotomicRightRelations hl

end Reflection

variable {n : ℕ}

variable (Λ) in
/-- **Moving the cyclotomic factor to the first strand.** Modulo the right ideal generated by
the cyclotomic ideal of the first `n` strands, any element of `Rₙ₊₁` times the cyclotomic factor
equals an element of the image of `Rₙ ⊗ R₁` times `ψₙ ⋯ ψ₁ a^Λ(y₁)`, where `ψₙ ⋯ ψ₁` is the
reflection of the crossing word `ψ₁ ⋯ ψₙ`. -/
theorem exists_mul_cyclotomicFactor_eq_add (b : QuiverHeckeAlgebra P (n + 1)) :
    ∃ r ∈ blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega), ∃ c ∈ (concat P n 1).range,
      b * cyclotomicFactor P Λ n =
        r + c * unop (reverseOpEquiv P (n + 1) (resolutionCrossingWord P n)) *
          cyclotomicFactor P Λ n := by
  obtain ⟨l, hl, c, hc, hb⟩ :=
    exists_cyclotomicFactor_mul_eq_add Λ (unop (reverseOpEquiv P (n + 1) b))
  refine ⟨_, unop_reverseOpEquiv_mem_blockCyclotomicRightRelations hl, _,
    unop_reverseOpEquiv_mem_range_concat hc, ?_⟩
  simpa [mul_assoc] using congrArg (fun t ↦ unop (reverseOpEquiv P (n + 1) t)) hb

/-- Placements on the last strand commute with the image of `Rₙ ⊗ R₁`, since `R₁` is
commutative. -/
private theorem commute_blockMap_last_of_mem_range_concat (b : QuiverHeckeAlgebra P 1)
    {c : QuiverHeckeAlgebra P (n + 1)} (hc : c ∈ (concat P n 1).range) :
    Commute (blockMap P n 1 (n + 1) (by omega) b) c := by
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp hc
  clear hc
  induction x using TensorProduct.inductionOn with
  | tmul z w =>
    rw [concat_tmul]
    refine Commute.mul_right (commute_blockMap _ _ (by omega) z b).symm ?_
    rw [commute_iff_eq, ← map_mul, ← map_mul, (commute_oneStrand b w).eq]
  | add x x' hx hx' =>
    rw [map_add]
    exact hx.add_right hx'

/-- The first-strand idempotent moves through the crossing word to the last strand. -/
private theorem blockMap_first_e_mul_resolutionCrossingWord (i : Fin 1 → I) :
    blockMap P 0 1 (n + 1) (by omega) (e i) * resolutionCrossingWord P n =
      resolutionCrossingWord P n * blockMap P n 1 (n + 1) (by omega) (e i) :=
  blockMap_e_mul_resolutionCrossingWord (by omega) (by omega) i fun r ↦ by
    rw [Fin.fin_one_eq_zero r]
    exact finRotate_last'

/-- The last-strand idempotent moves through the reflected crossing word to the first strand. -/
private theorem blockMap_last_e_mul_reflect_resolutionCrossingWord (i : Fin 1 → I) :
    blockMap P n 1 (n + 1) (by omega) (e i) *
        unop (reverseOpEquiv P (n + 1) (resolutionCrossingWord P n)) =
      unop (reverseOpEquiv P (n + 1) (resolutionCrossingWord P n)) *
        blockMap P 0 1 (n + 1) (by omega) (e i) := by
  simpa using (congrArg (fun t ↦ unop (reverseOpEquiv P (n + 1) t))
    (blockMap_first_e_mul_resolutionCrossingWord (P := P) (n := n) i)).symm

/-- The two-sided products of the cyclotomic factor, cut down by distinct last colours. -/
private theorem blockMap_e_mul_mul_cyclotomicFactor_mul_mem_sup {i j : I} (hij : i ≠ j)
    (u v : QuiverHeckeAlgebra P (n + 1)) :
    blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * (u * cyclotomicFactor P Λ n * v) *
        blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) ∈
      (blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k ⊔
        (blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k := by
  obtain ⟨l, hl, c, hc, hv⟩ := exists_cyclotomicFactor_mul_eq_add Λ v
  obtain ⟨r, hr, c', hc', hu⟩ := exists_mul_cyclotomicFactor_eq_add Λ u
  set x := cyclotomicFactor P Λ n
  set W := resolutionCrossingWord P n
  set W' := unop (reverseOpEquiv P (n + 1) W)
  set ei := blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i)
  set ej := blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)
  set fi := blockMap P 0 1 (n + 1) (by omega) (e fun _ ↦ i)
  set fj := blockMap P 0 1 (n + 1) (by omega) (e fun _ ↦ j)
  have hsplit : u * x * v = u * l + r * (W * c) + c' * W' * x * (W * c) := by
    rw [mul_assoc u, hv, mul_add, ← mul_assoc u, ← mul_assoc u, hu]
    noncomm_ring
  -- The last summand vanishes: the crossing words turn the last-strand idempotents into
  -- orthogonal first-strand idempotents, which commute with the cyclotomic factor.
  have hzero : ei * (c' * W' * x * (W * c)) * ej = 0 := by
    have hc'c (t : QuiverHeckeAlgebra P (n + 1)) : ei * (c' * t) = c' * (ei * t) := by
      rw [← mul_assoc, (commute_blockMap_last_of_mem_range_concat _ hc').eq, mul_assoc]
    have hW' (t : QuiverHeckeAlgebra P (n + 1)) : ei * (W' * t) = W' * (fi * t) := by
      rw [← mul_assoc, blockMap_last_e_mul_reflect_resolutionCrossingWord, mul_assoc]
    have hWj (t : QuiverHeckeAlgebra P (n + 1)) : W * (ej * t) = fj * (W * t) := by
      rw [← mul_assoc, ← blockMap_first_e_mul_resolutionCrossingWord, mul_assoc]
    have hxi (t : QuiverHeckeAlgebra P (n + 1)) : fi * (x * t) = x * (fi * t) := by
      rw [← mul_assoc, (commute_cyclotomicFactor_blockMap_e _ _).symm.eq, mul_assoc]
    have hfirst (t : QuiverHeckeAlgebra P (n + 1)) : fi * (fj * t) = 0 := by
      rw [← mul_assoc, ← map_mul, e_mul_e, ite_eq_right fun h ↦ absurd (congrFun h 0) hij,
        map_zero, zero_mul]
    simp only [mul_assoc]
    rw [← (commute_blockMap_last_of_mem_range_concat _ hc).eq, hWj, hc'c, hW', hxi, hfirst,
      mul_zero, mul_zero, mul_zero]
  have hL : ei * (u * l) * ej ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
    rw [← mul_assoc]
    exact mul_disjoint_blockMap_mem_blockCyclotomicRelations P Λ 0 n (n + 1) _
      (Submodule.smul_mem _ (ei * u) hl) (b := n) (l := 1) _ (.inl (by omega)) _
  have hR : ei * (r * (W * c)) * ej ∈
      blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega) := by
    rw [← mul_assoc]
    exact mul_mem_blockCyclotomicRightRelations P Λ 0 n (n + 1) _
      (mul_mem_blockCyclotomicRightRelations P Λ 0 n (n + 1) _
        (disjoint_blockMap_mul_mem_blockCyclotomicRightRelations hr (b := n) (l := 1) _
          (.inl (by omega)) _) _) _
  rw [hsplit, mul_add, mul_add, add_mul, add_mul, hzero, add_zero]
  exact add_mem (Submodule.mem_sup_left hL) (Submodule.mem_sup_right hR)

/-- **The cyclotomic ideal between distinct last colours.** For colours `i ≠ j`, cutting an
element of the cyclotomic ideal `I^Λₙ₊₁` down by the last-colour idempotents `e(n, i)` on the
left and `e(n, j)` on the right gives an element of `Rₙ₊₁ I^Λₙ + I^Λₙ Rₙ₊₁`, the sum of the
left and right ideals generated by the cyclotomic ideal of the first `n` strands. -/
theorem blockMap_e_mul_mul_blockMap_e_mem_sup {i j : I} (hij : i ≠ j)
    {z : QuiverHeckeAlgebra P (n + 1)} (hz : z ∈ cyclotomicIdeal P (n + 1) Λ) :
    blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * z *
        blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) ∈
      (blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k ⊔
        (blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k := by
  suffices h : ∀ u v, blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * (u * z * v) *
      blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) ∈
        (blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k ⊔
          (blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k by
    simpa using h 1 1
  rw [cyclotomicIdeal_def] at hz
  induction hz using TwoSidedIdeal.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, c, rfl⟩ := hz
    obtain rfl : r = 0 := Fin.ext hr
    intro u v
    rw [← cyclotomicFactor_mul_e, ← mul_assoc u, mul_assoc _ (e c)]
    exact blockMap_e_mul_mul_cyclotomicFactor_mul_mem_sup hij u (e c * v)
  | zero => simp
  | add z z' _ _ hz hz' =>
    intro u v
    rw [mul_add, add_mul, mul_add, add_mul]
    exact add_mem (hz u v) (hz' u v)
  | neg z _ hz =>
    intro u v
    rw [mul_neg, neg_mul, mul_neg, neg_mul]
    exact neg_mem (hz u v)
  | left_absorb w z _ hz =>
    intro u v
    simpa only [mul_assoc] using hz (u * w) v
  | right_absorb z w _ hz =>
    intro u v
    simpa only [mul_assoc] using hz u (z * v)

/-- **The corner `e(n, i) R^Λₙ₊₁ e(n, j)` for distinct colours.** For colours `i ≠ j`, an element
of the corner `e(n, i) Rₙ₊₁ e(n, j)` vanishes in the cyclotomic quotient `R^Λₙ₊₁` exactly when it
lies in `Rₙ₊₁ I^Λₙ + I^Λₙ Rₙ₊₁`, the sum of the left and right ideals generated by the cyclotomic
ideal of the first `n` strands. -/
theorem mkAlgHom_blockMap_e_mul_mul_blockMap_e_eq_zero_iff {i j : I} (hij : i ≠ j)
    (x : QuiverHeckeAlgebra P (n + 1)) :
    CyclotomicQuiverHeckeAlgebra.mkAlgHom (Λ := Λ)
        (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * x *
          blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)) = 0 ↔
      blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * x *
          blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) ∈
        (blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k ⊔
          (blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem := blockMap_e_mul_mul_blockMap_e_mem_sup hij
      ((CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff _).mp hx)
    have hidem (c : I) : blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ c) *
        blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ c) =
          blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ c) := by
      simp only [← map_mul, e_mul_e, ↓reduceIte]
    have hcut : blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) *
        (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * x *
          blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)) *
          blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) =
        blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) *
          blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * x *
          (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) *
            blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)) := by
      noncomm_ring
    rwa [hcut, hidem, hidem] at hmem
  · obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hx
    rw [← hst, map_add, mkAlgHom_eq_zero_of_mem_blockCyclotomicRelations P Λ _ hs,
      mkAlgHom_eq_zero_of_mem_blockCyclotomicRightRelations P Λ _ ht, add_zero]

end TauCeti.KLR.QuiverHeckeAlgebra
