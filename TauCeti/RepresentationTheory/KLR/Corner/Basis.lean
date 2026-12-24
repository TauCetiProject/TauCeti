/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RepresentationTheory.KLR.Grading

/-!
# Bases of sequence corners of quiver Hecke algebras

The corner `e(j) Rₙ e(i)` has the basis of normal forms `ψ_(ω w) y^a e(i)` for permutations
`w` with `j ∘ w = i`. The proof applies the corner projection to the basis theorem of Khovanov
and Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.3. It works
over any commutative coefficient ring and for any choice of reduced expressions `ω`. If the
sequences have content `ν`, this is also their corner in the content block `R(ν)`.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

variable (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
  (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
  (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)

variable {P} in
/-- Cutting a normal form down by two sequence idempotents selects its source and target. -/
theorem e_mul_basisOfReducedWords_mul_e (i j : Fin n → I)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :
    e j * basisOfReducedWords P n ω hω hprod x * e i =
      if j ∘ ⇑x.1 = x.2.2 ∧ x.2.2 = i then basisOfReducedWords P n ω hω hprod x else 0 := by
  classical
  rw [basisOfReducedWords_apply]
  let c := j ∘ ⇑x.1
  let d := orderedProdEval (y (P := P)) (monomial x.2.1 (1 : k))
  let b := ((ω x.1).map (psi (P := P))).prod
  have hm : e j * b = b * e c := by
    simpa only [b, c, hprod] using e_mul_psi_prod_wordProd (P := P) (ω x.1) j
  calc
    _ = (e j * b) * d * e x.2.2 * e i := by simp only [b, d, mul_assoc]
    _ = (b * d) * (e c * e x.2.2) * e i := by
      rw [hm, mul_assoc b, (commute_e_orderedProdEval_y c _).eq]
      simp only [d, mul_assoc]
    _ = _ := by
      rw [e_mul_e c x.2.2]
      dsimp only [c]
      by_cases hl : j ∘ ⇑x.1 = x.2.2
      · by_cases hr : x.2.2 = i <;> simp [hl, hr, b, d, mul_assoc, e_mul_e]
      · simp [hl]

variable (i j : Fin n → I)

private theorem span_cornerNormalForms :
    Submodule.span k (Set.range (fun x : {w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} ×
        (Fin n →₀ ℕ) ↦ basisOfReducedWords P n ω hω hprod (x.1, x.2, i))) =
      cornerSubmodule k (e (P := P) j) (e i) := by
  classical
  let b := basisOfReducedWords P n ω hω hprod
  rw [cornerSubmodule_def, ← Submodule.map_top, ← b.span_eq, Submodule.map_span,
    ← Set.range_comp]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    refine Submodule.subset_span ⟨(x.1, x.2, i), ?_⟩
    simp only [Function.comp_apply, LinearMap.mulLeftRight_apply,
      e_mul_basisOfReducedWords_mul_e, x.1.property, and_self, ite_true, b]
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨w, a, c⟩, rfl⟩
    simp only [Function.comp_apply, LinearMap.mulLeftRight_apply, b,
      e_mul_basisOfReducedWords_mul_e]
    split
    · rename_i h
      obtain ⟨hw, rfl⟩ := h
      exact Submodule.subset_span ⟨(⟨w, hw⟩, a), rfl⟩
    · exact Submodule.zero_mem _

/-- The normal forms with source `i` and target `j`, for any chosen reduced words, form a basis
of the two-sided sequence corner `e(j) Rₙ e(i)`. -/
def sequenceCornerBasis :
    Module.Basis ({w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} × (Fin n →₀ ℕ)) k
      (cornerSubmodule k (e (P := P) j) (e i)) :=
  (Module.Basis.span ((basisOfReducedWords P n ω hω hprod).linearIndependent.comp
    (fun x : {w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} × (Fin n →₀ ℕ) ↦
      (x.1.val, x.2, i))
    (fun _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (Prod.fst ∘ Prod.snd) h)))).map
    (LinearEquiv.ofEq _ _ (span_cornerNormalForms P ω hω hprod i j))

/-- The corner basis vector is the normal form indexed by its permutation, exponents and
source sequence. -/
@[simp]
theorem coe_sequenceCornerBasis_apply
    (x : {w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} × (Fin n →₀ ℕ)) :
    ↑(sequenceCornerBasis P ω hω hprod i j x) =
      basisOfReducedWords P n ω hω hprod (x.1, x.2, i) := by
  simp only [sequenceCornerBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply, Function.comp_apply]

end TauCeti.KLR.QuiverHeckeAlgebra
