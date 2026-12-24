/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Span.Basic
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
  rw [basisOfReducedWords_apply, e_mul_word_mul_e, hprod]

variable (i j : Fin n → I)

private theorem span_cornerNormalForms :
    Submodule.span k (Set.range (fun x : {w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} ×
        (Fin n →₀ ℕ) ↦ basisOfReducedWords P n ω hω hprod (x.1, x.2, i))) =
      cornerSubmodule k (e (P := P) j) (e i) := by
  classical
  let b := basisOfReducedWords P n ω hω hprod
  let incl (x : {w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} × (Fin n →₀ ℕ)) :=
    (x.1.val, x.2, i)
  rw [cornerSubmodule_def, b.range_eq_span_comp,
    Submodule.span_range_eq_span_range_comp_of_eq_zero incl]
  · congr 2
    funext x
    simp only [Function.comp_apply, LinearMap.mulLeftRight_apply, b, incl,
      e_mul_basisOfReducedWords_mul_e, x.1.property, and_self, ite_true]
  · rintro ⟨w, a, c⟩ h
    simp only [Function.comp_apply, LinearMap.mulLeftRight_apply, b,
      e_mul_basisOfReducedWords_mul_e]
    apply ite_eq_right
    rintro ⟨hw, rfl⟩
    exact h ⟨(⟨w, hw⟩, a), rfl⟩

/-- The normal forms with source `i` and target `j`, for any chosen reduced words, form a basis
of the two-sided sequence corner `e(j) Rₙ e(i)`. -/
def sequenceCornerBasis :
    Module.Basis ({w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} × (Fin n →₀ ℕ)) k
      (cornerSubmodule k (e (P := P) j) (e i)) :=
  Module.Basis.ofSpanEq ((basisOfReducedWords P n ω hω hprod).linearIndependent.comp
    (fun x : {w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} × (Fin n →₀ ℕ) ↦
      (x.1.val, x.2, i))
    (fun _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (Prod.fst ∘ Prod.snd) h)))
    (span_cornerNormalForms P ω hω hprod i j)

/-- The corner basis vector is the normal form indexed by its permutation, exponents and
source sequence. -/
@[simp]
theorem coe_sequenceCornerBasis_apply
    (x : {w : Equiv.Perm (Fin n) // j ∘ ⇑w = i} × (Fin n →₀ ℕ)) :
    ↑(sequenceCornerBasis P ω hω hprod i j x) =
      basisOfReducedWords P n ω hω hprod (x.1, x.2, i) :=
  Module.Basis.coe_ofSpanEq _ _ x

end TauCeti.KLR.QuiverHeckeAlgebra
