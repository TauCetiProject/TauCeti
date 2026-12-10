/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RepresentationTheory.KLR.Symmetries

/-!
# The anti-involution of a cyclotomic quiver Hecke algebra

The anti-involution `ω` of the quiver Hecke algebra, `QuiverHeckeAlgebra.reverseOpEquiv`, fixes
every sequence idempotent, dot and crossing. It sends a generator `y₁ ^ Λ(i₁) e(i)` of the
cyclotomic ideal to `e(i) y₁ ^ Λ(i₁)`, which is the same element because dots commute with
sequence idempotents. So `ω` preserves the cyclotomic ideal of every weight `Λ`, and descends
to an anti-involution `CyclotomicQuiverHeckeAlgebra.reverseOpEquiv` of `R^Λ`, bundled as an
algebra equivalence `R^Λ ≃ₐ[k] (R^Λ)ᵐᵒᵖ`. This holds over every commutative ring and for all
parameters.

The anti-involution `ω` preserves the coloured word spans of each degree
(`QuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece_iff`), so the descended
anti-involution preserves the homogeneous pieces of the cyclotomic quotient
(`CyclotomicQuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece_iff`).

Since `ω` fixes every sequence idempotent, it turns a right ideal `e R^Λ` into the left ideal
`R^Λ e`, and turns statements about right `R^Λ`-modules into statements about left ones.

The strand reversal `QuiverHeckeAlgebra.strandRevEquiv` does not descend in the same way: it
moves the cyclotomic relation from the first strand to the last.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients and the use of the
  anti-involution `ψ` (their notation) to pass between left and right modules.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the anti-involution.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open MulOpposite QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

/-- The reflection `ω` of representatives, read in the opposite cyclotomic quotient. -/
private def reverseOpHom :
    CyclotomicQuiverHeckeAlgebra P n Λ →ₐ[k] (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ :=
  lift ((AlgHom.op mkAlgHom).comp (QuiverHeckeAlgebra.reverseOpEquiv P n).toAlgHom)
    fun r hr i => by
      rw [← map_pow, ← map_mul, AlgHom.comp_apply, AlgHom.op_apply_apply, op_eq_zero_iff,
        AlgEquiv.coe_toAlgHom, map_mul, map_pow, QuiverHeckeAlgebra.reverseOpEquiv_y,
        QuiverHeckeAlgebra.reverseOpEquiv_e, ← op_pow, ← op_mul, unop_op,
        ← ((commute_y_e r i).pow_left _).eq, mkAlgHom_eq_zero_iff]
      exact y_pow_mul_e_mem_cyclotomicIdeal Λ r hr i

private theorem reverseOpHom_mkAlgHom (a : QuiverHeckeAlgebra P n) :
    reverseOpHom (Λ := Λ) (mkAlgHom a) =
      op (mkAlgHom (unop (QuiverHeckeAlgebra.reverseOpEquiv P n a))) := by
  simp [reverseOpHom, AlgHom.op_apply_apply]

private theorem reverseOpHom_comp_self :
    (AlgHom.opComm (reverseOpHom (P := P) (n := n) (Λ := Λ))).comp reverseOpHom =
      AlgHom.id k _ :=
  hom_ext (AlgHom.ext fun a => by simp [AlgHom.opComm_apply_apply, reverseOpHom_mkAlgHom])

variable (P n Λ) in
/-- The anti-involution `ω` of the cyclotomic quotient `R^Λ`, fixing the images of every
sequence idempotent, dot and crossing, bundled as an algebra equivalence with the opposite
algebra. It is induced by `QuiverHeckeAlgebra.reverseOpEquiv`. -/
def reverseOpEquiv :
    CyclotomicQuiverHeckeAlgebra P n Λ ≃ₐ[k] (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom reverseOpHom (AlgHom.opComm reverseOpHom)
    (AlgHom.ext fun a => unop_injective <| by
      simpa [AlgHom.opComm_apply_apply] using
        AlgHom.congr_fun (reverseOpHom_comp_self (P := P) (n := n) (Λ := Λ)) (unop a))
    reverseOpHom_comp_self

/-- The cyclotomic anti-involution is computed on representatives by the anti-involution of
the quiver Hecke algebra. -/
@[simp]
theorem reverseOpEquiv_mkAlgHom (a : QuiverHeckeAlgebra P n) :
    reverseOpEquiv P n Λ (mkAlgHom a) =
      op (mkAlgHom (unop (QuiverHeckeAlgebra.reverseOpEquiv P n a))) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseOpHom_mkAlgHom]

/-- Swapping the opposite algebra across the cyclotomic anti-involution gives its inverse. -/
@[simp]
theorem reverseOpEquiv_opComm :
    AlgEquiv.opComm (reverseOpEquiv P n Λ) = (reverseOpEquiv P n Λ).symm :=
  AlgEquiv.ext fun _ => by
    simp [reverseOpEquiv, AlgEquiv.opComm_apply_apply, AlgEquiv.ofAlgHom_symm,
      AlgEquiv.ofAlgHom_apply, AlgHom.opComm_apply_apply]

/-- The inverse equivalence is the cyclotomic anti-involution read in the opposite algebra. -/
@[simp]
theorem reverseOpEquiv_symm_apply (x : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :
    (reverseOpEquiv P n Λ).symm x = unop (reverseOpEquiv P n Λ (unop x)) := by
  rw [← reverseOpEquiv_opComm, AlgEquiv.opComm_apply_apply]

/-- Applying the cyclotomic anti-involution twice restores the original element. -/
@[simp]
theorem reverseOpEquiv_unop_reverseOpEquiv (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    reverseOpEquiv P n Λ (unop (reverseOpEquiv P n Λ x)) = op x := by
  simpa only [reverseOpEquiv_symm_apply, unop_op] using
    (reverseOpEquiv P n Λ).apply_symm_apply (op x)

/-- The cyclotomic anti-involution preserves the homogeneous piece of each degree, for all
parameters. -/
theorem unop_reverseOpEquiv_mem_gradedPiece {d : ℤ} {x : CyclotomicQuiverHeckeAlgebra P n Λ}
    (hx : x ∈ gradedPiece P n Λ d) : unop (reverseOpEquiv P n Λ x) ∈ gradedPiece P n Λ d := by
  obtain ⟨a, ha, rfl⟩ := mem_gradedPiece_iff.mp hx
  simpa using mkAlgHom_mem_gradedPiece (Λ := Λ)
    (QuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece ha)

/-- The cyclotomic anti-involution preserves and reflects membership in each homogeneous
piece. It is not a simp lemma: `mem_gradedPiece_iff` already unfolds both sides to quiver Hecke
representatives. -/
theorem unop_reverseOpEquiv_mem_gradedPiece_iff {d : ℤ}
    {x : CyclotomicQuiverHeckeAlgebra P n Λ} :
    unop (reverseOpEquiv P n Λ x) ∈ gradedPiece P n Λ d ↔ x ∈ gradedPiece P n Λ d := by
  refine ⟨fun hx => ?_, unop_reverseOpEquiv_mem_gradedPiece⟩
  simpa using unop_reverseOpEquiv_mem_gradedPiece hx

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
