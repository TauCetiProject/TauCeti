/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Polynomial.Content.Representation
import TauCeti.RepresentationTheory.KLR.Basis

/-!
# The polynomial representation for arbitrary colour sets

The fixed-content quiver Hecke algebra acts on polynomial families indexed by the sequences
of its content in the original colour type. Only the colours in the support of the content
enter the action. Choosing an order on that support supplies crossing factors for which the
action is faithful over every commutative coefficient ring.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3 and Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

namespace QuiverHeckeAlgebra

variable {I k J : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {ν : I →₀ ℕ} {n : ℕ}
  (F : I → I → MvPolynomial (Fin 2) k)
  (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
  (hn : ν.degree = n) (s : J ≃ {i : Fin n → I // content i = ν})

private def reindexedPolynomialRepresentation :
    (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner →ₐ[k]
      Module.End k (J → MvPolynomial (Fin n) k) := by
  subst n
  let E := LinearEquiv.piCongrLeft' k (fun _ : Seq ν => MvPolynomial (Fin ν.degree) k)
    (Seq.equivSubtypeContent.trans s.symm)
  exact (E.conjAlgEquiv k).toAlgHom.comp (contentPolynomialRepresentation P ν F hF)

private theorem reindexedPolynomialRepresentation_apply
    (a : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner)
    (f : J → MvPolynomial (Fin n) k) (j : J) :
    reindexedPolynomialRepresentation F hF hn s a f j =
      polynomialRepresentation P n F hF a.val (Function.extend (fun x => (s x).val) f 0)
        (s j).val := by
  subst n
  rw [reindexedPolynomialRepresentation]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.piCongrLeft'_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, contentPolynomialRepresentation_apply,
    Seq.coe_equivSubtypeContent_symm_apply]
  apply congrArg (fun g => QuiverHeckeAlgebra.polynomialRepresentation P ν.degree F hF a.val g
    (s j).val)
  funext i
  by_cases hi : content i = ν
  · let j' := s.symm ⟨i, hi⟩
    have hj' : (s j').val = i := congrArg Subtype.val (s.apply_symm_apply ⟨i, hi⟩)
    have h₁ := Seq.coe_injective.extend_apply
      ((LinearEquiv.piCongrLeft' k (fun _ : Seq ν => MvPolynomial (Fin ν.degree) k)
        (Seq.equivSubtypeContent.trans s.symm)).symm f) 0 (Seq.equivSubtypeContent.symm ⟨i, hi⟩)
    have hs : Function.Injective (fun x => (s x).val) :=
      Subtype.val_injective.comp s.injective
    have h₂ := hs.extend_apply f
      (0 : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) j'
    rw [Seq.coe_equivSubtypeContent_symm_apply, LinearEquiv.piCongrLeft'_symm_apply,
      Equiv.piCongrLeft'_symm, Equiv.piCongrLeft'_apply, Equiv.symm_symm, Equiv.trans_apply,
      Equiv.apply_symm_apply] at h₁
    exact h₁.trans ((by simpa only [hj'] using h₂ : _ = f j').symm)
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hi a.content_coe),
      Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hi (s a).property)]

private theorem reindexedPolynomialRepresentation_injective
    (h : Function.Injective (polynomialRepresentation P n F hF)) :
    Function.Injective (reindexedPolynomialRepresentation F hF hn s) := by
  subst n
  exact (LinearEquiv.conjAlgEquiv k _).injective.comp
    (contentPolynomialRepresentation_injective P ν F hF h)

end QuiverHeckeAlgebra

namespace ContentQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)
  (F : ν.support → ν.support → MvPolynomial (Fin 2) k)
  (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i.val j.val)

/-- The polynomial action of `R(ν)` on the sequences of content `ν` in the original colour
type. The factorization is specified only on the finite support of `ν`. -/
def polynomialRepresentation :
    ContentQuiverHeckeAlgebra P ν →ₐ[k]
      Module.End k (Seq ν → MvPolynomial (Fin ν.degree) k) :=
  reindexedPolynomialRepresentation F
    (fun i j hij => (hF i j hij).trans
      (P.Q_restrict (Function.Embedding.subtype (· ∈ ν.support)) i j).symm)
    (ν.degree_subtypeDomain_of_support_subset (· ∈ ν.support) (fun _ h => h))
    (Seq.supportSeqEquiv ν)

/-- On polynomial families the supported action extends by zero to all support-valued
sequences, applies the strand-algebra action, and reads the components of content `ν`. -/
theorem polynomialRepresentation_apply (a : ContentQuiverHeckeAlgebra P ν)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) (j : Seq ν) :
    polynomialRepresentation P ν F hF a f j =
      QuiverHeckeAlgebra.polynomialRepresentation
        (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree F
        (fun i l hil => (hF i l hil).trans
          (P.Q_restrict (Function.Embedding.subtype (· ∈ ν.support)) i l).symm)
        a.val (Function.extend (fun i => (Seq.supportSeqEquiv ν i).val) f 0)
          (Seq.supportSeqEquiv ν j).val :=
  reindexedPolynomialRepresentation_apply _ _ _ _ _ _ _

local notation "eν" =>
  isIdempotentElem_contentIdempotent
    (P := P.restrict (Function.Embedding.subtype (· ∈ ν.support))) (n := ν.degree)
    (ν.subtypeDomain (· ∈ ν.support))

private theorem polynomialRepresentation_compress_apply
    (a : QuiverHeckeAlgebra (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) (j : Seq ν) :
    polynomialRepresentation P ν F hF ((eν).compress a) f j =
      QuiverHeckeAlgebra.polynomialRepresentation
        (P.restrict (Function.Embedding.subtype (· ∈ ν.support))) ν.degree F
        (fun i l hil => (hF i l hil).trans
          (P.Q_restrict (Function.Embedding.subtype (· ∈ ν.support)) i l).symm)
        a (Function.extend (fun i => (Seq.supportSeqEquiv ν i).val) f 0)
          (Seq.supportSeqEquiv ν j).val := by
  rw [polynomialRepresentation_apply,
    (eν).val_compress_of_commute ((isMulCentral_contentIdempotent _).comm a),
    map_mul, mul_apply_eq_comp, polynomialRepresentation_contentIdempotent_apply,
    (Seq.supportSeqEquiv ν j).property, ite_eq_left rfl]

/-- A sequence idempotent projects onto its own fixed-content polynomial summand. -/
@[simp]
theorem polynomialRepresentation_e_apply (i : Seq ν)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    polynomialRepresentation P ν F hF
        ((eν).compress (e (fun r => ⟨i r, i.apply_mem_support r⟩))) f =
      Pi.single i (f i) := by
  rw [← Seq.val_supportSeqEquiv_apply ν i]
  funext j
  have hs : Function.Injective (fun x => (Seq.supportSeqEquiv ν x).val) :=
    Subtype.val_injective.comp (Seq.supportSeqEquiv ν).injective
  rw [polynomialRepresentation_compress_apply, QuiverHeckeAlgebra.polynomialRepresentation_e_apply,
    hs.extend_apply]
  simp only [Pi.single_apply, hs.eq_iff]

/-- A dot acts by multiplication by its strand variable on every summand. -/
@[simp]
theorem polynomialRepresentation_y_apply (r : Fin ν.degree)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    polynomialRepresentation P ν F hF ((eν).compress (y r)) f = fun i => X r * f i := by
  funext j
  have hs : Function.Injective (fun x => (Seq.supportSeqEquiv ν x).val) :=
    Subtype.val_injective.comp (Seq.supportSeqEquiv ν).injective
  rw [polynomialRepresentation_compress_apply, QuiverHeckeAlgebra.polynomialRepresentation_y_apply,
    Pi.smul_apply, smul_eq_mul, hs.extend_apply]

/-- A crossing reads the polynomial from the sequence with the adjacent colours exchanged and
applies the corresponding polynomial crossing. For equal colours this is minus Demazure. -/
@[simp]
theorem polynomialRepresentation_psi_apply (r : Fin (ν.degree - 1))
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) (j : Seq ν) :
    polynomialRepresentation P ν F hF ((eν).compress (psi r)) f j =
      polynomialCrossing F ((Seq.supportSeqEquiv ν j).val (strandSucc r))
        ((Seq.supportSeqEquiv ν j).val (strand r)) (strand_ne_strandSucc r)
        (f (Seq.swap (strand r) (strandSucc r) j)) := by
  have hs : Function.Injective (fun x => (Seq.supportSeqEquiv ν x).val) :=
    Subtype.val_injective.comp (Seq.supportSeqEquiv ν).injective
  have hswap : (Seq.supportSeqEquiv ν j).val ∘ transposition r =
      (Seq.supportSeqEquiv ν (Seq.swap (strand r) (strandSucc r) j)).val := by
    funext a
    apply Subtype.ext
    simp [Seq.swap_apply, transposition_eq_swap]
  rw [polynomialRepresentation_compress_apply,
    QuiverHeckeAlgebra.polynomialRepresentation_psi_apply, hswap, hs.extend_apply]

/-- For any order on the finite support, the ordered factorization gives a faithful
polynomial representation, including over rings with zero divisors. -/
theorem polynomialRepresentation_crossingFactor_injective [LinearOrder ν.support] :
    Function.Injective (polynomialRepresentation P ν
      (P.restrict (Function.Embedding.subtype (· ∈ ν.support))).crossingFactor
      (fun i j _ =>
        (Parameters.crossingFactor_mul_rename_swap _ i j).trans
          (P.Q_restrict (Function.Embedding.subtype (· ∈ ν.support)) i j))) := by
  unfold polynomialRepresentation
  apply reindexedPolynomialRepresentation_injective
  exact QuiverHeckeAlgebra.polynomialRepresentation_crossingFactor_injective _ _

/-- Every fixed-content quiver Hecke algebra has a faithful action on its polynomial families,
obtained by choosing an order on the support of the content. -/
theorem exists_injective_polynomialRepresentation :
    ∃ (G : ν.support → ν.support → MvPolynomial (Fin 2) k)
      (hG : ∀ i j, i ≠ j → G i j * rename (Equiv.swap 0 1) (G j i) = P.Q i.val j.val),
      Function.Injective (polynomialRepresentation P ν G hG) := by
  let := LinearOrder.lift' ν.support.equivFin ν.support.equivFin.injective
  exact ⟨_, _, polynomialRepresentation_crossingFactor_injective P ν⟩

end ContentQuiverHeckeAlgebra

end TauCeti.KLR
