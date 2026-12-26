/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Restrict.Basic
public import TauCeti.RepresentationTheory.KLR.Polynomial.Content.Representation

/-!
# The polynomial representation for arbitrary colour sets

The fixed-content quiver Hecke algebra acts on polynomial families indexed by the sequences
of its content in the original colour type. Only the colours in the support of the content
enter the action. Every factorization on that support gives a faithful action over any
commutative coefficient ring.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3 and Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

open Sym (content)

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
  let E := LinearEquiv.funCongrLeft k (MvPolynomial (Fin ν.degree) k)
    (s.trans Seq.equivSubtypeContent.symm)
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
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Equiv.trans_apply, contentPolynomialRepresentation_apply,
    Seq.coe_equivSubtypeContent_symm_apply]
  let e : J ≃ Seq ν := s.trans Seq.equivSubtypeContent.symm
  have he : (fun x => (s x).val) = (fun i : Seq ν => (i : Fin ν.degree → I)) ∘ e := by
    funext x
    exact (Seq.coe_equivSubtypeContent_symm_apply (s x)).symm
  have hext : Function.extend e f
      ((0 : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) ∘
        (fun i : Seq ν => (i : Fin ν.degree → I))) =
      f ∘ e.symm := funext (Equiv.extend_apply _ _)
  have hinv : (LinearEquiv.funCongrLeft k (MvPolynomial (Fin ν.degree) k) e).symm f =
      f ∘ e.symm := by
    funext x
    simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, Function.comp_apply]
  rw [he, e.injective.extend_comp Seq.coe_injective, hext, hinv]

private theorem reindexedPolynomialRepresentation_injective :
    Function.Injective (reindexedPolynomialRepresentation F hF hn s) := by
  subst n
  exact (LinearEquiv.conjAlgEquiv k _).injective.comp
    (contentPolynomialRepresentation_injective P ν F hF)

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

/-- Compression restricts the action of a support-coloured strand element to the
fixed-content polynomial summands. -/
theorem polynomialRepresentation_compress_apply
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
        ((eν).compress (e i.toSupport)) f =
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
      polynomialCrossing F (j.toSupport (strandSucc r)) (j.toSupport (strand r))
        (strand_ne_strandSucc r)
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
  simp only [Seq.val_supportSeqEquiv_apply]

/-- For finite colours, the supported action agrees with the corner action under
`algEquivCorner` when the crossing factors are restricted from the ambient colour type. -/
theorem contentPolynomialRepresentation_algEquivCorner [Fintype I]
    (G : I → I → MvPolynomial (Fin 2) k)
    (hG : ∀ i j, i ≠ j → G i j * rename (Equiv.swap 0 1) (G j i) = P.Q i j)
    (a : ContentQuiverHeckeAlgebra P ν) :
    contentPolynomialRepresentation P ν G hG (algEquivCorner P ν a) =
      polynomialRepresentation P ν (fun i j => G i.val j.val)
        (fun i j hij => hG i.val j.val (Subtype.val_injective.ne hij)) a := by
  let c := (eν).compressAlgHom k (isMulCentral_contentIdempotent _)
  let ρ := polynomialRepresentation P ν (fun i j => G i.val j.val)
    (fun i j hij => hG i.val j.val (Subtype.val_injective.ne hij))
  let ρ' := (contentPolynomialRepresentation P ν G hG).comp (algEquivCorner P ν).toAlgHom
  have h : ρ'.comp c = ρ.comp c := by
    apply QuiverHeckeAlgebra.hom_ext
    · intro i
      refine LinearMap.ext fun f => ?_
      funext j
      simp only [ρ', ρ, c, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        IsIdempotentElem.compressAlgHom_apply, algEquivCorner_compress_e,
        contentPolynomialRepresentation_compress_apply, polynomialRepresentation_compress_apply,
        QuiverHeckeAlgebra.polynomialRepresentation_e_apply, Pi.single_apply]
      let j' := (Seq.supportSeqEquiv ν j).val
      have hcoe : Subtype.val ∘ j' = (j : Fin ν.degree → I) := by
        funext r
        simp only [j', Function.comp_apply, Seq.val_supportSeqEquiv_apply, Seq.coe_toSupport_apply]
      have he : (j : Fin ν.degree → I) = Subtype.val ∘ i ↔ j' = i := by
        rw [← hcoe]
        exact Subtype.val_injective.comp_left.eq_iff
      by_cases hi : j' = i
      · rw [ite_eq_left (he.mpr hi), ite_eq_left hi, ← hi, hcoe]
        have hs : Function.Injective (fun x => (Seq.supportSeqEquiv ν x).val) :=
          Subtype.val_injective.comp (Seq.supportSeqEquiv ν).injective
        rw [Seq.coe_injective.extend_apply, hs.extend_apply]
      · rw [ite_eq_right (he.not.mpr hi), ite_eq_right hi]
    · intro r
      refine LinearMap.ext fun f => ?_
      simp [ρ', ρ, c, IsIdempotentElem.compressAlgHom_apply]
    · intro r
      refine LinearMap.ext fun f => ?_
      funext j
      simp only [ρ', ρ, c, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        IsIdempotentElem.compressAlgHom_apply, algEquivCorner_compress_psi,
        contentPolynomialRepresentation_psi_apply, polynomialRepresentation_psi_apply]
      let i : ν.support := j.toSupport (strandSucc r)
      let l : ν.support := j.toSupport (strand r)
      let g := f (Seq.swap (strand r) (strandSucc r) j)
      -- The public crossing lemmas need the ambient colours written as subtype values
      -- to use the same comparison in both operators. The definition is unexposed here.
      rw [← Seq.coe_toSupport_apply j (strandSucc r), ← Seq.coe_toSupport_apply j (strand r)]
      change polynomialCrossing G i.val l.val (strand_ne_strandSucc r) g =
        polynomialCrossing (fun x y : ν.support => G x.val y.val) i l
          (strand_ne_strandSucc r) g
      by_cases hil : i = l
      · rw [hil, polynomialCrossing_self, polynomialCrossing_self]
      · rw [polynomialCrossing_apply_of_ne _ (Subtype.val_injective.ne hil),
          polynomialCrossing_apply_of_ne _ hil]
  have ha := DFunLike.congr_fun h a.val
  simpa only [AlgHom.comp_apply, c, IsIdempotentElem.compressAlgHom_val, ρ',
    AlgEquiv.coe_toAlgHom] using ha

/-- The fixed-content polynomial representation is faithful for every factorization on the
support, including over rings with zero divisors. -/
theorem polynomialRepresentation_injective :
    Function.Injective (polynomialRepresentation P ν F hF) := by
  unfold polynomialRepresentation
  exact reindexedPolynomialRepresentation_injective _ _ _ _

/-- Every fixed-content quiver Hecke algebra has a faithful action on its polynomial families. -/
theorem exists_injective_polynomialRepresentation :
    ∃ (G : ν.support → ν.support → MvPolynomial (Fin 2) k)
      (hG : ∀ i j, i ≠ j → G i j * rename (Equiv.swap 0 1) (G j i) = P.Q i.val j.val),
      Function.Injective (polynomialRepresentation P ν G hG) := by
  let P' := P.restrict (Function.Embedding.subtype (· ∈ ν.support))
  obtain ⟨G, hG⟩ := P'.exists_mul_rename_swap_eq_Q
  exact ⟨G, fun i j hij => (hG i j hij).trans (P.Q_restrict _ i j),
    polynomialRepresentation_injective P ν _ _⟩

end ContentQuiverHeckeAlgebra

end TauCeti.KLR
