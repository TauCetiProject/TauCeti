/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Kernel
import TauCeti.RepresentationTheory.BaseChange.OfGL
import TauCeti.RepresentationTheory.Irreducible.Absolute.Residual
import TauCeti.RingTheory.PolynomialLaw.Determinant.MatrixKernel

/-!
# The image of a pair of residually distinct matrix representations

Let `A` be a local ring with residue field `κ`, `G` a monoid and `ρ, ρ' : G →* GL_n(A)` matrix
representations whose reductions `G →* GL_n(κ)` are absolutely irreducible. Write
`A[G] → M_n(A)` for the `A`-algebra map `MonoidAlgebra.lift` extending `ρ`.

* `A[G] → M_n(A)` is surjective
  (`MonoidHom.lift_surjective_of_isAbsolutelyIrreducible_ofGL_map`), by Burnside's theorem over
  `κ` and Nakayama's lemma.
* If moreover the two reductions are not equivalent, then `(ρ, ρ') : A[G] → M_n(A) × M_n(A)` is
  surjective (`MonoidHom.lift_prod_lift_surjective_of_isAbsolutelyIrreducible_ofGL_map`).
* The kernel of `(ρ, ρ')` is `Ker(det ∘ ρ) ∩ Ker(det ∘ ρ')`, the intersection of the kernels of the
  determinants `TauCeti.Determinant.algHomDet` of the two representations
  (`MonoidHom.ker_lift_prod_lift_eq_inf_ker_algHomDet`): the determinant of `M_n(A)` is faithful.

No completeness or Henselian hypothesis on `A` is needed. The non-equivalence hypothesis cannot be
dropped from the second statement: for `ρ = ρ'` the image is the diagonal copy of `M_n(A)`.

These are the surjectivity and kernel assertions of Chenevier's Theorem 2.22 for a residually
multiplicity-free pair of representations.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group, and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, Theorem 2.22(i)–(ii), p. 34.
* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §4.4, proof of Proposition 4.4.6.
-/

public section

open IsLocalRing Matrix

namespace MonoidHom

variable {A G n : Type*} [CommRing A] [IsLocalRing A] [Monoid G] [Fintype n] [DecidableEq n]

omit [IsLocalRing A] in
/-- The action of `A[G]` through `ofGL ρ` is matrix multiplication by the lift of `ρ`. -/
private theorem toLin'_lift_apply (ρ : G →* GL n A) (a : MonoidAlgebra A G) :
    Matrix.toLin' (MonoidAlgebra.lift A (Matrix n n A) G ((Units.coeHom _).comp ρ) a) =
      (Representation.ofGL ρ).asAlgebraHom a := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- **A residually absolutely irreducible matrix representation exhausts the matrix algebra.** If
the reduction of `ρ : G →* GL_n(A)` to the residue field of the local ring `A` is absolutely
irreducible, then the `A`-algebra map `A[G] → M_n(A)` extending `ρ` is surjective. -/
theorem lift_surjective_of_isAbsolutelyIrreducible_ofGL_map (ρ : G →* GL n A)
    (hρ : (Representation.ofGL
      ((GeneralLinearGroup.map (algebraMap A (ResidueField A))).comp ρ)).IsAbsolutelyIrreducible) :
    Function.Surjective (MonoidAlgebra.lift A (Matrix n n A) G ((Units.coeHom _).comp ρ)) := by
  intro X
  obtain ⟨a, ha⟩ :=
    Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible_baseChange
      (ι := Unit) (fun _ ↦ Representation.ofGL ρ)
      (fun _ ↦ (Representation.baseChangeOfGLEquiv ρ).isAbsolutelyIrreducible_iff.mpr hρ)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) fun _ ↦ Matrix.toLin' X
  exact ⟨a, Matrix.toLin'.injective ((toLin'_lift_apply ρ a).trans (ha ()))⟩

/-- **The image of a residually multiplicity-free pair.** Let `ρ, ρ' : G →* GL_n(A)` be matrix
representations over a local ring `A` whose reductions to the residue field are absolutely
irreducible and not equivalent. Then the `A`-algebra map `A[G] → M_n(A) × M_n(A)` given by
`(ρ, ρ')` is surjective. -/
theorem lift_prod_lift_surjective_of_isAbsolutelyIrreducible_ofGL_map (ρ ρ' : G →* GL n A)
    (hρ : (Representation.ofGL
      ((GeneralLinearGroup.map (algebraMap A (ResidueField A))).comp ρ)).IsAbsolutelyIrreducible)
    (hρ' : (Representation.ofGL
      ((GeneralLinearGroup.map (algebraMap A (ResidueField A))).comp ρ')).IsAbsolutelyIrreducible)
    (h : IsEmpty ((Representation.ofGL
      ((GeneralLinearGroup.map (algebraMap A (ResidueField A))).comp ρ)).Equiv
        (Representation.ofGL
          ((GeneralLinearGroup.map (algebraMap A (ResidueField A))).comp ρ')))) :
    Function.Surjective ((MonoidAlgebra.lift A (Matrix n n A) G ((Units.coeHom _).comp ρ)).prod
      (MonoidAlgebra.lift A (Matrix n n A) G ((Units.coeHom _).comp ρ'))) := by
  intro X
  -- The two reductions are inequivalent, in either order.
  have hne : IsEmpty (((Representation.ofGL ρ).baseChange (ResidueField A)).Equiv
      ((Representation.ofGL ρ').baseChange (ResidueField A))) :=
    ⟨fun e ↦ h.false (((Representation.baseChangeOfGLEquiv ρ).symm.trans e).trans
      (Representation.baseChangeOfGLEquiv ρ'))⟩
  have hne' : IsEmpty (((Representation.ofGL ρ').baseChange (ResidueField A)).Equiv
      ((Representation.ofGL ρ).baseChange (ResidueField A))) :=
    ⟨fun e ↦ hne.false e.symm⟩
  obtain ⟨a, ha⟩ :=
    Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible_baseChange
      ![Representation.ofGL ρ, Representation.ofGL ρ']
      (Fin.forall_fin_two.mpr
        ⟨(Representation.baseChangeOfGLEquiv ρ).isAbsolutelyIrreducible_iff.mpr hρ,
          (Representation.baseChangeOfGLEquiv ρ').isAbsolutelyIrreducible_iff.mpr hρ'⟩)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      ![Matrix.toLin' X.1, Matrix.toLin' X.2]
  refine ⟨a, Prod.ext (Matrix.toLin'.injective ?_) (Matrix.toLin'.injective ?_)⟩
  · rw [AlgHom.prod_apply, toLin'_lift_apply]
    simpa using ha 0
  · rw [AlgHom.prod_apply, toLin'_lift_apply]
    simpa using ha 1

/-- **The kernel of a residually absolutely irreducible pair is cut out by determinants.** If the
reductions of `ρ, ρ' : G →* GL_n(A)` to the residue field of the local ring `A` are absolutely
irreducible, the kernel of `(ρ, ρ') : A[G] → M_n(A) × M_n(A)` is `Ker(det ∘ ρ) ∩ Ker(det ∘ ρ')`. -/
theorem ker_lift_prod_lift_eq_inf_ker_algHomDet (ρ ρ' : G →* GL n A)
    (hρ : (Representation.ofGL
      ((GeneralLinearGroup.map (algebraMap A (ResidueField A))).comp ρ)).IsAbsolutelyIrreducible)
    (hρ' : (Representation.ofGL
      ((GeneralLinearGroup.map (algebraMap A (ResidueField A))).comp ρ')).IsAbsolutelyIrreducible) :
    TwoSidedIdeal.ker ((MonoidAlgebra.lift A (Matrix n n A) G ((Units.coeHom _).comp ρ)).prod
      (MonoidAlgebra.lift A (Matrix n n A) G ((Units.coeHom _).comp ρ'))) =
      (TauCeti.Determinant.algHomDet
          (MonoidAlgebra.lift A (Matrix n n A) G ((Units.coeHom _).comp ρ))).ker ⊓
        (TauCeti.Determinant.algHomDet
          (MonoidAlgebra.lift A (Matrix n n A) G ((Units.coeHom _).comp ρ'))).ker :=
  TauCeti.Determinant.ker_prod_eq_inf_ker_algHomDet _
    (lift_surjective_of_isAbsolutelyIrreducible_ofGL_map ρ hρ)
    (lift_surjective_of_isAbsolutelyIrreducible_ofGL_map ρ' hρ')

end MonoidHom
