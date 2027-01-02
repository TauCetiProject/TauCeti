/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine.Commutator
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
import TauCeti.Algebra.Field.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.RepresentationTheory.BrauerNesbitt.SpecialLinear
import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace

/-!
# Irreducible and reducible representations by `2 × 2` matrices

A representation `ρ` of a group by `2 × 2` matrices over a field is reducible exactly when it has
an invariant line (`MonoidHom.hasInvariantLine_iff_not_isIrreducible_ofGL`). This file describes
both cases through traces, as needed for the points of the `SL₂` character variety of a group.

* Over an algebraically closed field, `ρ` is irreducible exactly when some two of its values have
  an additive commutator `ρ g ρ h - ρ h ρ g` of nonzero determinant. For `ρ : G →* SL(2, K)` this
  says that the trace of `ρ ⁅g, h⁆` differs from `2` for some `g, h`: the irreducible
  representations are cut out of all representations by the trace functions of commutators.
* Over any field, a reducible `ρ` has the trace of a sum of two linear characters: the group acts
  on an invariant line through a character `χ : G →* Kˣ`, and on the quotient by `det ρ / χ`, so
  `tr ρ g = χ g + det (ρ g) / χ g`. For `ρ : G →* SL(2, K)` the character of a reducible
  representation is thus that of the diagonal representation `g ↦ diag (χ g, (χ g)⁻¹)`.
* Over an algebraically closed field, two irreducible representations into `SL(2, K)` with the
  same traces are conjugate by an element of `SL(2, K)`. This is the irreducible case of the
  statement for semisimple representations, `MonoidHom.exists_conj_of_trace_eq`.

## Main results

* `MonoidHom.isIrreducible_ofGL_iff_exists_det_mul_sub_mul_ne_zero`: irreducibility of a
  representation by `2 × 2` matrices through additive commutators.
* `MonoidHom.isIrreducible_ofGL_toGL_comp_iff_exists_trace_commutatorElement_ne_two`: a
  representation into `SL(2, K)` is irreducible exactly when some commutator is sent to a matrix
  of trace other than `2`.
* `MonoidHom.HasInvariantLine.exists_trace_eq_add_det_div`: the trace of a representation with an
  invariant line is `χ + det / χ` for a linear character `χ`.
* `MonoidHom.HasInvariantLine.exists_trace_eq_add_inv`: the trace of a representation into
  `SL(2, K)` with an invariant line is `χ + χ⁻¹` for a linear character `χ`.
* `MonoidHom.exists_conj_of_trace_eq_of_isIrreducible`: irreducible representations into
  `SL(2, K)` with the same traces are conjugate by an element of `SL(2, K)`; this is
  `MonoidHom.exists_conj_of_trace_eq` for irreducible representations.

## References

* M. Culler, P. B. Shalen, *Varieties of group representations and splittings of
  3-manifolds*, Ann. of Math. (2) 117 (1983), 109–146, Lemma 1.2.1, §1.4 and Proposition 1.5.2.
* M. L. Macasieb, K. L. Petersen, R. M. van Luijk, *On character varieties of two-bridge knot
  groups*, Proc. Lond. Math. Soc. (3) 103 (2011), 473–507, §2.1.1.
-/

public section

open Matrix

open scoped commutatorElement MatrixGroups

namespace MonoidHom

/-- **Characters determine irreducible representations into `SL(2, K)`.** Over an algebraically
closed field, two irreducible representations `ρ, σ : G →* SL(2, K)` with the same trace at every
element are conjugate by an element of `SL(2, K)` (Culler–Shalen, Proposition 1.5.2). -/
theorem exists_conj_of_trace_eq_of_isIrreducible {G : Type*} [Monoid G] {K : Type*} [Field K]
    [IsAlgClosed K] {ρ σ : G →* SL(2, K)}
    [(Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsIrreducible]
    [(Representation.ofGL (SpecialLinearGroup.toGL.comp σ)).IsIrreducible]
    (h : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K).trace = (σ g : Matrix (Fin 2) (Fin 2) K).trace) :
    ∃ P : SL(2, K), ∀ g, σ g = P * ρ g * P⁻¹ :=
  exists_conj_of_trace_eq inferInstance inferInstance h

variable {G : Type*} [Group G] {K : Type*} [Field K]

section IsAlgClosed

variable [IsAlgClosed K]

/-- **Irreducibility in dimension two by commutators.** Over an algebraically closed field, a
representation `ρ` of a group by `2 × 2` matrices is irreducible exactly when some two of its
values have an additive commutator of nonzero determinant, that is, exactly when some two of its
values have no common eigenvector. -/
theorem isIrreducible_ofGL_iff_exists_det_mul_sub_mul_ne_zero {ρ : G →* GL (Fin 2) K} :
    (Representation.ofGL ρ).IsIrreducible ↔
      ∃ g g', ((ρ g : Matrix (Fin 2) (Fin 2) K) * ρ g' - ρ g' * ρ g).det ≠ 0 := by
  refine not_iff_not.1 ?_
  rw [← hasInvariantLine_iff_not_isIrreducible_ofGL (Fintype.card_fin 2),
    hasInvariantLine_iff_forall_det_mul_sub_mul_eq_zero]
  simp only [not_exists, not_not]

/-- **Irreducibility by commutator traces.** Over an algebraically closed field, a representation
`ρ : G →* SL(2, K)` of a group is irreducible exactly when some commutator `⁅g, h⁆` is sent to a
matrix of trace other than `2`. -/
theorem isIrreducible_ofGL_toGL_comp_iff_exists_trace_commutatorElement_ne_two
    {ρ : G →* SL(2, K)} :
    (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsIrreducible ↔
      ∃ g g' : G, ((ρ ⁅g, g'⁆ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K).trace ≠ 2 := by
  refine not_iff_not.1 ?_
  rw [← hasInvariantLine_iff_not_isIrreducible_ofGL (Fintype.card_fin 2),
    hasInvariantLine_toGL_comp_iff_forall_trace_commutatorElement_eq_two]
  simp only [not_exists, not_not]

end IsAlgClosed

/-- **The trace of a reducible representation.** If a representation `ρ` of a group by `2 × 2`
matrices over a field has an invariant line, the group acts on that line through a linear
character `χ`, and `tr ρ g = χ g + det (ρ g) / χ g` for every `g`. -/
theorem HasInvariantLine.exists_trace_eq_add_det_div {ρ : G →* GL (Fin 2) K}
    (h : ρ.HasInvariantLine) :
    ∃ χ : G →* Kˣ, ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K).trace =
      χ g + (ρ g : Matrix (Fin 2) (Fin 2) K).det / χ g := by
  obtain ⟨v, hv, hρ⟩ := hasInvariantLine_iff_exists_mulVec_mem_span.1 h
  obtain ⟨χ, hχ⟩ := (Representation.ofGL ρ).exists_mem_charEigenspace_of_apply_mem_span hv
    fun g ↦ by simpa using hρ g
  refine ⟨χ, fun g ↦ ?_⟩
  have hg : (ρ g : Matrix (Fin 2) (Fin 2) K) *ᵥ v = (χ g : K) • v := by
    simpa using (Representation.mem_charEigenspace_iff _ _).1 hχ g
  exact ((TauCeti.sq_sub_mul_add_eq_zero_iff (ρ g).det_ne_zero).1
    (exists_mulVec_eq_smul_iff_fin_two.1 ⟨v, hv, hg⟩)).2

/-- **The character of a reducible representation into `SL(2, K)`.** If `ρ : G →* SL(2, K)` has
an invariant line, then there is a linear character `χ : G →* Kˣ` with `tr ρ g = χ g + (χ g)⁻¹`
for every `g`: the character of `ρ` is that of the diagonal representation
`g ↦ diag (χ g, (χ g)⁻¹)`. -/
theorem HasInvariantLine.exists_trace_eq_add_inv {ρ : G →* SL(2, K)}
    (h : (SpecialLinearGroup.toGL.comp ρ).HasInvariantLine) :
    ∃ χ : G →* Kˣ, ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K).trace = χ g + (χ g : K)⁻¹ := by
  obtain ⟨χ, hχ⟩ := h.exists_trace_eq_add_det_div
  refine ⟨χ, fun g ↦ ?_⟩
  simpa using hχ g

end MonoidHom
