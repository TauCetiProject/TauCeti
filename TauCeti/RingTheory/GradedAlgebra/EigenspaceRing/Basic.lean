/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Basic

/-!
# The graded ring of eigenspaces for the powers of a scalar

Let `B` be an `E`-algebra with an endomorphism `φ`, and let `π : E`. The eigenspaces
`B^{φ = πⁿ}`, `n ∈ ℕ`, satisfy `B^{φ = πᵐ} · B^{φ = πⁿ} ⊆ B^{φ = πᵐ⁺ⁿ}`, so their direct sum

`P = ⨁ₙ B^{φ = πⁿ}`

is a graded `E`-algebra. It is realized as the subalgebra `AlgHom.eigenspaceRing φ π` of `B[X]` of
polynomials `∑ bₙ Xⁿ` with `φ bₙ = πⁿ bₙ`, graded by the power of `X`. Its degree-zero part is the
subalgebra `B^{φ = 1}` of elements fixed by `φ`.

The motivating example is the graded ring of the schematic Fargues–Fontaine curve. There `B` is the
ring of analytic functions on the punctured disc `𝒴`, `φ` is the Frobenius and `π` a uniformizer of
the local field `E`; the eigenspace `B^{φ = πⁿ}` is the space of global sections of the line bundle
`𝒪(n)` on `𝒳 = 𝒴 / φ^ℤ`, and `Proj P` is the schematic curve. The homogeneous localizations of `P`
are computed in `TauCeti.RingTheory.GradedAlgebra.EigenspaceRing.Away`.

## Main definitions

* `AlgHom.powEigenspace φ π n`: the eigenspace `B^{φ = πⁿ}`.
* `AlgHom.eigenspaceRing φ π`: the ring `⨁ₙ B^{φ = πⁿ}`, inside `B[X]`.
* `AlgHom.eigenspaceRingGrade φ π`: its grading, `n ↦ B^{φ = πⁿ} Xⁿ`. The isomorphism
  `b ↦ b Xⁿ` from `B^{φ = πⁿ}` onto the degree `n` piece is `TauCeti.coeffSubalgebra.gradeEquiv`.
* `AlgHom.eigenspaceRingGradeZeroEquiv φ π`: the isomorphism from `B^{φ = 1}` onto the degree-zero
  part.
* `AlgHom.eigenspaceRingMap ψ h`: the graded homomorphism induced by a homomorphism `ψ : B → B'`
  that commutes with the endomorphisms.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section II.2.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Section 6.3.
-/

public section

open TauCeti Polynomial

namespace AlgHom

variable {E B : Type*} [CommRing E] [Ring B] [Algebra E B] (φ : B →ₐ[E] B) (π : E)

/-- The eigenspace `B^{φ = πⁿ}` of the elements `b` with `φ b = πⁿ b`. -/
abbrev powEigenspace (n : ℕ) : Submodule E B :=
  Module.End.eigenspace φ.toLinearMap (π ^ n)

variable {φ π} in
/-- The eigenvector equation for `B^{φ = πⁿ}`. -/
theorem mem_powEigenspace_iff {n : ℕ} {b : B} : b ∈ φ.powEigenspace π n ↔ φ b = π ^ n • b := by
  simp

/-- `B^{φ = πᵐ} · B^{φ = πⁿ} ⊆ B^{φ = πᵐ⁺ⁿ}`, and `1 ∈ B^{φ = 1}`. -/
instance gradedMonoid_powEigenspace : SetLike.GradedMonoid (φ.powEigenspace π) where
  one_mem := by simp
  mul_mem m n b c hb hc := by
    rw [mem_powEigenspace_iff] at hb hc ⊢
    rw [map_mul, hb, hc, smul_mul_smul_comm, pow_add]

/-- The graded ring `⨁ₙ B^{φ = πⁿ}`, realized as the polynomials `∑ bₙ Xⁿ` with
`φ bₙ = πⁿ bₙ`. -/
noncomputable abbrev eigenspaceRing : Subalgebra E B[X] :=
  coeffSubalgebra (φ.powEigenspace π)

/-- The grading of `⨁ₙ B^{φ = πⁿ}`: the degree `n` piece consists of the monomials `b Xⁿ` with
`φ b = πⁿ b`. -/
noncomputable abbrev eigenspaceRingGrade (n : ℕ) : Submodule E (φ.eigenspaceRing π) :=
  coeffSubalgebra.grade (φ.powEigenspace π) n

variable {φ π} in
/-- Membership in `⨁ₙ B^{φ = πⁿ}`, coefficient by coefficient. -/
theorem mem_eigenspaceRing_iff {f : B[X]} :
    f ∈ φ.eigenspaceRing π ↔ ∀ n, φ (f.coeff n) = π ^ n • f.coeff n := by
  simp

/-- The degree-zero part of `⨁ₙ B^{φ = πⁿ}` is the algebra `B^{φ = 1}` of elements fixed by `φ`:
the isomorphism sends `b` to the constant polynomial `b`. -/
noncomputable def eigenspaceRingGradeZeroEquiv :
    equalizer φ (AlgHom.id E B) ≃ₐ[E] φ.eigenspaceRingGrade π 0 where
  toFun b := ⟨coeffSubalgebra.monomial _ 0 b (by
      rw [mem_powEigenspace_iff, pow_zero, one_smul]
      exact b.property), coeffSubalgebra.monomial_mem_grade _ _ _⟩
  invFun f := ⟨((f : φ.eigenspaceRing π) : B[X]).coeff 0, by
    simpa using mem_eigenspaceRing_iff.mp (f : φ.eigenspaceRing π).property 0⟩
  left_inv b := by ext1; simp
  right_inv f := by
    ext1; ext1
    exact (coeffSubalgebra.coe_monomial _ _ _).trans
      (coeffSubalgebra.mem_grade_iff_monomial_coeff.mp f.property)
  map_mul' b c := by ext1; ext1; simp
  map_add' b c := by ext1; ext1; simp
  map_smul' r b := by ext1; ext1; simp

@[simp]
theorem coe_eigenspaceRingGradeZeroEquiv_apply (b : equalizer φ (AlgHom.id E B)) :
    ((φ.eigenspaceRingGradeZeroEquiv π b : φ.eigenspaceRing π) : B[X]) = C (b : B) := by
  simp [eigenspaceRingGradeZeroEquiv]

@[simp]
theorem coe_eigenspaceRingGradeZeroEquiv_symm_apply (f : φ.eigenspaceRingGrade π 0) :
    ((φ.eigenspaceRingGradeZeroEquiv π).symm f : B) =
      ((f : φ.eigenspaceRing π) : B[X]).coeff 0 :=
  (rfl)

/-! ### Functoriality -/

section Map

variable {φ} {B' B'' : Type*} [Ring B'] [Algebra E B'] {φ' : B' →ₐ[E] B'} [Ring B'']
  [Algebra E B''] {φ'' : B'' →ₐ[E] B''}

/-- A homomorphism that commutes with the endomorphisms preserves eigenspaces. -/
theorem map_mem_powEigenspace (ψ : B →ₐ[E] B') (h : φ'.comp ψ = ψ.comp φ) {n : ℕ} {b : B}
    (hb : b ∈ φ.powEigenspace π n) : ψ b ∈ φ'.powEigenspace π n := by
  rw [mem_powEigenspace_iff] at hb ⊢
  rw [← comp_apply, h, comp_apply, hb, map_smul]

/-- The homomorphism of graded rings `⨁ₙ B^{φ = πⁿ} → ⨁ₙ B'^{φ' = πⁿ}` induced by a homomorphism
`ψ : B → B'` with `φ' ∘ ψ = ψ ∘ φ`. -/
noncomputable def eigenspaceRingMap (ψ : B →ₐ[E] B') (h : φ'.comp ψ = ψ.comp φ) :
    φ.eigenspaceRingGrade π →ₐᵍ[E] φ'.eigenspaceRingGrade π :=
  coeffSubalgebra.gradedMap _ _ ψ fun _ _ ↦ map_mem_powEigenspace π ψ h

@[simp]
theorem coe_eigenspaceRingMap (ψ : B →ₐ[E] B') (h : φ'.comp ψ = ψ.comp φ)
    (f : φ.eigenspaceRing π) : (eigenspaceRingMap π ψ h f : B'[X]) = (f : B[X]).map ψ := by
  simp [eigenspaceRingMap]

@[simp]
theorem eigenspaceRingMap_id :
    eigenspaceRingMap π (AlgHom.id E B) (φ.comp_id.trans φ.id_comp.symm) =
      GradedAlgHom.id E (φ.eigenspaceRingGrade π) := by
  ext f n
  simp

theorem eigenspaceRingMap_comp (ψ : B →ₐ[E] B') (h : φ'.comp ψ = ψ.comp φ) (ψ' : B' →ₐ[E] B'')
    (h' : φ''.comp ψ' = ψ'.comp φ') :
    (eigenspaceRingMap π ψ' h').comp (eigenspaceRingMap π ψ h) =
      eigenspaceRingMap π (ψ'.comp ψ) (by rw [← comp_assoc, h', comp_assoc, h, comp_assoc]) := by
  ext f n
  simp

end Map

end AlgHom
