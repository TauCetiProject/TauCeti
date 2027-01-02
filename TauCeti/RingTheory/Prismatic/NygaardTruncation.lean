/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Truncated
public import TauCeti.RingTheory.AdicCompletion.BasisPresentation
public import TauCeti.RingTheory.Prismatic.NygaardCoefficients

/-!
# A monoid presentation for the first quotient

For a topological monomial basis whose classes modulo an ideal satisfy the
monoid relations and kill a given monomial, one may compute the quotient using
just the surviving coordinates. If these descend, the quotient is the completion
of the monoid algebra truncated at that monomial. The coefficient action is
twisted by inverse Frobenius.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal AddMonoidAlgebra AdicCompletion

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommMonoid M]
  (φ : A ≃+* A) {d : A} (J : Ideal B) (hJ : algebraMap A B (φ.symm d) ∈ J)
  {I : Ideal A} (p : ℕ) (c : AdicBasis M I B) (x : M)

local notation "R" => A ⧸ span {(d : A)}
local notation "S" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "T" => Truncated R x
local notation "P" => span {(p : T)}
local notation "g" => fun i ↦ π (c.b i)

/-- The presentation records the coefficient twist and the image of every monomial. -/
@[expose] def HasTruncatedPresentation : Prop :=
  letI : Algebra R S := (coefficientHom φ J hJ).toAlgebra
  ∃ E : AdicCompletion P T ≃ₐ[R] S,
    ∀ i, E (of P T (Ideal.Quotient.mk _ (of' R M i))) = π (c.b i)

variable [IsAdicComplete (span {(p : B ⧸ J)}) (B ⧸ J)]
  (hI : I.map φ ≤ span {(p : A), d})
  (hc : ∀ i, (¬ ∃ j, i = x + j) → ∀ b ∈ J, d ∣ φ (c.coord i b))

include hI hc in
/-- A criterion using only the relations and the coordinates of the original basis. -/
theorem hasTruncatedPresentation_of_basis
    (h₀ : π (c.b 0) = 1) (hm : ∀ i j, π (c.b (i + j)) = π (c.b i) * π (c.b j))
    (hx : π (c.b x) = 0) : HasTruncatedPresentation φ J hJ p c x := by
  classical
  let : Algebra R S := (coefficientHom φ J hJ).toAlgebra
  have ha (a : A) : algebraMap R S (Ideal.Quotient.mk _ (φ a)) = π (algebraMap A B a) :=
    coefficientHom_mk φ J hJ a
  let F : T →ₐ[R] S := Truncated.lift R x (g) h₀ hm hx
  have hF (i : M) : F (Ideal.Quotient.mk _ (of' R M i)) = π (c.b i) :=
    Truncated.lift_mk_of' _ _ _ _ _ _ i
  let b := Truncated.quotientBasis R x
  have hcoord (i) : ∃ L : S →ₗ[R] R, ∀ j, L (F (b j)) = b.repr (b j) i := by
    obtain ⟨L, hL⟩ := exists_twisted_coordinate φ J ha (c.coord i.val) (hc i.val i.property)
    refine ⟨L, fun j ↦ ?_⟩
    have hj : F (b j) = π (c.b j.val) := Truncated.lift_quotientBasis _ _ _ _ _ _ j
    rw [hj, hL, Module.Basis.repr_self]
    by_cases h : i = j
    · subst j
      simp only [AdicBasis.coord_b_self, map_one, Finsupp.single_eq_same]
    · rw [c.coord_b_ne (fun he ↦ h (Subtype.ext he)), map_zero, map_zero,
        Finsupp.single_eq_of_ne h]
  have hs := exists_approximation_of_twist φ J ha p hI c F (fun i ↦ ⟨_, hF i⟩)
  obtain ⟨E, hE⟩ := exists_equiv_of_basis_coords b F hcoord p hs
  exact ⟨E, fun i ↦ (hE _).trans (hF i)⟩

end TauCeti.Prismatic.Nygaard
