/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees

/-!
# Basic invariants

`Representation.IsBasicInvariants` says that a family of homogeneous invariants freely generates
the invariant algebra, using Mathlib's `MvPolynomial.aeval`.
`Representation.IsBasicInvariants.aevalEquiv` gives the resulting polynomial presentation, and
`Representation.IsBasicInvariants.algebraicIndependent` gives algebraic independence over a ring.
`Representation.IsBasicInvariants.degree_pos` proves that every specified degree of a system of
basic invariants is positive over a nontrivial coefficient semiring.
`Representation.isBasicInvariants_iff` characterizes a system over a ring in terms of homogeneity,
algebraic independence and generation by `Algebra.adjoin`.
Conversely to `aevalEquiv`, `AlgEquiv.isBasicInvariants` reads a system of basic
invariants off a polynomial presentation with homogeneous generators.
`Representation.isBasicInvariants_equivOfEq_comp_iff` says that the systems of basic invariants
depend only on the invariant algebra. If `G` acts trivially, every element of `Sym M` is invariant,
and by `Representation.isBasicInvariants_of_coe_eq_ι_basis` the vectors of a basis of `M` are a
system of basic invariants, of degree `1`. `Representation.isBasicInvariants_of_subsingleton` is the
case of the zero module, on which the invariants are the scalars and the empty family is a system.

For a group representation on `V`, the contragredient gives formal invariants in `Sym(V*)`.
Pointwise evaluation on `V` can identify distinct formal invariants, for instance over
finite fields.

See L. Smith, *Polynomial Invariants of Finite Groups*, A K Peters (1995), Chapter 2.
-/

public section

open MvPolynomial TauCeti.SymmetricAlgebra

namespace Representation

variable {R G M ι : Type*}

section CommSemiring

variable [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]

/-- The family `f` is a system of basic invariants of degrees `d` if each `f i` is homogeneous of
degree `d i` and evaluation at `f` identifies the polynomial algebra with `Sym(M)^G`. -/
structure IsBasicInvariants (ρ : Representation R G M)
    (f : ι → ρ.symmetricAlgebraInvariants) (d : ι → ℕ) : Prop where
  /-- Each generator belongs to the specified homogeneous piece. -/
  homogeneous (i : ι) : (f i : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M (d i)
  /-- Polynomial evaluation at the generators is bijective. -/
  bijective_aeval : Function.Bijective (aeval (R := R) f)

variable {ρ : Representation R G M} {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ}

/-- A system of basic invariants gives a polynomial presentation of the invariant algebra. -/
noncomputable def IsBasicInvariants.aevalEquiv (h : ρ.IsBasicInvariants f d) :
    MvPolynomial ι R ≃ₐ[R] ρ.symmetricAlgebraInvariants :=
  AlgEquiv.ofBijective (aeval f) h.bijective_aeval

/-- The polynomial presentation evaluates at the given system of basic invariants. -/
@[simp]
theorem IsBasicInvariants.aevalEquiv_toAlgHom (h : ρ.IsBasicInvariants f d) :
    h.aevalEquiv.toAlgHom = aeval f :=
  AlgEquiv.toAlgHom_ofBijective _ _

/-- On a polynomial, the presentation is evaluation at the given basic invariants. -/
@[simp]
theorem IsBasicInvariants.aevalEquiv_apply (h : ρ.IsBasicInvariants f d) (p : MvPolynomial ι R) :
    h.aevalEquiv p = aeval f p :=
  AlgEquiv.ofBijective_apply _ _ _

/-- The inverse presentation recovers a polynomial from its value at the basic invariants. -/
@[simp]
theorem IsBasicInvariants.aevalEquiv_symm_aeval (h : ρ.IsBasicInvariants f d)
    (p : MvPolynomial ι R) : h.aevalEquiv.symm (aeval f p) = p := by
  rw [← h.aevalEquiv_apply, AlgEquiv.symm_apply_apply]

/-- Evaluating the inverse polynomial presentation recovers the invariant. -/
@[simp]
theorem IsBasicInvariants.aeval_aevalEquiv_symm (h : ρ.IsBasicInvariants f d)
    (y : ρ.symmetricAlgebraInvariants) : aeval f (h.aevalEquiv.symm y) = y := by
  rw [← h.aevalEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The inverse presentation sends a basic invariant to its corresponding variable. -/
@[simp]
theorem IsBasicInvariants.aevalEquiv_symm_apply_generator (h : ρ.IsBasicInvariants f d) (i : ι) :
    h.aevalEquiv.symm (f i) = X i :=
  h.aevalEquiv.symm_apply_eq.mpr (by simp)

/-- Over a nontrivial coefficient semiring, each degree `d i` of a system of basic invariants
is positive. -/
theorem IsBasicInvariants.degree_pos [Nontrivial R] (h : ρ.IsBasicInvariants f d) (i : ι) :
    0 < d i := by
  have hi : d i ≠ 0 :=
    ρ.ne_zero_of_injective_aeval_symmetricAlgebraInvariants h.homogeneous
      h.bijective_aeval.injective i
  exact Nat.pos_of_ne_zero hi

/-- A polynomial presentation `e` of the invariant algebra sending the variables to homogeneous
invariants gives a system of basic invariants, the images of the variables. -/
theorem _root_.AlgEquiv.isBasicInvariants (e : MvPolynomial ι R ≃ₐ[R] ρ.symmetricAlgebraInvariants)
    (he : ∀ i, (e (X i) : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M (d i)) :
    ρ.IsBasicInvariants (fun i ↦ e (X i)) d :=
  ⟨he, (bijective_aeval_algEquiv_comp_iff e).2 <| by
    simpa [aeval_X_left] using Function.bijective_id⟩

/-- **Basic invariants depend only on the invariant algebra**: two representations on `M`, possibly
of different monoids, with the same invariant subalgebra of `Sym M` have the same systems of basic
invariants, with the same degrees. -/
@[simp]
theorem isBasicInvariants_equivOfEq_comp_iff {G' : Type*} [Monoid G'] {ρ' : Representation R G' M}
    (h : ρ.symmetricAlgebraInvariants = ρ'.symmetricAlgebraInvariants) :
    ρ'.IsBasicInvariants (Subalgebra.equivOfEq _ _ h ∘ f) d ↔ ρ.IsBasicInvariants f d := by
  have hhom (i : ι) : ((Subalgebra.equivOfEq _ _ h ∘ f) i : SymmetricAlgebra R M) = f i := by
    simp
  exact ⟨fun hf ↦ ⟨fun i ↦ hhom i ▸ hf.homogeneous i,
      (bijective_aeval_algEquiv_comp_iff _).1 hf.bijective_aeval⟩,
    fun hf ↦ ⟨fun i ↦ (hhom i).symm ▸ hf.homogeneous i,
      (bijective_aeval_algEquiv_comp_iff _).2 hf.bijective_aeval⟩⟩

/-- **Trivial actions.** If the vectors `b i` of a basis of `M` are invariant, that is, if `G` acts
trivially on `M`, they are a system of basic invariants of `Sym M`, all of degree `1`. -/
theorem isBasicInvariants_of_coe_eq_ι_basis {b : Module.Basis ι R M}
    (hf : ∀ i, (f i : SymmetricAlgebra R M) = SymmetricAlgebra.ι R M (b i)) :
    ρ.IsBasicInvariants f fun _ ↦ 1 := by
  -- Read in `Sym M`, evaluation at `f` is the polynomial presentation of `Sym M` given by `b`.
  have h : ρ.symmetricAlgebraInvariants.val.comp (aeval f) =
      (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom := algHom_ext fun i ↦ by simp [hf]
  refine ⟨fun i ↦ hf i ▸ ι_mem_homogeneousSubmodule R M (b i),
    .of_comp_left (f := ρ.symmetricAlgebraInvariants.val) ?_ Subtype.val_injective⟩
  rw [← AlgHom.coe_comp, h, AlgEquiv.coe_toAlgHom]
  exact (SymmetricAlgebra.equivMvPolynomial b).symm.bijective

section RankZero

variable [Subsingleton M] (ρ)

/-- **Rank zero.** The invariant algebra of an action on the zero module consists of the scalars, so
the empty family is a system of basic invariants. -/
@[simp]
theorem isBasicInvariants_of_subsingleton [IsEmpty ι] (f : ι → ρ.symmetricAlgebraInvariants)
    (d : ι → ℕ) : ρ.IsBasicInvariants f d := by
  rw [Subsingleton.elim d fun _ ↦ 1]
  exact isBasicInvariants_of_coe_eq_ι_basis (b := .empty M) isEmptyElim

end RankZero

end CommSemiring

/-- A system of basic invariants over a commutative ring is algebraically independent. -/
theorem IsBasicInvariants.algebraicIndependent [CommRing R] [Monoid G] [AddCommMonoid M]
    [Module R M] {ρ : Representation R G M} {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ}
    (h : ρ.IsBasicInvariants f d) : AlgebraicIndependent R f :=
  algebraicIndependent_iff_injective_aeval.mpr h.bijective_aeval.injective

/-- Over a commutative ring, basic invariants are precisely homogeneous, algebraically independent
generators of the invariant algebra, with the specified degrees. -/
theorem isBasicInvariants_iff [CommRing R] [Monoid G] [AddCommMonoid M] [Module R M]
    (ρ : Representation R G M) {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ} :
    ρ.IsBasicInvariants f d ↔
      (∀ i, (f i : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M (d i)) ∧
        AlgebraicIndependent R f ∧ Algebra.adjoin R (Set.range f) = ⊤ := by
  rw [algebraicIndependent_iff_injective_aeval, ← aeval_surjective_iff_adjoin_range_eq_top]
  exact ⟨fun h ↦ ⟨h.homogeneous, h.bijective_aeval⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end Representation
