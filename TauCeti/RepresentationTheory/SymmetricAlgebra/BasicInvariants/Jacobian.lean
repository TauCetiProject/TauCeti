/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
public import TauCeti.RingTheory.MvPolynomial.Automorphism.WeightedHomogeneous
import TauCeti.RepresentationTheory.SymmetricAlgebra.Galois

/-!
# Detecting a subgroup by the Jacobian on basic invariants

Suppose a finite group and a subgroup both have systems of basic invariants.
Express the basic invariants of the group as polynomials in those of the subgroup.
For a faithful action the subgroup is the whole group exactly when the resulting
Jacobian matrix is invertible at the origin. In particular, for the subgroup generated
by pseudoreflections this reduces the converse of the Chevalley–Shephard–Todd theorem
to a Jacobian calculation on the residual quotient.

The connection with the residual quotient is motivated by D. J. Benson,
*Polynomial Invariants of Finite Groups* (1993), Theorem 7.2.1, pp. 85–86.
Here the weighted homogeneous inverse function theorem identifies the two invariant
algebras directly, and `Representation.fixingSubgroup_symmetricAlgebraInvariants_comp_subtype`
recovers the subgroup.
-/

public section

open MvPolynomial TauCeti.SymmetricAlgebra

namespace Representation

variable {R G M ι : Type*} [CommRing R] [IsDomain R] [Group G] [Finite G]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Fintype ι] [DecidableEq ι]

/-- For a faithful action of a finite group, a subgroup with basic invariants `g` equals
the whole group if and only if the expressions for the basic invariants `f` of the group
in terms of `g` have invertible linear part. -/
theorem eq_top_iff_isUnit_jacobiMatrixAt_zero (ρ : Representation R G M)
    (hρ : Function.Injective ρ) {H : Subgroup G}
    {f : ι → ρ.symmetricAlgebraInvariants} {d : ι → ℕ} (hf : ρ.IsBasicInvariants f d)
    {g : ι → symmetricAlgebraInvariants (ρ.comp H.subtype)} {e : ι → ℕ}
    (hg : IsBasicInvariants (ρ.comp H.subtype) g e) {p : ι → MvPolynomial ι R}
    (hp : ∀ i, aeval (fun j ↦ (g j : SymmetricAlgebra R M)) (p i) = f i) :
    H = ⊤ ↔ IsUnit (TauCeti.jacobiMatrixAt p 0) := by
  have hhom (i : ι) : (p i).IsWeightedHomogeneous e (d i) := by
    refine isWeightedHomogeneous_of_aeval_mem (homogeneousSubmodule R M) hg.homogeneous ?_ ?_
    · exact algebraicIndependent_iff_injective_aeval.mp
        (hg.algebraicIndependent.map' (f := (symmetricAlgebraInvariants (ρ.comp H.subtype)).val)
          Subtype.val_injective)
    · rw [hp]
      exact hf.homogeneous i
  rw [← TauCeti.bijective_aeval_iff_isUnit_jacobiMatrixAt_zero_of_isWeightedHomogeneous
    hg.degree_pos hhom]
  -- In the two polynomial presentations, substitution represents the inclusion.
  have hle := ρ.symmetricAlgebraInvariants_le_comp H.subtype
  have hcomp : (aeval g).comp (aeval p) = (Subalgebra.inclusion hle).comp (aeval f) := by
    apply algHom_ext
    intro i
    apply Subtype.ext
    simp only [AlgHom.comp_apply, aeval_X, Subalgebra.coe_inclusion]
    rw [← Subalgebra.coe_val, comp_aeval_apply, Subalgebra.coe_val]
    exact hp i
  rw [← Function.Bijective.of_comp_iff' hg.bijective_aeval, ← AlgHom.coe_comp, hcomp,
    AlgHom.coe_comp, Function.Bijective.of_comp_iff _ hf.bijective_aeval]
  constructor
  · intro h
    have heq := ρ.symmetricAlgebraInvariants_comp_of_surjective H.subtype
      (fun x ↦ ⟨⟨x, by simp [h]⟩, rfl⟩)
    exact ⟨Subalgebra.inclusion_injective hle, fun x ↦
      ⟨⟨x, heq.le x.property⟩, Subalgebra.inclusion_right hle x _⟩⟩
  · intro h
    -- Surjectivity makes every H-invariant fixed by G.
    let := ρ.symmetricAlgebraMulSemiringAction
    rw [← ρ.fixingSubgroup_symmetricAlgebraInvariants_comp_subtype hρ H]
    refine top_unique fun s _ ↦ (mem_fixingSubgroup_iff G).mpr fun x hx ↦ ?_
    obtain ⟨y, hy⟩ := h.surjective ⟨x, hx⟩
    have hy' : (y : SymmetricAlgebra R M) = x := by
      simpa only [Subalgebra.coe_inclusion] using congrArg Subtype.val hy
    rw [← hy', symmetricAlgebraMulSemiringAction_smul]
    exact (ρ.mem_symmetricAlgebraInvariants _).mp y.property s

end Representation
