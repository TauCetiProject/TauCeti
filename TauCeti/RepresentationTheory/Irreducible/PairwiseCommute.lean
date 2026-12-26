/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Irreducible representations with commuting operators

A finite-dimensional irreducible representation whose operators `ρ g` commute pairwise and have
all their eigenvalues in the base field is a line: the operators have a common eigenvector
(`TauCeti.exists_jointEigenvector_of_pairwise_commute`), whose line is a nonzero
subrepresentation (`Representation.isAtom_lineSubrepresentation`), hence everything. For a
commutative monoid over an algebraically closed field this is Mathlib's
`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`; here the field is arbitrary and
only the operators are required to commute.

The result cannot sit next to `Representation.lineSubrepresentation` in
`TauCeti.RepresentationTheory.Subrepresentation.Eigenvector`, because
`TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists` imports that file transitively.

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_pairwise_commute`: a finite-dimensional
  irreducible representation whose operators commute and have all their eigenvalues in `k` is a
  line.
* `Representation.IsIrreducible.finrank_eq_one_of_sq_eq_one`: an irreducible representation of a
  group of exponent dividing two is a line, over any field and with no finiteness hypothesis.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V}

/-- **An irreducible representation with commuting triangularizable operators is a line.** If the
operators `ρ g` of a finite-dimensional irreducible representation commute pairwise and all their
eigenvalues lie in `k`, the representation is one-dimensional. -/
theorem IsIrreducible.finrank_eq_one_of_pairwise_commute (h : ρ.IsIrreducible)
    (hc : Pairwise fun g g' : G ↦ Commute (ρ g) (ρ g'))
    (htri : ∀ g, ⨆ μ, Module.End.maxGenEigenspace (ρ g) μ = ⊤) : finrank k V = 1 := by
  have := h.nontrivial
  obtain ⟨χ, v, hv, hχ⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute (fun g ↦ ρ g) hc htri
  exact h.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦
    ⟨χ g, Module.End.mem_eigenspace_iff.1 (hχ g)⟩

/-- **Irreducible representations of groups of exponent two are lines**, over any field and with no
finiteness hypothesis: every element acts as `1` or as `-1`. -/
theorem IsIrreducible.finrank_eq_one_of_sq_eq_one {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (h : ρ.IsIrreducible)
    (hG : ∀ g : G, g ^ 2 = 1) : finrank k V = 1 := by
  have := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine h.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦ ?_
  have hcomm (g' : G) : Commute g g' :=
    .of_orderOf_dvd_two (fun g ↦ orderOf_dvd_of_pow_eq_one (hG g)) g g'
  rcases h.eq_one_or_eq_neg_one_of_commute_of_mul_self_eq_one (fun g' ↦ ((hcomm g').map ρ).eq)
    (by rw [← map_mul, ← sq, hG, map_one]) with hg | hg
  · exact ⟨1, by simp [hg]⟩
  · exact ⟨-1, by simp [hg]⟩

end Representation
