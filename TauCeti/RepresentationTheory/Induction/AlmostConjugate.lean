/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.GroupTheory.AlmostConjugate
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.CharacterTable.FixedPointCount
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift

/-!
# Invariants of almost-conjugate subgroups

Two subgroups `H` and `K` of a finite group `G` are almost conjugate (`Subgroup.AlmostConjugate`)
when they meet every conjugacy class of `G` in the same number of elements. Over a commutative
`ℚ`-algebra `k`, almost-conjugate subgroups have isomorphic submodules of invariants in **every**
`k`-linear representation of `G`:

`V ^ H ≃ₗ[k] V ^ K`.

Almost-conjugacy gives an equivalence of the rational permutation representations `ℚ[G ⧸ H]`
and `ℚ[G ⧸ K]` (`TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction`). Extending scalars
gives an equivalence of `k[G ⧸ H]` and `k[G ⧸ K]` (`TauCeti.baseChangeOfMulActionEquiv`).
By Frobenius reciprocity (`Representation.ofMulActionQuotientMapEquiv`), the `H`-invariants of
`V` are the intertwining maps from `k[G ⧸ H]` to `V`, so precomposition gives the result.
Only the coset representations change scalars: `V` need not be free or finitely generated.
The coefficient ring, the group and the module may lie in different universes.

This is the representation-theoretic core of Sunada's construction of isospectral manifolds.
What this file proves is purely algebraic:
`Subgroup.AlmostConjugate.nonempty_linearEquiv_invariants_inf_eigenspace` says that for a linear
operator commuting with the action, the `H`-fixed and `K`-fixed vectors in each eigenspace are
linearly equivalent, so have the same `finrank`. The two submodules need not be equal.

The geometric application needs analytic input that is not formalised here. Let `G` act freely by
isometries on a closed Riemannian manifold `X`. Then `X ⧸ H` and `X ⧸ K` are closed Riemannian
manifolds, each eigenspace of the Laplacian on `X` is a finite-dimensional representation of `G`,
and the eigenfunctions on `X ⧸ H` are identified with the `H`-invariant eigenfunctions on `X`.
Given these facts, the algebraic result shows that `X ⧸ H` and `X ⧸ K` have the same eigenvalues
with the same multiplicities.

## Main statements

* `Subgroup.AlmostConjugate.nonempty_linearEquiv_invariants`: almost-conjugate subgroups have
  linearly equivalent invariants in every representation.
* `Subgroup.AlmostConjugate.finrank_invariants_eq`: the invariants have the same `finrank`.
* `Subgroup.AlmostConjugate.nonempty_linearEquiv_invariants_inf`,
  `Subgroup.AlmostConjugate.finrank_invariants_inf_eq`: the same holds for the invariants lying
  in any `G`-stable submodule.
* `Subgroup.AlmostConjugate.nonempty_linearEquiv_invariants_inf_eigenspace`,
  `Subgroup.AlmostConjugate.finrank_invariants_inf_eigenspace_eq`: for an operator commuting with
  the action, the `H`-fixed and `K`-fixed submodules in each eigenspace are linearly equivalent
  and have the same `finrank`.

## References

* T. Sunada, *Riemannian coverings and isospectral manifolds*, Ann. of Math. **121** (1985),
  169–186.
* P. Bérard, *Transplantation et isospectralité I*, Séminaire de Théorie spectrale et
  géométrie **9** (1990–1991), §II, Theorem 17, p. 159.
-/

public section

open Module

namespace Subgroup.AlmostConjugate

variable {k : Type*} [CommRing k] [Algebra ℚ k] {G : Type*} [Group G] [Finite G]
  {H K : Subgroup G} {V : Type*} [AddCommGroup V] [Module k V]

/-- **Almost-conjugate subgroups have isomorphic invariants.** If `H` and `K` are almost conjugate
subgroups of a finite group `G`, then in every representation of `G` over a commutative
`ℚ`-algebra `k` the `H`-invariants and the `K`-invariants are `k`-linearly equivalent. -/
theorem nonempty_linearEquiv_invariants (h : H.AlmostConjugate K) (ρ : Representation k G V) :
    Nonempty (Representation.invariants (ρ.comp H.subtype) ≃ₗ[k]
      Representation.invariants (ρ.comp K.subtype)) := by
  obtain ⟨e⟩ := (TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction ℚ H K).1 h
  let bc (L : Subgroup G) := TauCeti.baseChangeOfMulActionEquiv ℚ k G (G ⧸ L)
  let e' := ((bc H).symm.trans (e.baseChange k)).trans (bc K)
  exact ⟨(ρ.ofMulActionQuotientMapEquiv H).symm ≪≫ₗ
    e'.intertwiningMapCongr (.refl ρ) ≪≫ₗ ρ.ofMulActionQuotientMapEquiv K⟩

/-- Almost-conjugate subgroups have invariants of the same `finrank` in every representation
over a commutative `ℚ`-algebra. -/
theorem finrank_invariants_eq (h : H.AlmostConjugate K) (ρ : Representation k G V) :
    finrank k (Representation.invariants (ρ.comp H.subtype)) =
      finrank k (Representation.invariants (ρ.comp K.subtype)) :=
  let ⟨e⟩ := h.nonempty_linearEquiv_invariants ρ
  e.finrank_eq

/-- Almost-conjugate subgroups have linearly equivalent invariants in every `G`-stable
submodule `W` of a representation over a commutative `ℚ`-algebra. -/
theorem nonempty_linearEquiv_invariants_inf (h : H.AlmostConjugate K) (ρ : Representation k G V)
    (W : Submodule k V) (hW : ∀ g, W ≤ W.comap (ρ g)) :
    Nonempty (↥(Representation.invariants (ρ.comp H.subtype) ⊓ W) ≃ₗ[k]
      ↥(Representation.invariants (ρ.comp K.subtype) ⊓ W)) := by
  obtain ⟨e⟩ := h.nonempty_linearEquiv_invariants (ρ.subrepresentation W hW)
  rw [ρ.subrepresentation_comp hW H.subtype, ρ.subrepresentation_comp hW K.subtype] at e
  let incl (L : Subgroup G) :=
    Representation.subrepresentationInvariantsEquiv (ρ.comp L.subtype) (W := W) fun g ↦ hW g
  exact ⟨(incl H).symm ≪≫ₗ e ≪≫ₗ incl K⟩

/-- Almost-conjugate subgroups have invariants of the same `finrank` in every `G`-stable
submodule `W` of a representation over a commutative `ℚ`-algebra. -/
theorem finrank_invariants_inf_eq (h : H.AlmostConjugate K) (ρ : Representation k G V)
    (W : Submodule k V) (hW : ∀ g, W ≤ W.comap (ρ g)) :
    finrank k ↥(Representation.invariants (ρ.comp H.subtype) ⊓ W) =
      finrank k ↥(Representation.invariants (ρ.comp K.subtype) ⊓ W) :=
  let ⟨e⟩ := h.nonempty_linearEquiv_invariants_inf ρ W hW
  e.finrank_eq

/-- If a linear operator `T` commutes with the action of `G` and `H`, `K` are almost conjugate,
then the `H`-fixed vectors and the `K`-fixed vectors in each eigenspace of `T` are linearly
equivalent. -/
theorem nonempty_linearEquiv_invariants_inf_eigenspace (h : H.AlmostConjugate K)
    (ρ : Representation k G V) {T : End k V} (hT : ∀ g, Commute T (ρ g)) (μ : k) :
    Nonempty (↥(Representation.invariants (ρ.comp H.subtype) ⊓ T.eigenspace μ) ≃ₗ[k]
      ↥(Representation.invariants (ρ.comp K.subtype) ⊓ T.eigenspace μ)) :=
  h.nonempty_linearEquiv_invariants_inf ρ _ fun g _ hv ↦
    End.mapsTo_genEigenspace_of_comm (hT g) μ 1 hv

/-- If a linear operator `T` commutes with the action of `G` and `H`, `K` are almost conjugate,
then the `H`-fixed and `K`-fixed submodules in each eigenspace of `T` have the same `finrank`. -/
theorem finrank_invariants_inf_eigenspace_eq (h : H.AlmostConjugate K) (ρ : Representation k G V)
    {T : End k V} (hT : ∀ g, Commute T (ρ g)) (μ : k) :
    finrank k ↥(Representation.invariants (ρ.comp H.subtype) ⊓ T.eigenspace μ) =
      finrank k ↥(Representation.invariants (ρ.comp K.subtype) ⊓ T.eigenspace μ) :=
  let ⟨e⟩ := h.nonempty_linearEquiv_invariants_inf_eigenspace ρ hT μ
  e.finrank_eq

end Subgroup.AlmostConjugate
