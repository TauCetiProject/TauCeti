/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Ring.Action.Basic

import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# A semilinear representation has a basis of invariant vectors

Let a finite group `G` act faithfully on a field `L`, and semilinearly on an `L`-vector space `V`.
The invariant vectors span `V` by Galois descent, so they contain a basis of `V`. In the coordinates
of such a basis, `G` acts on the coefficients only. So every semilinear representation of `G` is
isomorphic to a direct sum of copies of `L` with the given action of `G`. This is the form of
Hilbert's Theorem 90 for general linear groups. The space `V` can have infinite dimension.

## Main results

* `Module.Basis.repr_smul_of_forall_smul_eq`: in a basis of invariant vectors, the group acts on
  the coordinates.
* `TauCeti.GaloisDescent.exists_basis_forall_smul_eq`: there is a basis of invariant vectors.
* `TauCeti.GaloisDescent.exists_linearEquiv_finsupp_forall_smul`: every semilinear representation is
  a direct sum of copies of `L`.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Remark 4.2.5.
-/

public section

/-- In a basis of vectors that are invariant under `G`, the coordinates of `g • v` are the images
of the coordinates of `v` under `g`. -/
theorem Module.Basis.repr_smul_of_forall_smul_eq {G L V ι : Type*} [Monoid G] [Semiring L]
    [MulSemiringAction G L] [AddCommMonoid V] [Module L V] [DistribMulAction G V]
    [SMulDistribClass G L V] (b : Module.Basis ι L V) (hb : ∀ (g : G) (i : ι), g • b i = b i)
    (g : G) (v : V) (i : ι) : b.repr (g • v) i = g • b.repr v i := by
  classical
  obtain ⟨f, rfl⟩ := b.repr.symm.surjective v
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, smul_add, add_apply, h₁, h₂]
  | single j a =>
    rw [b.repr_symm_single, smul_distrib_smul, hb, ← b.repr_symm_single, ← b.repr_symm_single,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Finsupp.single_apply,
      Finsupp.single_apply, apply_ite (g • ·), smul_zero]

namespace TauCeti.GaloisDescent

variable (G L V : Type*) [Group G] [Finite G] [Field L] [MulSemiringAction G L] [FaithfulSMul G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

/-- A semilinear representation of a finite group that acts faithfully on the field `L` has an
`L`-basis of invariant vectors. The index set is a set of vectors. -/
theorem exists_basis_forall_smul_eq :
    ∃ (s : Set V) (b : Module.Basis s L V), ∀ (g : G) (i : s), g • b i = b i := by
  let ρ := Representation.ofDistribMulAction ℤ G V
  have hspan : ⊤ ≤ Submodule.span L (ρ.invariants : Set V) :=
    (span_invariants_eq_top (ρ := ρ) fun g a v ↦ smul_distrib_smul g a v).ge
  exact ⟨_, .ofSpan hspan, fun g i ↦
    (ρ.mem_invariants _).1 (Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩) g⟩

/-- A semilinear representation of a finite group that acts faithfully on the field `L` is
isomorphic to a direct sum of copies of `L`, on which the group acts by its action on the
coefficients. -/
theorem exists_linearEquiv_finsupp_forall_smul :
    ∃ (s : Set V) (e : V ≃ₗ[L] s →₀ L), ∀ (g : G) (v : V) (i : s), e (g • v) i = g • e v i := by
  obtain ⟨s, b, hb⟩ := exists_basis_forall_smul_eq G L V
  exact ⟨s, b.repr, b.repr_smul_of_forall_smul_eq hb⟩

end TauCeti.GaloisDescent
