/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Smooth.Fiberwise
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Hecke
import TauCeti.Algebra.Ring.Card
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.RepresentationTheory.Smooth.Admissible.Uniform

/-!
# Uniform admissibility for quasi-split groups with good reduction

Let `E` be a nonarchimedean local field with valuation ring `𝒪[E]`, and let `G` be a smooth affine
group over `𝒪[E]` with connected fibres. Let `λ` be a cocharacter of `G` over `𝒪[E]` such that
`P(λ)` and `P(-λ)` are parabolic subgroups, and such that the centralizer `Z(λ)` is a torus over
`𝒪[E]`. The torus need not be split. Then `P(λ)` and `P(-λ)` are opposite Borel subgroups over
`𝒪[E]`, so the generic fibre of `G` is quasi-split. The example to have in mind is a reductive
group scheme over `𝒪[E]`, that is, an unramified reductive group over `E` with a hyperspecial
maximal compact subgroup `G(𝒪[E])`, and a regular cocharacter `λ` of a maximal split torus.

This file proves Bernstein's uniform admissibility theorem for `G(E)`: if `k` is an algebraically
closed field in which the order of the residue field of `E` is invertible, then for every open
subgroup `K` of `G(E)` there is a constant that bounds the dimension of `V^K` for all irreducible
admissible representations `V` of `G(E)` over `k`.

The proof follows Bernstein. Let `K` be the congruence subgroup of `G(𝒪[E])` of a positive level. It
is normal in `G(𝒪[E])`, and it has an Iwahori factorization for `λ`. By the Cartan decomposition
`G(E) = G(𝒪[E]) T G(𝒪[E])`, for a finitely generated monoid `T` of elements of `Z(λ)(E)` that are
positive for `G(𝒪[E])`. Since `Z(λ)` is a torus, these elements are also positive for `K`. So the
Hecke algebra of `(G(E), K)` is a finite sum `∑ uᵢ C vⱼ` with a finitely generated commutative
subalgebra `C` (`TauCeti.Cocharacter.exists_finite_span_mul_adjoin_mul_span_eq_top`), and this
bounds the dimension of `V^K` (`TauCeti.RepresentationTheory.Smooth.Admissible.Uniform`).

## Main results

* `TauCeti.Cocharacter.exists_forall_rank_invariants_le`: uniform admissibility.

## References

* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter II, §§1.1, 1.4, 2.1 and 2.2.
* I. N. Bernstein, *All reductive `p`-adic groups are tame*, Functional Anal. Appl. 8 (1974), no. 2,
  91–93.
-/

public section

open Representation TensorProduct TauCeti.HopfAlgebra ValuativeRel WithConv
open scoped TauCeti.PointTopology

universe u w

namespace TauCeti

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type u} [CommRing H] [HopfAlgebra 𝒪[E] H]

namespace Cocharacter

variable [Algebra.Smooth 𝒪[E] H] [ConnectedSpace (PrimeSpectrum (𝓀[E] ⊗[𝒪[E]] H))]
  [ConnectedSpace (PrimeSpectrum (E ⊗[𝒪[E]] H))] {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]}
  (hl : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] H) (parabolicDefiningHopfIdeal l))
  (hl' : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] H)
    (parabolicDefiningHopfIdeal l.oppositeCocharacter))
  (hT : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty 𝒪[E]
    (.quotient (.of 𝒪[E] H) (leviDefiningHopfIdeal l)))

include hl hl' hT

/-- **Uniform admissibility for quasi-split groups with good reduction.** Let `G` be a smooth affine
group over the valuation ring `𝒪[E]` of a nonarchimedean local field `E`, with connected fibres. Let
`λ` be a cocharacter of `G` such that `P(λ)` and `P(-λ)` are parabolic subgroups and the centralizer
`Z(λ)` is a torus over `𝒪[E]`. Let `k` be an algebraically closed field in which the order of the
residue field of `E` is not zero. For every open subgroup `K` of `G(E)` there is a natural number
that bounds the dimension of `V^K` for all irreducible admissible representations `V` of `G(E)` over
`k`. -/
theorem exists_forall_rank_invariants_le {k : Type*} [Field k] [IsAlgClosed k]
    (hq : (Nat.card 𝓀[E] : k) ≠ 0) (K : OpenSubgroup (WithConv (H →ₐ[𝒪[E]] E))) :
    ∃ C : ℕ, ∀ (V : Type w) [AddCommGroup V] [Module k V]
      (ρ : Representation k (WithConv (H →ₐ[𝒪[E]] E)) V) [IsAdmissible ρ] [ρ.IsIrreducible],
      Module.rank k (invariants (ρ.comp K.subtype)) ≤ C := by
  obtain ⟨V, m, hm, hVm, hVc, hV, hVK⟩ :=
    exists_openSubgroup_eq_map_congruenceSubgroup (ringChar 𝓀[E]) (K.isOpen.mem_nhds K.one_mem)
  rw [IsScalarTower.toAlgHom_eq_ofId] at hVm
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc
  have : IsTopologicalGroup V := inferInstanceAs (IsTopologicalGroup V.toSubgroup)
  -- The residue characteristic divides the order of the residue field, so it is a unit in `k`.
  have hV' : HasUnitProOrder k V.toSubgroup :=
    hV.hasUnitProOrder (hq.isUnit.natCast_of_dvd (ringChar_dvd_natCard _))
  refine Representation.exists_forall_rank_invariants_le
    ⟨V.toSubgroup, hVK, V.isOpen, hVc, hV', ?_⟩
  rw [hVm]
  exact ⟨inferInstance, exists_finite_span_mul_adjoin_mul_span_eq_top hl hl' hT k hm⟩

end Cocharacter

end TauCeti
