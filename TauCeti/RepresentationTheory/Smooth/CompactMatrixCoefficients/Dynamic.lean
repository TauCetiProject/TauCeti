/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Coinvariants
import TauCeti.Topology.Algebra.PointTopology.Dynamic
import TauCeti.Topology.Algebra.PointTopology.Dynamic.BigCell
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Representations that are compact modulo the centre and dynamic unipotent subgroups

Let `G` be a smooth affine group over a ring with a homomorphism to a nonarchimedean local field
`E`, and let `ρ` be a smooth representation of `G(E)` on a vector space `V` whose matrix
coefficients are compactly supported modulo the centre. Suppose that the compact open subgroups of
`G(E)` whose pro-order is invertible in the coefficients form a neighbourhood basis of `1`. For
every cocharacter `λ` of `G` with nontrivial `U(λ)(E)`, the coinvariants of `V` under `U(λ)(E)` are
zero: for a unit `t` of `E` whose powers tend to `0`, conjugation by `λ(t)` contracts `U(λ)(E)`, and
for every neighbourhood `W` of the identity, each point of `G(E)` close enough to the identity is a
product of a point of `U(λ)(E)` and a point of `P(-λ)(E)` all of whose conjugates by powers of
`λ(t)⁻¹` lie in `W`. So
`Representation.HasCompactMatrixCoefficientsModCenter.coinvariantsKer_comp_subtype_eq_top` applies.
The group `G` need not be reductive, and no integral model or Iwahori subgroup is used.

## Main results

* `Representation.HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unipotent_eq_top`: the
  vectors `u v - v` with `u` in `U(λ)(E)` span `V`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 5.3.1.
-/

public section

open Filter Module TauCeti TauCeti.Cocharacter TauCeti.PointTopology Topology ValuativeRel WithConv

universe u

namespace Representation

/-- **A representation that is compact modulo the centre has no coinvariants under `U(λ)`.** Let `G`
be a smooth affine group, `λ` a cocharacter of `G`, and `ρ` a smooth representation of `G(E)`, for a
nonarchimedean local field `E`, with matrix coefficients compactly supported modulo the centre. If
`U(λ)(E)` is nontrivial, then the vectors `u v - v` with `u` in `U(λ)(E)` span `V`. The compact open
subgroups of `G(E)` of pro-order invertible in the coefficients are assumed to form a neighbourhood
basis of `1`. -/
theorem HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unipotent_eq_top
    {k : Type*} {R H E : Type u} {V : Type*} [Field k] [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Algebra.Smooth R H] [Field E] [Algebra R E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [AddCommGroup V] [Module k V]
    {ρ : Representation k (WithConv (H →ₐ[R] E)) V} [HasCompactMatrixCoefficientsModCenter ρ]
    (hG : HasCofinalUnitProOrder k (WithConv (H →ₐ[R] E))) {l : H →ₐc[R] LaurentPolynomial R}
    (hl : unipotent E l ≠ ⊥) : Coinvariants.ker (ρ.comp (unipotent E l).subtype) = ⊤ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let t : Eˣ := Units.mk0 (π : E) (by simpa using hπ.ne_zero)
  have ht : Tendsto (fun n : ℕ ↦ ((t ^ n : Eˣ) : E)) atTop (𝓝 0) := by
    simpa [t, IsTopologicallyNilpotent] using hπ.isTopologicallyNilpotent_coe
  obtain ⟨⟨u, hu⟩, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hl
  refine coinvariantsKer_comp_subtype_eq_top hG (a := pointsHom E l t) (u := u)
    (parabolic_le_normalizer_unipotent (levi_le_parabolic (pointsHom_mem_levi t)))
    (fun h ↦ hu1 (Subtype.ext h))
    (by simpa only [map_pow] using BialgHom.tendsto_pointsHom_conj_nhds_one ht hu)
    fun W hW ↦ ?_
  -- The powers of `t` lie in the compact set `{t ^ n} ∪ {0}`.
  filter_upwards [l.unipotent_mul_parabolic_oppositeCocharacter_inter_mem_nhds_one
    (l.oppositeCocharacter.eventually_forall_pointsHom_conj_mem
      ht.isCompact_insert_range hW)]
  rintro _ ⟨n, hn, y, ⟨hy, hyW⟩, rfl⟩
  refine ⟨n, hn, y, rfl, fun j ↦ ?_⟩
  simpa [pointsHom_oppositeCocharacter] using hyW hy (t ^ j) (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

end Representation
