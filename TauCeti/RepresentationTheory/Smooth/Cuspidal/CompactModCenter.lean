/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Coinvariants
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.PointTopology.Dynamic
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Representations that are compact modulo the centre are quasi-cuspidal

Let `G` be a smooth affine group over a ring with a homomorphism to a nonarchimedean local field
`E`, and let `ρ` be a smooth representation of `G(E)` on a vector space `V` whose matrix
coefficients are compactly supported modulo the centre. For every cocharacter `λ` of `G` with
nontrivial `U(λ)(E)`, the coinvariants of `V` under `U(λ)(E)` are zero: for a unit `t` of `E` whose
powers tend to `0`, conjugation by `λ(t)` contracts `U(λ)(E)`, and near the identity `G(E)` is the
product of `U(λ)(E)` and `P(-λ)(E)`, on which the conjugates by powers of `λ(t)⁻¹` stay close to the
identity. So
`Representation.HasCompactMatrixCoefficientsModCenter.coinvariantsKer_comp_subtype_eq_top` applies.
The group `G` need not be reductive, and no integral model or Iwahori subgroup is used.

Consequently `ρ` is quasi-cuspidal if the unipotent radical of every proper parabolic subgroup of
`G` contains a nontrivial group of the form `U(λ)(E)`. For a connected reductive group every
parabolic subgroup is of the form `P(λ)`, with unipotent radical `U(λ)` (Springer, Lemma 15.1.2), so
the condition holds. This is one half of Harish-Chandra's theorem that the quasi-cuspidal
representations are those whose matrix coefficients are compactly supported modulo the centre.

## Main results

* `Representation.HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unipotent_eq_top`: the
  vectors `u v - v` with `u` in `U(λ)(E)` span `V`.
* `Representation.HasCompactMatrixCoefficientsModCenter.isQuasiCuspidal`: the criterion for
  quasi-cuspidality.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 5.3.1.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser (1998), §15.1.
-/

public section

open Filter Module TauCeti TauCeti.Cocharacter TauCeti.PointTopology Topology ValuativeRel WithConv

namespace Representation

/-- **A representation that is compact modulo the centre has no coinvariants under `U(λ)`.** Let `G`
be a smooth affine group, `λ` a cocharacter of `G`, and `ρ` a smooth representation of `G(E)`, for a
nonarchimedean local field `E`, with matrix coefficients compactly supported modulo the centre. If
`U(λ)(E)` is nontrivial, then the vectors `u v - v` with `u` in `U(λ)(E)` span `V`. The compact open
subgroups of `G(E)` of pro-order invertible in the coefficients are assumed to form a neighbourhood
basis of `1`. -/
theorem HasCompactMatrixCoefficientsModCenter.coinvariantsKer_unipotent_eq_top
    {k R H E V : Type*} [Field k] [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Algebra.Smooth R H] [Field E] [Algebra R E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [AddCommGroup V] [Module k V]
    {ρ : Representation k (WithConv (H →ₐ[R] E)) V} [HasCompactMatrixCoefficientsModCenter ρ]
    (hG : HasCofinalUnitProOrder k (WithConv (H →ₐ[R] E))) {l : H →ₐc[R] LaurentPolynomial R}
    (hl : unipotent E l ≠ ⊥) : Coinvariants.ker (ρ.comp (unipotent E l).subtype) = ⊤ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let t : Eˣ := Units.mk0 (π : E) (by simpa using hπ.ne_zero)
  have ht : Tendsto (fun n : ℕ ↦ ((t ^ n : Eˣ) : E)) atTop (𝓝 0) := by
    have hπ' := (isAdic_maximalIdeal E).isTopologicallyNilpotent_of_mem
      ((IsLocalRing.mem_maximalIdeal _).2 hπ.not_isUnit)
    simpa [t, IsTopologicallyNilpotent] using hπ'.map (φ := 𝒪[E].subtype) continuous_subtypeVal
  obtain ⟨⟨u, hu⟩, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hl
  refine coinvariantsKer_comp_subtype_eq_top hG (a := pointsHom E l t) (u := u)
    (parabolic_le_normalizer_unipotent (levi_le_parabolic (pointsHom_mem_levi t)))
    (fun h ↦ hu1 (Subtype.ext h))
    (by simpa only [map_pow] using BialgHom.tendsto_pointsHom_mul_mul_inv_nhds_one ht hu)
    fun W hW ↦ ?_
  -- The powers of `t` lie in the compact set `{t ^ n} ∪ {0}`.
  filter_upwards [l.unipotent_mul_parabolic_inter_mem_nhds_one
    (l.oppositeCocharacter.eventually_forall_pointsHom_mul_mul_inv_mem
      ht.isCompact_insert_range hW)]
  rintro _ ⟨n, hn, y, ⟨hy, hyW⟩, rfl⟩
  refine ⟨n, hn, y, rfl, fun j ↦ ?_⟩
  simpa [pointsHom_oppositeCocharacter] using hyW hy (t ^ j) (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

universe u

/-- **A representation that is compact modulo the centre is quasi-cuspidal**, if the unipotent
radical of each proper parabolic `F`-subgroup of `G` contains a nontrivial group `U(λ)(F)` for a
cocharacter `λ` defined over `F`. For a connected reductive group this condition holds, since the
parabolic `F`-subgroups are the groups `P(λ)`. -/
theorem HasCompactMatrixCoefficientsModCenter.isQuasiCuspidal {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} [Algebra.Smooth F G] {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (G →ₐ[F] F)) V}
    [HasCompactMatrixCoefficientsModCenter ρ]
    (hG : HasCofinalUnitProOrder k (WithConv (G →ₐ[F] F)))
    (h : ∀ I : HopfIdeal F G, I.IsParabolic F G.obj → I ≠ ⊥ → ∃ l : G →ₐc[F] LaurentPolynomial F,
      unipotent F l ≠ ⊥ ∧ unipotent F l ≤ I.unipotentRadicalPoints) : IsQuasiCuspidal ρ := by
  refine isQuasiCuspidal_iff_coinvariantsKer_eq_top.2 ⟨inferInstance, fun I hI hI' ↦ ?_⟩
  obtain ⟨l, hl, hlI⟩ := h I hI hI'
  exact top_le_iff.1 ((coinvariantsKer_unipotent_eq_top hG hl).ge.trans
    (coinvariantsKer_comp_le (ρ.comp I.unipotentRadicalPoints.subtype) (Subgroup.inclusion hlI)))

end Representation
