/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Iwahori.Jacquet

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Localization
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.Topology.Algebra.Valued.Nonarchimedean
import TauCeti.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# Pro-`p` Iwahori exponents and equivariant forms on the Jacquet module

Let `K` be a valued field with valuation subring `𝒪`, with a uniformizer and multiplicatively
Archimedean value group, and let `I₁ ⊆ GL_N(K)` be the pro-`p` Iwahori subgroup, assumed compact
with pro-order invertible in the commutative ring `R`. Let `𝒯 = Fin N → Kˣ` be the diagonal torus,
`𝒩` the upper unitriangular subgroup and `𝒯₁` the subgroup of `t ∈ 𝒯` whose diagonal matrix lies in
`I₁`. For a smooth representation `ρ` of `GL_N(K)` on `V`, write `pr_𝒩 : V → V_𝒩` for the projection
onto the unnormalised Jacquet module and `ρ_𝒩 = ρ.jacquetRep` for the action of `𝒯` on `V_𝒩`.

An exponent of `ρ` for a character `ξ` of `𝒯` is a linear map `ℓ` on `V` with
`ℓ (ρ t (e_{I₁} v)) = ξ t • ℓ v` for all dominant `t`, where `e_{I₁}` is the averaging projector
onto `V^{I₁}`. When `ξ` is trivial on `𝒯₁`, the map `ℓ_N ↦ ℓ_N ∘ pr_𝒩 ∘ e_{I₁}` is a bijection
from the `ξ`-equivariant linear maps on `V_𝒩` onto the exponents for `ξ`. When `ξ` is not trivial
on `𝒯₁`, every exponent for `ξ` with values in a torsion-free module is zero.

## Main definitions

* `Representation.jacquetFormEquivExponent`: the bijection `ℓ_N ↦ ℓ_N ∘ pr_𝒩 ∘ e_{I₁}` from
  `ξ`-equivariant linear maps on `V_𝒩` to exponents for `ξ`.

## Main results

* `Representation.isSmooth_jacquetRep`: the action of `𝒯` on `V_𝒩` is smooth.
* `Representation.hasUnitProOrder_comap_diagonal_iwahoriOne`: `𝒯₁` has invertible pro-order.
* `Representation.jacquetFormEquivExponent_apply_val_apply_of_mem_invariants`: on `V^{I₁}` the
  exponent attached to `ℓ_N` is `ℓ_N ∘ pr_𝒩`.
* `Representation.exists_ne_zero_isExponent_iff_exists_ne_zero_jacquetRep`: a nonzero exponent for
  `ξ` exists if and only if `ξ` is trivial on `𝒯₁` and `V_𝒩` has a nonzero `ξ`-equivariant linear
  map.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), Propositions 2.4 and 2.5, pp. 395–396.
-/

public section

open Matrix

namespace Representation

/-- The torus representation on the unnormalised Jacquet module of a smooth representation of
`GL_m(K)` is smooth. -/
instance isSmooth_jacquetRep {R K m V : Type*} [CommRing R] [Ring K] [TopologicalSpace K]
    [ContinuousMul K] [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ] : IsSmooth ρ.jacquetRep :=
  have : IsSmooth (ρ.comp (GeneralLinearGroup.diagonal (R := K) (n := m))) :=
    IsSmooth.comp TauCeti.continuous_diagGL
  IsSmooth.of_surjective (ρ := ρ.comp (GeneralLinearGroup.diagonal (R := K) (n := m)))
    ⟨Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype), fun t ↦
      LinearMap.ext fun v ↦ (ρ.jacquetRep_apply_mk t v).symm⟩
    (Coinvariants.mk_surjective _)

section Torus

variable {R K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [LinearOrder m]

/-- If the pro-`p` Iwahori subgroup `I₁` of `GL_m(K)` is compact, then so is the group `𝒯₁` of
diagonal tuples lying in `I₁`. -/
instance compactSpace_comap_diagonal_iwahoriOne
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))] :
    CompactSpace (((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).comap
        (GeneralLinearGroup.diagonal (R := K) (n := m))) :=
  isCompact_iff_compactSpace.1 <|
    TauCeti.isClosedEmbedding_diagGL.isCompact_preimage (isCompact_iff_compactSpace.2 ‹_›)

/-- If the pro-`p` Iwahori subgroup `I₁` of `GL_m(K)` is compact of invertible pro-order, then the
group `𝒯₁` of diagonal tuples lying in `I₁` has invertible pro-order. -/
theorem hasUnitProOrder_comap_diagonal_iwahoriOne [Semiring R]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))) :
    TauCeti.HasUnitProOrder R (((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).comap
        (GeneralLinearGroup.diagonal (R := K) (n := m))) :=
  hI.of_isEmbedding (f := (GeneralLinearGroup.diagonal (R := K) (n := m)).subgroupComap _) <|
    .of_comp (TauCeti.continuous_diagGL.restrictPreimage) continuous_subtypeVal
      (TauCeti.isEmbedding_diagGL.comp .subtypeVal)

end Torus

section Exponent

variable {R K Γ₀ V W : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [MulArchimedean Γ₀ˣ] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {N : ℕ} (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  (hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))))
  {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
  (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
    (Valued.v (R := K)).valuationSubring.valuation x ≤
      (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
  (ξ : (Fin N → Kˣ) →* R)
  (hξ : ∀ t ∈ ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K))).comap
      (GeneralLinearGroup.diagonal (R := K) (n := Fin N)), ξ t = 1)

variable (W) in
/-- **Exponents and equivariant forms on the Jacquet module.** If the character `ξ` of the diagonal
torus `𝒯` is trivial on `𝒯₁`, then `ℓ_N ↦ ℓ_N ∘ pr_𝒩 ∘ e_{I₁}` is a bijection from the linear maps
`ℓ_N : V_𝒩 →ₗ[R] W` with `ℓ_N (ρ_𝒩 t u) = ξ t • ℓ_N u` for all `t ∈ 𝒯` onto the exponents of `ρ` for
`I₁`, the dominant diagonal matrices and `ξ`. An exponent is only required to transform by `ξ` under
dominant `t`; since the dominant tuples generate `𝒯`, the corresponding `ℓ_N` does so under all of
`𝒯`. -/
noncomputable def jacquetFormEquivExponent :
    {ℓ_N : Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) →ₗ[R] W //
        ∀ t u, ℓ_N (ρ.jacquetRep t u) = ξ t • ℓ_N u} ≃
      {ℓ : V →ₗ[R] W // IsExponent ρ
        ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) hI
        ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N))
        (ξ.comp ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagEntries (Fin N))) ℓ} :=
  exponentEquiv (hasUnitProOrder_comap_diagonal_iwahoriOne hI) (Coinvariants.mk _)
    (ρ.iwahoriInvariantsEquivJacquetInvariants hI hϖ hϖ_max)
    (ρ.coe_iwahoriInvariantsEquivJacquetInvariants_apply hI hϖ hϖ_max)
    (fun t v hv ↦ by
      have ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation
          (((Valued.v (R := K)).valuationSubring.valuation.dominantDiagEntries (Fin N) t i : Kˣ) :
            K) := by
        rw [← Valuation.diagGL_mem_dominantDiagSubmonoid_iff,
          Valuation.diagonal_dominantDiagEntries]
        exact t.property
      simpa only [Valuation.diagonal_dominantDiagEntries] using
        coinvariantsMk_uOperator_iwahoriOne ρ hI ht hv)
    (by
      have := (Valued.v (R := K)).mulArchimedean_valueGroup_units_valuationSubring
      obtain ⟨s, hs, -⟩ := exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
      rw [Valuation.range_dominantDiagEntries]
      exact Valuation.closure_dominantTorus_eq_top _ hs)
    ξ hξ

/-- `jacquetFormEquivExponent` sends `ℓ_N` to `ℓ_N ∘ pr_𝒩 ∘ e_{I₁}`. -/
@[simp]
theorem jacquetFormEquivExponent_apply_val
    (ℓ_N : {ℓ_N : Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) →ₗ[R]
      W // ∀ t u, ℓ_N (ρ.jacquetRep t u) = ξ t • ℓ_N u}) :
    (ρ.jacquetFormEquivExponent W hI hϖ hϖ_max ξ hξ ℓ_N).val =
      ℓ_N.val ∘ₗ Coinvariants.mk _ ∘ₗ smoothAverage (ρ.comp (Subgroup.subtype _)) hI :=
  exponentEquiv_apply_val ..

/-- On `V^{I₁}` the exponent attached to `ℓ_N` is `ℓ_N ∘ pr_𝒩`. -/
theorem jacquetFormEquivExponent_apply_val_apply_of_mem_invariants
    (ℓ_N : {ℓ_N : Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) →ₗ[R]
      W // ∀ t u, ℓ_N (ρ.jacquetRep t u) = ξ t • ℓ_N u})
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.jacquetFormEquivExponent W hI hϖ hϖ_max ξ hξ ℓ_N).val v =
      ℓ_N.val (Coinvariants.mk _ v) :=
  exponentEquiv_apply_val_apply_of_mem_invariants (hv := hv) ..

include hϖ hϖ_max in
omit hξ in
/-- **Characters with a nonzero exponent.** For values in a torsion-free `R`-module
`W`, there is a nonzero exponent for the character `ξ` of the diagonal torus `𝒯` if and only if `ξ`
is trivial on `𝒯₁` and there is a nonzero linear map from the Jacquet module `V_𝒩` to `W` that
transforms by `ξ` under `𝒯`. -/
theorem exists_ne_zero_isExponent_iff_exists_ne_zero_jacquetRep [NoZeroSMulDivisors R W] :
    (∃ ℓ : V →ₗ[R] W, ℓ ≠ 0 ∧ IsExponent ρ
        ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) hI
        ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid (Fin N))
        (ξ.comp ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagEntries (Fin N))) ℓ) ↔
      (∀ t ∈ ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (GeneralLinearGroup.diagonal (R := K) (n := Fin N)), ξ t = 1) ∧
      ∃ ℓ_N : Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) →ₗ[R] W,
        ℓ_N ≠ 0 ∧ ∀ t u, ℓ_N (ρ.jacquetRep t u) = ξ t • ℓ_N u := by
  constructor
  · rintro ⟨ℓ, h0, hℓ⟩
    have hξ : ∀ t ∈ ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (GeneralLinearGroup.diagonal (R := K) (n := Fin N)), ξ t = 1 := by
      intro t ht
      by_contra hne
      refine h0 (hℓ.eq_zero_of_apply_ne_one (t := ⟨GeneralLinearGroup.diagonal t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).2 ?_⟩) ht (by simpa using hne))
      -- The diagonal entries of an element of `I₁` are units, so the tuple `t` is dominant.
      have hone (i : Fin N) :
          (Valued.v (R := K)).valuationSubring.valuation (t i : K) = 1 := by
        have hi := (TauCeti.mem_map_iwahoriOne_iff_valued.1 ht).2.2 i
        rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply_eq] at hi
        have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
        refine heq.eq_one_iff_eq_one.1 ?_
        simpa using Valuation.map_add_eq_of_lt_left Valued.v (hi.trans_eq (map_one _).symm)
      exact fun i j _ ↦ by simp only [hone, le_refl]
    let E := ρ.jacquetFormEquivExponent W hI hϖ hϖ_max ξ hξ
    refine ⟨hξ, (E.symm ⟨ℓ, hℓ⟩).val, fun h ↦ h0 ?_, (E.symm ⟨ℓ, hℓ⟩).property⟩
    have hE := congrArg Subtype.val (E.apply_symm_apply ⟨ℓ, hℓ⟩)
    rw [jacquetFormEquivExponent_apply_val, h, LinearMap.zero_comp] at hE
    exact hE.symm
  · rintro ⟨hξ, ℓ_N, h0, hℓ_N⟩
    let E := ρ.jacquetFormEquivExponent W hI hϖ hϖ_max ξ hξ
    refine ⟨(E ⟨ℓ_N, hℓ_N⟩).val, fun h ↦ h0 ?_, (E ⟨ℓ_N, hℓ_N⟩).property⟩
    have hE : E ⟨ℓ_N, hℓ_N⟩ = E ⟨0, by simp⟩ := Subtype.ext <| by
      rw [h, jacquetFormEquivExponent_apply_val, LinearMap.zero_comp]
    exact congrArg Subtype.val (E.injective hE)

end Exponent

end Representation
