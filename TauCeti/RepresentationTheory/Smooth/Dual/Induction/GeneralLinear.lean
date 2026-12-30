/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.GeneralLinear
public import TauCeti.NumberTheory.LocalField.ParabolicQuotient
public import TauCeti.RepresentationTheory.Smooth.Dual.Induction.Parabolic
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Modulus
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# The smooth dual of normalized parabolic induction for `GL m F`

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `A` be a
commutative ring with a unit `r` such that `r² = q`. For a standard parabolic subgroup
`P = M ⋉ N` of `GL m F`, the normalized parabolic induction functor `i_P^G` commutes with the smooth
dual:

`i_P^G(σ)^∨ ≅ i_P^G(σ^∨)`,

naturally in the smooth representation `σ` of `M`. This is the general theorem
`TauCeti.SmoothRep.smoothDualNormalizedParabolicIndIso`, whose hypotheses hold here: `GL m F` and
`M` are unimodular, `GL m F ⧸ P` is compact, and `GL m F` has arbitrarily small compact open
subgroups of pro-order invertible in `A`, because `q` is a unit in `A`.

## Main definitions

* `TauCeti.SmoothRep.smoothDualNormalizedParabolicIndGLIso`: the isomorphism
  `i_P^G(σ)^∨ ≅ i_P^G(σ^∨)`.
* `TauCeti.SmoothRep.normalizedParabolicIndGLCompSmoothDualIso`: the same as an isomorphism of
  functors.

## Main results

* `TauCeti.SmoothRep.nonempty_normalizedParabolicIndGL_comp_smoothDualFunctor_iso`: such an
  isomorphism exists over every commutative ring with a unit `r` such that `r² = q`.
* `TauCeti.SmoothRep.smoothDualNormalizedParabolicIndGLIso_inv_hom_hom_apply_val`: the pairing.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 3.1.2.
-/

public section

open CategoryTheory Matrix TauCeti.HaarMeasureWithValues TopologicalSpace ValuativeRel
open scoped Pointwise

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} [CommRing A] {m : Type v'} [Fintype m] [DecidableEq m] {α : Type*}
  [LinearOrder α] {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {U₀ : OpenSubgroup (GL m F)}
  (hU₀ : IsCompact (U₀ : Set (GL m F))) (hA : HasUnitProOrder A U₀) (b : m → α) {r : Aˣ}
  (hr : (r : A) ^ 2 = Nat.card 𝓀[F])

/-- **Normalized parabolic induction for `GL m F` commutes with the smooth dual**:
`i_P^G(W)^∨ ≅ i_P^G(W^∨)`. The isomorphism is normalised by the Haar measures of `GL m F` and of `P`
that give `U₀` and `U₀ ∩ P` the volume `1`. -/
-- An abbreviation, like `normalizedParabolicIndGL`, so that the formulas for
-- `smoothDualNormalizedParabolicIndIso` apply.
noncomputable abbrev smoothDualNormalizedParabolicIndGLIso
    (W : SmoothRep.{max u v v' w} A (leviSubgroup b F)) :
    smoothDualObj.{max v v' w} ((normalizedParabolicIndGL.{u, v, v', max u w} A b r).obj W) ≅
      (normalizedParabolicIndGL.{u, v, v', max u w} A b r).obj (smoothDualObj.{max v v' w} W) :=
  have : LocallyCompactSpace (leviSubgroup b F) := isClosed_leviSubgroup.locallyCompactSpace
  smoothDualNormalizedParabolicIndIso.{w, u, max v v', max v v'} hU₀ hA
    isClosed_blockTriangularGroup
    (rightTranslationCharacter_eq_one hU₀ hA GeneralLinearGroup.modulus_conj)
    modulus_conj_leviSubgroup (unitriangularSubgroup_le_blockTriangularGroup _)
    isOpenQuotientMap_continuousLeviProjection
    (fun p ↦ by rw [continuousLeviProjection_apply, leviProjection_eq_one_iff]) _ _ _ hr W

/-- **The pairing of `i_P^G(W^∨)` with `i_P^G(W)`.** Let `K` be a compact open subgroup of
`G = GL m F` of invertible pro-order that fixes `ψ` and `f`, let `c q` represent the double coset
`q ∈ P \ G / K`, and let `W q = P ∩ c q K (c q)⁻¹`. The linear form attached to `ψ` takes at `f` the
value `∑_q μ_G(K) μ_P(W q)⁻¹ ψ(c q)(f(c q))`, for the Haar measures of `G` and `P` normalised on
`U₀` and `U₀ ∩ P`. -/
theorem smoothDualNormalizedParabolicIndGLIso_inv_hom_hom_apply_val
    (W : SmoothRep.{max u v v' w} A (leviSubgroup b F)) {K : OpenSubgroup (GL m F)}
    (hK : IsCompact (K : Set (GL m F))) (hKA : HasUnitProOrder A K)
    {c : DoubleCoset.Quotient (blockTriangularGroup F b : Set (GL m F))
      (K : Subgroup (GL m F)) → GL m F}
    (hc : ∀ q, DoubleCoset.mk (blockTriangularGroup F b) (K : Subgroup (GL m F)) (c q) = q)
    (ψ : ((normalizedParabolicIndGL.{u, v, v', max u w} A b r).obj
      (smoothDualObj.{max v v' w} W)).obj)
    (hψ : ∀ k ∈ K, ∀ g, ψ.val.val (g * k) = ψ.val.val g)
    (f : ((normalizedParabolicIndGL.{u, v, v', max u w} A b r).obj W).obj)
    (hf : ∀ k ∈ K, ∀ g, f.val.val (g * k) = f.val.val g) :
    ((smoothDualNormalizedParabolicIndGLIso.{w} hU₀ hA b hr W).inv.hom.hom ψ).val f =
      ∑ᶠ q, normalized A U₀ hU₀ hA (K.toCompactOpens hK) *
        Ring.inverse (normalized A
          (U₀.comap (blockTriangularGroup F b).subtype continuous_subtypeVal)
          (OpenSubgroup.isCompact_comap_subtype hU₀ isClosed_blockTriangularGroup)
          (hA.comap_subtype hU₀ _)
          (CompactOpens.subgroupInvTransporter isClosed_blockTriangularGroup
            (c q • K.toCompactOpens hK) (c q))) *
              (ψ.val.val (c q)).val (f.val.val (c q)) := by
  have : LocallyCompactSpace (leviSubgroup b F) := isClosed_leviSubgroup.locallyCompactSpace
  exact smoothDualNormalizedParabolicIndIso_inv_hom_hom_apply_val.{w, u, max v v', max v v'} hU₀ hA
    _ _ _ _ _ _ _ _ _ hr W hK hKA hc ψ hψ f hf

/-- **Normalized parabolic induction for `GL m F` commutes with the smooth dual**: the isomorphisms
`i_P^G(W)^∨ ≅ i_P^G(W^∨)` as an isomorphism of contravariant functors of `W`. -/
noncomputable abbrev normalizedParabolicIndGLCompSmoothDualIso :
    normalizedParabolicIndGL.{u, v, v', max u w} A b r ⋙ smoothDualFunctor.{max v v' w} A (GL m F) ≅
      smoothDualFunctor.{max v v' w} A (leviSubgroup b F) ⋙
        (normalizedParabolicIndGL.{u, v, v', max u w} A b r).op :=
  have : LocallyCompactSpace (leviSubgroup b F) := isClosed_leviSubgroup.locallyCompactSpace
  normalizedParabolicIndCompSmoothDualIso.{w, u, max v v', max v v'} hU₀ hA
    isClosed_blockTriangularGroup
    (rightTranslationCharacter_eq_one hU₀ hA GeneralLinearGroup.modulus_conj)
    modulus_conj_leviSubgroup (unitriangularSubgroup_le_blockTriangularGroup _)
    isOpenQuotientMap_continuousLeviProjection
    (fun p ↦ by rw [continuousLeviProjection_apply, leviProjection_eq_one_iff]) _ _ _ hr

include hr in
/-- Over every commutative ring with a chosen square root `r` of `q`, a unit, normalized parabolic
induction for `GL m F` commutes with the smooth dual. No compact open subgroup has to be chosen. -/
theorem nonempty_normalizedParabolicIndGL_comp_smoothDualFunctor_iso :
    Nonempty (normalizedParabolicIndGL.{u, v, v', max u w} A b r ⋙
        smoothDualFunctor.{max v v' w} A (GL m F) ≅
      smoothDualFunctor.{max v v' w} A (leviSubgroup b F) ⋙
        (normalizedParabolicIndGL.{u, v, v', max u w} A b r).op) := by
  have hq : IsUnit (Nat.card 𝓀[F] : A) := hr ▸ r.isUnit.pow 2
  obtain ⟨U₀, hU₀, hA, -⟩ := hasCofinalUnitProOrder_iff.1
    (hasCofinalUnitProOrder_generalLinearGroup m hq) Set.univ Filter.univ_mem
  exact ⟨normalizedParabolicIndGLCompSmoothDualIso.{w} hU₀ hA b hr⟩

end TauCeti.SmoothRep
