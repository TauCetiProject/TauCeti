/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic

/-!
# The sphere bundle below the rank

For a real vector bundle `E → B` with fibre norms, the pullback `Hⁿ(B) ⟶ Hⁿ(S(E))` along the
projection of the unit sphere bundle is injective for `n` less than the rank of `E`
(`TauCeti.injective_singularCohomologyMap_sphereBundleProj`). This follows from the corresponding
statement for the nonzero vectors `E₀`
(`TauCeti.injective_singularCohomologyMap_zeroSectionComplProjHom`), since the inclusion
`S(E) → E₀` induces isomorphisms on cohomology. So a class of low degree on the base can be computed
after pulling back to `S(E)`, where the bundle has a tautological unit section
(`TauCeti.sphereBundleTautologicalSection`).

## Main results

* `TauCeti.injective_singularCohomologyMap_sphereBundleProj`: pullback to the sphere bundle is
  injective below the rank.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the Gysin sequence).
-/

public section

open Bundle CategoryTheory Limits Module

universe w

namespace TauCeti

/-- **Pullback to the sphere bundle is injective below the rank.** For a real vector bundle with
continuous fibre norm, of rank `r` over an arbitrary base, and `n < r`, the pullback
`Hⁿ(B) ⟶ Hⁿ(S(E))` is injective, with projective chain coefficients. -/
theorem injective_singularCohomologyMap_sphereBundleProj {B : Type w} [TopologicalSpace B]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type w)
    [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖) {k : Type*} [CommRing k]
    [Linear k (ModuleCat.{w} k)] (R M : ModuleCat.{w} k) [Module.Projective k R] {n : ℕ}
    (hn : n < finrank ℝ F) :
    Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (sphereBundleProj F E)) n) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (n.zero_le.trans_lt hn)
  -- The projection factors as `S(E) → E₀ → B`, and `S(E) → E₀` is an isomorphism on cohomology.
  have := isIso_singularCohomologyMap_sphereBundleInclusion F E hnorm R k M n
  intro x y hxy
  rw [← sphereBundleInclusion_comp_zeroSectionComplProjHom, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hxy
  exact injective_singularCohomologyMap_zeroSectionComplProjHom R M hn
    ((ConcreteCategory.bijective_of_isIso _).injective hxy)

end TauCeti
