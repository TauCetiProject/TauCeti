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
(`TauCeti.injective_singularCohomologyMap_sphereBundleProj`): by exactness of the Gysin sequence its
kernel is the image of `Hⁿ(E, E₀)`, which vanishes below the rank. So a class of low degree on the
base can be computed after pulling back to `S(E)`, where the bundle has a tautological unit section.
Over a compact base the sphere bundle is compact (`TauCeti.compactSpace_sphereBundle`), as a closed
subset of the disc bundle, which is proper over the base.

## Main results

* `TauCeti.injective_singularCohomologyMap_sphereBundleProj`: pullback to the sphere bundle is
  injective below the rank.
* `TauCeti.compactSpace_sphereBundle`: the sphere bundle over a compact base is compact.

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
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type w)
    [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖) {k : Type*} [CommRing k]
    [Linear k (ModuleCat.{w} k)] (R M : ModuleCat.{w} k) [Module.Projective k R] {n : ℕ}
    (hn : n < finrank ℝ F) :
    Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (sphereBundleProj F E)) n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨u, rfl⟩ :=
    (exact_eulerClass_singularCohomologyMap_sphereBundleProj F E hnorm R k M n x).1 hx
  rw [(ModuleCat.isZero_iff_subsingleton.1 (isZero_singularCohomology_thomPair R M hn)).elim u 0,
    map_zero]

/-- **The unit sphere bundle over a compact base is compact**, for a finite-rank real or complex
vector bundle whose fibres carry inner products with norm continuous on the total space. -/
theorem compactSpace_sphereBundle (𝕜 : Type*) [RCLike 𝕜] {B : Type w} [TopologicalSpace B]
    [CompactSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (E : B → Type w) [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
    [ContinuousFiberNorm F E] : CompactSpace (sphereBundle F E) := by
  have hD : CompactSpace (discBundle F E) := isCompact_univ_iff.1 (by
    simpa using (isProperMap_discBundle_proj 𝕜 F E).isCompact_preimage (isCompact_univ (X := B)))
  exact isCompact_iff_compactSpace.1 ((isCompact_iff_compactSpace.2 hD).of_isClosed_subset
    (isClosed_sphereBundle F E) (sphereBundle_subset_discBundle F E))

end TauCeti
