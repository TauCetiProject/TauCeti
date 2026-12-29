/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.BaseChange.Basic
public import TauCeti.RingTheory.Connection.DeRham
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Integrability of a pulled-back connection

Let `φ : B ⊗ Ω → Ω'` be a map of one-forms along `A → B` compatible with derivations `d` and `d'`,
and let `∇` be a connection on an `A`-module `M`. If the induced map of forms intertwines exterior
derivatives extending `d` and `d'`, then `m ⊗ ξ ↦ (1 ⊗ m) ⊗ φ ξ` commutes with the exterior
derivatives of `∇` and its pullback `∇_B` (giving the map of de Rham complexes when `∇` is
integrable). Hence the curvature of `∇_B` is the pullback of the curvature of `∇`, and the pullback
of an integrable connection is integrable.

## References

* The Stacks Project, [Remark 60.6.9](https://stacks.math.columbia.edu/tag/07KJ).
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω S B Ω' M : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] [CommRing B]
  [Algebra S B] [Algebra A B] [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  [AddCommGroup Ω'] [Module B Ω'] [Module S Ω'] [IsScalarTower S B Ω']
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {d : Derivation R A Ω} {d' : Derivation S B Ω'}
  (c : ModuleConnection d M) (φ : B ⊗[A] Ω →ₗ[B] Ω')
  (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))
  {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
  {D' : ExteriorAlgebra B Ω' →ₗ[S] ExteriorAlgebra B Ω'}
  (hD : d.IsExtDeriv D) (hD' : d'.IsExtDeriv D')
  (hι : ∀ ω, D' (ExteriorAlgebra.ι B (φ (1 ⊗ₜ ω))) =
    ExteriorAlgebra.semilinearMap (φ ∘ₛₗ TensorProduct.mkSemilinear A B)
      (D (ExteriorAlgebra.ι A ω)))

include hι in
/-- The map `m ⊗ ξ ↦ (1 ⊗ m) ⊗ φ ξ` commutes with the exterior derivatives of `∇` and its
pullback, provided `φ` is compatible with `D` and `D'` on one-forms. When `∇` is integrable, this
gives the map of de Rham complexes. -/
theorem map_extDeriv_baseChange (x : M ⊗[A] ExteriorAlgebra A Ω) :
    TensorProduct.map (TensorProduct.mkSemilinear A B)
        (ExteriorAlgebra.semilinearMapLinear (φ ∘ₛₗ TensorProduct.mkSemilinear A B))
        (c.extDeriv hD x) =
      (c.baseChange d' φ hφ).extDeriv hD'
        (TensorProduct.map (TensorProduct.mkSemilinear A B)
          (ExteriorAlgebra.semilinearMapLinear (φ ∘ₛₗ TensorProduct.mkSemilinear A B)) x) :=
  (isSemilinearHorizontal_mkSemilinear c d' φ hφ).map_extDeriv hD hD'
    (hD.apply_semilinearMap hD' (by simpa using hφ) (by simpa using hι)) x

include hι in
/-- The curvature of the pullback is the pullback of the curvature when the induced map of
forms is compatible with the exterior derivatives on one-forms. -/
theorem curvature_baseChange_one_tmul (m : M) :
    (c.baseChange d' φ hφ).curvature hD' (1 ⊗ₜ m) =
      TensorProduct.map (TensorProduct.mkSemilinear A B)
        (ExteriorAlgebra.semilinearMapLinear (φ ∘ₛₗ TensorProduct.mkSemilinear A B))
        (c.curvature hD m) := by
  simpa only [TensorProduct.mkSemilinear_apply] using
    ((isSemilinearHorizontal_mkSemilinear c d' φ hφ).map_curvature hD hD'
      (hD.apply_semilinearMap hD' (by simpa using hφ) (by simpa using hι)) m).symm

include hι in
/-- **The pullback of an integrable connection is integrable** when the induced map of forms
is compatible with the exterior derivatives on one-forms. -/
theorem IsIntegrable.baseChange {c : ModuleConnection d M} (hc : c.IsIntegrable hD) :
    (c.baseChange d' φ hφ).IsIntegrable hD' :=
  (isIntegrable_iff ..).2 <| LinearMap.congr_fun (g := 0) <| LinearMap.ext_one_tmul fun m ↦ by
    rw [curvature_baseChange_one_tmul c φ hφ hD hD' hι, (isIntegrable_iff c hD).1 hc m, map_zero,
      LinearMap.zero_apply]

end TauCeti.ModuleConnection
