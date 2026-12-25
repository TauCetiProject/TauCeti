/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.BaseChange
public import TauCeti.RingTheory.Connection.DeRham

/-!
# Integrability of a pulled-back connection

Let `φ : B ⊗ Ω → Ω'` be a map of one-forms along `A → B` compatible with derivations `d` and `d'`,
and let `∇` be a connection on an `A`-module `M`. If the induced map of forms intertwines exterior
derivatives extending `d` and `d'`, then `m ⊗ ξ ↦ (1 ⊗ m) ⊗ φ ξ` maps the de Rham complex of
`(M, ∇)` to that of its pullback `(B ⊗ M, ∇_B)`. Hence the curvature of `∇_B` is the pullback of
the curvature of `∇`, and the pullback of an integrable connection is integrable.

## References

* The Stacks Project, Section 60.6 (Tag 07I5).
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω S B Ω' M : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] [CommRing B]
  [Algebra S B] [Algebra A B] [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup Ω'] [Module B Ω'] [Module S Ω'] [AddCommGroup M] [Module A M]
  {d : Derivation R A Ω} {d' : Derivation S B Ω'}

/-- The map `m ↦ φ (1 ⊗ m)`, semilinear along `A → B`, attached to a `B`-linear `φ` on `B ⊗ M`. -/
def _root_.TauCeti.restrictOneTmul {N : Type*} [AddCommGroup N] [Module B N]
    (φ : B ⊗[A] M →ₗ[B] N) : M →ₛₗ[algebraMap A B] N where
  toFun m := φ (1 ⊗ₜ m)
  map_add' m n := by rw [tmul_add, map_add]
  map_smul' a m := by rw [tmul_smul, ← algebraMap_smul B a, map_smul]

@[simp]
theorem _root_.TauCeti.restrictOneTmul_apply {N : Type*} [AddCommGroup N] [Module B N]
    (φ : B ⊗[A] M →ₗ[B] N) (m : M) : restrictOneTmul φ m = φ (1 ⊗ₜ m) := (rfl)

variable (c : ModuleConnection d M) (φ : B ⊗[A] Ω →ₗ[B] Ω')
  (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] d a) = d' (algebraMap A B a))

/-- The map `m ↦ 1 ⊗ m` from a module with connection to its pullback is horizontal. -/
theorem isSemilinearHorizontal_restrictOneTmul :
    c.IsSemilinearHorizontal (c.baseChange d' φ hφ) (restrictOneTmul φ)
      (restrictOneTmul (M := M) (B := B) LinearMap.id) := by
  refine (isSemilinearHorizontal_iff ..).2 fun m ↦ ?_
  simp only [restrictOneTmul_apply, LinearMap.id_apply, baseChange_tmul, Derivation.map_one_eq_zero,
    tmul_zero, add_zero]
  induction c m using TensorProduct.inductionOn with
  | tmul x ω => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]

variable [IsScalarTower R A Ω] [IsScalarTower S B Ω'] [Module R M] [IsScalarTower R A M]
  [SMulCommClass A S B]
  {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}
  {D' : ExteriorAlgebra B Ω' →ₗ[S] ExteriorAlgebra B Ω'}
  (hD : d.IsExtDeriv D) (hD' : d'.IsExtDeriv D')
  (hι : ∀ ω, D' (ExteriorAlgebra.ι B (φ (1 ⊗ₜ ω))) =
    ExteriorAlgebra.semilinearMap (restrictOneTmul φ) (D (ExteriorAlgebra.ι A ω)))

include hι in
/-- **The map of de Rham complexes** from `(M, ∇)` to its pullback. -/
theorem map_extDeriv_baseChange (x : M ⊗[A] ExteriorAlgebra A Ω) :
    TensorProduct.map (restrictOneTmul LinearMap.id)
        (ExteriorAlgebra.semilinearMapLinear (restrictOneTmul φ)) (c.extDeriv hD x) =
      (c.baseChange d' φ hφ).extDeriv hD' (TensorProduct.map (restrictOneTmul LinearMap.id)
        (ExteriorAlgebra.semilinearMapLinear (restrictOneTmul φ)) x) :=
  (isSemilinearHorizontal_restrictOneTmul c φ hφ).map_extDeriv hD hD'
    (hD.apply_semilinearMap hD' (by simpa using hφ) (by simpa using hι)) x

include hι in
/-- The curvature of the pullback is the pullback of the curvature. -/
theorem curvature_baseChange_one_tmul (m : M) :
    (c.baseChange d' φ hφ).curvature hD' (1 ⊗ₜ m) =
      TensorProduct.map (restrictOneTmul LinearMap.id)
        (ExteriorAlgebra.semilinearMapLinear (restrictOneTmul φ)) (c.curvature hD m) := by
  rw [curvature_eq_extDeriv_extDeriv_tmul_one, curvature_eq_extDeriv_extDeriv_tmul_one,
    map_extDeriv_baseChange c φ hφ hD hD' hι, map_extDeriv_baseChange c φ hφ hD hD' hι]
  simp

include hι in
/-- **The pullback of an integrable connection is integrable.** -/
theorem IsIntegrable.baseChange {c : ModuleConnection d M} (hc : c.IsIntegrable hD) :
    (c.baseChange d' φ hφ).IsIntegrable hD' := by
  refine (isIntegrable_iff ..).2 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    rw [tmul_eq_smul_one_tmul, map_smul, curvature_baseChange_one_tmul c φ hφ hD hD' hι,
      (isIntegrable_iff c hD).1 hc m, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

end TauCeti.ModuleConnection
