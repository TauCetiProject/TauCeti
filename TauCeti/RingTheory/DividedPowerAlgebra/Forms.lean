/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.LiftExterior
public import TauCeti.RingTheory.DividedPowerAlgebra.Derivation
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.DividedPowerAlgebra.Basis

/-!
# Divided-power differential forms along a linear map

Let `M` and `Q` be modules over a commutative ring `R`, let `Γ = Γ_R(M)` be the divided power
algebra of `M`, and let `π : M →ₗ[R] Q` be a linear map. The *divided-power forms* are the exterior
algebra

`Ω = ⋀_Γ (Γ ⊗[R] Q)`,

which Mathlib's `ExteriorAlgebra.baseChangeEquiv` identifies with `Γ ⊗[R] ⋀_R Q`, graded by
exterior degree. Along `π` they carry the differential `d = (derivation π).liftExterior`, the
extension (`Derivation.liftExterior`) of the divided-power derivation
`TauCeti.DividedPowerForms.derivation π : Γ → Γ ⊗[R] Q`. It is determined by

* `d (γₙ₊₁(m)) = γₙ(m) · ι (1 ⊗ₜ π m)` for the divided powers `γₙ(m) = dp R n m` in degree zero,
* `d (ι (1 ⊗ₜ q)) = 0` for every `q : Q`,

and by the graded Leibniz rule. This file shows that `d` squares to zero in every characteristic,
so that `Ω` is a differential graded `R`-algebra
(`TauCeti.DividedPowerForms.isExtDeriv_liftExterior_derivation`): by the Leibniz rule this reduces
to the generators `γₙ₊₂(m)`, where it is `γₙ(m) · ι (1 ⊗ₜ π m) ∧ ι (1 ⊗ₜ π m) = 0`.

For `π = id` this is the divided-power de Rham complex of `Γ_R(M)`. For `M = R^σ` and `π` the
quotient map onto `R^σ ⧸ R ∙ (1, …, 1)` it is Deligne's algebra of relative divided-power forms on
the simplex with vertex set `σ`: the differential kills the coordinate sum `t` (so `dt = 0`),
but `t` itself is retained, and the forms `γᵣ(t)` are cycles over which `d` is linear
(`TauCeti.DividedPowerForms.liftExterior_derivation_algebraMap_map_mul`).

## Main definitions

* `TauCeti.DividedPowerForms R M Q`: the algebra `⋀_Γ (Γ ⊗[R] Q)` of divided-power forms.
* `TauCeti.DividedPowerForms.derivation π`: the derivation `Γ → Γ ⊗[R] Q`,
  `γₙ₊₁(m) ↦ γₙ(m) • (1 ⊗ₜ π m)`, whose extension is the differential.

## Main results

* `TauCeti.DividedPowerForms.liftExterior_derivation_algebraMap_dp_succ`: the differential of a
  divided power.
* `TauCeti.DividedPowerForms.liftExterior_derivation_liftExterior`: the differential squares to
  zero.
* `TauCeti.DividedPowerForms.isExtDeriv_liftExterior_derivation`: it is an exterior derivative
  extending `derivation π`, so the divided-power forms along `π` are a differential graded
  `R`-algebra.
* `TauCeti.DividedPowerForms.liftExterior_derivation_algebraMap_map_mul`: the divided powers of a
  module mapped into the kernel of `π` are cycles, and the differential is linear over them.
* `TauCeti.DividedPowerForms.algHom_ext_of_span_eq_top`, `TauCeti.DividedPowerForms.algHom_ext`:
  `R`-algebra maps out of the divided-power forms are determined by their values on the divided
  powers `γₙ(m)` and the one-forms `ι (1 ⊗ₜ q)`, for `m` and `q` in spanning families.

## References

* [P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (5.1.6.1)–(5.1.6.3)]
-/

public section

noncomputable section

open TensorProduct DividedPowerAlgebra

namespace TauCeti

namespace DividedPowerForms

section Derivation

variable {R M Q : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid Q]
  [Module R Q] (π : M →ₗ[R] Q)

/-- The derivation `Γ_R(M) → Γ_R(M) ⊗[R] Q` underlying the differential of the divided-power forms
along `π`: the divided-power derivation with `γₙ₊₁(m) ↦ γₙ(m) • (1 ⊗ₜ π m)`. It is the universal
divided-power derivation followed by the base change of `π`
(`TauCeti.DividedPowerForms.baseChange_compDer_dpDifferential`). -/
def derivation : Derivation R (DividedPowerAlgebra R M) (DividedPowerAlgebra R M ⊗[R] Q) :=
  dpDerivation (TensorProduct.mk R (DividedPowerAlgebra R M) Q 1 ∘ₗ π)

@[simp]
theorem derivation_dp_succ (n : ℕ) (m : M) :
    derivation π (dp R (n + 1) m) = dp R n m ⊗ₜ[R] π m := by
  rw [derivation, dpDerivation_dp_succ, LinearMap.comp_apply, TensorProduct.mk_apply,
    smul_tmul', smul_eq_mul, mul_one]

@[simp]
theorem derivation_dp_zero (m : M) : derivation π (dp R 0 m) = 0 :=
  dpDerivation_dp_zero _ m

@[simp]
theorem derivation_embed (m : M) : derivation π (embed R M m) = 1 ⊗ₜ[R] π m := by
  rw [embed_def, derivation_dp_succ, dp_zero]

/-- The derivation along `π` is the universal divided-power derivation followed by the base change
of `π`. -/
theorem baseChange_compDer_dpDifferential :
    (π.baseChange (DividedPowerAlgebra R M)).compDer (dpDifferential R M) = derivation π :=
  eq_dpDerivation_iff.mpr fun n m ↦ by simp [smul_tmul']

/-- The derivation along `π` kills the divided powers of a module mapped into the kernel of `π`. -/
theorem derivation_map_eq_zero {K : Type*} [AddCommMonoid K] [Module R K] {g : K →ₗ[R] M}
    (hg : π ∘ₗ g = 0) (a : DividedPowerAlgebra R K) : derivation π (map R g a) = 0 :=
  dpDerivation_map_eq_zero (by rw [LinearMap.comp_assoc, hg, LinearMap.comp_zero]) a

end Derivation

end DividedPowerForms

variable (R M Q : Type*) [CommRing R] [AddCommMonoid M] [Module R M] [AddCommGroup Q]
  [Module R Q]

/-- The *divided-power forms* `⋀_Γ (Γ ⊗[R] Q)` over the divided power algebra `Γ = Γ_R(M)`: the
exterior algebra over `Γ` of the scalar extension of `Q`. Mathlib's
`ExteriorAlgebra.baseChangeEquiv` identifies it with `Γ ⊗[R] ⋀_R Q`. A linear map `π : M → Q`
equips it with the differential `(TauCeti.DividedPowerForms.derivation π).liftExterior`. -/
abbrev DividedPowerForms : Type _ :=
  ExteriorAlgebra (DividedPowerAlgebra R M) (DividedPowerAlgebra R M ⊗[R] Q)

namespace DividedPowerForms

variable {R M Q} (π : M →ₗ[R] Q)

/-- The differential of a divided power `γₙ₊₁(m)` is `γₙ(m) · ι (1 ⊗ₜ π m)`. -/
theorem liftExterior_derivation_algebraMap_dp_succ (n : ℕ) (m : M) :
    (derivation π).liftExterior (algebraMap _ (DividedPowerForms R M Q) (dp R (n + 1) m)) =
      algebraMap _ _ (dp R n m) * ExteriorAlgebra.ι _ (1 ⊗ₜ[R] π m) := by
  rw [Derivation.liftExterior_algebraMap, derivation_dp_succ,
    ExteriorAlgebra.ι_tmul_eq_algebraMap_mul]

/-- The differential of the degree-zero form `γ₁(m) = m` is the one-form `ι (1 ⊗ₜ π m)`. -/
theorem liftExterior_derivation_algebraMap_embed (m : M) :
    (derivation π).liftExterior (algebraMap _ (DividedPowerForms R M Q) (embed R M m)) =
      ExteriorAlgebra.ι _ (1 ⊗ₜ[R] π m) := by
  rw [Derivation.liftExterior_algebraMap, derivation_embed]

/-- The differential kills the exact one-forms `ι (derivation π a)`. -/
theorem liftExterior_derivation_ι_derivation (a : DividedPowerAlgebra R M) :
    (derivation π).liftExterior (ExteriorAlgebra.ι _ (derivation π a)) = 0 := by
  -- By the Leibniz rule it suffices to check the generators `a = γₙ(m)`; for `n ≥ 2` the value is
  -- `γₙ₋₂(m) * ι (1 ⊗ₜ π m) * ι (1 ⊗ₜ π m) = 0`.
  induction a using DividedPowerAlgebra.induction_on with
  | C r => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | dp x n m hx =>
    rw [Derivation.liftExterior_ι_apply_mul, hx, mul_zero, add_zero]
    rcases n with _ | _ | n
    · simp [dp_zero]
    · simp [dp_zero]
    · rw [derivation_dp_succ, Derivation.liftExterior_ι_tmul, derivation_dp_succ,
        ExteriorAlgebra.ι_tmul_eq_algebraMap_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero,
        mul_zero]

/-- **The differential of the divided-power forms squares to zero**, in every characteristic. -/
@[simp]
theorem liftExterior_derivation_liftExterior (x : DividedPowerForms R M Q) :
    (derivation π).liftExterior ((derivation π).liftExterior x) = 0 :=
  (derivation π).liftExterior_liftExterior (liftExterior_derivation_ι_derivation π) x

/-- **The divided-power forms along `π` form a differential graded `R`-algebra**: the extension of
`derivation π` is an exterior derivative on `⋀_Γ (Γ ⊗[R] Q)`, graded by exterior degree. -/
theorem isExtDeriv_liftExterior_derivation :
    (derivation π).IsExtDeriv (derivation π).liftExterior :=
  (derivation π).isExtDeriv_liftExterior (liftExterior_derivation_ι_derivation π)

/-- The divided powers of a module mapped into the kernel of `π` are cycles. -/
theorem liftExterior_derivation_algebraMap_map {K : Type*} [AddCommMonoid K] [Module R K]
    {g : K →ₗ[R] M} (hg : π ∘ₗ g = 0) (a : DividedPowerAlgebra R K) :
    (derivation π).liftExterior (algebraMap _ (DividedPowerForms R M Q) (map R g a)) = 0 := by
  rw [Derivation.liftExterior_algebraMap, derivation_map_eq_zero π hg, map_zero]

/-- The differential is linear over the divided powers of a module mapped into the kernel of
`π`. -/
theorem liftExterior_derivation_algebraMap_map_mul {K : Type*} [AddCommMonoid K] [Module R K]
    {g : K →ₗ[R] M} (hg : π ∘ₗ g = 0) (a : DividedPowerAlgebra R K)
    (x : DividedPowerForms R M Q) :
    (derivation π).liftExterior (algebraMap _ _ (map R g a) * x) =
      algebraMap _ _ (map R g a) * (derivation π).liftExterior x := by
  rw [Derivation.liftExterior_mul, liftExterior_derivation_algebraMap_map π hg, zero_mul, zero_add,
    AlgHom.commutes]

/-! ### Algebra maps out of the forms -/

/-- If `v` spans `M` and `w` spans `Q`, then `R`-algebra maps out of the divided-power forms are
determined by their values on the divided powers `γₙ(v i)` and the one-forms `ι (1 ⊗ₜ w j)`. -/
theorem algHom_ext_of_span_eq_top {ι κ B : Type*} [Semiring B] [Algebra R B] {v : ι → M}
    {w : κ → Q} (hv : Submodule.span R (Set.range v) = ⊤)
    (hw : Submodule.span R (Set.range w) = ⊤) {f g : DividedPowerForms R M Q →ₐ[R] B}
    (hdp : ∀ n i, f (algebraMap _ _ (dp R n (v i))) = g (algebraMap _ _ (dp R n (v i))))
    (hι : ∀ j, f (ExteriorAlgebra.ι _ (1 ⊗ₜ[R] w j)) = g (ExteriorAlgebra.ι _ (1 ⊗ₜ[R] w j))) :
    f = g := by
  let φ := IsScalarTower.toAlgHom R (DividedPowerAlgebra R M) (DividedPowerForms R M Q)
  -- Degree zero: the `γₙ(v i)` generate `Γ_R(M)` as an `R`-algebra.
  have h₀ : f.comp φ = g.comp φ :=
    AlgHom.ext_of_adjoin_eq_top (adjoin_range_dp_eq_top hv) <| by
      rintro _ ⟨⟨n, i⟩, rfl⟩
      simpa [φ] using hdp n i
  -- Degree one: the `1 ⊗ₜ w j` span `Γ_R(M) ⊗[R] Q`.
  exact AlgHom.toRingHom_injective <| ExteriorAlgebra.ringHom_ext_of_span_eq_top
    (span_one_tmul_eq_top hw) (fun a ↦ by simpa [φ] using DFunLike.congr_fun h₀ a) hι

/-- `R`-algebra maps out of the divided-power forms are determined by their values on the divided
powers `γₙ(m)` and the one-forms `ι (1 ⊗ₜ q)`. -/
@[ext]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f g : DividedPowerForms R M Q →ₐ[R] B}
    (hdp : ∀ (n : ℕ) (m : M), f (algebraMap _ _ (dp R n m)) = g (algebraMap _ _ (dp R n m)))
    (hι : ∀ q : Q, f (ExteriorAlgebra.ι _ (1 ⊗ₜ[R] q)) = g (ExteriorAlgebra.ι _ (1 ⊗ₜ[R] q))) :
    f = g :=
  algHom_ext_of_span_eq_top (v := id) (w := id) (by simp) (by simp) hdp hι

end DividedPowerForms

end TauCeti
