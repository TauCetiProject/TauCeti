/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.LiftExterior
public import TauCeti.RingTheory.DividedPowerAlgebra.Derivation
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.IntegerGrading
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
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
* `TauCeti.DividedPowerForms.mapOneForms S g h`: the semilinear map of one-forms
  `Γ_R(M) ⊗[R] Q → Γ_S(M') ⊗[S] Q'` induced by `g : M → M'` and `h : Q → Q'`.
* `TauCeti.DividedPowerForms.map S g h`: the `R`-algebra map of divided-power forms induced by
  `R`-linear maps `g : M → M'` and `h : Q → Q'` into modules over an `R`-algebra `S`, which is
  `DividedPowerAlgebra.map S g` in degree zero and sends `a ⊗ₜ q` to
  `DividedPowerAlgebra.map S g a ⊗ₜ h q` on one-forms.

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
* `TauCeti.DividedPowerForms.map_id`, `TauCeti.DividedPowerForms.map_comp`,
  `TauCeti.DividedPowerForms.map_map`: functoriality of the forms in the pair `(M, Q)`, also along
  a tower `R → S → T` of coefficient rings.
* `TauCeti.DividedPowerForms.derivation_map`,
  `TauCeti.DividedPowerForms.liftExterior_derivation_map`: if `h ∘ π = π' ∘ g`, the derivation and
  the differential are natural, also along `R → S`, so `map S g h` is a map of differential graded
  algebras. This gives the pullback of forms on a simplex along a map of vertex sets and their
  change of coefficients.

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

section OneForms

variable (S : Type*) [CommSemiring S] [Algebra R S]
  {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  {Q' : Type*} [AddCommMonoid Q'] [Module R Q'] [Module S Q'] [IsScalarTower R S Q']

/-- The map of one-forms `Γ_R(M) ⊗[R] Q → Γ_S(M') ⊗[S] Q'`,
`a ⊗ₜ q ↦ DividedPowerAlgebra.map S g a ⊗ₜ h q`, which is semilinear along
`DividedPowerAlgebra.map S g`. -/
def mapOneForms (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') :
    DividedPowerAlgebra R M ⊗[R] Q →ₛₗ[(DividedPowerAlgebra.map S g).toRingHom]
      DividedPowerAlgebra S M' ⊗[S] Q' :=
  (h.toSemilinearMapOfCompHom (σ := algebraMap R S)
    fun r q ↦ (algebraMap_smul S r q).symm).baseChangeₛₗ
      fun r ↦ by simp [← IsScalarTower.algebraMap_apply]

/-- The map of one-forms sends `a ⊗ₜ q` to `DividedPowerAlgebra.map S g a ⊗ₜ h q`. -/
@[simp]
theorem mapOneForms_tmul (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') (a : DividedPowerAlgebra R M)
    (q : Q) : mapOneForms S g h (a ⊗ₜ q) = DividedPowerAlgebra.map S g a ⊗ₜ h q := by
  rw [mapOneForms, LinearMap.baseChangeₛₗ_tmul, LinearMap.coe_toSemilinearMapOfCompHom,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- **The derivation along `π` is natural**, also along a change of coefficients `R → S`: if
`h ∘ π = π' ∘ g`, then the derivation along `π'` of `DividedPowerAlgebra.map S g a` is the image of
the derivation along `π` of `a` under the map of one-forms induced by `g` and `h`. -/
theorem derivation_map {π' : M' →ₗ[S] Q'} {g : M →ₗ[R] M'}
    {h : Q →ₗ[R] Q'} (hgh : ∀ m, h (π m) = π' (g m)) (a : DividedPowerAlgebra R M) :
    derivation π' (DividedPowerAlgebra.map S g a) = mapOneForms S g h (derivation π a) := by
  induction a using DividedPowerAlgebra.induction_on with
  | C r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S (DividedPowerAlgebra S M'),
      Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | dp x n m hx =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, map_add, map_smulₛₗ, map_smulₛₗ]
    congr 2
    rcases n with _ | n
    · simp only [DividedPowerAlgebra.map_apply_dp, derivation_dp_zero, map_zero]
    · rw [DividedPowerAlgebra.map_apply_dp, derivation_dp_succ, derivation_dp_succ,
        mapOneForms_tmul, DividedPowerAlgebra.map_apply_dp, hgh]

end OneForms

/-- Over one base ring the map of one-forms is the tensor product `Γ_R(g) ⊗ h`. -/
theorem coe_mapOneForms {M' Q' : Type*} [AddCommMonoid M'] [Module R M'] [AddCommMonoid Q']
    [Module R Q'] (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') :
    ⇑(mapOneForms R g h) = TensorProduct.map (DividedPowerAlgebra.map R g).toLinearMap h := by
  funext ω
  induction ω using TensorProduct.inductionOn with
  | tmul a q => rw [mapOneForms_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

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

/-! ### Functoriality -/

section Map

variable (S : Type*) [CommRing S] [Algebra R S]
  {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  {Q' : Type*} [AddCommGroup Q'] [Module R Q'] [Module S Q'] [IsScalarTower R S Q']

/-- The map of divided-power forms induced by `R`-linear maps `g : M → M'` and `h : Q → Q'` into
modules over an `R`-algebra `S`: the `R`-algebra map `⋀_Γ (Γ ⊗[R] Q) → ⋀_Γ' (Γ' ⊗[S] Q')`, for
`Γ = Γ_R(M)` and `Γ' = Γ_S(M')`, which is `DividedPowerAlgebra.map S g` in degree zero and sends the
one-form `ι (a ⊗ₜ q)` to `ι (DividedPowerAlgebra.map S g a ⊗ₜ h q)`. If `h ∘ π = π' ∘ g`, it
commutes with the differentials along `π` and `π'`
(`TauCeti.DividedPowerForms.liftExterior_derivation_map`). -/
def map (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') :
    DividedPowerForms R M Q →ₐ[R] DividedPowerForms S M' Q' where
  toRingHom := ExteriorAlgebra.semilinearMap (mapOneForms S g h)
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R (DividedPowerAlgebra R M) (DividedPowerForms R M Q),
      IsScalarTower.algebraMap_apply R (DividedPowerAlgebra S M') (DividedPowerForms S M' Q')]
    exact (ExteriorAlgebra.semilinearMap_algebraMap _ _).trans
      (congrArg _ ((DividedPowerAlgebra.map S g).commutes r))

private theorem map_apply_eq_semilinearMap (g : M →ₗ[R] M') (h : Q →ₗ[R] Q')
    (x : DividedPowerForms R M Q) :
    map S g h x = ExteriorAlgebra.semilinearMap (mapOneForms S g h) x :=
  (rfl)

/-- In degree zero the map of divided-power forms is `DividedPowerAlgebra.map S g`. -/
@[simp]
theorem map_algebraMap (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') (a : DividedPowerAlgebra R M) :
    map S g h (algebraMap _ (DividedPowerForms R M Q) a) =
      algebraMap _ _ (DividedPowerAlgebra.map S g a) := by
  rw [map_apply_eq_semilinearMap, ExteriorAlgebra.semilinearMap_algebraMap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- The map of divided-power forms sends the one-form `ι (a ⊗ₜ q)` to
`ι (DividedPowerAlgebra.map S g a ⊗ₜ h q)`. -/
@[simp]
theorem map_ι_tmul (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') (a : DividedPowerAlgebra R M) (q : Q) :
    map S g h (ExteriorAlgebra.ι _ (a ⊗ₜ[R] q)) =
      ExteriorAlgebra.ι _ (DividedPowerAlgebra.map S g a ⊗ₜ[S] h q) := by
  rw [map_apply_eq_semilinearMap, ExteriorAlgebra.semilinearMap_ι, mapOneForms_tmul]

/-- The map of divided-power forms commutes with the grade involution. -/
@[simp]
theorem map_involute (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') (x : DividedPowerForms R M Q) :
    map S g h (CliffordAlgebra.involute (Q := (0 : QuadraticForm _ _)) x) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm _ _)) (map S g h x) := by
  rw [map_apply_eq_semilinearMap, ExteriorAlgebra.semilinearMap_involute,
    map_apply_eq_semilinearMap]

/-- The map of divided-power forms preserves the exterior degree. -/
theorem map_mem_restrictScalarsIntegerGrading (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') {p : ℤ}
    {x : DividedPowerForms R M Q}
    (hx : x ∈ ExteriorAlgebra.restrictScalarsIntegerGrading R (DividedPowerAlgebra R M)
      (DividedPowerAlgebra R M ⊗[R] Q) p) :
    map S g h x ∈ ExteriorAlgebra.restrictScalarsIntegerGrading S (DividedPowerAlgebra S M')
      (DividedPowerAlgebra S M' ⊗[S] Q') p := by
  rw [ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff] at hx ⊢
  exact ExteriorAlgebra.semilinearMap_mem_integerGrading _ hx

/-- The identity maps induce the identity of the divided-power forms. -/
@[simp]
theorem map_id : map R (LinearMap.id : M →ₗ[R] M) (LinearMap.id : Q →ₗ[R] Q) = AlgHom.id R _ :=
  algHom_ext (fun n m ↦ by simp) fun q ↦ by simp

/-- The maps of divided-power forms compose, also along a tower `R → S → T` of coefficient
rings. -/
theorem map_map (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {M'' : Type*} [AddCommMonoid M''] [Module R M''] [Module S M''] [Module T M'']
    [IsScalarTower R T M''] [IsScalarTower S T M'']
    {Q'' : Type*} [AddCommGroup Q''] [Module R Q''] [Module S Q''] [Module T Q'']
    [IsScalarTower R T Q''] [IsScalarTower S T Q'']
    (g' : M' →ₗ[S] M'') (h' : Q' →ₗ[S] Q'') (g : M →ₗ[R] M') (h : Q →ₗ[R] Q')
    (x : DividedPowerForms R M Q) :
    haveI := IsScalarTower.to₁₂₄ R S T M''
    haveI := IsScalarTower.to₁₂₄ R S T Q''
    map T g' h' (map S g h x) =
      map T (g'.restrictScalars R ∘ₗ g) (h'.restrictScalars R ∘ₗ h) x := by
  have := IsScalarTower.to₁₂₄ R S T M''
  have := IsScalarTower.to₁₂₄ R S T Q''
  refine DFunLike.congr_fun (f := ((map T g' h').restrictScalars R).comp (map S g h))
    (algHom_ext (fun n m ↦ ?_) fun q ↦ ?_) x <;> simp

/-- The map of divided-power forms is functorial over a fixed coefficient ring. -/
theorem map_comp {M' Q' M'' Q'' : Type*} [AddCommMonoid M'] [Module R M'] [AddCommGroup Q']
    [Module R Q'] [AddCommMonoid M''] [Module R M''] [AddCommGroup Q''] [Module R Q'']
    (g' : M' →ₗ[R] M'') (h' : Q' →ₗ[R] Q'') (g : M →ₗ[R] M') (h : Q →ₗ[R] Q') :
    map R (g' ∘ₗ g) (h' ∘ₗ h) = (map R g' h').comp (map R g h) :=
  AlgHom.ext fun x ↦ (map_map R R g' h' g h x).symm

/-- **The map of divided-power forms commutes with the differentials**: if `h ∘ π = π' ∘ g`, then
the map induced by `g` and `h` intertwines the differentials along `π` and `π'`. -/
theorem liftExterior_derivation_map {π' : M' →ₗ[S] Q'} {g : M →ₗ[R] M'} {h : Q →ₗ[R] Q'}
    (hgh : ∀ m, h (π m) = π' (g m)) (x : DividedPowerForms R M Q) :
    (derivation π').liftExterior (map S g h x) = map S g h ((derivation π).liftExterior x) := by
  simp only [map_apply_eq_semilinearMap]
  refine (isExtDeriv_liftExterior_derivation π).apply_semilinearMap
    (isExtDeriv_liftExterior_derivation π')
    (fun a ↦ (derivation_map π S hgh a).symm) (fun ω ↦ ?_) x
  -- On a one-form `ι (a ⊗ₜ q)` both sides are `ι (d (map S g a)) * ι (1 ⊗ₜ h q)`.
  induction ω using TensorProduct.inductionOn with
  | tmul a q =>
    rw [mapOneForms_tmul, Derivation.liftExterior_ι_tmul, Derivation.liftExterior_ι_tmul, map_mul,
      ExteriorAlgebra.semilinearMap_ι, ExteriorAlgebra.semilinearMap_ι,
      derivation_map π S hgh, mapOneForms_tmul, map_one]
  | add x y hx hy => simp only [map_add, hx, hy]

end Map

end DividedPowerForms

end TauCeti
