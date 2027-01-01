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

The construction is functorial in `M` and `Q`, and in the coefficient ring: linear maps `f` and `g`
induce the algebra map `TauCeti.DividedPowerForms.map S f g`, with `γₙ(m) ↦ γₙ(f m)` and
`ι (1 ⊗ₜ q) ↦ ι (1 ⊗ₜ g q)`, which commutes with the differentials when `f` and `g` form a
commutative square with the maps `π`.

## Main definitions

* `TauCeti.DividedPowerForms R M Q`: the algebra `⋀_Γ (Γ ⊗[R] Q)` of divided-power forms.
* `TauCeti.DividedPowerForms.derivation π`: the derivation `Γ → Γ ⊗[R] Q`,
  `γₙ₊₁(m) ↦ γₙ(m) • (1 ⊗ₜ π m)`, whose extension is the differential.
* `TauCeti.DividedPowerForms.map S f g`: the map of divided-power forms induced by linear maps
  `f` and `g` into modules over an `R`-algebra `S`.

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
* `TauCeti.DividedPowerForms.liftExterior_derivation_map`: the maps of divided-power forms commute
  with the differentials.
* `TauCeti.DividedPowerForms.map_id`, `TauCeti.DividedPowerForms.map_map`: functoriality.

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

/-! ### Functoriality -/

section Functoriality

variable (S : Type*) [CommRing S] [Algebra R S]
  {N : Type*} [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  {P : Type*} [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]

/-- The map of one-forms `a ⊗ₜ q ↦ DividedPowerAlgebra.map S f a ⊗ₜ g q` underlying
`TauCeti.DividedPowerForms.map`, semilinear over the map of divided power algebras. -/
private def mapOneForms (f : M →ₗ[R] N) (g : Q →ₗ[R] P) :
    DividedPowerAlgebra R M ⊗[R] Q →ₛₗ[(DividedPowerAlgebra.map S f).toRingHom]
      DividedPowerAlgebra S N ⊗[S] P :=
  LinearMap.baseChangeₛₗ (σ := algebraMap R S) { g with map_smul' := fun r q ↦ by simp }
    fun r ↦ by simp [← IsScalarTower.algebraMap_apply]

private theorem mapOneForms_tmul (f : M →ₗ[R] N) (g : Q →ₗ[R] P) (a : DividedPowerAlgebra R M)
    (q : Q) : mapOneForms S f g (a ⊗ₜ[R] q) = DividedPowerAlgebra.map S f a ⊗ₜ[S] g q :=
  LinearMap.baseChangeₛₗ_tmul _ _ a q

/-- The map of divided-power forms induced by `R`-linear maps `f : M → N` and `g : Q → P` into
modules over an `R`-algebra `S`: the `R`-algebra map `Ω_R(M, Q) → Ω_S(N, P)` which is
`DividedPowerAlgebra.map S f` on functions, so that `γₙ(m) ↦ γₙ(f m)`, and sends the one-form
`ι (a ⊗ₜ q)` to `ι (DividedPowerAlgebra.map S f a ⊗ₜ g q)`. It commutes with the differentials
along `π : M → Q` and `π' : N → P` as soon as `π' ∘ f = g ∘ π`
(`TauCeti.DividedPowerForms.liftExterior_derivation_map`). -/
protected def map (f : M →ₗ[R] N) (g : Q →ₗ[R] P) :
    DividedPowerForms R M Q →ₐ[R] DividedPowerForms S N P where
  toRingHom := ExteriorAlgebra.semilinearMap (mapOneForms S f g)
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R (DividedPowerAlgebra R M) (DividedPowerForms R M Q),
      IsScalarTower.algebraMap_apply R (DividedPowerAlgebra S N) (DividedPowerForms S N P)]
    exact (ExteriorAlgebra.semilinearMap_algebraMap _ _).trans
      (congrArg _ ((DividedPowerAlgebra.map S f).commutes r))

variable (f : M →ₗ[R] N) (g : Q →ₗ[R] P)

private theorem map_eq_semilinearMap (x : DividedPowerForms R M Q) :
    DividedPowerForms.map S f g x = ExteriorAlgebra.semilinearMap (mapOneForms S f g) x :=
  rfl

@[simp]
theorem map_algebraMap (a : DividedPowerAlgebra R M) :
    DividedPowerForms.map S f g (algebraMap _ (DividedPowerForms R M Q) a) =
      algebraMap _ (DividedPowerForms S N P) (DividedPowerAlgebra.map S f a) :=
  ExteriorAlgebra.semilinearMap_algebraMap _ a

private theorem map_ι (ω : DividedPowerAlgebra R M ⊗[R] Q) :
    DividedPowerForms.map S f g (ExteriorAlgebra.ι _ ω) =
      ExteriorAlgebra.ι _ (mapOneForms S f g ω) := by
  rw [map_eq_semilinearMap, ExteriorAlgebra.semilinearMap_ι]

@[simp]
theorem map_ι_tmul (a : DividedPowerAlgebra R M) (q : Q) :
    DividedPowerForms.map S f g (ExteriorAlgebra.ι _ (a ⊗ₜ[R] q)) =
      ExteriorAlgebra.ι _ (DividedPowerAlgebra.map S f a ⊗ₜ[S] g q) := by
  rw [map_ι, mapOneForms_tmul]

/-- The maps of divided-power forms preserve the exterior degree. -/
theorem map_mem_restrictScalarsIntegerGrading {p : ℤ} {x : DividedPowerForms R M Q}
    (hx : x ∈ ExteriorAlgebra.restrictScalarsIntegerGrading R (DividedPowerAlgebra R M)
      (DividedPowerAlgebra R M ⊗[R] Q) p) :
    DividedPowerForms.map S f g x ∈
      ExteriorAlgebra.restrictScalarsIntegerGrading S (DividedPowerAlgebra S N)
        (DividedPowerAlgebra S N ⊗[S] P) p := by
  rw [ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff] at hx ⊢
  -- The integer grading is zero in negative degrees and the exterior power in degree `p ≥ 0`.
  obtain hp | hp := lt_or_ge p 0
  · rw [ExteriorAlgebra.integerGrading_of_neg hp, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · lift p to ℕ using hp
    rw [ExteriorAlgebra.integerGrading_natCast] at hx ⊢
    exact ExteriorAlgebra.semilinearMap_mem_exteriorPower _ hx

/-- **The maps of divided-power forms are maps of differential graded algebras**: if
`π' ∘ f = g ∘ π`, then `DividedPowerForms.map S f g` commutes with the differentials along `π`
and `π'`. -/
theorem liftExterior_derivation_map {π : M →ₗ[R] Q} {π' : N →ₗ[S] P}
    (h : ∀ m, π' (f m) = g (π m)) (x : DividedPowerForms R M Q) :
    (derivation π').liftExterior (DividedPowerForms.map S f g x) =
      DividedPowerForms.map S f g ((derivation π).liftExterior x) := by
  have hd (a : DividedPowerAlgebra R M) :
      mapOneForms S f g (derivation π a) = derivation π' (DividedPowerAlgebra.map S f a) := by
    induction a using DividedPowerAlgebra.induction_on with
    | C r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S (DividedPowerAlgebra S N),
        Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | dp x n m hx =>
      have hm : mapOneForms S f g (derivation π (dp R n m)) = derivation π' (dp S n (f m)) := by
        cases n with
        | zero => rw [derivation_dp_zero, derivation_dp_zero, map_zero]
        | succ n =>
          rw [derivation_dp_succ, derivation_dp_succ, mapOneForms_tmul,
            DividedPowerAlgebra.map_apply_dp, h]
      rw [Derivation.leibniz, map_add, map_smulₛₗ, map_smulₛₗ, hx, hm]
      simp [Derivation.leibniz, DividedPowerAlgebra.map_apply_dp]
  have hι (a : DividedPowerAlgebra R M) :
      DividedPowerForms.map S f g (ExteriorAlgebra.ι _ (derivation π a)) =
        ExteriorAlgebra.ι _ (derivation π' (DividedPowerAlgebra.map S f a)) := by
    rw [map_ι, hd]
  refine (isExtDeriv_liftExterior_derivation π).apply_semilinearMap
    (isExtDeriv_liftExterior_derivation π') hd (fun ω ↦ ?_) x
  induction ω using TensorProduct.inductionOn with
  | tmul a q =>
    rw [← map_eq_semilinearMap, mapOneForms_tmul]
    simp [Derivation.liftExterior_ι_tmul, hι]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The identity maps of both modules, over unchanged coefficients, induce the identity algebra map
of the divided-power forms. -/
@[simp]
theorem map_id : DividedPowerForms.map R (LinearMap.id : M →ₗ[R] M) (LinearMap.id : Q →ₗ[R] Q) =
    AlgHom.id R _ := by
  ext <;> simp [DividedPowerAlgebra.map_id]

/-- The maps of divided-power forms compose, also along a tower `R → S → T` of coefficient
rings. -/
@[simp]
theorem map_map (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module S N'] [Module T N']
    [IsScalarTower R S N'] [IsScalarTower R T N'] [IsScalarTower S T N']
    {P' : Type*} [AddCommGroup P'] [Module R P'] [Module S P'] [Module T P']
    [IsScalarTower R S P'] [IsScalarTower R T P'] [IsScalarTower S T P']
    (f' : N →ₗ[S] N') (g' : P →ₗ[S] P') (x : DividedPowerForms R M Q) :
    DividedPowerForms.map T f' g' (DividedPowerForms.map S f g x) =
      DividedPowerForms.map T (f'.restrictScalars R ∘ₗ f) (g'.restrictScalars R ∘ₗ g) x := by
  refine DFunLike.congr_fun (f := ((DividedPowerForms.map T f' g').restrictScalars R).comp
    (DividedPowerForms.map S f g)) (algHom_ext (fun n m ↦ ?_) fun q ↦ ?_) x <;> simp

end Functoriality

end DividedPowerForms

end TauCeti
