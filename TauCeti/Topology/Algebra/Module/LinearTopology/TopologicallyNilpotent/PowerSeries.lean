/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.TopologicallyNilpotent
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# The power series action of a topologically nilpotent endomorphism

Let `R` be a commutative ring with a topology, let `R⟦X⟧` carry the topology of coefficientwise
convergence, and let `M` be a complete Hausdorff linearly topologized `R`-module on which `R` acts
continuously. The main case is that of a discrete ring `R`: then `R⟦X⟧` carries the `X`-adic
topology, and `R` acts continuously by `IsLinearTopology.continuousSMul_of_discreteTopology`. A
continuous endomorphism `T` of `M` is topologically nilpotent exactly when `M` has a continuous
`R⟦X⟧`-module structure, extending that of `R`, for which `X` acts by `T`. This structure is unique
and is given by `(∑ aₙ Xⁿ) • m = ∑ aₙ Tⁿ m`.

For the existence, the sum converges because its terms tend to zero and `M` is complete and
nonarchimedean, and it is jointly continuous in the power series and in `m` because the powers of
`T` are equicontinuous. That it is multiplicative can then be checked on
polynomials, which are dense in `R⟦X⟧`. It is unique because a power series is the sum of its
monomials. Conversely, `Xⁿ → 0` in `R⟦X⟧`, so `Tⁿ m' = Xⁿ • m'` tends
to zero as `n → ∞` and `m' → m`.

## Main definitions

* `ContinuousLinearMap.IsTopologicallyNilpotent.aeval`: the homomorphism `R⟦X⟧ →ₐ[R] End_R M`
  sending `∑ aₙ Xⁿ` to `∑ aₙ Tⁿ`.
* `ContinuousLinearMap.IsTopologicallyNilpotent.powerSeriesModule`: the resulting `R⟦X⟧`-module
  structure on `M`.

## Main results

* `ContinuousLinearMap.isTopologicallyNilpotent_of_continuousSMul`: if `X` acts by `T` in a
  continuous `R⟦X⟧`-module structure, then `T` is topologically nilpotent.
* `ContinuousLinearMap.IsTopologicallyNilpotent.continuous_aeval`: joint continuity of the action.
* `ContinuousLinearMap.IsTopologicallyNilpotent.map_aeval_apply`: continuous linear maps which
  intertwine two topologically nilpotent endomorphisms are linear for the power series actions.
* `ContinuousLinearMap.isTopologicallyNilpotent_iff_existsUnique_algHom`,
  `ContinuousLinearMap.isTopologicallyNilpotent_iff_existsUnique_module`: if `R` acts
  continuously, then topological nilpotence is equivalent to the existence of a unique continuous
  `R⟦X⟧`-module structure, extending the `R`-module structure, with `X` acting by `T`.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  Lemma 3.9, for Tate modules.
-/

public section

open Filter Topology PowerSeries
open scoped PowerSeries.WithPiTopology

namespace ContinuousLinearMap

section Module

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  {T : M →L[R] M}

/-- If `X` acts by `T` in a continuous action of `R⟦X⟧` for which `0 • m = 0` for all `m`, then `T`
is topologically nilpotent, for every topology on `R`. The action is a `MulActionWithZero`: it may
be a module structure, but it need not be additive. -/
theorem isTopologicallyNilpotent_of_continuousSMul [TopologicalSpace R]
    [MulActionWithZero R⟦X⟧ M] [ContinuousSMul R⟦X⟧ M]
    (h : ∀ m : M, (X : R⟦X⟧) • m = T m) : T.IsTopologicallyNilpotent := by
  refine isTopologicallyNilpotent_iff.mpr fun m ↦ ?_
  have hpow (n : ℕ) (x : M) : (X : R⟦X⟧) ^ n • x = (T ^ n) x := by
    rw [← smul_iterate_apply, FunLike.coe_pow_eq_iterate]
    exact congrArg (·^[n] x) (funext h)
  have hX : Tendsto (fun n : ℕ ↦ (X : R⟦X⟧) ^ n) atTop (𝓝 0) :=
    (WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mpr fun d ↦
      tendsto_atTop_of_eventually_const (i₀ := d + 1) fun n hn ↦ by
        simp [coeff_X_pow, show d ≠ n by omega]
  simpa [hpow] using (hX.comp tendsto_fst).smul (tendsto_snd (f := atTop) (g := 𝓝 m))

end Module

namespace IsTopologicallyNilpotent

/-- The series `∑ aₙ Tⁿ m` converges in a complete linearly topologized module if `T` is
topologically nilpotent. -/
theorem summable_smul_pow_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [UniformSpace M] [IsUniformAddGroup M] [IsLinearTopology R M] [CompleteSpace M] {T : M →L[R] M}
    (hT : T.IsTopologicallyNilpotent) (a : ℕ → R) (m : M) :
    Summable fun n ↦ a n • (T ^ n) m := by
  have := IsLinearTopology.nonarchimedeanAddGroup R (M := M)
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  exact IsLinearTopology.tendsto_smul_zero R a _ (hT.tendsto_pow_apply m)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [UniformSpace M]
  [IsUniformAddGroup M] [IsLinearTopology R M] [CompleteSpace M] [T2Space M] {T : M →L[R] M}

/-- The map `(∑ aₙ Xⁿ, m) ↦ ∑ aₙ Tⁿ m`, as a linear map in the power series. It underlies the
algebra homomorphism `ContinuousLinearMap.IsTopologicallyNilpotent.aeval`. -/
private noncomputable def aevalLinearMap (hT : T.IsTopologicallyNilpotent) :
    R⟦X⟧ →ₗ[R] Module.End R M :=
  have := IsLinearTopology.continuousConstSMul R M
  LinearMap.mk₂ R (fun p m ↦ ∑' n, coeff n p • (T ^ n) m)
    (fun p q m ↦ by
      simpa [add_smul] using
        (hT.summable_smul_pow_apply _ m).tsum_add (hT.summable_smul_pow_apply _ m))
    (fun a p m ↦ by
      simpa [mul_smul] using (hT.summable_smul_pow_apply _ m).tsum_const_smul a)
    (fun p m m' ↦ by
      simpa using
        (hT.summable_smul_pow_apply _ m).tsum_add (hT.summable_smul_pow_apply _ m'))
    (fun a p m ↦ by
      simpa [smul_comm a] using (hT.summable_smul_pow_apply (coeff · p) m).tsum_const_smul a)

private theorem aevalLinearMap_apply (hT : T.IsTopologicallyNilpotent) (p : R⟦X⟧) (m : M) :
    hT.aevalLinearMap p m = ∑' n, coeff n p • (T ^ n) m :=
  rfl

/-- If the terms `aₙ Tⁿ m` lie in an open submodule, then so does their sum. -/
private theorem aevalLinearMap_apply_mem (hT : T.IsTopologicallyNilpotent) {U : Submodule R M}
    (hU : IsOpen (U : Set M)) {p : R⟦X⟧} {m : M} (h : ∀ n, coeff n p • (T ^ n) m ∈ U) :
    hT.aevalLinearMap p m ∈ U :=
  tsum_mem (U.toAddSubgroup.isClosed_of_isOpen hU) h

private theorem eventually_forall_aevalLinearMap_apply_mem (hT : T.IsTopologicallyNilpotent)
    {U : Submodule R M} (hU : IsOpen (U : Set M)) :
    ∀ᶠ m in 𝓝 (0 : M), ∀ p, hT.aevalLinearMap p m ∈ U := by
  filter_upwards [hT.eventually_forall_pow_apply_mem (hU.mem_nhds U.zero_mem)] with m hm p
  exact hT.aevalLinearMap_apply_mem hU fun n ↦ U.smul_mem _ (hm n)

private theorem continuous_aevalLinearMap [TopologicalSpace R] [ContinuousSMul R M]
    (hT : T.IsTopologicallyNilpotent) :
    Continuous fun p : R⟦X⟧ × M ↦ hT.aevalLinearMap p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨p₀, m₀⟩ ↦ tendsto_sub_nhds_zero_iff.mp <|
    (IsLinearTopology.hasBasis_open_submodule R).tendsto_right_iff.mpr fun U hU ↦ ?_
  have hU₀ := hU.mem_nhds U.zero_mem
  -- Only finitely many terms of the series for `m₀` lie outside `U`, and these are continuous in
  -- the coefficients.
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hT.tendsto_pow_apply m₀).eventually hU₀)
  have hp : ∀ᶠ p in 𝓝 p₀, ∀ n ∈ Finset.range N, coeff n (p - p₀) • (T ^ n) m₀ ∈ U := by
    refine (Finset.eventually_all _).mpr fun n _ ↦ ?_
    have h : Continuous fun p : R⟦X⟧ ↦ coeff n p • (T ^ n) m₀ :=
      (WithPiTopology.continuous_coeff R n).smul continuous_const
    simpa [sub_smul] using (tendsto_sub_nhds_zero_iff.mpr (h.tendsto p₀)).eventually hU₀
  have hm : ∀ᶠ m in 𝓝 m₀, ∀ p, hT.aevalLinearMap p (m - m₀) ∈ U :=
    (tendsto_sub_nhds_zero_iff.mpr tendsto_id).eventually
      (hT.eventually_forall_aevalLinearMap_apply_mem hU)
  rw [nhds_prod_eq]
  filter_upwards [hp.prod_mk hm] with ⟨p, m⟩ ⟨hp, hm⟩
  have hsub : hT.aevalLinearMap p m - hT.aevalLinearMap p₀ m₀ =
      hT.aevalLinearMap p (m - m₀) + hT.aevalLinearMap (p - p₀) m₀ := by simp
  rw [hsub]
  refine U.add_mem (hm p) (hT.aevalLinearMap_apply_mem hU fun n ↦ ?_)
  obtain hn | hn := lt_or_ge n N
  · exact hp n (Finset.mem_range.mpr hn)
  · exact U.smul_mem _ (hN n hn)

/-- The action of polynomials. -/
private theorem aevalLinearMap_coe (hT : T.IsTopologicallyNilpotent) (f : Polynomial R) :
    hT.aevalLinearMap f = Polynomial.aeval (T : M →ₗ[R] M) f := by
  ext m
  rw [aevalLinearMap_apply, Polynomial.aeval_endomorphism, Polynomial.sum_def,
    tsum_eq_sum (s := f.support) (by simp +contextual)]
  simp [← ContinuousLinearMap.toLinearMap_pow]

/-- The homomorphism `R⟦X⟧ →ₐ[R] End_R M` sending `∑ aₙ Xⁿ` to `∑ aₙ Tⁿ`, for a topologically
nilpotent endomorphism `T` of a complete Hausdorff linearly topologized module `M`. -/
noncomputable def aeval (hT : T.IsTopologicallyNilpotent) : R⟦X⟧ →ₐ[R] Module.End R M :=
  AlgHom.ofLinearMap hT.aevalLinearMap
    (by simpa using hT.aevalLinearMap_coe 1)
    (by
      let _ : TopologicalSpace R := ⊥
      have : DiscreteTopology R := ⟨rfl⟩
      have := IsLinearTopology.continuousSMul_of_discreteTopology R M
      have hc := hT.continuous_aevalLinearMap
      refine fun p q ↦ LinearMap.ext fun m ↦ ?_
      -- Both sides are continuous in `(p, q)`, so it suffices to compare them on polynomials.
      refine congrFun (((WithPiTopology.denseRange_toPowerSeries R).prodMap
        (WithPiTopology.denseRange_toPowerSeries R)).equalizer
        (g := fun x : R⟦X⟧ × R⟦X⟧ ↦ hT.aevalLinearMap (x.1 * x.2) m)
        (h := fun x ↦ hT.aevalLinearMap x.1 (hT.aevalLinearMap x.2 m)) ?_ ?_ ?_) (p, q)
      · exact hc.comp (continuous_mul.prodMk continuous_const)
      · exact hc.comp (continuous_fst.prodMk (hc.comp (continuous_snd.prodMk continuous_const)))
      · ext ⟨f, g⟩
        simp [← Polynomial.coe_mul, aevalLinearMap_coe])

/-- The action of a power series is the sum of its terms. -/
theorem aeval_apply (hT : T.IsTopologicallyNilpotent) (p : R⟦X⟧) (m : M) :
    hT.aeval p m = ∑' n, coeff n p • (T ^ n) m := by
  rw [aeval, AlgHom.ofLinearMap_apply, aevalLinearMap_apply]

/-- The series defining the action of a power series converges to it. -/
theorem hasSum_aeval_apply (hT : T.IsTopologicallyNilpotent) (p : R⟦X⟧) (m : M) :
    HasSum (fun n ↦ coeff n p • (T ^ n) m) (hT.aeval p m) :=
  hT.aeval_apply p m ▸ (hT.summable_smul_pow_apply _ m).hasSum

/-- On polynomials the action of power series is the usual one. -/
@[simp]
theorem aeval_coe (hT : T.IsTopologicallyNilpotent) (f : Polynomial R) :
    hT.aeval f = Polynomial.aeval (T : M →ₗ[R] M) f := by
  rw [aeval, AlgHom.ofLinearMap_apply, aevalLinearMap_coe]

/-- The variable acts by `T`. -/
@[simp]
theorem aeval_X (hT : T.IsTopologicallyNilpotent) : hT.aeval X = (T : M →ₗ[R] M) := by
  simpa using hT.aeval_coe Polynomial.X

/-- A constant power series acts by the corresponding scalar. -/
@[simp]
theorem aeval_C (hT : T.IsTopologicallyNilpotent) (a : R) :
    hT.aeval (C a) = algebraMap R (Module.End R M) a := by
  rw [← hT.aeval.commutes, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]

/-- The action of a power series on a vector is jointly continuous if `R` acts continuously. -/
theorem continuous_aeval [TopologicalSpace R] [ContinuousSMul R M]
    (hT : T.IsTopologicallyNilpotent) : Continuous fun p : R⟦X⟧ × M ↦ hT.aeval p.1 p.2 := by
  simpa only [aeval, AlgHom.ofLinearMap_apply] using hT.continuous_aevalLinearMap

/-- The endomorphisms given by all power series are equicontinuous at zero. -/
theorem eventually_forall_aeval_apply_mem (hT : T.IsTopologicallyNilpotent) {U : Set M}
    (hU : U ∈ 𝓝 0) : ∀ᶠ m in 𝓝 (0 : M), ∀ p, hT.aeval p m ∈ U := by
  obtain ⟨W, hW, hWU⟩ := (IsLinearTopology.hasBasis_open_submodule R).mem_iff.mp hU
  filter_upwards [hT.eventually_forall_aevalLinearMap_apply_mem hW] with m hm p
  simpa only [aeval, AlgHom.ofLinearMap_apply] using hWU (hm p)

/-- For any topology on `R`, every pointwise continuous homomorphism `R⟦X⟧ →ₐ[R] End_R M` which
sends `X` to `T` is equal to `ContinuousLinearMap.IsTopologicallyNilpotent.aeval`. -/
theorem eq_aeval [TopologicalSpace R] (hT : T.IsTopologicallyNilpotent)
    {φ : R⟦X⟧ →ₐ[R] Module.End R M} (hφ : ∀ m, Continuous fun p ↦ φ p m)
    (h : φ X = (T : M →ₗ[R] M)) : φ = hT.aeval := by
  ext p m
  -- Apply `φ` to the expansion of `p` as the sum of its monomials.
  refine HasSum.unique ?_ (hT.hasSum_aeval_apply p m)
  have hn (n : ℕ) : monomial n (coeff n p) = coeff n p • (X : R⟦X⟧) ^ n := by
    rw [monomial_eq_C_mul_X_pow, smul_eq_C_mul]
  simpa [Function.comp_def, hn, h, ← ContinuousLinearMap.toLinearMap_pow] using
    (hasSum_of_monomials_self p).map ((LinearMap.applyₗ m).comp φ.toLinearMap)
      ((hφ m).congr fun _ ↦ by simp)

/-- In every `R⟦X⟧`-module structure which extends the `R`-module structure, for which `X` acts by
`T` and for which `p • m` is continuous in `p` for every `m`, a power series acts by
`ContinuousLinearMap.IsTopologicallyNilpotent.aeval`. -/
theorem smul_eq_aeval_apply [TopologicalSpace R] (hT : T.IsTopologicallyNilpotent)
    [Module R⟦X⟧ M] [IsScalarTower R R⟦X⟧ M] (hc : ∀ m : M, Continuous fun p : R⟦X⟧ ↦ p • m)
    (h : ∀ m : M, (X : R⟦X⟧) • m = T m) (p : R⟦X⟧) (m : M) :
    p • m = hT.aeval p m := by
  have hφ := hT.eq_aeval (φ := Algebra.lsmul R R M) (by simpa using hc)
    (LinearMap.ext fun m ↦ by simp [h])
  simpa using congr($hφ p m)

/-- A continuous linear map which intertwines two topologically nilpotent endomorphisms is linear
for the two power series actions. -/
theorem map_aeval_apply {N : Type*} [AddCommGroup N] [Module R N] [UniformSpace N]
    [IsUniformAddGroup N] [IsLinearTopology R N] [CompleteSpace N] [T2Space N] {S : N →L[R] N}
    (hT : T.IsTopologicallyNilpotent) (hS : S.IsTopologicallyNilpotent) (f : M →L[R] N)
    (h : ∀ m, f (T m) = S (f m)) (p : R⟦X⟧) (m : M) : f (hT.aeval p m) = hS.aeval p (f m) := by
  have hpow (n : ℕ) : f ((T ^ n) m) = (S ^ n) (f m) := by
    simp only [FunLike.coe_pow_eq_iterate]
    exact Function.Semiconj.iterate_right h n m
  refine ((hT.hasSum_aeval_apply p m).map f f.continuous).unique ?_
  simpa [Function.comp_def, hpow] using hS.hasSum_aeval_apply p (f m)

/-- The `R⟦X⟧`-module structure on a complete Hausdorff linearly topologized module for which `X`
acts by the topologically nilpotent endomorphism `T`. -/
@[instance_reducible]
noncomputable def powerSeriesModule (hT : T.IsTopologicallyNilpotent) : Module R⟦X⟧ M :=
  Module.compHom M hT.aeval.toRingHom

/-- In the `R⟦X⟧`-module structure given by `T`, a power series acts by
`ContinuousLinearMap.IsTopologicallyNilpotent.aeval`. -/
theorem powerSeriesModule_smul_def (hT : T.IsTopologicallyNilpotent) (p : R⟦X⟧) (m : M) :
    letI := hT.powerSeriesModule
    p • m = hT.aeval p m :=
  (rfl)

/-- In the `R⟦X⟧`-module structure given by `T`, the variable acts by `T`. -/
@[simp]
theorem X_smul_powerSeriesModule (hT : T.IsTopologicallyNilpotent) (m : M) :
    letI := hT.powerSeriesModule
    (X : R⟦X⟧) • m = T m := by
  simp [powerSeriesModule_smul_def]

/-- In the `R⟦X⟧`-module structure given by `T`, a constant power series acts by the corresponding
scalar. -/
@[simp]
theorem C_smul_powerSeriesModule (hT : T.IsTopologicallyNilpotent) (a : R) (m : M) :
    letI := hT.powerSeriesModule
    (C a : R⟦X⟧) • m = a • m := by
  simp [powerSeriesModule_smul_def]

/-- The `R⟦X⟧`-module structure given by `T` extends the `R`-module structure. -/
theorem isScalarTower_powerSeriesModule (hT : T.IsTopologicallyNilpotent) :
    letI := hT.powerSeriesModule
    IsScalarTower R R⟦X⟧ M :=
  hT.aeval.isScalarTower_compHom

/-- The `R⟦X⟧`-module structure given by `T` is continuous if `R` acts continuously. -/
theorem continuousSMul_powerSeriesModule [TopologicalSpace R] [ContinuousSMul R M]
    (hT : T.IsTopologicallyNilpotent) :
    letI := hT.powerSeriesModule
    ContinuousSMul R⟦X⟧ M :=
  letI := hT.powerSeriesModule
  ⟨hT.continuous_aeval.congr fun p ↦ (hT.powerSeriesModule_smul_def p.1 p.2).symm⟩

end IsTopologicallyNilpotent

section Iff

variable {R M : Type*} [CommRing R] [TopologicalSpace R] [AddCommGroup M] [Module R M]
  [UniformSpace M] [ContinuousSMul R M] [IsUniformAddGroup M] [IsLinearTopology R M]
  [CompleteSpace M] [T2Space M] {T : M →L[R] M}

/-- **Topological nilpotence and power series.** Let `M` be a complete Hausdorff linearly
topologized `R`-module on which `R` acts continuously, for example with `R` discrete. A continuous
endomorphism `T` of `M` is topologically nilpotent exactly when there is a unique continuous
`R⟦X⟧`-module structure on `M`, extending the `R`-module structure, for which `X` acts by `T`. -/
theorem isTopologicallyNilpotent_iff_existsUnique_module :
    T.IsTopologicallyNilpotent ↔ ∃! _ : Module R⟦X⟧ M,
      IsScalarTower R R⟦X⟧ M ∧ ContinuousSMul R⟦X⟧ M ∧ ∀ m : M, (X : R⟦X⟧) • m = T m := by
  refine ⟨fun hT ↦ ⟨hT.powerSeriesModule, ⟨hT.isScalarTower_powerSeriesModule,
    hT.continuousSMul_powerSeriesModule, hT.X_smul_powerSeriesModule⟩, ?_⟩,
    fun ⟨_, ⟨_, _, h⟩, _⟩ ↦ isTopologicallyNilpotent_of_continuousSMul h⟩
  rintro inst ⟨_, _, h⟩
  exact Module.ext' _ _ fun p m ↦
    (hT.smul_eq_aeval_apply (fun _ ↦ continuous_id.smul continuous_const) h p m).trans
      (hT.powerSeriesModule_smul_def p m).symm

/-- The form of `ContinuousLinearMap.isTopologicallyNilpotent_iff_existsUnique_module` with algebra
homomorphisms `R⟦X⟧ →ₐ[R] End_R M` in place of module structures. -/
theorem isTopologicallyNilpotent_iff_existsUnique_algHom :
    T.IsTopologicallyNilpotent ↔ ∃! φ : R⟦X⟧ →ₐ[R] Module.End R M,
      φ X = (T : M →ₗ[R] M) ∧ Continuous fun p : R⟦X⟧ × M ↦ φ p.1 p.2 := by
  refine ⟨fun hT ↦ ⟨hT.aeval, ⟨hT.aeval_X, hT.continuous_aeval⟩, fun φ ⟨h, hφ⟩ ↦
    hT.eq_aeval (fun _ ↦ hφ.comp (.prodMk_left _)) h⟩, fun ⟨φ, ⟨h, hφ⟩, _⟩ ↦ ?_⟩
  let _ : Module R⟦X⟧ M := Module.compHom M (φ : R⟦X⟧ →+* Module.End R M)
  have hsmul (p : R⟦X⟧) (m : M) : p • m = φ p m :=
    (MulAction.compHom_smul_def ..).trans (Module.End.smul_def ..)
  have : ContinuousSMul R⟦X⟧ M := ⟨hφ.congr fun p ↦ (hsmul p.1 p.2).symm⟩
  exact isTopologicallyNilpotent_of_continuousSMul fun m ↦ by simp [hsmul, h]

end Iff

end ContinuousLinearMap
