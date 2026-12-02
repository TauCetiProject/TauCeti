/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.Omega.DeRham.Complex
import TauCeti.RingTheory.Derivation.Basic

/-!
# Positive-characteristic counterexamples for the overconvergent de Rham complex

Over a complete ultrametric normed field `K` of prime characteristic `p > 0`, the degree-zero
Poincaré lemma fails on every nonempty dagger polydisc `K⟨X_σ⟩†` (`d(Xᵢ ^ p) = 0`), and on
every nonempty finite dagger polydisc `K⟨X_σ⟩†` the `1`-form `Xᵢ ^ (p - 1) • d Xᵢ` is closed
and not exact, so the overconvergent de Rham complex is not exact in degree `1` and
`H¹_dR(K⟨X_σ⟩† / K)` is nontrivial.
-/

public section

namespace TauCeti.Dagger.Omega

open TauCeti.Dagger.washnitzerAlgebra

section CharP

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- **Failure of the degree-zero Poincaré lemma in characteristic `p > 0`** on every dagger
polydisc with at least one variable `i : σ`. -/
theorem exists_d_eq_zero_and_notMem_range_algebraMap_charP {σ : Type*} (i : σ)
    (p : ℕ) [CharP K p] [Fact p.Prime] :
    ∃ f : washnitzerAlgebra σ K,
      d K (washnitzerAlgebra σ K) f = 0 ∧
        f ∉ Set.range (algebraMap K (washnitzerAlgebra σ K)) :=
  ⟨X σ K i ^ p, (d K _).map_pow_eq_zero_of_charP p _,
    X_pow_notMem_range_algebraMap i (Fact.out : p.Prime).pos⟩

/-- In characteristic `p > 0`, on every finite dagger polydisc `K⟨X_σ⟩†` with a variable `i : σ`,
the `1`-form `Xᵢ ^ (p - 1) • d Xᵢ` is not exact (has no potential `g ∈ K⟨X_σ⟩†`). -/
theorem not_exists_d_eq_X_pow_sub_one_smul_d_X_charP {σ : Type*} [Finite σ] (i : σ) (p : ℕ)
    [CharP K p] [Fact p.Prime] :
    ¬∃ g : washnitzerAlgebra σ K,
      d K (washnitzerAlgebra σ K) g =
        X σ K i ^ (p - 1) • d K (washnitzerAlgebra σ K) (X σ K i) := by
  classical
  rintro ⟨g, hg⟩
  have hrepr := congrArg (fun ω ↦ (washnitzerBasis σ K).repr ω i) hg
  simp only [washnitzerBasis_repr_d, map_smul, ← washnitzerBasis_apply, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same] at hrepr
  let e : σ →₀ ℕ := Finsupp.single i (p - 1)
  have hcoeff := congrArg (fun f : washnitzerAlgebra σ K ↦ MvPowerSeries.coeff e f.val) hrepr
  have hp : ((p - 1 : ℕ) + 1 : K) = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).pos, CharP.cast_eq_zero]
  simp [e, coe_pderiv, MvPowerSeries.coeff_pderiv, hp, MvPowerSeries.coeff_X_pow] at hcoeff

/-- In characteristic `p > 0`, `deRhamComplex K (K⟨X_σ⟩†)` is not exact in degree `1` whenever
`σ` is finite and nonempty. -/
theorem not_exactAt_deRhamComplex_washnitzer_one_charP {σ : Type*} [Finite σ] (i : σ)
    (p : ℕ) [CharP K p] [Fact p.Prime] :
    ¬(deRhamComplex K (washnitzerAlgebra σ K)).ExactAt 1 := by
  rw [exactAt_deRhamComplex_succ_iff K (washnitzerAlgebra σ K) 0]; intro hex
  let W := washnitzerAlgebra σ K
  let ω : ⋀[W]^1 (Omega K W) := (exteriorPower.oneEquiv W _).symm
    (X σ K i ^ (p - 1) • d K W (X σ K i))
  have hclosed : ω ∈ closedForms K W 1 := by
    rw [mem_closedForms]
    refine Subtype.ext ?_
    simp only [ω, coe_extDerivPow_apply, exteriorPower.oneEquiv_symm_apply, map_smul,
      SetLike.val_smul, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one, extDeriv_smul, extDeriv_ι_d, smul_zero,
      add_zero, ZeroMemClass.coe_zero]
    rw [(d K W).leibniz_pow, ← Nat.cast_smul_eq_nsmul W]
    simp
  obtain ⟨f₀, hf₀⟩ := LinearMap.mem_range.mp ((exactForms_succ K W 0) ▸ hex.symm ▸ hclosed)
  obtain ⟨c, rfl⟩ := (exteriorPower.zeroEquiv W _).symm.surjective f₀
  exact not_exists_d_eq_X_pow_sub_one_smul_d_X_charP i p
    ⟨c, (exteriorPower.oneEquiv W _).symm.injective
      (by rwa [extDerivPow_zero_zeroEquiv_symm] at hf₀)⟩

/-- In characteristic `p > 0`, `H¹_dR(K⟨X_σ⟩† / K)` is nontrivial whenever `σ` is finite and
nonempty. -/
theorem nontrivial_deRhamCohomology_washnitzer_one_charP {σ : Type*} [Finite σ] (i : σ)
    (p : ℕ) [CharP K p] [Fact p.Prime] :
    Nontrivial (deRhamCohomology K (washnitzerAlgebra σ K) 1) :=
  not_subsingleton_iff_nontrivial.mp fun _ ↦
    not_exactAt_deRhamComplex_washnitzer_one_charP (K := K) i p <|
      (HomologicalComplex.exactAt_iff_isZero_homology _ 1).mpr
        (ModuleCat.isZero_iff_subsingleton.mpr ‹_›)

end CharP

end TauCeti.Dagger.Omega
