/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.Derivation.Adjoin
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Partial differentiation of substitution subalgebras

The chain rule over a coefficient algebra characterizes when the image of
`MvPowerSeries.substAlgHom` is stable under a partial derivative. It suffices to
test the derivatives of the substituted series
(`MvPowerSeries.mapsTo_pderiv_range_substAlgHom_iff`).

In particular, if `Y' = G(Y)` with `G` over the base ring, then the series in the
parameters `Y(L_j)` with coefficients in that ring are stable under partial
differentiation whenever the linear forms `L_j` have coefficients in the base
ring (`MvPowerSeries.mapsTo_pderiv_range_substAlgHom_of_derivative_eq_subst`).
This uses `MvPowerSeries.pderiv_substAlgHom` and `PowerSeries.pderiv_subst`.

The application to integral series in the formal parameter of a CM elliptic curve
follows `New.CMLattice.pderiv_mem_multiSeriesRing` in
`grh/src/New/Derivatives/FormalGroup/Resolution.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).

For theta jets we also adjoin the pullbacks of `f` and its logarithmic derivative `g` to the
series in the parameters `y(b j)`. If `f' = g * f`, both `y'` and `d • g'` are base-ring series in
`y`, and `y` and the finitely many `b j` admit substitution, the resulting `logDerivJetSubalgebra`
is stable under partial derivatives for which the derivatives of the `b j` are scalars divisible
by `d`. For an admissible family of parameters `y(b j)`, the algebra's constant terms lie in the
image of the base ring if the constant terms of the pullbacks of `y`, `f`, and `g` do. When `y`
and all `b j` have zero constant term, it suffices to check `f` and `g` before pullback.

This generalizes `New.CMLattice.jetRing`, `New.CMLattice.pderiv_mem_jetRing`, and
`New.CMLattice.norm_constantCoeff_le_of_mem_jetRing` in
`grh/src/New/Derivatives/Vacuum/JetIntegrality.lean` of the same repository and revision.
-/

public section

namespace MvPowerSeries

variable {σ τ : Type*}

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {a : σ → MvPowerSeries τ S}

/-- The substitution image is stable under a partial derivative exactly when it
contains the derivatives of the substituted series. -/
theorem mapsTo_pderiv_range_substAlgHom_iff [Finite σ] {ha : HasSubst a} {i : τ} :
    Set.MapsTo (pderiv i : MvPowerSeries τ S → MvPowerSeries τ S)
      (substAlgHom ha : MvPowerSeries σ R →ₐ[R] _).range
      (substAlgHom ha : MvPowerSeries σ R →ₐ[R] _).range ↔
    ∀ j, pderiv i (a j) ∈ (substAlgHom (R := R) ha).range := by
  constructor
  · intro h j
    have hj : a j ∈ (substAlgHom (R := R) ha).range := ⟨X j, substAlgHom_X ha j⟩
    exact h hj
  · intro h F hF
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range (substAlgHom ha)).mp hF
    let := Fintype.ofFinite σ
    rw [pderiv_substAlgHom ha]
    exact Subalgebra.sum_mem _ fun j _ ↦
      Subalgebra.mul_mem _ ((substAlgHom ha).mem_range_self (pderiv j f)) (h j)

private theorem powerSeries_subst_mem_range_substAlgHom (ha : HasSubst a)
    (j : σ) (G : PowerSeries R) : PowerSeries.subst (a j) G ∈ (substAlgHom (R := R) ha).range := by
  rw [← subst_X (R := R) ha j, ← subst_powerSeriesSubst ha (PowerSeries.HasSubst.X (S := R) j) G,
    ← substAlgHom_apply (R := R) ha]
  exact (substAlgHom ha).mem_range_self (PowerSeries.subst (X j) G)

variable {b : σ → MvPowerSeries τ S} {y : PowerSeries S}
variable (hy : PowerSeries.HasSubst y) (hb : ∀ j, PowerSeries.HasSubst (b j))

/-- Series over `R` in the parameters `y(b j)` are stable under differentiation in
`X i` if `y' = g(y)` with `g` over `R` and each `∂ᵢ b_j` is a scalar from `R`.
In particular, one can take the `b_j` to be integral linear forms. -/
theorem mapsTo_pderiv_range_substAlgHom_of_derivative_eq_subst [Finite σ]
    {i : τ} {g : PowerSeries R} (hyg : PowerSeries.derivative y = PowerSeries.subst y g)
    {c : σ → R}
    (hc : ∀ j, pderiv i (b j) = algebraMap R (MvPowerSeries τ S) (c j)) :
    Set.MapsTo (pderiv (R := S) i)
      (substAlgHom (R := R) (hasSubst_of_constantCoeff_nilpotent
        fun j ↦ hy.comp (hb j))).range
      (substAlgHom (R := R) (hasSubst_of_constantCoeff_nilpotent
        fun j ↦ hy.comp (hb j))).range := by
  let a : σ → MvPowerSeries τ S := fun k ↦ PowerSeries.substAlgHom (hb k) y
  have ha : HasSubst a := hasSubst_of_constantCoeff_nilpotent fun k ↦ hy.comp (hb k)
  refine (mapsTo_pderiv_range_substAlgHom_iff (ha := ha)).mpr fun j ↦ ?_
  have hderiv : pderiv i (a j) = PowerSeries.subst (a j) g *
      algebraMap R (MvPowerSeries τ S) (c j) := by
    have hj : a j = PowerSeries.subst (b j) y := by
      simp only [a, PowerSeries.coe_substAlgHom]
    rw [hj, PowerSeries.pderiv_subst (hb j), hyg,
      PowerSeries.subst_comp_subst_apply hy (hb j), hc j]
  rw [hderiv]
  exact mul_mem (powerSeries_subst_mem_range_substAlgHom ha j g)
    ((substAlgHom ha).range.algebraMap_mem (c j))

end

section LogDerivJet

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {b : σ → MvPowerSeries τ S} {y f g : PowerSeries S}

/-- The `R`-subalgebra generated by the series over `R` in the parameters `y(b j)` and
by the pullbacks `f(b j)` and `g(b j)`. In the theta application `f` is the theta series,
`g` its logarithmic derivative, and `b j` are scaled linear forms. -/
noncomputable def logDerivJetSubalgebra (R : Type*) [CommRing R] [Algebra R S]
    (b : σ → MvPowerSeries τ S) (y f g : PowerSeries S) : Subalgebra R (MvPowerSeries τ S) :=
  Algebra.adjoin R (Set.range (subst (fun j ↦ PowerSeries.subst (b j) y) :
    MvPowerSeries σ R → MvPowerSeries τ S) ∪ Set.range (fun j ↦ PowerSeries.subst (b j) f) ∪
      Set.range (fun j ↦ PowerSeries.subst (b j) g))

/-- Series over `R` in the parameters `y(b j)` belong to the jet subalgebra. -/
theorem subst_mem_logDerivJetSubalgebra (H : MvPowerSeries σ R) :
    subst (fun j ↦ PowerSeries.subst (b j) y) H ∈ logDerivJetSubalgebra R b y f g :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨H, rfl⟩))

/-- The pullbacks `f(b j)` and `g(b j)` belong to the jet subalgebra. -/
theorem powerSeries_subst_mem_logDerivJetSubalgebra (j : σ) :
    PowerSeries.subst (b j) f ∈ logDerivJetSubalgebra R b y f g ∧
      PowerSeries.subst (b j) g ∈ logDerivJetSubalgebra R b y f g :=
  ⟨Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)), Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩

/-- The jet subalgebra is contained in `B` exactly when `B` contains the parameter series
and the two families of pullbacks. -/
theorem logDerivJetSubalgebra_le_iff {B : Subalgebra R (MvPowerSeries τ S)} :
    logDerivJetSubalgebra R b y f g ≤ B ↔
      (∀ H : MvPowerSeries σ R, subst (fun j ↦ PowerSeries.subst (b j) y) H ∈ B) ∧
      ∀ j, PowerSeries.subst (b j) f ∈ B ∧ PowerSeries.subst (b j) g ∈ B := by
  simp only [logDerivJetSubalgebra, Algebra.adjoin_le_iff, Set.union_subset_iff,
    Set.range_subset_iff, SetLike.mem_coe, forall_and, and_assoc]

/-- The jet subalgebra is stable under `∂ᵢ` if `y` and all `b j` admit substitution,
`y'` and `d • g'` are `R`-series in `y`, `f' = g * f`, and `∂ᵢ b_j = d * c j`
with `d` and `c j` in the base ring. -/
theorem mapsTo_pderiv_logDerivJetSubalgebra [Finite σ] {i : τ}
    {Y G : PowerSeries R} {d : R} {c : σ → R}
    (hy : PowerSeries.HasSubst y) (hb : ∀ j, PowerSeries.HasSubst (b j))
    (hY : PowerSeries.derivative y = PowerSeries.subst y Y)
    (hf : PowerSeries.derivative f = g * f)
    (hg : d • PowerSeries.derivative g = PowerSeries.subst y G)
    (hc : ∀ j, pderiv i (b j) = algebraMap R (MvPowerSeries τ S) (d * c j)) :
    Set.MapsTo (pderiv (R := S) i) (logDerivJetSubalgebra R b y f g : Set _)
      (logDerivJetSubalgebra R b y f g) := by
  let B := logDerivJetSubalgebra R b y f g
  let a : σ → MvPowerSeries τ S := fun j ↦ PowerSeries.subst (b j) y
  have ha : HasSubst a := hasSubst_of_constantCoeff_nilpotent fun j ↦ by
    simpa only [a, PowerSeries.coe_substAlgHom] using hy.comp (hb j)
  let A := (substAlgHom (R := R) ha).range
  have hA : A ≤ B := by
    intro H hH
    obtain ⟨F, rfl⟩ := (AlgHom.mem_range (substAlgHom (R := R) ha)).mp hH
    rw [substAlgHom_apply]
    exact subst_mem_logDerivJetSubalgebra F
  have hfg (j : σ) : PowerSeries.subst (b j) f ∈ B ∧ PowerSeries.subst (b j) g ∈ B :=
    powerSeries_subst_mem_logDerivJetSubalgebra j
  change Set.MapsTo ((pderiv (R := S) i).restrictScalars R) (B : Set _) B
  apply (Derivation.mapsTo_adjoin_iff _ _).2
  rintro _ ((⟨H, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · have hstable : Set.MapsTo (pderiv (R := S) i) (A : Set _) A := by
      simpa only [A, a, PowerSeries.coe_substAlgHom] using
        mapsTo_pderiv_range_substAlgHom_of_derivative_eq_subst (R := R) (i := i) hy hb hY hc
    exact hA (hstable (show subst a H ∈ A from ⟨H, substAlgHom_apply ha H⟩))
  · rw [Derivation.restrictScalars_apply, PowerSeries.pderiv_subst (hb j), hf,
      PowerSeries.subst_mul (hb j), hc]
    exact mul_mem (mul_mem (hfg j).2 (hfg j).1) (B.algebraMap_mem _)
  · -- The factor `d` from differentiating `b j` supplies the scale in `hg`.
    have he : PowerSeries.subst (b j) (d • PowerSeries.derivative g) =
        PowerSeries.subst (a j) G := (congrArg (PowerSeries.subst (b j)) hg).trans
      (PowerSeries.subst_comp_subst_apply hy (hb j) G)
    have hscaled : pderiv i (PowerSeries.subst (b j) g) =
        algebraMap R (MvPowerSeries τ S) (c j) * PowerSeries.subst (a j) G := calc
      _ = algebraMap R (MvPowerSeries τ S) (c j) *
          PowerSeries.subst (b j) (d • PowerSeries.derivative g) := by
        rw [PowerSeries.pderiv_subst (hb j), hc, map_mul,
          PowerSeries.subst_smul (hb j), Algebra.smul_def]
        ac_rfl
      _ = _ := by rw [he]
    rw [Derivation.restrictScalars_apply, hscaled]
    exact mul_mem (B.algebraMap_mem _) (hA (powerSeries_subst_mem_range_substAlgHom ha j G))

private theorem constantCoeff_subst_mem_range {a : σ → MvPowerSeries τ S} (ha : HasSubst a)
    (ha₀ : ∀ j, constantCoeff (a j) ∈ Set.range (algebraMap R S)) (H : MvPowerSeries σ R) :
    constantCoeff (subst a H) ∈ Set.range (algebraMap R S) := by
  change constantCoeff (subst a H) ∈ (⊥ : Subalgebra R S)
  have hfin := coeff_subst_finite ha H (0 : τ →₀ ℕ)
  simp only [coeff_zero_eq_constantCoeff_apply] at hfin
  rw [constantCoeff_subst ha, finsum_eq_sum _ hfin]
  refine Subalgebra.sum_mem _ fun e _ ↦ ?_
  rw [Algebra.smul_def, map_finsuppProd]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun j _ ↦ by
    simpa only [map_pow] using pow_mem (Algebra.mem_bot.mpr (ha₀ j)) (e j))

/-- If the family `y(b j)` admits substitution and the pullbacks of `y`, `f`, and `g` have
constant term in the image of `R`, so does every series in the jet subalgebra. The parameter
constants may be nonzero nilpotents. -/
theorem constantCoeff_mem_range_of_mem_logDerivJetSubalgebra
    (ha : HasSubst (fun j ↦ PowerSeries.subst (b j) y))
    (hy₀ : ∀ j, constantCoeff (PowerSeries.subst (b j) y) ∈ Set.range (algebraMap R S))
    (hf₀ : ∀ j, constantCoeff (PowerSeries.subst (b j) f) ∈ Set.range (algebraMap R S))
    (hg₀ : ∀ j, constantCoeff (PowerSeries.subst (b j) g) ∈ Set.range (algebraMap R S))
    {F : MvPowerSeries τ S} (hF : F ∈ logDerivJetSubalgebra R b y f g) :
    constantCoeff F ∈ Set.range (algebraMap R S) := by
  let C₀ : MvPowerSeries τ S →ₐ[R] S :=
    { constantCoeff with commutes' := fun r ↦ by simp [algebraMap_apply] }
  let I := (⊥ : Subalgebra R S).comap C₀
  have hI {H : MvPowerSeries τ S} : H ∈ I ↔ constantCoeff H ∈ Set.range (algebraMap R S) :=
    (Subalgebra.mem_comap _ _ _).trans Algebra.mem_bot
  have hle : logDerivJetSubalgebra R b y f g ≤ I := logDerivJetSubalgebra_le_iff.mpr
    ⟨fun H ↦ hI.mpr (constantCoeff_subst_mem_range ha hy₀ H),
      fun j ↦ ⟨hI.mpr (hf₀ j), hI.mpr (hg₀ j)⟩⟩
  exact hI.mp (hle hF)

/-- With zero-constant `y` and `b j`, it suffices that the constant terms of `f` and `g`
lie in the image of `R` before substitution. -/
theorem constantCoeff_mem_range_of_mem_logDerivJetSubalgebra_of_constantCoeff_zero [Finite σ]
    (hy : PowerSeries.constantCoeff y = 0) (hb : ∀ j, constantCoeff (b j) = 0)
    (hf₀ : PowerSeries.constantCoeff f ∈ Set.range (algebraMap R S))
    (hg₀ : PowerSeries.constantCoeff g ∈ Set.range (algebraMap R S))
    {F : MvPowerSeries τ S} (hF : F ∈ logDerivJetSubalgebra R b y f g) :
    constantCoeff F ∈ Set.range (algebraMap R S) := by
  have ha₀ (j : σ) : constantCoeff (PowerSeries.subst (b j) y) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (hb j) y hy
  refine constantCoeff_mem_range_of_mem_logDerivJetSubalgebra
    (hasSubst_of_constantCoeff_zero ha₀) (fun j ↦ ⟨0, (map_zero _).trans (ha₀ j).symm⟩) ?_ ?_ hF
  · intro j
    simpa [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (hb j)] using hf₀
  · intro j
    simpa [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (hb j)] using hg₀

end LogDerivJet

end MvPowerSeries
