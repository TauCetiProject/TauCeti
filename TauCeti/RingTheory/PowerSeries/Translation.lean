/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.PowerSeries.Taylor
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Convergent translation of formal power series

Over a complete Hausdorff linearly topologized commutative ring, the substitution
`X ↦ X + c` is defined on all formal series whenever `c` is topologically nilpotent.
The topology on the power series ring is coefficientwise. The resulting continuous
algebra map implements `PowerSeries.taylor`, and its inverse is translation by `-c`.

The construction uses Mathlib's `PowerSeries.aeval`, the algebra-homomorphism form of
continuous power-series evaluation. Its polynomial equation and density determine the
translation and give the addition law for successive shifts.
-/

public section

namespace PowerSeries

open scoped Polynomial PowerSeries.WithPiTopology

private theorem hasEval_X_add_C {B : Type*} [CommRing B] [TopologicalSpace B]
    [IsLinearTopology B B] {c : B} (hc : HasEval c) : HasEval (X + C c : B⟦X⟧) := by
  apply MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff
  simpa only [← constantCoeff_eq, map_add, constantCoeff_X, constantCoeff_C, zero_add] using hc

variable {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]

/-- Continuous translation by a topologically nilpotent constant, sending `X` to `X + C c`. -/
noncomputable def taylorAlgHom {c : B} (hc : HasEval c) : B⟦X⟧ →ₐ[B] B⟦X⟧ :=
  aeval (hasEval_X_add_C hc)

/-- Translation is continuous in the coefficientwise topology. -/
@[fun_prop]
theorem continuous_taylorAlgHom {c : B} (hc : HasEval c) :
    Continuous (taylorAlgHom hc) :=
  continuous_aeval (hasEval_X_add_C hc)

/-- Translation fixes constant series. -/
@[simp]
theorem taylorAlgHom_C {c : B} (hc : HasEval c) (b : B) : taylorAlgHom hc (C b) = C b := by
  simpa only [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using
    (taylorAlgHom hc).commutes b

/-- Translation sends the variable to the shifted variable. -/
@[simp]
theorem taylorAlgHom_X {c : B} (hc : HasEval c) : taylorAlgHom hc X = X + C c := by
  rw [taylorAlgHom, coe_aeval, eval₂_X]

/-- On a polynomial, convergent translation is ordinary polynomial Taylor translation. -/
@[simp]
theorem taylorAlgHom_coe {c : B} (hc : HasEval c) (p : B[X]) :
    taylorAlgHom hc (p : B⟦X⟧) = (Polynomial.taylor c p : B⟦X⟧) := by
  have h : (taylorAlgHom hc).comp (Polynomial.coeToPowerSeries.algHom (R := B) B) =
      (Polynomial.coeToPowerSeries.algHom B).comp (Polynomial.taylorAlgHom c) := by
    ext
    simp
  simpa using AlgHom.congr_fun h p

/-- The coefficient of degree `j` after translation is the convergent binomial sum indexed by
the original degrees `i + j`. -/
theorem hasSum_coeff_taylorAlgHom {c : B} (hc : HasEval c) (f : B⟦X⟧) (j : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + j).choose j : B) * coeff (i + j) f * c ^ i)
      (coeff j (taylorAlgHom hc f)) := by
  have h := (hasSum_aeval (hasEval_X_add_C hc) f).map
    (coeff j) (WithPiTopology.continuous_coeff B j)
  have hbinom (i : ℕ) :
      coeff j ((X + C c : B⟦X⟧) ^ i) = c ^ (i - j) * (i.choose j : B) := by
    have hcoe : (((Polynomial.X + Polynomial.C c : B[X]) ^ i : B[X]) : B⟦X⟧) =
        (X + C c) ^ i := by
      simp only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
    rw [← hcoe, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]
  simp only [Function.comp_def, smul_eq_C_mul, coeff_C_mul, hbinom] at h
  have hj : Function.Injective (fun i : ℕ ↦ i + j) := fun _ _ hab ↦ Nat.add_right_cancel hab
  rw [← hj.hasSum_iff] at h
  · refine h.congr_fun fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.add_sub_cancel]
    ac_rfl
  · intro i hi
    have hij : i < j := lt_of_not_ge (fun hle ↦ hi ⟨i - j, Nat.sub_add_cancel hle⟩)
    simp [Nat.choose_eq_zero_of_lt hij]

/-- For an admissible shift, the bundled translation agrees with the coefficient-defined
Taylor translation using the values of the Hasse derivatives. -/
theorem taylorAlgHom_eq_taylor {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    taylorAlgHom hc f = taylor c f := by
  ext j
  rw [coeff_taylor, evalAt_def, ← (hasSum_coeff_taylorAlgHom hc f j).tsum_eq]
  simp only [coeff_hasseDeriv, smul_eq_mul]

/-- The constant coefficient after translation is evaluation at the shift. -/
@[simp]
theorem constantCoeff_taylorAlgHom {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    constantCoeff (taylorAlgHom hc f) = aeval hc f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact ((hasSum_coeff_taylorAlgHom hc f 0).congr_fun fun i ↦ by
    simp [smul_eq_mul]).unique (hasSum_aeval hc f)

/-- Translation by zero fixes every power series. -/
@[simp]
theorem taylorAlgHom_zero (h₀ : HasEval (0 : B)) :
    taylorAlgHom h₀ = AlgHom.id B B⟦X⟧ := by
  ext f : 1
  rw [taylorAlgHom_eq_taylor, taylor_zero, AlgHom.id_apply]

/-- Successive translations add their shifts. -/
theorem taylorAlgHom_comp {c d : B} (hc : HasEval c) (hd : HasEval d) :
    (taylorAlgHom hd).comp (taylorAlgHom hc) = taylorAlgHom (hd.add hc) := by
  apply DFunLike.coe_injective
  refine (WithPiTopology.denseRange_toPowerSeries B).equalizer
    ((continuous_taylorAlgHom hd).comp (continuous_taylorAlgHom hc))
    (continuous_taylorAlgHom (hd.add hc)) ?_
  funext p
  simpa only [Function.comp_apply, AlgHom.comp_apply, taylorAlgHom_coe] using
    congrArg (fun p : B[X] ↦ (p : B⟦X⟧)) (Polynomial.taylor_taylor p d c)

/-- On each series, successive translations act as translation by the sum of their shifts. -/
@[simp]
theorem taylorAlgHom_taylorAlgHom {c d : B} (hc : HasEval c) (hd : HasEval d) (f : B⟦X⟧) :
    taylorAlgHom hd (taylorAlgHom hc f) = taylorAlgHom (hd.add hc) f :=
  AlgHom.congr_fun (taylorAlgHom_comp hc hd) f

/-- Translation by a topologically nilpotent constant is an algebra automorphism, with inverse
translation by the negative constant. -/
noncomputable def taylorEquiv {c : B} (hc : HasEval c) : B⟦X⟧ ≃ₐ[B] B⟦X⟧ :=
  AlgEquiv.ofAlgHom (taylorAlgHom hc) (taylorAlgHom (IsTopologicallyNilpotent.neg hc))
    (by simpa using taylorAlgHom_comp (IsTopologicallyNilpotent.neg hc) hc)
    (by simpa using taylorAlgHom_comp hc (IsTopologicallyNilpotent.neg hc))

/-- The forward map is continuous Taylor translation. -/
@[simp]
theorem taylorEquiv_apply {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    taylorEquiv hc f = taylorAlgHom hc f := by
  rw [taylorEquiv, AlgEquiv.ofAlgHom_apply]

/-- The inverse translates by the negative shift. -/
@[simp]
theorem taylorEquiv_symm_apply {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    (taylorEquiv hc).symm f = taylorAlgHom (IsTopologicallyNilpotent.neg hc) f := by
  rw [taylorEquiv, AlgEquiv.ofAlgHom_symm_apply]

/-- A continuous coefficient homomorphism commutes with translating the series and the shift. -/
theorem taylorAlgHom_map {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsLinearTopology A A] [CompleteSpace A] [T2Space A]
    {φ : B →+* A} (hφ : Continuous φ) {c : B} (hc : HasEval c) (f : B⟦X⟧) :
    taylorAlgHom (hc.map hφ) (map φ f) = map φ (taylorAlgHom hc f) := by
  have hmap := WithPiTopology.continuous_map hφ
  refine congrFun ((WithPiTopology.denseRange_toPowerSeries B).equalizer
    ((continuous_taylorAlgHom (hc.map hφ)).comp hmap)
    (hmap.comp (continuous_taylorAlgHom hc)) ?_) f
  funext p
  simp only [Function.comp_apply, ← Polynomial.polynomial_map_coe, taylorAlgHom_coe,
    Polynomial.taylor_apply, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]

end PowerSeries
