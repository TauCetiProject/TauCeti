/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.Ideal.Cotangent.Relative
public import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.RingTheory.MvPowerSeries.Cotangent

/-!
# The relative cotangent space of a formal power series ring

Let `A` be a local ring with maximal ideal `𝔪_A` and let `S = A⟦X_i : i ∈ σ⟧`, a local ring with
residue field `k`. The relative cotangent space `𝔪_S ⧸ (𝔪_S ^ 2 + 𝔪_A S)` of `A → S` has the
classes of the variables as a basis when `σ` is finite: it is the direct sum `k ^ σ`, with
coordinates given by the linear coefficients of a series, reduced modulo `𝔪_A`. For instance,
for a discrete valuation ring `O`, the relative cotangent space of `O → O⟦x, y⟧` is `k ^ 2`,
whereas the cotangent space `𝔪_S ⧸ 𝔪_S ^ 2` is three-dimensional, spanned by the classes of a
uniformizer, `x` and `y`.

The coordinate functionals are the derivations `f ↦ ∂f/∂X_i (0)` modulo `𝔪_S`, transported
through the identification of `A`-linear derivations `S → k` with the dual of the relative
cotangent space. This is the input for presentations `A⟦X_1, …, X_d⟧ → B` of a complete local
`A`-algebra in which `d` is the dimension of the relative cotangent space of `B`.

## Main definitions

* `TauCeti.residuePDeriv`: the partial derivative `∂/∂X_i` at the origin modulo the maximal
  ideal, an `A`-linear derivation of `A⟦X⟧` into its residue field.
* `TauCeti.relativeCotangentCoeff`: the linear coefficients modulo `𝔪_A`, a `k`-linear map from
  the relative cotangent space of `A → A⟦X⟧` to `σ → k`.
* `TauCeti.relativeCotangentCoeffEquiv`: for finite `σ`, this map is a linear equivalence.
* `TauCeti.relativeCotangentSpaceMvPowerSeriesBasis`: for finite `σ`, the basis given by the
  classes of the variables.

## Main results

* `TauCeti.relativeCotangentCoeff_toRelativeCotangentSpace`: the coordinates of the class of a
  series are the residues of its linear coefficients.
* `TauCeti.span_range_toRelativeCotangentSpace_X`: in finitely many variables the classes of the
  variables span the relative cotangent space.
* `TauCeti.linearIndependent_toRelativeCotangentSpace_X`: in any number of variables the classes
  of the variables are linearly independent.
* `TauCeti.finrank_relativeCotangentSpace_mvPowerSeries`: in finitely many variables, the
  relative cotangent space has dimension the number of variables. The statement
  `finrank = Nat.card σ` holds for any `σ`, but for infinitely many variables it only says that
  both sides take the junk value zero: the space is then infinite-dimensional, containing the
  independent classes of the variables.

The surjectivity argument and the treatment of infinitely many variables adapt the absolute
version in `TauCeti.RingTheory.MvPowerSeries.Cotangent`: the surjectivity of the relative
coordinates is derived from `TauCeti.cotangentCoeff_surjective`, and
`TauCeti.finrank_relativeCotangentSpace_mvPowerSeries` follows the argument of
`TauCeti.finrank_cotangent_ker_constantCoeff`.

## References

* [Stacks Project, Tag 06GY](https://stacks.math.columbia.edu/tag/06GY), the relative cotangent
  space of a map of local rings.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222,
  Section 2, where `A⟦X_1, …, X_d⟧` has relative tangent space of dimension `d`.
-/

public section

open IsLocalRing Finsupp

namespace TauCeti

open MvPowerSeries

variable {σ A : Type*} [CommRing A] [IsLocalRing A]

/-- The partial derivative `∂/∂X_i` at the origin, reduced modulo the maximal ideal, as an
`A`-linear derivation of `A⟦X⟧` into its residue field. -/
noncomputable def residuePDeriv (i : σ) :
    Derivation A (MvPowerSeries σ A) (ResidueField (MvPowerSeries σ A)) :=
  (Algebra.linearMap (MvPowerSeries σ A) (ResidueField (MvPowerSeries σ A))).compDer (pderiv i)

/-- The residue-valued partial derivative of a series is the residue of its linear coefficient in
the variable `X i`. -/
@[simp]
theorem residuePDeriv_apply (i : σ) (f : MvPowerSeries σ A) :
    residuePDeriv i f =
      algebraMap A (ResidueField (MvPowerSeries σ A)) (coeff (single i 1) f) := by
  simp [residuePDeriv, residue_eq_algebraMap_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
    coeff_pderiv]

/-- The linear coordinates on the relative cotangent space of `A → A⟦X⟧`: the class of a series
`f` in the maximal ideal goes to the residues of its linear coefficients
`(∂f/∂X_i (0))_i`. -/
noncomputable def relativeCotangentCoeff :
    RelativeCotangentSpace A (MvPowerSeries σ A) →ₗ[ResidueField (MvPowerSeries σ A)]
      (σ → ResidueField (MvPowerSeries σ A)) :=
  LinearMap.pi fun i ↦ RelativeCotangentSpace.derivationEquivDual
    (fun f ↦ ⟨constantCoeff f, sub_algebraMap_constantCoeff_mem_maximalIdeal f⟩) (residuePDeriv i)

/-- The coordinates of the class of a series are the residues of its linear coefficients. -/
@[simp]
theorem relativeCotangentCoeff_toRelativeCotangentSpace
    (f : maximalIdeal (MvPowerSeries σ A)) (i : σ) :
    relativeCotangentCoeff (toRelativeCotangentSpace A (MvPowerSeries σ A) f) i =
      algebraMap A (ResidueField (MvPowerSeries σ A))
        (coeff (single i 1) (f : MvPowerSeries σ A)) := by
  rw [relativeCotangentCoeff, LinearMap.pi_apply,
    RelativeCotangentSpace.derivationEquivDual_apply_toRelativeCotangentSpace, residuePDeriv_apply]

/-- The coordinates of the class of the variable `X i` form the unit vector at `i`. -/
@[simp]
theorem relativeCotangentCoeff_toRelativeCotangentSpace_X [DecidableEq σ] (i : σ) :
    relativeCotangentCoeff
        (toRelativeCotangentSpace A (MvPowerSeries σ A) ⟨X i, X_mem_maximalIdeal i⟩) =
      Pi.single i 1 := by
  funext j
  rw [relativeCotangentCoeff_toRelativeCotangentSpace, coeff_index_single_X, Pi.single_apply]
  split_ifs <;> simp

/-- Every vector of coordinates is attained, in any number of variables. -/
theorem relativeCotangentCoeff_surjective :
    Function.Surjective (relativeCotangentCoeff (σ := σ) (A := A)) := by
  intro v
  choose a ha using fun i ↦ surjective_algebraMap_residueField (σ := σ) (A := A) (v i)
  obtain ⟨z, hz⟩ := cotangentCoeff_surjective (σ := σ) (R := A) a
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ z
  have hf : (f : MvPowerSeries σ A) ∈ maximalIdeal (MvPowerSeries σ A) := by
    rw [mem_maximalIdeal_iff, RingHom.mem_ker.mp f.property]
    exact zero_mem _
  refine ⟨toRelativeCotangentSpace A _ ⟨f, hf⟩, funext fun i ↦ ?_⟩
  rw [relativeCotangentCoeff_toRelativeCotangentSpace, ← ha i, ← hz, cotangentCoeff_toCotangent]

/-- In any number of variables, the classes of the variables in the relative cotangent space are
linearly independent. -/
theorem linearIndependent_toRelativeCotangentSpace_X :
    LinearIndependent (ResidueField (MvPowerSeries σ A))
      fun i : σ ↦ toRelativeCotangentSpace A (MvPowerSeries σ A) ⟨X i, X_mem_maximalIdeal i⟩ := by
  classical
  apply LinearIndependent.of_comp relativeCotangentCoeff
  simpa only [Function.comp_def, relativeCotangentCoeff_toRelativeCotangentSpace_X] using
    Pi.linearIndependent_single_one σ (ResidueField (MvPowerSeries σ A))

/-- In finitely many variables, the classes of the variables span the relative cotangent space:
modulo `𝔪_A S`, every element of the maximal ideal is a combination of the variables. -/
theorem span_range_toRelativeCotangentSpace_X [Finite σ] :
    Submodule.span (ResidueField (MvPowerSeries σ A))
        (Set.range fun i : σ ↦
          toRelativeCotangentSpace A (MvPowerSeries σ A) ⟨X i, X_mem_maximalIdeal i⟩) = ⊤ := by
  set W := Submodule.span (ResidueField (MvPowerSeries σ A))
    (Set.range fun i : σ ↦
      toRelativeCotangentSpace A (MvPowerSeries σ A) ⟨X i, X_mem_maximalIdeal i⟩)
  -- Every element of the variable ideal has a representative in `𝔪_S` whose class lies in `W`.
  have hspan : Ideal.span (Set.range X) ≤
      ((W.restrictScalars (MvPowerSeries σ A)).comap
        (toRelativeCotangentSpace A (MvPowerSeries σ A))).map (maximalIdeal _).subtype :=
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun i ↦
      ⟨⟨X i, X_mem_maximalIdeal i⟩, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨⟨f, hf⟩, rfl⟩ := toRelativeCotangentSpace_surjective A _ v
  have hf' := hf
  rw [maximalIdeal_eq_map_C_sup_span_range_X, c_eq_algebraMap] at hf'
  -- Modulo `𝔪_A S`, the series `f` is an element `b` of the variable ideal.
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf'
  obtain ⟨y, hy, hyb⟩ := hspan hb
  have hfy : toRelativeCotangentSpace A (MvPowerSeries σ A) ⟨a + b, hf⟩ =
      toRelativeCotangentSpace A (MvPowerSeries σ A) y := by
    rw [toRelativeCotangentSpace_eq_iff]
    dsimp only
    rw [← hyb, Submodule.subtype_apply, add_sub_cancel_right]
    exact Ideal.mem_sup_right ha
  rw [hfy]
  exact hy

/-- In finitely many variables, a class in the relative cotangent space is determined by its
coordinates. -/
theorem relativeCotangentCoeff_injective [Finite σ] :
    Function.Injective (relativeCotangentCoeff (σ := σ) (A := A)) := by
  classical
  refine LinearMap.injective_of_linearIndependent span_range_toRelativeCotangentSpace_X ?_
  simpa only [Function.comp_def, relativeCotangentCoeff_toRelativeCotangentSpace_X] using
    Pi.linearIndependent_single_one σ (ResidueField (MvPowerSeries σ A))

/-- **The relative cotangent space of a power series ring.** In finitely many variables, the
relative cotangent space of `A → A⟦X⟧` is `k ^ σ`, with coordinates the residues of the linear
coefficients. -/
noncomputable def relativeCotangentCoeffEquiv [Finite σ] :
    RelativeCotangentSpace A (MvPowerSeries σ A) ≃ₗ[ResidueField (MvPowerSeries σ A)]
      (σ → ResidueField (MvPowerSeries σ A)) :=
  LinearEquiv.ofBijective relativeCotangentCoeff
    ⟨relativeCotangentCoeff_injective, relativeCotangentCoeff_surjective⟩

/-- As a function, the coordinate equivalence is the coordinate map. -/
@[simp]
theorem coe_relativeCotangentCoeffEquiv [Finite σ] :
    ⇑(relativeCotangentCoeffEquiv (σ := σ) (A := A)) =
      ⇑(relativeCotangentCoeff (σ := σ) (A := A)) :=
  funext fun v ↦ LinearEquiv.ofBijective_apply _ v

/-- As a linear map, the coordinate equivalence is the coordinate map. -/
@[simp]
theorem relativeCotangentCoeffEquiv_toLinearMap [Finite σ] :
    (relativeCotangentCoeffEquiv (σ := σ) (A := A) :
      RelativeCotangentSpace A (MvPowerSeries σ A) →ₗ[ResidueField (MvPowerSeries σ A)]
        (σ → ResidueField (MvPowerSeries σ A))) = relativeCotangentCoeff :=
  LinearMap.ext fun v ↦ LinearEquiv.ofBijective_apply _ v

/-- The inverse of the coordinate equivalence sends the unit vector at `i` to the class of the
variable `X i`. -/
@[simp]
theorem relativeCotangentCoeffEquiv_symm_single [Finite σ] [DecidableEq σ] (i : σ) :
    relativeCotangentCoeffEquiv.symm (Pi.single i 1) =
      toRelativeCotangentSpace A (MvPowerSeries σ A) ⟨X i, X_mem_maximalIdeal i⟩ := by
  rw [LinearEquiv.symm_apply_eq, coe_relativeCotangentCoeffEquiv,
    relativeCotangentCoeff_toRelativeCotangentSpace_X]

/-- In finitely many variables, the classes of the variables form a basis of the relative
cotangent space of `A → A⟦X⟧`. -/
noncomputable def relativeCotangentSpaceMvPowerSeriesBasis [Finite σ] :
    Module.Basis σ (ResidueField (MvPowerSeries σ A))
      (RelativeCotangentSpace A (MvPowerSeries σ A)) :=
  .ofEquivFun relativeCotangentCoeffEquiv

/-- The basis vector at `i` is the class of the variable `X i`. -/
@[simp]
theorem relativeCotangentSpaceMvPowerSeriesBasis_apply [Finite σ] (i : σ) :
    relativeCotangentSpaceMvPowerSeriesBasis (A := A) i =
      toRelativeCotangentSpace A (MvPowerSeries σ A) ⟨X i, X_mem_maximalIdeal i⟩ := by
  classical
  rw [relativeCotangentSpaceMvPowerSeriesBasis, Module.Basis.coe_ofEquivFun]
  exact relativeCotangentCoeffEquiv_symm_single i

/-- The coefficients of a vector in the basis of variables are its coordinates. -/
@[simp]
theorem relativeCotangentSpaceMvPowerSeriesBasis_repr_apply [Finite σ]
    (v : RelativeCotangentSpace A (MvPowerSeries σ A)) (i : σ) :
    relativeCotangentSpaceMvPowerSeriesBasis.repr v i = relativeCotangentCoeff v i := by
  rw [relativeCotangentSpaceMvPowerSeriesBasis, Module.Basis.ofEquivFun_repr_apply,
    coe_relativeCotangentCoeffEquiv]

/-- In finitely many variables, the relative cotangent space of `A → A⟦X⟧` has dimension the
number of variables. The statement holds for any `σ`, but for infinitely many variables it only
records that `Module.finrank` and `Nat.card` both take the junk value zero; the space is then
infinite-dimensional. -/
theorem finrank_relativeCotangentSpace_mvPowerSeries :
    Module.finrank (ResidueField (MvPowerSeries σ A))
      (RelativeCotangentSpace A (MvPowerSeries σ A)) = Nat.card σ := by
  cases finite_or_infinite σ with
  | inl h => exact Module.finrank_eq_nat_card_basis relativeCotangentSpaceMvPowerSeriesBasis
  | inr h =>
    rw [Nat.card_eq_zero_of_infinite]
    exact linearIndependent_toRelativeCotangentSpace_X.finrank_eq_zero_of_infinite

-- The relative cotangent space of `A → A⟦x, y⟧` is two-dimensional, whatever the local ring `A`.
example : Module.finrank (ResidueField (MvPowerSeries (Fin 2) A))
    (RelativeCotangentSpace A (MvPowerSeries (Fin 2) A)) = 2 := by
  rw [finrank_relativeCotangentSpace_mvPowerSeries, Nat.card_eq_fintype_card, Fintype.card_fin]

end TauCeti
