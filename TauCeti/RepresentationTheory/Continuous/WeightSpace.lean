/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.HilbertBasis
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.RepresentationTheory.Continuous.CharProjector
import TauCeti.RepresentationTheory.Continuous.Integrated.Basic

/-!
# Weight spaces of a circle subgroup

Let `U` be a continuous representation of a monoid `G` on a complex inner product space `H`, and
let `κ : Circle →* G` be a circle subgroup. The **weight space** of weight `j : ℤ` is

`weightSpace U κ j = {v | U (κ u) v = u ^ j • v for every u : Circle}`,

the eigenspace of the character `u ↦ u ^ j` of the restriction of `U` along `κ`
(`Representation.charEigenspace`), hence a closed subspace
(`ContRepresentation.isClosed_charEigenspace`).

For a unitary representation the weight spaces of distinct weights are orthogonal. If moreover
`H` is complete and the orbits `u ↦ U (κ u) v` are continuous, the weight spaces span a dense
subspace, so `H` is the Hilbert sum of the weight spaces (`isHilbertSum_weightSpace`). Density
comes from Fourier analysis on the circle: for `t` in `AddCircle T`, the `n`-th Fourier
coefficient of the orbit `t ↦ U (κ (toCircle t)) v` is a vector of weight `n`
(`fourierCoeff_orbit_mem_weightSpace`), so a vector `v` orthogonal to every weight space gives a
continuous function `t ↦ ⟪v, U (κ (toCircle t)) v⟫` whose Fourier coefficients all vanish; the
function vanishes, and at `t = 0` its value is `‖v‖ ^ 2`.

The weights also govern matrix elements: if the basis vectors `e m` and `e n` have weights `jₘ`
and `jₙ`, then `D_{mn}(κ u₁ * g * κ u₂) = u₁ ^ jₘ * u₂ ^ jₙ * D_{mn}(g)`
(`matrixElement_weightSpace`), Edmonds's form `e^{i m' α} d_{m' m}(β) e^{i m γ}` of the matrix
elements in Euler angles.

## Main definitions

* `ContRepresentation.weightSpace`: the weight space of weight `j` of a circle subgroup.

## Main results

* `ContRepresentation.mem_weightSpace`: the defining property of a weight vector.
* `ContRepresentation.IsUnitary.inner_apply_of_mem_weightSpace`: for a unitary representation,
  `⟪v, U (κ u) x⟫ = u ^ j * ⟪v, x⟫` for a weight vector `v` of weight `j`.
* `ContRepresentation.IsUnitary.orthogonalFamily_weightSpace`: weight spaces of distinct weights
  are orthogonal.
* `ContRepresentation.fourierCoeff_orbit_mem_weightSpace`: the Fourier coefficients of an orbit of
  the circle subgroup are weight vectors.
* `ContRepresentation.isHilbertSum_weightSpace`: **weight decomposition**, a unitary
  representation with continuous orbits on the circle subgroup is the Hilbert sum of its weight
  spaces.
* `ContRepresentation.matrixElement_weightSpace`: **weight law of matrix elements**.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.1 (1)–(4), p. 311, and §6.5.2 (1)–(5), pp. 312–313.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.1
  (5.1.4)–(5.1.5), p. 209.
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.12), p. 55.
-/

public section

noncomputable section

open AddCircle MeasureTheory
open scoped InnerProductSpace

namespace ContRepresentation

variable {G H : Type*} [Monoid G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : ContRepresentation ℂ G H) (κ : Circle →* G)

/-- The **weight space** `{v | U (κ u) v = u ^ j • v for every u}` of weight `j` of the circle
subgroup `κ`: the eigenspace of the character `u ↦ u ^ j` of the restriction of `U` along `κ`. -/
def weightSpace (j : ℤ) : Submodule ℂ H :=
  Representation.charEigenspace (U.toRepresentation.comp κ) (Circle.toUnits.comp (zpowGroupHom j))

/-- Unfold a weight space to the eigenspace of the character `u ↦ u ^ j`. -/
theorem weightSpace_def (j : ℤ) :
    U.weightSpace κ j =
      Representation.charEigenspace (U.toRepresentation.comp κ)
        (Circle.toUnits.comp (zpowGroupHom j)) :=
  (rfl)

variable {U κ}

/-- A vector has weight `j` exactly when `U (κ u)` acts on it by `u ^ j` for every `u`. -/
@[simp]
theorem mem_weightSpace {j : ℤ} {v : H} :
    v ∈ U.weightSpace κ j ↔ ∀ u : Circle, U (κ u) v = (u : ℂ) ^ j • v := by
  simp [weightSpace_def, toMonoidHom_apply]

/-- For a unitary representation, a weight vector `v` of weight `j` satisfies
`⟪v, U (κ u) x⟫ = u ^ j * ⟪v, x⟫`: the adjoint of `U (κ u)` acts on `v` by `conj (u ^ j)`. -/
theorem IsUnitary.inner_apply_of_mem_weightSpace (hU : U.IsUnitary) {j : ℤ} {v : H}
    (hv : v ∈ U.weightSpace κ j) (u : Circle) (x : H) :
    ⟪v, U (κ u) x⟫_ℂ = (u : ℂ) ^ j * ⟪v, x⟫_ℂ := by
  have hv' : v = U (κ u) (((u⁻¹ : Circle) : ℂ) ^ j • v) := by
    rw [← mem_weightSpace.mp hv u⁻¹, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel,
      map_one, map_one, one_apply_eq_self]
  conv_lhs => rw [hv']
  rw [hU.inner_map_map, inner_smul_left, map_zpow₀ (starRingEnd ℂ), Circle.coe_inv_eq_conj,
    Complex.conj_conj]

/-- For a unitary representation, weight spaces of distinct weights are orthogonal. -/
theorem IsUnitary.orthogonalFamily_weightSpace (hU : U.IsUnitary) :
    OrthogonalFamily ℂ (fun j : ℤ ↦ U.weightSpace κ j) fun j ↦ (U.weightSpace κ j).subtypeₗᵢ := by
  refine orthogonalFamily_iff_pairwise.mpr fun i j hij ↦
    Submodule.isOrtho_iff_inner_eq.mpr fun v hv w hw ↦ ?_
  -- At `u = exp (π / (j - i))` the two weights differ: `u ^ j = -u ^ i`.
  set u := Circle.exp (Real.pi / (j - i : ℤ))
  have hji : ((j - i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hij.symm)
  have hu : (u : ℂ) ^ i ≠ (u : ℂ) ^ j := by
    intro h
    have h' : u ^ (j - i) = 1 := by
      rw [← Circle.coe_eq_one, Circle.coe_zpow, zpow_sub₀ (Circle.coe_ne_zero u), h,
        div_self (zpow_ne_zero _ (Circle.coe_ne_zero u))]
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hji] at h'
    exact Circle.exp_pi_ne_one h'
  have hi := hU.inner_apply_of_mem_weightSpace hv u w
  rw [mem_weightSpace.mp hw u, inner_smul_right] at hi
  exact (mul_eq_zero.mp (by linear_combination hi : ((u : ℂ) ^ j - (u : ℂ) ^ i) * ⟪v, w⟫_ℂ = 0))
    |>.resolve_left (sub_ne_zero.mpr hu.symm)

/-- The `n`-th Fourier coefficient `∫ e_{-n}(t) • U (κ (toCircle t)) v dt` of an orbit of the
circle subgroup, read on `AddCircle T`, is a weight vector of weight `n`. (When the integrand is not
Bochner integrable, for instance when `H` is not complete, the coefficient is `0`.) -/
theorem fourierCoeff_orbit_mem_weightSpace {T : ℝ} [hT : Fact (0 < T)] (v : H) (n : ℤ) :
    AddCircle.fourierCoeff (fun t : AddCircle T ↦ U (κ (toCircle t)) v) n ∈ U.weightSpace κ n := by
  set F : AddCircle T → H := fun t ↦ U (κ (toCircle t)) v
  refine mem_weightSpace.mpr fun u ↦ ?_
  obtain ⟨s, rfl⟩ : ∃ s : AddCircle T, toCircle s = u :=
    ⟨(homeomorphCircle hT.out.ne').symm u, by rw [← homeomorphCircle_apply hT.out.ne',
      Homeomorph.apply_symm_apply]⟩
  -- Acting by `κ (toCircle s)` translates the orbit by `s`; the Haar measure absorbs the shift.
  calc U (κ (toCircle s)) (AddCircle.fourierCoeff F n)
      = ∫ t, (fun t ↦ AddCircle.fourier (-n) (t - s) • F t) (s + t) ∂haarAddCircle := by
        have h := (U.restrict κ).integral_comp_comm (toCircle s) (μ := haarAddCircle)
          fun t ↦ AddCircle.fourier (-n) t • F t
        simp only [restrict_apply] at h
        rw [AddCircle.fourierCoeff, ← h]
        congr 1
        ext t
        simp only [F, map_smul, ← mul_apply_eq_comp, ← map_mul, ← toCircle_add,
          add_sub_cancel_left]
    _ = ∫ t, ((toCircle s : ℂ) ^ n * AddCircle.fourier (-n) t) • F t ∂haarAddCircle := by
        rw [integral_add_left_eq_self (fun t ↦ AddCircle.fourier (-n) (t - s) • F t) s]
        congr 1
        ext t
        simp only [TauCeti.fourier_apply_eq_coe_toCircle_zpow, sub_eq_add_neg, toCircle_add,
          toCircle_neg, Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow', neg_neg]
        rw [mul_comm]
    _ = (toCircle s : ℂ) ^ n • AddCircle.fourierCoeff F n := by
        simp only [mul_smul, integral_smul, AddCircle.fourierCoeff]

/-- **Weight decomposition.** A unitary representation on a Hilbert space whose orbits
`u ↦ U (κ u) v` on the circle subgroup are continuous is the Hilbert sum of its weight spaces. -/
theorem isHilbertSum_weightSpace [CompleteSpace H] (hU : U.IsUnitary)
    (hκ : ∀ v, Continuous fun u ↦ U (κ u) v) :
    IsHilbertSum ℂ (fun j : ℤ ↦ U.weightSpace κ j) fun j ↦ (U.weightSpace κ j).subtypeₗᵢ := by
  have (j : ℤ) : CompleteSpace (U.weightSpace κ j) :=
    (U.isClosed_charEigenspace κ _).completeSpace_coe
  refine .mkInternal _ hU.orthogonalFamily_weightSpace ?_
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  -- The Fourier coefficients of `t ↦ ⟪v, U (κ (toCircle t)) v⟫` are `⟪v, w⟫` for weight vectors
  -- `w`, hence vanish.
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set F : AddCircle (1 : ℝ) → H := fun t ↦ U (κ (toCircle t)) v
  have hF : Continuous F := (hκ v).comp continuous_toCircle
  have hf : Continuous fun t ↦ ⟪v, F t⟫_ℂ := continuous_const.inner hF
  have hcoeff (n : ℤ) : AddCircle.fourierCoeff (fun t ↦ ⟪v, F t⟫_ℂ) n = 0 := by
    simp only [AddCircle.fourierCoeff, smul_eq_mul, ← inner_smul_right,
      integral_inner ((hF.integrable_of_hasCompactSupport (.of_compactSpace _)).fourier_smul _)]
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.mem_iSup_of_mem n (fourierCoeff_orbit_mem_weightSpace v n)) hv
  have hint : Integrable (fun t ↦ ⟪v, F t⟫_ℂ) haarAddCircle :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 := (hf.ae_eq_iff_eq haarAddCircle continuous_const).mp
    (hint.ae_eq_zero_of_forall_fourierCoeff_eq_zero hcoeff)
  have h00 := congrFun h0 0
  simp only [F, toCircle_zero, map_one, one_apply_eq_self] at h00
  exact inner_self_eq_zero.mp h00

/-- **Weight law of matrix elements.** If the basis vectors `e m` and `e n` are weight vectors of
weights `jm` and `jn` of a unitary representation, then
`D_{mn}(κ u₁ * g * κ u₂) = u₁ ^ jm * u₂ ^ jn * D_{mn}(g)`. -/
theorem matrixElement_weightSpace {ι : Type*} (hU : U.IsUnitary) (e : HilbertBasis ι ℂ H)
    (m n : ι) (jm jn : ℤ) (hm : e m ∈ U.weightSpace κ jm) (hn : e n ∈ U.weightSpace κ jn)
    (u₁ u₂ : Circle) (g : G) :
    matrixElement U e m n (κ u₁ * g * κ u₂) =
      (u₁ : ℂ) ^ jm * (u₂ : ℂ) ^ jn * matrixElement U e m n g := by
  simp only [matrixElement_def, map_mul, mul_apply_eq_comp]
  rw [hU.inner_apply_of_mem_weightSpace hm, mem_weightSpace.mp hn, map_smul, inner_smul_right,
    mul_assoc]

end ContRepresentation
