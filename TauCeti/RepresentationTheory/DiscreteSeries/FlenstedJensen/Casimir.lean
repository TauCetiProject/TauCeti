/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.DoubledParameter
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting
public import TauCeti.RepresentationTheory.DiscreteSeries.RightDeriv
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.RightLineDeriv.Integral
import TauCeti.Analysis.Calculus.RightLineDeriv.PrincipalMinorProd
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor.ParametricIntegral
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order

/-!
# The Casimir eigenvalue of Flensted-Jensen's function

Let `l = 2λ` be a doubled Harish-Chandra parameter for `G = U(ε)` with distinct entries of the
parity of `|ι| - 1`. Flensted-Jensen's function `c_λ` (`TauCeti.DiscreteSeries.flenstedJensen`) is
an eigenfunction of the Casimir operator `Ω = ∑ a b, R_{E_ab} R_{E_ba}` of the right derivatives,
with eigenvalue the Casimir value `κ_λ = ∑ a, (λ+ρ)_a (λ-ρ)_a`
(`TauCeti.DiscreteSeries.casimirValue`).

Near a point `g` with `a_g⁻¹ g` strictly accretive, where `a_g` is the block diagonal part of `g`,
`c_λ(x) = Ξ_l(a, a⁻¹ x)` with the fixed block diagonal `a = a_g`, so that `x` occurs only in the
factor `m_{-(λ+ρ)}(k* a⁻¹ x k)⁻¹` of the integrand. The operator `Ω` commutes with left and
right translations, and `m_{-(λ+ρ)}⁻¹` is a highest weight vector of weight `λ + ρ` for the order
opposite to `l`, hence an eigenfunction.

## Main results

* `TauCeti.DiscreteSeries.rightLineDerivCasimir_flenstedJensen`: for `l` injective with entries of
  the parity of `|ι| - 1`, `Ω c_λ(g) = κ_λ c_λ(g)` for `c_λ` as a function of a matrix, at every `g`
  with `a_g⁻¹ g` strictly accretive, in particular at the points of `G`.
* `TauCeti.DiscreteSeries.flenstedJensen_mem_smoothUnitaryFunctions`: `c_λ` is smooth on `G`, for
  every `l`.
* `TauCeti.DiscreteSeries.glRelationCasimir_rightDeriv_flenstedJensen`: for `l` injective with
  entries of the parity of `|ι| - 1`, `Ω c_λ = κ_λ c_λ` in the smooth functions on `G`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* B. Sun, *Matrix coefficients of cohomologically induced representations*, Compositio Math. 143
  (2007), Theorem 1.1.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the statement on `G` follows
  `New.casimir_dsCoeffSmooth` in
  `src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean`. There the eigenvalue is
  computed on `G` in a basis of the Lie algebra conjugated by `k`; here it is computed on matrices,
  from the invariance of `Ω` under translations.
-/

public section

open MeasureTheory Matrix TauCeti.Fock
open scoped ComplexConjugate ContDiff Matrix.Norms.Operator Topology

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

omit [DecidableEq ι] in
/-- Let `l` be injective with entries of the parity of `|ι| - 1`. The eigenvalue of the Casimir
operator on `m_{-(λ+ρ)}⁻¹` is the Casimir value
`κ_λ = ∑ a, (λ+ρ)_a (λ-ρ)_a`: the sum of `(λ+ρ)_a - (λ+ρ)_b` over the pairs with `l a < l b` is
`-∑ a, (2ρ)_a (λ+ρ)_a`. -/
private theorem sum_sq_add_sum_sum_sub_eq_casimirValue (hl : l.Injective)
    (hpar : ∀ a, Even (l a + Fintype.card ι - 1)) :
    ∑ a, (paramAddRho l a : ℂ) ^ 2 +
      ∑ a, ∑ b with paramAddRho l a < paramAddRho l b, ((paramAddRho l a : ℂ) - paramAddRho l b) =
        (casimirValue l : ℂ) := by
  have h := sum_sum_filter_sub_eq_sum_twoRhoOn_smul (-l) (fun _ _ ↦ True) (fun _ _ _ ↦ trivial)
    (paramAddRho l)
  simp only [true_and, Pi.neg_apply, neg_lt_neg_iff, twoRhoOn_neg, smul_eq_mul] at h
  rw [casimirValue_eq_sum_paramAddRho_mul hl hpar]
  simp only [paramAddRho_lt_iff]
  norm_cast
  rw [h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Let `l` be injective with entries of the parity of `|ι| - 1`. For every unitary `k`, the
function `q ↦ m_{-(λ+ρ)}(k* c q k)⁻¹` satisfies the Casimir equation with eigenvalue `κ_λ` at
every `g` with `c g` strictly accretive. -/
private theorem rightLineDerivCasimir_inv_principalMinorProd_conjTranspose_mul (hl : l.Injective)
    (hpar : ∀ a, Even (l a + Fintype.card ι - 1)) {c k g : Matrix ι ι ℂ}
    (hk : k ∈ Matrix.unitaryGroup ι ℂ) (hg : (c * g).IsStrictlyAccretive) :
    rightLineDerivCasimir ℂ
        (fun q ↦ ((kᴴ * (c * q) * k).principalMinorProd (-paramAddRho l))⁻¹) g =
      (casimirValue l : ℂ) * ((kᴴ * (c * g) * k).principalMinorProd (-paramAddRho l))⁻¹ := by
  have hkk : k * kᴴ = 1 := mem_unitaryGroup_iff.1 hk
  have hacc : (kᴴ * c * (g * k)).IsStrictlyAccretive := by
    simpa only [Matrix.mul_assoc] using
      hg.conjTranspose_mul_mul_of_isUnit (IsUnit.of_mul_eq_one _ hkk)
  have hF := (analyticAt_inv_principalMinorProd (f := id)
    (fun a c ↦ analyticAt_apply_apply a c _) hacc (-paramAddRho l)).contDiffAt (n := 2)
  have h1 := rightLineDerivCasimir_comp_mul_right hkk (p := g)
    (hF.comp (g * k) (f := fun q ↦ kᴴ * c * q) (by fun_prop))
  have h2 := rightLineDerivCasimir_comp_mul_left (kᴴ * c) hF
  have h3 := rightLineDerivCasimir_inv_principalMinorProd (paramAddRho_injective hl)
    hacc.det_ne_zero (hacc.principalMinorProd_ne_zero _)
  rw [sum_sq_add_sum_sum_sub_eq_casimirValue hl hpar] at h3
  simpa only [Matrix.mul_assoc, Function.comp_def, id] using h1.trans (h2.trans h3)

/-- Let `l` be injective with entries of the parity of `|ι| - 1`. For a fixed `a` with `a⁻¹ g`
strictly accretive, the function `x ↦ Ξ_l(a, a⁻¹ x)` satisfies the Casimir equation at `g`:
the Casimir operator acts under the integral sign, where each integrand is an eigenfunction. -/
private theorem rightLineDerivCasimir_flenstedJensenIntegral (hl : l.Injective)
    (hpar : ∀ a, Even (l a + Fintype.card ι - 1)) {a g : Matrix ι ι ℂ}
    (hg : (a⁻¹ * g).IsStrictlyAccretive) :
    rightLineDerivCasimir ℂ (fun x ↦ flenstedJensenIntegral ε l a (a⁻¹ * x)) g =
      casimirValue l * flenstedJensenIntegral ε l a (a⁻¹ * g) := by
  let ψ (k : maxCompact ε) : ℂ := (a * (k : GL ι ℂ)).principalMinorProd (lowestKType ε l) *
    conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l))
  let f (x : Matrix ι ι ℂ × (Matrix ι ι ℂ × Matrix ι ι ℂ)) : ℂ :=
    ((x.2.2 * (a⁻¹ * x.1) * x.2.1).principalMinorProd (-paramAddRho l))⁻¹
  let φ (k : maxCompact ε) : Matrix ι ι ℂ × Matrix ι ι ℂ :=
    (((k : GL ι ℂ) : Matrix ι ι ℂ), ((k : GL ι ℂ) : Matrix ι ι ℂ)ᴴ)
  have hΞ (x : Matrix ι ι ℂ) : flenstedJensenIntegral ε l a (a⁻¹ * x) =
      (kTypeNormSq ε (lowestKType ε l) : ℂ)⁻¹ •
        ∫ k : maxCompact ε, ψ k • f (x, φ k) ∂haarProb (maxCompact ε) := by
    rw [flenstedJensenIntegral_def, div_eq_inv_mul]
    simp only [ψ, f, φ, smul_eq_mul, div_eq_mul_inv, star_eq_conjTranspose]
  have hk (k : maxCompact ε) : ((k : GL ι ℂ) : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1
  have hφ : Continuous φ :=
    have h : Continuous fun k : maxCompact ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ) :=
      Units.continuous_val.comp continuous_subtypeVal
    h.prodMk h.matrix_conjTranspose
  have hψ : Continuous ψ :=
    ((continuous_principalMinorProd _).comp
      (continuous_const.mul continuous_subtypeVal : Continuous fun k : maxCompact ε ↦
        GeneralLinearGroup.mkOfDetNeZero a hg.det_ne_zero_of_inv_mul * (k : GL ι ℂ))).mul
      (Complex.continuous_conj.comp (continuous_principalMinorProd_maxCompact ε _))
  have hf : ∀ y ∈ (fun u ↦ (u, uᴴ)) '' (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)),
      AnalyticAt ℂ f (g, y) := by
    rintro _ ⟨u, hu, rfl⟩
    have hentry {F : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ → Matrix ι ι ℂ}
        (hF : AnalyticAt ℂ F (g, u, uᴴ)) (i j : ι) : AnalyticAt ℂ (fun x ↦ F x i j) (g, u, uᴴ) :=
      (analyticAt_apply_apply i j (F (g, u, uᴴ))).comp_of_eq hF rfl
    exact analyticAt_inv_principalMinorProd_mul_mul (hentry (analyticAt_snd.comp analyticAt_snd))
      (AnalyticAt.matrix_mul_apply (M := fun _ ↦ a⁻¹) (fun _ _ ↦ analyticAt_const)
        (hentry analyticAt_fst)) (hentry (analyticAt_fst.comp analyticAt_snd))
      (hg.conjTranspose_mul_mul_of_isUnit (IsUnit.of_mul_eq_one _ (mem_unitaryGroup_iff.1 hu))) _
  have hint := rightLineDerivCasimir_integral_smul (μ := haarProb (maxCompact ε))
    (Matrix.isCompact_unitary.image
      (continuous_id.prodMk (continuous_id.matrix_conjTranspose))) hφ
    (fun k ↦ ⟨_, hk k, rfl⟩) hf (hψ.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [hΞ]
  rw [rightLineDerivCasimir_const_smul, hint, mul_smul_comm, ← integral_const_mul]
  congr 2 with k
  simp only [f, φ]
  rw [rightLineDerivCasimir_inv_principalMinorProd_conjTranspose_mul hl hpar (hk k) hg,
    mul_smul_comm]

/-- **The Casimir eigenvalue on matrices.** Let `l = 2λ` be injective with entries of the parity of
`|ι| - 1`. At every `g` with `a_g⁻¹ g` strictly accretive, the Casimir operator
`Ω = ∑ a b, R_{E_ab} R_{E_ba}` of the right derivatives satisfies `Ω c_λ(g) = κ_λ · c_λ(g)`, for
`κ_λ = TauCeti.DiscreteSeries.casimirValue l`. -/
theorem rightLineDerivCasimir_flenstedJensen (hl : l.Injective)
    (hpar : ∀ a, Even (l a + Fintype.card ι - 1)) {g : Matrix ι ι ℂ}
    (hg : ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive) :
    rightLineDerivCasimir ℂ (flenstedJensen ε l) g = casimirValue l * flenstedJensen ε l g := by
  have hc : Continuous (compactPart ε : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
    simp only [funext (compactPart_eq_inv_two_smul ε)]
    fun_prop
  -- Near `g` the block diagonal factor of the splitting can be kept equal to that of `g`.
  have hev : flenstedJensen ε l =ᶠ[𝓝 g]
      fun x ↦ flenstedJensenIntegral ε l (compactPart ε g) ((compactPart ε g)⁻¹ * x) := by
    filter_upwards [((ContinuousAt.matrix_inv hc.continuousAt hg.det_ne_zero_of_inv_mul).mul
      continuousAt_id).eventually hg.eventually_nhds, hg.eventually_nhds_mul_left] with x hx hax
    exact flenstedJensen_eq_flenstedJensenIntegral hl (fun a b ↦ by
      simpa using (hpar a).sub (hpar b)) hx (compactPart_mem_blockDiagonalSubalgebra ε g) hax
  rw [hev.rightLineDerivCasimir_eq, hev.eq_of_nhds,
    rightLineDerivCasimir_flenstedJensenIntegral hl hpar hg]

/-- For every `l`, `c_λ` is a smooth function on `U(ε)`. -/
theorem flenstedJensen_mem_smoothUnitaryFunctions (ε : ι → ℤˣ) (l : ι → ℤ) :
    (fun g : unitaryGroup ε ↦ flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)) ∈
      smoothUnitaryFunctions (signMatrix ε) ℂ :=
  mem_smoothUnitaryFunctions_of_eventually isUnit_signMatrix fun g ↦
    (analyticAt_flenstedJensen_coe g).eventually_analyticAt.mono fun _ h ↦
      h.contDiffAt.restrict_scalars ℝ

/-- **The Casimir eigenvalue of Flensted-Jensen's function.** Let `l = 2λ` be injective with entries
of the parity of `|ι| - 1`. The Casimir operator `Ω = ∑ a b, R_{E_ab} R_{E_ba}`, acting on the
smooth functions on `U(ε)` by right derivatives, satisfies `Ω c_λ = κ_λ · c_λ`, for
`κ_λ = TauCeti.DiscreteSeries.casimirValue l`. -/
theorem glRelationCasimir_rightDeriv_flenstedJensen (hl : l.Injective)
    (hpar : ∀ a, Even (l a + Fintype.card ι - 1)) :
    glRelationCasimir (rightDeriv conjTranspose_signMatrix signMatrix_mul_signMatrix)
        (fun _ _ ↦ True) ⟨_, flenstedJensen_mem_smoothUnitaryFunctions ε l⟩ =
      (casimirValue l : ℂ) •
        (⟨_, flenstedJensen_mem_smoothUnitaryFunctions ε l⟩ :
          smoothUnitaryFunctions (signMatrix ε) ℂ) :=
  Subtype.ext <| funext fun g ↦
    (glRelationCasimir_rightDeriv_apply_eq_rightLineDerivCasimir _ _
      (fun x ↦ (analyticAt_flenstedJensen_coe x).contDiffAt) (fun _ ↦ rfl) g).trans
      (rightLineDerivCasimir_flenstedJensen hl hpar (isStrictlyAccretive_inv_compactPart_mul_coe g))

end TauCeti.DiscreteSeries
