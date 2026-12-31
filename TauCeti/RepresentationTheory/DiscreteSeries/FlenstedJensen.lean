/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Flensted-Jensen's function `c_λ`, the formal degree and the kernel `e_λ`

Let `ε : ι → ℤˣ` be signs, `G = U(ε)` the unitary group of the hermitian form of `diag(ε)`
(`U(p, q)`) and `K = U(p) × U(q)` its maximal compact subgroup (`TauCeti.Fock.maxCompact ε`), with
its Haar probability measure `dk`. For a doubled Harish-Chandra parameter `l = 2λ`, write
`Λ = λ + ρ - 2ρ_c` for its lowest `K`-type (`TauCeti.lowestKType`), `λ + ρ` for
`TauCeti.paramAddRho l` and `m_w` for the product of principal minors of weight `w`
(`Matrix.principalMinorProd`). Following Flensted-Jensen, the coefficient of the lowest `K`-type
of the discrete series of parameter `λ` is the explicit integral

`Ξ_l(a, z) = (∫_K m_Λ(a k) · conj m_Λ(k) / m_{-(λ+ρ)}(k* z k) dk) / ‖m_Λ‖²_K`,
`c_λ(g) = Ξ_l(a_g, a_g⁻¹ g)`,

where `‖m_w‖²_K = ∫_K |m_w(k)|² dk` (`TauCeti.Fock.kTypeNormSq`) and `a_g` is the block diagonal
part of `g` for the signs `ε` (`Matrix.compactPart`), which is invertible for `g ∈ G`
(`Matrix.det_compactPart_ne_zero`). This file defines `Ξ_l`
(`TauCeti.DiscreteSeries.flenstedJensenIntegral`) and `c_λ` as a function of a complex matrix
(`TauCeti.DiscreteSeries.flenstedJensen`). For `n` indices `Fin n` it defines the formal degree
`deg_λ = (∫_G |c_λ|² dμ^{cd})⁻¹` (`TauCeti.DiscreteSeries.formalDegree`) and the kernel
`e_λ = deg_λ · conj c_λ` (`TauCeti.DiscreteSeries.flenstedJensenKernel`), where
`μ^{cd} = μ^c / vol U(n)` is the compact-dual measure of `G`
(`Matrix.unitaryGroupOf.compactDualMeasure`), the Cayley measure `μ^c` of `G` divided by the volume
of `U(n)`; when the measurable structure of `G` is the Borel one, `μ^{cd}` is the Haar measure of
`G` normalised compatibly with the compact dual `U(n)`
(`TauCeti.DiscreteSeries.isHaarMeasure_compactDualMeasure_signMatrix`). The normalisation of `c_λ`
is `c_λ(1) = 1` (`TauCeti.DiscreteSeries.flenstedJensen_one`): `m_Λ` is continuous on `K` and `1` at
`1`, so `‖m_Λ‖²_K > 0` (`TauCeti.Fock.kTypeNormSq_pos`), and the integrand of `Ξ_l(1, 1)` is
`|m_Λ(k)|²`.

The definitions make sense for every `l`. When the entries of `l` are distinct and of one parity and
`a_g⁻¹ g` is strictly accretive (as it is for `g ∈ G`), `c_λ(g) = Ξ_l(a, a⁻¹ g)` for every block
diagonal `a` with `a⁻¹ g` strictly accretive
(`TauCeti.DiscreteSeries.flenstedJensen_eq_flenstedJensenIntegral`). A gap between entries of `l`
of different signs (`TauCeti.DiscreteSeries.HasGap`) controls their separation in `λ + ρ`, which
in turn controls the decay of `c_λ`. When `c_λ` is not square integrable the integral defining
`deg_λ` is `0`, and so is `deg_λ`, the value `1 / ∞` of the formal degree of a function that is not
square integrable.

## Main definitions

* `TauCeti.DiscreteSeries.flenstedJensenIntegral ε l a z`: `Ξ_l(a, z)`.
* `TauCeti.DiscreteSeries.flenstedJensen ε l g`: Flensted-Jensen's function `c_λ(g)`.
* `TauCeti.DiscreteSeries.formalDegree ε l`: `deg_λ` for the compact-dual measure on `G`.
* `TauCeti.DiscreteSeries.flenstedJensenKernel ε l g`: `e_λ(g) = deg_λ · conj c_λ(g)`.

## Main results

* `TauCeti.DiscreteSeries.norm_flenstedJensenIntegral_le_inv`: for a factor in the maximal compact
  subgroup and a positive uniform lower bound on the norms of the principal-minor denominators,
  the norm of the normalized integral is at most the reciprocal of that bound.
* `TauCeti.DiscreteSeries.flenstedJensen_one`: `c_λ(1) = 1`.
* `TauCeti.DiscreteSeries.isHaarMeasure_compactDualMeasure_signMatrix`: for the Borel measurable
  structure on `G`, the compact-dual measure `μ^{cd}` is a Haar measure.
* `TauCeti.DiscreteSeries.formalDegree_nonneg`: `deg_λ ≥ 0`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* B. Sun, *Matrix coefficients of cohomologically induced representations*, Compositio Math. 143
  (2007).
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the definitions follow `New.HCParam.flenstedJensen`,
  `New.HCParam.dsCoeff`, `New.HCParam.formalDegree` and `New.HCParam.dsKernel` in
  `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`, and `c_λ(1) = 1` follows `New.dsCoeff_one` in
  `src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean`.
* The integral bound generalizes the integral estimate in `New.norm_dsCoeff_sq_mul_det_pow_le_one`
  in `src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis> at `bc0e48a9c6` (Apache 2.0).
-/

public section

open MeasureTheory Matrix TauCeti.Fock
open scoped ComplexConjugate

namespace TauCeti.DiscreteSeries

section FlenstedJensen

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-- **Flensted-Jensen's integral** `Ξ_l(a, z)` of the doubled parameter `l = 2λ`:
`(∫_K m_Λ(a k) · conj m_Λ(k) / m_{-(λ+ρ)}(k* z k) dk) / ‖m_Λ‖²_K`, where `Λ` is the lowest `K`-type
of `l` for the signs `ε`, `ρ` is taken for the order of `l`, and `dk` is the Haar probability
measure of `K`. -/
noncomputable def flenstedJensenIntegral (l : ι → ℤ) (a z : Matrix ι ι ℂ) : ℂ :=
  (∫ k : maxCompact ε,
      (a * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
        conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
        (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * z * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
          (-paramAddRho l) ∂haarProb (maxCompact ε)) /
    kTypeNormSq ε (lowestKType ε l)

theorem flenstedJensenIntegral_def (l : ι → ℤ) (a z : Matrix ι ι ℂ) :
    flenstedJensenIntegral ε l a z =
      (∫ k : maxCompact ε,
          (a * ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (lowestKType ε l) *
            conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
            (star ((k : GL ι ℂ) : Matrix ι ι ℂ) * z *
              ((k : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)
          ∂haarProb (maxCompact ε)) /
        kTypeNormSq ε (lowestKType ε l) :=
  (rfl)

variable {ε} in
/-- For a maximal compact factor `p`, a positive uniform lower bound `b` on the norms of the
principal-minor denominators bounds the norm of the normalized integral by `b⁻¹`. -/
theorem norm_flenstedJensenIntegral_le_inv {l : ι → ℤ}
    (p : maxCompact ε) (z : Matrix ι ι ℂ)
    {b : ℝ} (hb : 0 < b) (hden : ∀ u : maxCompact ε,
      b ≤ ‖(star ((u : GL ι ℂ) : Matrix ι ι ℂ) * z * (u : GL ι ℂ)).principalMinorProd
        (-paramAddRho l)‖) :
    ‖flenstedJensenIntegral ε l p.val.val z‖ ≤ b⁻¹ := by
  let w (u : maxCompact ε) := ‖u.val.val.principalMinorProd (lowestKType ε l)‖ ^ 2
  have hw : Integrable w (haarProb (maxCompact ε)) :=
    integrable_norm_principalMinorProd_sq_maxCompact ε (lowestKType ε l)
  have hpw := hw.comp_mul_left p
  have hK := kTypeNormSq_pos ε (lowestKType ε l)
  rw [flenstedJensenIntegral_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hK.le,
    div_le_iff₀ hK]
  refine (norm_integral_le_of_norm_le (((hpw.add hw).div_const 2).div_const b)
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq ?_
  · rw [norm_div, norm_mul, Complex.norm_conj]
    have hnum := mul_nonneg (norm_nonneg ((p.val.val * u.val.val).principalMinorProd
      (lowestKType ε l))) (norm_nonneg (u.val.val.principalMinorProd (lowestKType ε l)))
    refine (div_le_div_of_nonneg_left hnum hb (hden u)).trans
      ((div_le_div_iff_of_pos_right hb).2 ?_)
    simp only [Pi.add_apply, w, Subgroup.coe_mul, Units.val_mul]
    linarith only [two_mul_le_add_sq
      ‖(p.val.val * u.val.val).principalMinorProd (lowestKType ε l)‖
      ‖u.val.val.principalMinorProd (lowestKType ε l)‖]
  · have hw_int : (∫ u, w u ∂haarProb (maxCompact ε)) = kTypeNormSq ε (lowestKType ε l) := by
      simp only [w, kTypeNormSq_def]
    simp only [Pi.add_apply, integral_div]
    rw [integral_add hpw hw, integral_mul_left_eq_self, hw_int]
    ring

/-- **Flensted-Jensen's function** `c_λ(g) = Ξ_l(a_g, a_g⁻¹ g)` of the doubled parameter
`l = 2λ`, where `a_g = Matrix.compactPart ε g` is the block diagonal part of `g` for the signs `ε`,
invertible on the unitary group `U(ε)` (`Matrix.det_compactPart_ne_zero`).
Flensted-Jensen's integral formula identifies it, for a parameter with a gap, with the coefficient
of the lowest `K`-type of the discrete series of parameter `λ`. -/
noncomputable def flenstedJensen (l : ι → ℤ) (g : Matrix ι ι ℂ) : ℂ :=
  flenstedJensenIntegral ε l (compactPart ε g) ((compactPart ε g)⁻¹ * g)

theorem flenstedJensen_def (l : ι → ℤ) (g : Matrix ι ι ℂ) :
    flenstedJensen ε l g =
      flenstedJensenIntegral ε l (compactPart ε g) ((compactPart ε g)⁻¹ * g) :=
  (rfl)

/-- **Normalisation of Flensted-Jensen's function**: `c_λ(1) = 1`. -/
@[simp]
theorem flenstedJensen_one (l : ι → ℤ) : flenstedJensen ε l 1 = 1 := by
  have hk (k : maxCompact ε) : star ((k : GL ι ℂ) : Matrix ι ι ℂ) * 1 * ((k : GL ι ℂ) :
      Matrix ι ι ℂ) = 1 := by
    rw [Matrix.mul_one, ← mem_unitaryGroup_iff']
    exact mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 ((mem_maxCompact_iff ε).1 k.property).2
  rw [flenstedJensen_def, compactPart_one, inv_one, Matrix.mul_one, flenstedJensenIntegral_def]
  simp only [Matrix.one_mul, hk, principalMinorProd_one, div_one, Complex.mul_conj',
    ← Complex.ofReal_pow]
  rw [integral_complex_ofReal, ← kTypeNormSq_def]
  exact div_self (by exact_mod_cast (kTypeNormSq_pos ε _).ne')

end FlenstedJensen

/-! ### The formal degree and the kernel -/

section FormalDegree

variable {n : ℕ} (ε : Fin n → ℤˣ) [MeasurableSpace (unitaryGroup ε)]

/-- For the Borel measurable structure on `U(ε)`, the compact-dual measure of `U(ε)` is a Haar
measure: the sign matrix `diag(ε)` is hermitian and invertible. -/
instance isHaarMeasure_compactDualMeasure_signMatrix [BorelSpace (unitaryGroup ε)] :
    (unitaryGroupOf.compactDualMeasure (signMatrix ε)).IsHaarMeasure :=
  unitaryGroupOf.isHaarMeasure_compactDualMeasure conjTranspose_signMatrix isUnit_signMatrix

/-- **The formal degree** `deg_λ = (∫_G |c_λ|² dμ^{cd})⁻¹` of Flensted-Jensen's function, for the
compact-dual measure `μ^{cd} = μ^c / vol U(n)` on `G = U(ε)`
(`Matrix.unitaryGroupOf.compactDualMeasure`). When the measurable structure of `G` is the Borel
one, `μ^{cd}` is the Haar measure of `G` normalised compatibly with the compact dual `U(n)`
(`TauCeti.DiscreteSeries.isHaarMeasure_compactDualMeasure_signMatrix`).
The formal degree is `0` when `c_λ` is not square integrable. -/
noncomputable def formalDegree (l : Fin n → ℤ) : ℝ :=
  (∫ g : unitaryGroup ε, ‖flenstedJensen ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ^ 2
    ∂unitaryGroupOf.compactDualMeasure (signMatrix ε))⁻¹

theorem formalDegree_def (l : Fin n → ℤ) :
    formalDegree ε l =
      (∫ g : unitaryGroup ε,
        ‖flenstedJensen ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ^ 2
          ∂unitaryGroupOf.compactDualMeasure (signMatrix ε))⁻¹ :=
  (rfl)

/-- The formal degree is nonnegative: it is the inverse of the integral of the nonnegative
function `‖c_λ‖²`, and it is `0` when `c_λ` is not square integrable. -/
theorem formalDegree_nonneg (l : Fin n → ℤ) : 0 ≤ formalDegree ε l :=
  inv_nonneg.2 (integral_nonneg fun _ ↦ by positivity)

/-- **The Flensted-Jensen kernel** `e_λ = deg_λ · conj c_λ` of the doubled parameter `l = 2λ`,
with the formal degree taken for the compact-dual measure on `U(ε)`: the kernel attached to the
discrete series of parameter `λ` through its lowest `K`-type coefficient `c_λ`. -/
noncomputable def flenstedJensenKernel (l : Fin n → ℤ) (g : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  formalDegree ε l * conj (flenstedJensen ε l g)

theorem flenstedJensenKernel_apply (l : Fin n → ℤ) (g : Matrix (Fin n) (Fin n) ℂ) :
    flenstedJensenKernel ε l g = formalDegree ε l * conj (flenstedJensen ε l g) :=
  (rfl)

end FormalDegree

end TauCeti.DiscreteSeries
