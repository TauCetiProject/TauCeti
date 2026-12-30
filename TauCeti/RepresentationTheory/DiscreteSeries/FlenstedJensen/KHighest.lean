/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Casimir
import TauCeti.Analysis.Calculus.RightLineDeriv.PrincipalMinorProd
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CompactPart

/-!
# The highest weight of Flensted-Jensen's function

Let the doubled Harish-Chandra parameter `l = 2λ` be injective with entries of one parity,
and let `Λ = lowestKType ε l`. For `ε a = ε b` and `l b ≤ l a`, the matrix `1 + t • E_ab` is
block diagonal for `ε` and block triangular for `-l`. Near `t = 0`, strict accretivity of the
normalized matrix persists, so `flenstedJensen_mul_right_of_blockTriangular` gives the right
multiplication law for `c_λ` with character `diagChar Λ`. Its derivative at zero gives weight
`Λ a` along `E_aa` and zero along the raising units with `l b < l a`. These are the highest-weight
equations for the smooth restriction to `U(ε)`.

## Main results

* `TauCeti.DiscreteSeries.rightLineDeriv_single_flenstedJensen` computes the derivative along a
  compact matrix unit at a matrix whose block-diagonal normalization is strictly accretive.
* `TauCeti.DiscreteSeries.isKHighest_flenstedJensen` shows that the smooth restriction to `U(ε)`
  is `K`-highest of weight `Λ` for right derivatives.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* B. Sun, *Matrix coefficients of cohomologically induced representations*, Compositio Math. 143
  (2007), Theorem 1.1.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC). The highest-weight statement corresponds to
  `New.isKHighest_dsGenerator` in `src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean`.
-/

public section

open Matrix TauCeti.Fock
open scoped Matrix.Norms.Operator Topology

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-- For an injective doubled parameter of one parity and a matrix whose block-diagonal
normalization is strictly accretive, the right derivative along `E_ab` with `ε a = ε b` and
`l b ≤ l a` acts on `c_λ` by the lowest `K`-type entry at `a = b`, and vanishes at `a ≠ b`. -/
theorem rightLineDeriv_single_flenstedJensen (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j))
    {g : Matrix ι ι ℂ} (hg : ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive)
    {a b : ι} (hε : ε a = ε b) (hab : l b ≤ l a) :
    rightLineDeriv ℂ (single a b 1) (flenstedJensen ε l) g =
      (if a = b then (lowestKType ε l a : ℂ) else 0) • flenstedJensen ε l g := by
  refine rightLineDeriv_single_eq_of_eventually (analyticAt_flenstedJensen hg).differentiableAt
    (lowestKType ε l) ?_
  have hc : ContinuousAt (fun t : ℂ ↦ g * (1 + t • single a b 1)) 0 := by fun_prop
  have ht : Filter.Tendsto (fun t : ℂ ↦ g * (1 + t • single a b 1)) (𝓝 0) (𝓝 g) := by
    simpa only [zero_smul, add_zero, Matrix.mul_one] using hc.tendsto
  filter_upwards [ht.eventually hg.eventually_nhds_inv_compactPart_mul] with t ht
  rw [smul_eq_mul]
  exact flenstedJensen_mul_right_of_blockTriangular hl hpar
    (add_mem (one_mem _) (Subalgebra.smul_mem _ (single_mem_blockDiagonalSubalgebra hε 1) t))
    (blockTriangular_one.add ((blockTriangular_single (b := -l) (neg_le_neg hab) 1).smul t))
    hg ht

/-- For an injective doubled parameter of one parity, the smooth restriction of `c_λ` to `U(ε)`
is `K`-highest of weight `lowestKType ε l` under the action by right derivatives. -/
theorem isKHighest_flenstedJensen (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j)) :
    IsKHighest
      (rightDeriv (V := ℂ) (conjTranspose_signMatrix (ε := ε)) signMatrix_mul_signMatrix)
      (fun a ↦ decide (ε a = 1)) l (fun a ↦ (lowestKType ε l a : ℂ))
      (⟨_, flenstedJensen_mem_smoothUnitaryFunctions ε l⟩ :
        smoothUnitaryFunctions (signMatrix ε) ℂ) := by
  rw [isKHighest_iff]
  -- The smooth restriction is the subtype pair with the matrix function on `U(ε)` as its value.
  have h (g : unitaryGroup ε) {a b : ι} (hε : ε a = ε b) (hab : l b ≤ l a) :=
    (rightDeriv_apply_eq_rightLineDeriv conjTranspose_signMatrix signMatrix_mul_signMatrix
      (f := ⟨_, flenstedJensen_mem_smoothUnitaryFunctions ε l⟩) (g := g)
      (analyticAt_flenstedJensen_coe g).differentiableAt (fun _ ↦ rfl) (single a b 1)).trans
      (rightLineDeriv_single_flenstedJensen hl hpar
        (isStrictlyAccretive_inv_compactPart_mul_coe g) hε hab)
  refine ⟨fun a ↦ Subtype.ext (funext fun g ↦ ?_), fun a b hε hab ↦
    Subtype.ext (funext fun g ↦ ?_)⟩
  · have ha := h g (a := a) (b := a) rfl le_rfl
    rw [ite_eq_left rfl] at ha
    simpa only [Submodule.coe_smul, Pi.smul_apply] using ha
  · have hs := (decide_eq_decide.trans Int.units_eq_one_iff_eq_one_iff_eq).1 hε
    have hne : a ≠ b := fun heq ↦ hab.ne (congrArg l heq).symm
    have hb := h g hs hab.le
    rw [ite_eq_right hne, zero_smul] at hb
    simpa only [Submodule.coe_zero, Pi.zero_apply] using hb

end TauCeti.DiscreteSeries
