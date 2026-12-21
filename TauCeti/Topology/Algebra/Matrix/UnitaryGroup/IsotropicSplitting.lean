/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of the Levi and unipotent elements of an isotropic splitting

Over a commutative ring `R` with continuous addition, separately continuous multiplication, and
continuous involution, the Levi element `m(a, g₀)` (`TauCeti.IsotropicSplitting.levi`) of an
isotropic splitting depends continuously on `(a, g₀)`. Over a topological commutative ring with
continuous involution `R`, the unipotent element `n(c, b)` (`TauCeti.IsotropicSplitting.unipotent`)
depends continuously on `(c, b)`; if `R` is Hausdorff, these elements for hermitian `b` form a
closed subset of the unitary group, homeomorphic to the space of pairs `(c, b)`.

## Main results

* `TauCeti.IsotropicSplitting.continuous_levi`: the Levi element `m(a, g₀)` depends continuously
  on `(a, g₀)`.
* `TauCeti.IsotropicSplitting.continuous_unipotent`: the unipotent element `n(c, b)` depends
  continuously on `(c, b)`.
* `TauCeti.IsotropicSplitting.isClosedEmbedding_unipotent`: `(c, b) ↦ n(c, b)`, for `b` hermitian,
  is a closed embedding.

## Attribution

`isClosedEmbedding_unipotent` is adapted from `New.Exchange.isClosedEmbedding_radicalPoint` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where the ring is the adele ring of a CM field and the
splitting is along one line.
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R] [ContinuousStar R]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)

/-- The Levi element `m(a, g₀)` of a splitting over a commutative ring with continuous addition,
separately continuous multiplication, and continuous involution depends continuously on
`(a, g₀)`. -/
@[fun_prop]
theorem continuous_levi [ContinuousAdd R] [SeparatelyContinuousMul R] :
    Continuous fun x : GL p R × unitaryGroupOf A₀ ↦ D.levi x := by
  have : ContinuousInv (unitaryGroupOf A₀) :=
    Topology.IsInducing.subtypeVal.continuousInv (Subgroup.coe_inv _)
  rw [D.levi.continuous_iff_continuous_val_subgroup]
  have h1 : Continuous fun x : GL p R × unitaryGroupOf A₀ ↦ (x.1 : Matrix p p R) :=
    Units.continuous_val.comp continuous_fst
  have h1inv : Continuous fun x : GL p R × unitaryGroupOf A₀ ↦
      ((x.1⁻¹ : GL p R) : Matrix p p R) :=
    Units.continuous_coe_inv.comp continuous_fst
  have h2 : Continuous fun x : GL p R × unitaryGroupOf A₀ ↦
      ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) :=
    unitaryGroupOf.continuous_val.comp continuous_snd
  refine ((((h1.matrix_const_mul D.k).matrix_mul_const D.kCoord).add
      ((h2.matrix_const_mul D.ι).matrix_mul_const D.ιCoord)).add
      ((h1inv.matrix_conjTranspose.matrix_const_mul D.l).matrix_mul_const D.lCoord)).congr
    fun x ↦ (by
      rw [D.val_levi, ← GeneralLinearGroup.coe_inv]
      simp only [Pi.add_apply] :
      ((D.levi x : GL n R) : Matrix n n R) = _).symm

variable [IsTopologicalRing R] [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

/-- The unipotent element `n(c, b)` of a splitting over a topological ring depends continuously on
`(c, b)`. -/
@[fun_prop]
theorem continuous_unipotent :
    Continuous fun x : Matrix n₀ p R × Matrix p p R ↦ D.unipotent hj x.1 x.2 := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · simp only [Function.comp_def, val_unipotent]
    fun_prop
  · simp only [← Subgroup.coe_inv, unipotent_inv, val_unipotent]
    fun_prop

/-- Over a Hausdorff topological ring, `(c, b) ↦ n(c, b)` embeds the pairs of an `n₀ × p` matrix and
a hermitian `p × p` matrix as a closed subset of the unitary group. -/
theorem isClosedEmbedding_unipotent [T2Space R] :
    Topology.IsClosedEmbedding fun x : Matrix n₀ p R × selfAdjoint (Matrix p p R) ↦
      D.unipotent hj x.1 x.2 := by
  -- `n l = l - ι c - k Z` determines `c` and `b = -j (Z' + ⅟2 cᴴ A₀ c)`, where `Z' = -Z` is the
  -- `k`-coordinate of `n l`. The inverse takes the hermitian part, so that it is defined on the
  -- whole group.
  have h2 : star (⅟2 : R) = ⅟2 := by rw [star_invOf]; simp
  let c (g : unitaryGroupOf A) : Matrix n₀ p R :=
    -(D.ιCoord * (((g : GL n R) : Matrix n n R) * D.l))
  let b (g : unitaryGroupOf A) : Matrix p p R :=
    -((j : R) • (D.kCoord * (((g : GL n R) : Matrix n n R) * D.l) + (⅟2 : R) • ((c g)ᴴ * A₀ * c g)))
  have hval : Continuous fun g : unitaryGroupOf A ↦ ((g : GL n R) : Matrix n n R) :=
    unitaryGroupOf.continuous_val
  have hc : Continuous c := by fun_prop
  have hb : Continuous b := by fun_prop
  let q (g : unitaryGroupOf A) : Matrix n₀ p R × selfAdjoint (Matrix p p R) :=
    (c g, ⟨(⅟2 : R) • (b g + (b g)ᴴ), by
      simp [selfAdjoint.mem_iff, star_eq_conjTranspose, h2, add_comm]⟩)
  have hq : Continuous q := hc.prodMk (Continuous.subtype_mk (by fun_prop) _)
  have hn : Continuous fun x : Matrix n₀ p R × selfAdjoint (Matrix p p R) ↦
      D.unipotent hj x.1 x.2 :=
    (D.continuous_unipotent hj).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  refine Function.LeftInverse.isClosedEmbedding (f := q) (fun x ↦ ?_) hq hn
  have hx : (x.2 : Matrix p p R)ᴴ = x.2 := x.2.property
  have h_c : c (D.unipotent hj x.1 x.2) = x.1 := by simp [c, Matrix.mul_sub]
  have h_two (X : Matrix p p R) : (⅟2 : R) • (X + X) = X := by
    rw [← two_smul R X, smul_smul, invOf_mul_self, one_smul]
  have h_b : b (D.unipotent hj x.1 x.2) = x.2 := by
    simp only [b, h_c, unipotent_mul_l, Matrix.mul_sub, kCoord_mul_l, kCoord_mul_ι_mul,
      kCoord_mul_k_mul, Matrix.mul_assoc, hx, smul_add, sub_zero, zero_sub, smul_neg, neg_neg,
      neg_add_rev, h_two]
    simp [smul_smul]
  exact Prod.ext h_c (Subtype.ext (by simp only [q, h_b, hx, h_two]))

end TauCeti.IsotropicSplitting
