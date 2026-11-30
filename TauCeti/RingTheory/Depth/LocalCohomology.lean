/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Depth.Basic
import TauCeti.Algebra.Homology.Ext.LeftDerived
import TauCeti.Algebra.Homology.LocalCohomology.Basic
import TauCeti.Algebra.Homology.LocalCohomology.DegreeZero
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Depth.Basic

/-!
# Local cohomology and depth

Let `R` be a Noetherian ring, `I` an ideal of `R` and `M` a finite `R`-module. The local cohomology
module `H^i_I(M) = (localCohomology I i).obj M` vanishes for every `i` smaller than the depth
`I.depth M` of `M` with respect to `I` (Stacks, Lemma 47.11.1 (0AVZ), first part). For instance,
over a Noetherian local ring `(A, 𝔪)` of depth at least `3`, the modules `H¹_𝔪(A)` and `H²_𝔪(A)`
vanish; this is the hypothesis through which depth enters the full faithfulness of restricting
finite étale covers of a punctured spectrum to a hypersurface section (Stacks, Lemmas 58.19.6
(0BM6) and 58.19.7 (0BLJ)).

Mathlib defines `H^i_I(M)` as the colimit of the groups `Extⁱ(R ⧸ Iⁿ, M)`, computed by the left
derived functor `Ext R (ModuleCat R) i`, while `I.depth M` is defined by the vanishing of the
derived-category groups `Ext (R ⧸ I) M i`. The two constructions of `Ext` vanish together
(`CategoryTheory.Abelian.Ext.subsingleton_iff_isZero_Ext`), so it suffices to show that each
`Ext (R ⧸ Iⁿ) M i` vanishes for `i < I.depth M`. This follows from the Rees theorem
`ModuleCat.exists_isRegular_tfae`: below the `I`-depth of `M`, `Ext N M i` vanishes for every finite
module `N` supported in `V(I)`. Equivalently, `I.depth M ≤ N.depth M` for such `N`
(`ModuleCat.depth_le_depth_of_support_subset` in `TauCeti.RingTheory.Depth.Basic`), which also
holds when `I M = M`, as then `N` and `M` have comaximal annihilators.

In degree zero the converse holds over any commutative ring. A nonzero element killed by a
power of `I` yields a nonzero element killed by `I` itself, and the latter identifies with a
nonzero linear map from `R ⧸ I`. Thus `H^0_I(M) ≠ 0` exactly when `I.depth M = 0`.

## Main results

* `localCohomology.isZero_obj_of_lt_depth`: `H^i_I(M) = 0` for `i < I.depth M`.
* `localCohomology.not_isZero_obj_zero_iff_depth_eq_zero`: `H^0_I(M) ≠ 0` exactly at depth zero.

## References

* [Stacks Project, Lemma 47.11.1](https://stacks.math.columbia.edu/tag/0AVZ)
* H. Matsumura, *Commutative Algebra*, Theorem 28 (the Rees theorem, Mathlib's
  `ModuleCat.exists_isRegular_tfae`).
-/

public section

universe v u

open CategoryTheory Limits Abelian

namespace localCohomology

variable {R : Type u} [CommRing R]

/-- **Local cohomology vanishes below the depth.** For a finite module `M` over a Noetherian ring
and an ideal `I`, the local cohomology module `H^i_I(M)` vanishes for every `i < I.depth M`. -/
@[stacks 0AVZ "The vanishing part. Stacks states it for `I M ≠ M`; when `I M = M` the depth is
`⊤` and every local cohomology module vanishes."]
theorem isZero_obj_of_lt_depth [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{u} R)
    [Module.Finite R M] {i : ℕ} (hi : (i : ℕ∞) < I.depth M) :
    IsZero ((localCohomology I i).obj M) := by
  have hExt (n : ℕ) :
      IsZero (((Ext R (ModuleCat.{u} R) i).obj (Opposite.op (.of R (R ⧸ I ^ n)))).obj M) := by
    refine (Abelian.Ext.subsingleton_iff_isZero_Ext R _ M i).1
      (ModuleCat.subsingleton_ext_of_lt_depth ?_)
    refine hi.trans_le (ModuleCat.depth_le_depth_of_support_subset I _ M fun p hp ↦ ?_)
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient] at hp
    exact Ideal.IsPrime.le_of_pow_le hp
  -- `H^i_I(M)` is the colimit over `n` of the groups `Extⁱ(R ⧸ Iⁿ, M)`, all of which vanish.
  exact isZero_obj_of_forall_isZero_ext I M hExt

/-- Degree-zero local cohomology is nonzero exactly at depth zero. The equivalence holds for
arbitrary modules and ideals over a commutative ring. -/
theorem not_isZero_obj_zero_iff_depth_eq_zero (I : Ideal R) (M : ModuleCat.{u} R) :
    ¬ IsZero ((localCohomology I 0).obj M) ↔ I.depth M = 0 := by
  rw [isZero_obj_zero_iff, Ideal.primaryComponent_eq_bot_iff_torsionBySet_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot, not_subsingleton_iff_nontrivial,
    Ideal.depth, ModuleCat.depth_eq_zero_iff_nontrivial_linearMap]
  exact ((Shrink.linearEquiv R (R ⧸ I)).arrowCongr (LinearEquiv.refl R M) ≪≫ₗ
    I.quotientLinearMapEquivTorsionBySet M).symm.nontrivial_congr

/-- Degree-zero local cohomology vanishes exactly when the depth is positive. -/
theorem isZero_obj_zero_iff_depth_pos (I : Ideal R) (M : ModuleCat.{u} R) :
    IsZero ((localCohomology I 0).obj M) ↔ 0 < I.depth M := by
  rw [pos_iff_ne_zero]
  exact not_not.symm.trans (not_isZero_obj_zero_iff_depth_eq_zero I M).not

end localCohomology
