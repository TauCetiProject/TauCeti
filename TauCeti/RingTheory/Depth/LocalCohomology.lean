/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Depth.Basic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Filtered.Final
import TauCeti.Algebra.Homology.LocalCohomology.Basic
import TauCeti.Algebra.Homology.LocalCohomology.DegreeZero
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Depth.QuotientExt

/-!
# Local cohomology and depth

Let `R` be a Noetherian ring, `I` an ideal of `R` and `M` a finite `R`-module. The local cohomology
module `H^i_I(M) = (localCohomology I i).obj M` vanishes for every `i` smaller than the depth
`I.depth M` of `M` with respect to `I` (Stacks, Lemma 47.11.1 (0AVZ), first part). For instance,
over a Noetherian local ring `(A, 𝔪)` of depth at least `3`, the modules `H¹_𝔪(A)` and `H²_𝔪(A)`
vanish; this is the hypothesis through which depth enters the full faithfulness of restricting
finite étale covers of a punctured spectrum to a hypersurface section (Stacks, Lemmas 58.19.6
(0BM6) and 58.19.7 (0BLJ)).

Mathlib defines `H^i_I(M)` as the colimit of the `R`-modules `Extⁱ(R ⧸ Iⁿ, M)`, while `I.depth M`
is defined by the vanishing of the groups `Ext (R ⧸ I) M i`; both are Mathlib's derived-category
`Ext`. So it suffices to show that each `Ext (R ⧸ Iⁿ) M i` vanishes for `i < I.depth M`
(`localCohomology.isZero_obj_of_forall_subsingleton_ext`). This follows from the Rees theorem
`ModuleCat.exists_isRegular_tfae`: below the `I`-depth of `M`, `Ext N M i` vanishes for every finite
module `N` supported in `V(I)`. Equivalently, `I.depth M ≤ N.depth M` for such `N`
(`ModuleCat.depth_le_depth_of_support_subset` in `TauCeti.RingTheory.Depth.Basic`), which also
holds when `I M = M`, as then `N` and `M` have comaximal annihilators.

Conversely, `H^d_I(M) ≠ 0` when `I.depth M = d` is finite (Stacks, Lemma 47.11.1 (0AVZ), second
part). By definition of the depth, `Ext^d(R ⧸ I, M) ≠ 0`. Up to degree `I.depth M`, the
transition maps `Ext^d(R ⧸ Iⁿ, M) → Ext^d(R ⧸ Iⁿ⁺ᵏ, M)` of the colimit defining `H^d_I(M)` are
injective (`Ideal.injective_ext_precomp_idealPowers_of_le_depth`), and the colimit is filtered in
`R`-modules, which satisfy Grothendieck's axiom AB5; so `Ext^d(R ⧸ I, M)` injects into
`H^d_I(M)`. Together with the vanishing, this computes the depth as the first degree in which
local cohomology is nonzero, and `I.depth M = ⊤` exactly when every `H^i_I(M)` vanishes.

In degree zero the converse holds over any commutative ring. A nonzero element killed by a
power of `I` yields a nonzero element killed by `I` itself, and the latter identifies with a
nonzero linear map from `R ⧸ I`. Thus `H^0_I(M) ≠ 0` exactly when `I.depth M = 0`.

## Main results

* `localCohomology.isZero_obj_of_lt_depth`: `H^i_I(M) = 0` for `i < I.depth M`.
* `localCohomology.not_isZero_obj_of_depth_eq`: `H^d_I(M) ≠ 0` for `I.depth M = d`.
* `localCohomology.depth_eq_iff`: `I.depth M = d` exactly when `H^d_I(M) ≠ 0` and `H^i_I(M) = 0`
  for `i < d`.
* `localCohomology.depth_eq_top_iff`: `I.depth M = ⊤` exactly when every `H^i_I(M)` vanishes.
* `localCohomology.not_isZero_obj_zero_iff_depth_eq_zero`: `H^0_I(M) ≠ 0` exactly at depth zero.

## References

* [Stacks Project, Lemma 47.11.1](https://stacks.math.columbia.edu/tag/0AVZ)
* H. Matsumura, *Commutative Algebra*, Theorem 28 (the Rees theorem, Mathlib's
  `ModuleCat.exists_isRegular_tfae`).
-/

public section

universe v u

open CategoryTheory Limits Abelian Opposite

namespace localCohomology

variable {R : Type u} [CommRing R]

/-- **Local cohomology vanishes below the depth.** For a finite module `M` over a Noetherian ring
and an ideal `I`, the local cohomology module `H^i_I(M)` vanishes for every `i < I.depth M`. -/
@[stacks 0AVZ "The vanishing part. Stacks states it for `I M ≠ M`; when `I M = M` the depth is
`⊤` and every local cohomology module vanishes."]
theorem isZero_obj_of_lt_depth [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{u} R)
    [Module.Finite R M] {i : ℕ} (hi : (i : ℕ∞) < I.depth M) :
    IsZero ((localCohomology I i).obj M) := by
  have hExt (n : ℕ) : Subsingleton (Ext.{u} (ModuleCat.of R (R ⧸ I ^ n)) M i) := by
    refine ModuleCat.subsingleton_ext_of_lt_depth ?_
    refine hi.trans_le (ModuleCat.depth_le_depth_of_support_subset I _ M fun p hp ↦ ?_)
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient] at hp
    exact Ideal.IsPrime.le_of_pow_le hp
  -- `H^i_I(M)` is the colimit over `n` of the groups `Extⁱ(R ⧸ Iⁿ, M)`, all of which vanish.
  exact isZero_obj_of_forall_subsingleton_ext I M hExt

/-- **Local cohomology is nonzero in the degree of the depth.** For a finite module `M` over a
Noetherian ring and an ideal `I` with `I.depth M = d` finite, the local cohomology module
`H^d_I(M)` is nonzero: the nonzero group `Ext^d(R ⧸ I, M)` injects into it. -/
@[stacks 0AVZ "The nonvanishing part. Stacks states it for `I M ≠ M`, which is equivalent to the
finiteness of `I.depth M`."]
theorem not_isZero_obj_of_depth_eq [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{u} R)
    [Module.Finite R M] {d : ℕ} (hd : I.depth M = d) :
    ¬ IsZero ((localCohomology I d).obj M) := by
  -- `H^d_I(M)` is the colimit of the diagram `n ↦ Ext^d(R ⧸ Iⁿ, M)`.
  let X := diagram (idealPowersDiagram I) d ⋙ (evaluation _ _).obj M
  -- Its term `Ext^d(R ⧸ I¹, M)` at `n = 1` is nonzero, since `I.depth M = d`.
  have hne : ¬ IsZero (X.obj (op (op 1))) := by
    let e : ModuleCat.of R (Shrink.{u} (R ⧸ I)) ≅ ModuleCat.of R (R ⧸ I ^ 1) :=
      ((Shrink.linearEquiv R (R ⧸ I)).trans
        (Submodule.quotEquivOfEq _ _ (pow_one I).symm)).toModuleIso
    rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
    exact (((extFunctor.{u} d).mapIso e.op).app M).addCommGroupIsoToAddEquiv.nontrivial_congr.mpr
      ((ModuleCat.depth_eq_iff _ M d).1 hd).1
  -- Its transition maps are injective up to the depth, and filtered colimits of `R`-modules are
  -- exact, so this term injects into the colimit.
  have (j j' : ℕᵒᵖᵒᵖ) (φ : j ⟶ j') : Mono (X.map φ) :=
    (ModuleCat.mono_iff_injective _).2
      (I.injective_ext_precomp_idealPowers_of_le_depth M hd.ge φ.unop)
  -- The index category `ℕᵒᵖᵒᵖ` is small in universe `0`, below the universe of `ModuleCat.{u} R`.
  have : AB5OfSize.{0, 0} (ModuleCat.{u} R) := AB5OfSize_shrink.{0, 0, u, u} _
  have : Mono (colimit.ι X (op (op 1))) :=
    (colimit.isColimit X).mono_ι_app_of_isFiltered (op (op 1))
  exact fun h ↦ hne (IsZero.of_mono (colimit.ι X (op (op 1)))
    (h.of_iso (colimitObjIsoColimitCompEvaluation (diagram (idealPowersDiagram I) d) M).symm))

/-- **Depth is the first degree of nonvanishing local cohomology.** For a finite module `M` over a
Noetherian ring and an ideal `I`, `I.depth M = d` exactly when `H^d_I(M) ≠ 0` and `H^i_I(M) = 0`
for every `i < d`. -/
@[stacks 0AVZ]
theorem depth_eq_iff [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{u} R) [Module.Finite R M]
    (d : ℕ) : I.depth M = d ↔
      ¬ IsZero ((localCohomology I d).obj M) ∧ ∀ i < d, IsZero ((localCohomology I i).obj M) := by
  refine ⟨fun hd ↦ ⟨not_isZero_obj_of_depth_eq I M hd, fun i hi ↦
    isZero_obj_of_lt_depth I M (hd ▸ Nat.cast_lt.2 hi)⟩, fun ⟨hne, hlt⟩ ↦ ?_⟩
  refine le_antisymm (not_lt.1 fun h ↦ hne (isZero_obj_of_lt_depth I M h)) ?_
  -- Below `d` local cohomology vanishes, so the depth is not a finite number smaller than `d`.
  refine not_lt.1 fun h ↦ ?_
  lift I.depth M to ℕ using h.ne_top with e he
  exact not_isZero_obj_of_depth_eq I M he.symm (hlt e (Nat.cast_lt.1 h))

/-- **Infinite depth is the vanishing of local cohomology.** For a finite module `M` over a
Noetherian ring and an ideal `I`, `I.depth M = ⊤` exactly when `H^i_I(M) = 0` for every `i`. -/
theorem depth_eq_top_iff [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{u} R)
    [Module.Finite R M] :
    I.depth M = ⊤ ↔ ∀ i, IsZero ((localCohomology I i).obj M) := by
  refine ⟨fun h i ↦ isZero_obj_of_lt_depth I M (h ▸ ENat.natCast_lt_top i), fun h ↦ ?_⟩
  by_contra hne
  lift I.depth M to ℕ using hne with d hd
  exact not_isZero_obj_of_depth_eq I M hd.symm (h d)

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
