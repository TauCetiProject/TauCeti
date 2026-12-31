/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.Sheaves.Cech.ExtensionByZero
public import TauCeti.Topology.Sheaves.Cech.Supports.Pullback
public import TauCeti.Topology.Sheaves.KSheaf.OpenCoverCech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
import TauCeti.Topology.Sheaves.KSheaf.Equivalence

/-!
# Čech cohomology of K-sheaves on a one-point compactification

Let `Y` be a locally compact Hausdorff space with one-point compactification `Y⁺ = Y ∪ {∞}`
(`OnePoint Y`), and let `G` be a K-sheaf of modules on `Y⁺` which vanishes at the point `∞`. The
compact-cover Čech cohomology of `G` on the compact space `Y⁺` is the Čech cohomology with compact
supports on `Y` of the sheaf of the restriction of `G` to `Y`:

`H^q_Čech(Y⁺; G) ≅ H^q_c(Y; G|_Y)`

(`TopCat.KPresheaf.IsKSheaf.compactCoverCechCohomologyIsoCompactSupport`). It combines two lemmas of
Pardon: compact-cover and open-cover Čech cohomology agree on a compact Hausdorff space
(Lemma A.4.11), and Čech cohomology with compact supports of an open subset is that of the
extension by zero (Lemma A.4.7), which applies because the stalk at `∞` vanishes.

This is how the purity formula for homotopy K-sheaves (Pardon, Proposition A.5.4), which is stated
on compact spaces, is used on noncompact ones: local homology along a closed subset `Z` of a
manifold is the cohomology of a pure homotopy K-sheaf on `Z⁺`, so it is a Čech cohomology group of
`Z` with compact supports (Pardon, Lemma A.6.4).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A: Lemmas A.4.7 and
  A.4.11.
-/

public section

noncomputable section

open TauCeti CategoryTheory Limits Opposite Set Topology TopologicalSpace

universe w

namespace TauCeti

variable (Y : Type w) [TopologicalSpace Y]

/-- The inclusion `Y ⟶ Y⁺` of a space into its one-point compactification. -/
abbrev onePointCoe : TopCat.of Y ⟶ TopCat.of (OnePoint Y) :=
  TopCat.ofHom ⟨(↑), OnePoint.continuous_coe⟩

end TauCeti

namespace TopCat.KPresheaf

variable (Y : Type w) [TopologicalSpace Y]

/-- The open copy of `Y` in its one-point compactification `Y⁺`, the range of `Y → Y⁺`. -/
private def onePointRange : Opens (TopCat.of (OnePoint Y)) :=
  ⟨range ((↑) : Y → OnePoint Y), OnePoint.isOpen_range_coe⟩

/-- `Y` onto its open copy in `Y⁺`. -/
private def onePointRangeHom : TopCat.of Y ⟶ (Opens.toTopCat _).obj (onePointRange Y) :=
  TopCat.ofHom (OnePoint.isOpenEmbedding_coe (X := Y)).isEmbedding.toHomeomorph.toContinuousMap

/-- `Y` is homeomorphic to its open copy in `Y⁺`. -/
private theorem isHomeomorph_onePointRangeHom : IsHomeomorph (onePointRangeHom Y) :=
  (OnePoint.isOpenEmbedding_coe (X := Y)).isEmbedding.toHomeomorph.isHomeomorph

variable {Y} {Λ : Type w} [Ring Λ] [T2Space Y] [WeaklyLocallyCompactSpace Y]

/-- **Čech cohomology on the one-point compactification is Čech cohomology with compact
supports.** Let `Y` be a locally compact Hausdorff space and `G` a K-sheaf of modules on its
one-point compactification `Y⁺` with `G({∞}) = 0`. Then the compact-cover Čech cohomology of `G` on
`Y⁺` is the Čech cohomology with compact supports on `Y` of the sheaf of the restriction of `G` to
the compact subsets of `Y`. -/
def IsKSheaf.compactCoverCechCohomologyIsoCompactSupport
    {G : TopCat.KPresheaf (ModuleCat.{w} Λ) (TopCat.of (OnePoint Y))} (hG : G.IsKSheaf)
    (h : IsZero (G.obj (op {OnePoint.infty}))) (q : ℕ) :
    (Topology.compactCoverCechCohomology (TopCat.of (OnePoint Y)) (ModuleCat.{w} Λ) q).obj
        G ≅
      (Topology.compactSupportCechCohomology (TopCat.of Y) (ModuleCat.{w} Λ) q).obj
        ((KPresheaf.pullback (onePointCoe Y)).obj G).toPresheaf := by
  have := hG.isIso_toPresheafCounit
  have hGs : G.toPresheaf.IsSheaf := hG.isSheaf_toPresheaf
  -- the stalk at `∞` of the sheaf of `G` vanishes, as `G` vanishes at the point `∞`
  have hstalk (x : OnePoint Y) (hx : x ∉ onePointRange Y) : IsZero (G.toPresheaf.stalk x) := by
    induction x using OnePoint.rec with
    | infty =>
      exact G.toPresheaf.isZero_stalk_of_isZero_toKPresheaf_obj
        (h.of_iso (asIso (G.toPresheafCounit.app (op {OnePoint.infty}))))
    | coe y => exact (hx ⟨y, rfl⟩).elim
  have := (onePointRange Y).isIso_compactSupportCechCohomologyExtend q G.toPresheaf hGs hstalk
  have := Topology.isIso_compactSupportCechCohomologyToCech_app_sheaf q ⟨G.toPresheaf, hGs⟩
  have hprop := (isHomeomorph_onePointRangeHom Y).isProperMap
  have hfin (y : (Opens.toTopCat _).obj (onePointRange Y)) : (onePointRangeHom Y ⁻¹' {y}).Finite :=
    (subsingleton_singleton.preimage (isHomeomorph_onePointRangeHom Y).injective).finite
  exact (Topology.compactCoverCechCohomology _ _ q).mapIso (asIso G.toPresheafCounit).symm ≪≫
    G.toPresheaf.compactCoverCechCohomologyIso q ≪≫
    (asIso ((Topology.compactSupportCechCohomologyToCech _ _ q).app G.toPresheaf)).symm ≪≫
    (asIso ((onePointRange Y).compactSupportCechCohomologyExtend q G.toPresheaf)).symm ≪≫
    (Topology.compactSupportCechCohomology _ _ q).mapIso
      (G.toPresheafRangeRestrictIso (onePointCoe Y) OnePoint.isOpenEmbedding_coe) ≪≫
    Topology.compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers hprop hfin q
      ⟨_, (hG.pullback (f := onePointCoe Y) OnePoint.coe_injective).isSheaf_toPresheaf⟩

end TopCat.KPresheaf
