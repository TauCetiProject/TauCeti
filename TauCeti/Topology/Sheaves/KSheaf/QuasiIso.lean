/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
public import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# Quasi-isomorphisms of homotopy K-sheaves are detected on stalks

Let `τ : F ⟶ G` be a morphism of homotopy K-sheaves of complexes of modules on a locally compact
Hausdorff space `X` (`TopCat.KPresheaf.IsHomotopyKSheaf`), whose cohomology is locally bounded
below: every point has a neighbourhood `U` and an integer `N` such that the cohomology of `F(K)`
and of `G(K)` vanishes in degrees `≤ N` for every compact `K ⊆ U`. Then `τ_K : F(K) ⟶ G(K)` is a
quasi-isomorphism for every compact `K` exactly when it is one on every stalk `F({x}) ⟶ G({x})`
(Pardon, Corollary A.4.19;
`TopCat.KPresheaf.forall_quasiIso_app_iff_forall_quasiIso_app_singleton`). This is the analogue for
homotopy K-sheaves of the fact that a morphism of sheaves is an isomorphism when it is one on
stalks. In Pardon's construction of virtual fundamental cycles it is how the virtual cochain
complexes of implicit atlases are compared with each other and with Čech complexes: such
comparisons are built as morphisms of homotopy K-sheaves and checked at points.

The proof passes to the mapping cone `K ↦ cone (τ_K)`
(`CategoryTheory.NatTrans.mappingConeFunctor`), which is a homotopy K-sheaf
(`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`, Pardon, Lemma A.2.11), and in which `τ_K`
is a quasi-isomorphism exactly when `cone (τ_K)` is acyclic
(`CochainComplex.quasiIso_iff_acyclic_mappingCone`). Its stalks are acyclic, and its cohomology is
locally bounded below, one degree lower than the bounds for `F` and `G`
(`TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor`, by
`CochainComplex.exactAt_mappingCone`). A homotopy K-sheaf of complexes of modules with these two
properties is acyclic on every compact set
(`TopCat.KPresheaf.IsHomotopyKSheaf.acyclic_of_forall_acyclic_singleton`): near a point the
vanishing of the cohomology propagates upwards from the local lower bound through the stalks, and
the Mayer–Vietoris axiom makes it global.

Pure homotopy K-sheaves (`TopCat.KPresheaf.IsPure`, Pardon, Definition A.5.1) have locally bounded
below cohomology and stalks with cohomology only in degree `0`, so a morphism between them is a
quasi-isomorphism on every compact set as soon as it induces isomorphisms on the cohomology of the
stalks in degree `0` (`TopCat.KPresheaf.quasiIso_app_of_isPure`). This is the form in which the
partial and global virtual complexes of a locally orientable implicit atlas, which are pure, are
compared. The same holds on the compact subsets of a set `W` of points when the stalk condition
holds at the points of `W` (`TopCat.KPresheaf.quasiIso_app_of_isPure_of_subset`): the cone of `τ`
vanishes below degree `-1` on every compact set (Pardon, Lemma A.5.3), and the vanishing
propagates upwards through the stalks at the points of `W`.

## Main results

* `TopCat.KPresheaf.quasiIso_app_of_forall_quasiIso_app_singleton`: a morphism of homotopy
  K-sheaves with locally bounded below cohomology which is a quasi-isomorphism on all stalks is a
  quasi-isomorphism on all compact sets.
* `TopCat.KPresheaf.forall_quasiIso_app_iff_forall_quasiIso_app_singleton`: Pardon's
  Corollary A.4.19.
* `TopCat.KPresheaf.quasiIso_app_of_isPure`: for pure homotopy K-sheaves it suffices to check
  the cohomology of the stalks in degree `0`.
* `TopCat.KPresheaf.quasiIso_app_of_isPure_of_subset`: the same on the compact subsets of a set
  of points at which the stalk condition holds.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A.2 (Lemma A.2.11) and
  Appendix A.4 (Proposition A.4.18 and Corollary A.4.19) and Appendix A.5 (Lemma A.5.3).
-/

public section

open CategoryTheory Opposite TopologicalSpace HomologicalComplex CochainComplex Topology

universe w

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X] {R : Type w} [Ring R]
  {F G : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X}

/-- **Quasi-isomorphisms on stalks.** Let `τ : F ⟶ G` be a morphism of homotopy K-sheaves of
complexes of modules on a locally compact Hausdorff space, whose cohomology is locally bounded
below: every point has neighbourhoods on whose compact subsets the cohomology of `F` and of `G`
vanishes below some degree. If `τ` is a quasi-isomorphism `F({x}) ⟶ G({x})` on every stalk, then
`τ_K : F(K) ⟶ G(K)` is a quasi-isomorphism for every compact `K`. -/
theorem quasiIso_app_of_forall_quasiIso_app_singleton (τ : F ⟶ G) (hF : F.IsHomotopyKSheaf)
    (hG : G.IsHomotopyKSheaf) (hFlb : F.LocallyBoundedBelow) (hGlb : G.LocallyBoundedBelow)
    (h : ∀ x : X, QuasiIso (τ.app (op {x}))) (K : Compacts X) : QuasiIso (τ.app (op K)) := by
  rw [quasiIso_iff_acyclic_mappingCone]
  exact (isHomotopyKSheaf_mappingConeFunctor τ hF hG).acyclic_of_forall_acyclic_singleton
    (hFlb.mappingConeFunctor τ hGlb) (fun x ↦ (quasiIso_iff_acyclic_mappingCone _).1 (h x)) K

/-- **Pardon, Corollary A.4.19.** A morphism `τ : F ⟶ G` of homotopy K-sheaves of complexes of
modules on a locally compact Hausdorff space, whose cohomology is locally bounded below, is a
quasi-isomorphism `F(K) ⟶ G(K)` on every compact set `K` exactly when it is a quasi-isomorphism
`F({x}) ⟶ G({x})` on every stalk. -/
theorem forall_quasiIso_app_iff_forall_quasiIso_app_singleton (τ : F ⟶ G)
    (hF : F.IsHomotopyKSheaf) (hG : G.IsHomotopyKSheaf) (hFlb : F.LocallyBoundedBelow)
    (hGlb : G.LocallyBoundedBelow) :
    (∀ K : Compacts X, QuasiIso (τ.app (op K))) ↔ ∀ x : X, QuasiIso (τ.app (op {x})) :=
  ⟨fun h x ↦ h {x}, quasiIso_app_of_forall_quasiIso_app_singleton τ hF hG hFlb hGlb⟩

/-- **Pure homotopy K-sheaves, on a subset.** Let `τ : F ⟶ G` be a morphism of pure homotopy
K-sheaves of complexes of modules on a locally compact Hausdorff space, and `W` a set of points. If
`τ` induces isomorphisms `H^0(F({x})) ⟶ H^0(G({x}))` on the cohomology of the stalks in degree `0`
at the points of `W`, then `τ_K : F(K) ⟶ G(K)` is a quasi-isomorphism for every compact `K ⊆ W`. -/
theorem quasiIso_app_of_isPure_of_subset (τ : F ⟶ G) (hF : F.IsPure) (hG : G.IsPure) {W : Set X}
    (h : ∀ x ∈ W, IsIso (homologyMap (τ.app (op {x})) 0)) (K : Compacts X)
    (hKW : (K : Set X) ⊆ W) : QuasiIso (τ.app (op K)) := by
  have hC := isHomotopyKSheaf_mappingConeFunctor τ hF.toIsHomotopyKSheaf hG.toIsHomotopyKSheaf
  -- the cone of `τ` vanishes in degrees `≤ -2` on every compact set, by Pardon's Lemma A.5.3
  have hlow (L : Compacts X) {i : ℤ} (hi : i ≤ -2) :
      (NatTrans.mappingConeFunctor τ |>.obj (op L)).ExactAt i :=
    exactAt_mappingCone _ rfl (hG.exactAt_of_neg L (by omega)) (hF.exactAt_of_neg L (by omega))
  -- its stalks at the points of `W` are acyclic, as `τ` is a quasi-isomorphism there
  have hstalk (x : X) (hx : x ∈ W) : (NatTrans.mappingConeFunctor τ |>.obj (op {x})).Acyclic := by
    refine (quasiIso_iff_acyclic_mappingCone _).1 ((quasiIso_iff _).2 fun i ↦ ?_)
    by_cases hi : i = 0
    · subst hi
      exact (quasiIsoAt_iff_isIso_homologyMap _ _).2 (h x hx)
    · exact (quasiIsoAt_iff_exactAt _ _ (hF.exactAt_singleton x hi)).2 (hG.exactAt_singleton x hi)
  -- so the vanishing propagates upwards through the stalks, on the compact subsets of `W`
  have step (k : ℕ) : ∀ L : Compacts X, (L : Set X) ⊆ W →
      (NatTrans.mappingConeFunctor τ |>.obj (op L)).ExactAt (-2 + k) := by
    induction k with
    | zero => exact fun L _ ↦ hlow L (by omega)
    | succ k ih =>
      exact hC.exactAt_of_forall_exactAt_singleton (by push_cast; ring) ih
        fun x hx ↦ hstalk x hx _
  refine (quasiIso_iff_acyclic_mappingCone _).2 fun i ↦ ?_
  by_cases hi : i ≤ -2
  · exact hlow K hi
  · have hi' : -2 + ((i + 2).toNat : ℤ) = i := by omega
    exact hi' ▸ step (i + 2).toNat K hKW

/-- **Pure homotopy K-sheaves.** A morphism `τ : F ⟶ G` of pure homotopy K-sheaves of complexes of
modules on a locally compact Hausdorff space is a quasi-isomorphism `F(K) ⟶ G(K)` on every compact
set `K` as soon as it induces isomorphisms `H^0(F({x})) ⟶ H^0(G({x}))` on the cohomology of the
stalks in degree `0`, the only degree in which the stalks of `F` and `G` have cohomology. -/
theorem quasiIso_app_of_isPure (τ : F ⟶ G) (hF : F.IsPure) (hG : G.IsPure)
    (h : ∀ x : X, IsIso (homologyMap (τ.app (op {x})) 0)) (K : Compacts X) :
    QuasiIso (τ.app (op K)) :=
  quasiIso_app_of_isPure_of_subset τ hF hG (W := Set.univ) (fun x _ ↦ h x) K
    (Set.subset_univ _)

end TopCat.KPresheaf
