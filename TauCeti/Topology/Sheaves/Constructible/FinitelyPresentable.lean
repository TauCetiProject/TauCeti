/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Topology.Sheaves.Constructible.Colimits
public import TauCeti.Topology.Sheaves.FreeOnOpen
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic
import TauCeti.Data.Set.Lattice
import TauCeti.Topology.Constructible.Basic
import TauCeti.Topology.Sheaves.Cohomology.FilteredColimit
import TauCeti.Topology.Sheaves.Constructible.Kernels
import TauCeti.Topology.Sheaves.Exact

/-!
# Constructible sheaves and finitely presentable sheaves of modules

Let `Λ` be a ring and `X` a quasi-compact and quasi-separated space with a basis of quasi-compact
open sets, for example a spectral space. Every sheaf of `Λ`-modules on `X` is a filtered colimit of
constructible sheaves, and the finitely presentable objects of the category of sheaves of
`Λ`-modules are constructible. Every constructible sheaf is a quotient of a finitely presentable
one. For this the ring need not be noetherian.

If `Λ` is noetherian, the kernel of the quotient map is again constructible, so constructible
sheaves are finitely presentable. Thus the constructible sheaves on `X` are exactly the finitely
presentable sheaves of modules.

## Main results

* `TopCat.Sheaf.isConstructible_freeOnOpen`: the free sheaf on a constructible open set is
  constructible.
* `TopCat.Sheaf.isFinitelyPresentable_le_isConstructible`: on a quasi-compact and quasi-separated
  space with a basis of quasi-compact open sets, finitely presentable sheaves are constructible.
* `TopCat.Sheaf.ind_isConstructible`: on such a space, every sheaf of modules is a filtered colimit
  of constructible sheaves.
* `TopCat.Sheaf.IsConstructible.exists_isFinitelyPresentable_epi`: on such a space, every
  constructible sheaf is a quotient of a finitely presentable sheaf.
* `TopCat.Sheaf.IsConstructible.isFinitelyPresentable`: on such a space and over a noetherian ring,
  every constructible sheaf is finitely presentable.
* `TopCat.Sheaf.isConstructible_iff_isFinitelyPresentable`: on such a space and over a
  noetherian ring, a sheaf of modules is constructible if and only if it is finitely presentable.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Lemma 20.4.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite

universe u

namespace TopCat.Sheaf

open TauCeti.CategoryTheory (freeModuleYonedaSheafFunctor)

variable (Λ : Type u) [Ring Λ] {X : TopCat.{u}}

/-- The free sheaf on a constructible open set of a topological space is constructible. -/
theorem isConstructible_freeOnOpen {U : Opens X} (hU : Topology.IsConstructible (U : Set X)) :
    TopCat.Sheaf.IsConstructible (X := X) (Λ := Λ)
      (freeOnOpen Λ U) := by
  have h₁ : TopCat.Sheaf.IsFiniteConstantOn (X := X) (Λ := Λ)
      (freeOnOpen Λ U) U := by
    refine isFiniteConstantOn_iff.2 ⟨ModuleCat.of Λ Λ, inferInstanceAs (Module.Finite Λ Λ),
      ⟨pullbackFreeOnOpenIso Λ _ U ≪≫
        (freeModuleYonedaSheafFunctor (Opens.grothendieckTopology _) Λ).mapIso (eqToIso ?_) ≪≫
        IsTerminal.freeModuleYonedaSheafIsoConstant (Opens.grothendieckTopology U) Λ
          (isTerminalTop (α := Opens U))⟩⟩
    exact Opens.inclusion'_map_eq_top U
  have h₂ : TopCat.Sheaf.IsFiniteConstantOn (X := X) (Λ := Λ)
      (freeOnOpen Λ U) (U : Set X)ᶜ := by
    refine isFiniteConstantOn_iff.2 (isFiniteConstant_iff.1 (isFiniteConstant_of_isZero
      ((isZero_freeOnOpen_bot Λ _).of_iso
        (pullbackFreeOnOpenIso Λ _ U ≪≫
          (freeModuleYonedaSheafFunctor (Opens.grothendieckTopology _) Λ).mapIso (eqToIso ?_)))))
    exact Opens.ext (Subtype.preimage_coe_compl' (U : Set X))
  refine isConstructible_iff.2 ⟨2, ![U, (U : Set X)ᶜ], Fin.forall_fin_two.2
    ⟨⟨hU, U.isOpen.isLocallyClosed⟩, hU.compl, U.isOpen.isClosed_compl.isLocallyClosed⟩, ?_, ?_,
    Fin.forall_fin_two.2 ⟨h₁, h₂⟩⟩
  · simp [_root_.Pairwise, Fin.forall_fin_two, Function.onFun, disjoint_compl_left,
      disjoint_compl_right]
  · rw [Set.iUnion_vecCons_pair, Set.union_compl_self]

variable [QuasiSeparatedSpace X] [PrespectralSpace X] [CompactSpace X]

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, every
finitely presentable sheaf of modules is constructible. -/
theorem isFinitelyPresentable_le_isConstructible :
    ObjectProperty.isFinitelyPresentable.{u} (X.Sheaf (ModuleCat.{u} Λ)) ≤ IsConstructible := by
  have : HasColimitsOfSize.{u, u} (X.Sheaf (ModuleCat.{u} Λ)) :=
    (isLocallyFinitelyPresentable Λ).toHasColimitsOfSize
  have h := ofObj_freeOnOpen_le_isFinitelyPresentable Λ (X := X)
  rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable] at h ⊢
  refine (IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
    (isStrongGenerator_freeOnOpen Λ) h).trans_le ?_
  refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ ↦ ?_) ?_
  · rw [hasCardinalLT_aleph0_iff, Arrow.finite_iff] at hJ
    obtain ⟨_⟩ := hJ
    exact .of_equivalence (FinCategory.equivAsType J)
  · rintro _ ⟨U⟩
    exact isConstructible_freeOnOpen Λ (U.property.isConstructible U.val.isOpen)

omit [CompactSpace X] in
/-- On a quasi-separated space with a basis of quasi-compact open sets, every sheaf of modules is a
filtered colimit of finitely presentable ones. -/
private lemma ind_isFinitelyPresentable (F : X.Sheaf (ModuleCat.{u} Λ)) :
    ObjectProperty.ind.{u} (ObjectProperty.isFinitelyPresentable.{u} _) F := by
  obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable
    (X.Sheaf (ModuleCat.{u} Λ)) Cardinal.aleph0.{u}).exists_colimitsOfShape F
  exact ⟨J, inferInstance, isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u},
    p.toColimitPresentation, p.prop_diag_obj⟩

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, every
sheaf of modules is a filtered colimit of constructible sheaves. -/
theorem ind_isConstructible (F : X.Sheaf (ModuleCat.{u} Λ)) :
    ObjectProperty.ind.{u} IsConstructible F :=
  let ⟨J, _, _, p, hp⟩ := ind_isFinitelyPresentable Λ F
  ⟨J, inferInstance, inferInstance, p, fun j ↦ isFinitelyPresentable_le_isConstructible Λ _ (hp j)⟩

section Converse

variable {Λ}

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, a filtered
colimit of sheaves of modules which is finite constant is a quotient of some stage. -/
private lemma IsFiniteConstant.exists_epi_ι_app {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsFiniteConstant)
    (p : ColimitPresentation J F) : ∃ j, Epi (p.ι.app j) := by
  obtain ⟨M, _, ⟨e⟩⟩ := isFiniteConstant_iff.1 hF
  let Γ := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op ⊤)
  have : PreservesColimitsOfShape J Γ :=
    TauCeti.Topology.preservesColimitsOfShape_sheafSections_moduleCat Λ isCompact_univ
      isQuasiSeparated_univ J
  let adj : constantSheaf _ _ ⊣ Γ := constantSheafAdj (Opens.grothendieckTopology X)
    (ModuleCat.{u} Λ) (isTerminalTop (α := Opens X))
  -- Finitely many generators of the value of `F` lift to sections of one stage.
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Λ) (M := M)
  obtain ⟨j, y, hy⟩ := Concrete.isColimit_exists_rep_fin _ (isColimitOfPreserves Γ p.isColimit)
    fun k ↦ adj.homEquiv M F e.inv (s k)
  replace hy (k : Fin n) : Γ.map (p.ι.app j) (y k) = adj.homEquiv M F e.inv (s k) := hy k
  refine ⟨j, ⟨fun g h hgh ↦ ?_⟩⟩
  rw [← cancel_epi e.inv]
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  refine ModuleCat.hom_ext (LinearMap.ext_on_range hs fun k ↦ ?_)
  have key {G : X.Sheaf (ModuleCat.{u} Λ)} (t : F ⟶ G) :
      Γ.map t (adj.homEquiv M F e.inv (s k)) = Γ.map (p.ι.app j ≫ t) (y k) :=
    by rw [Γ.map_comp, ConcreteCategory.comp_apply, hy k]
  calc
    _ = Γ.map (p.ι.app j ≫ g) (y k) := key g
    _ = Γ.map (p.ι.app j ≫ h) (y k) := by rw [hgh]
    _ = _ := (key h).symm

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, every
constructible sheaf of modules is a quotient of a finitely presentable sheaf. The ring need not be
noetherian. -/
theorem IsConstructible.exists_isFinitelyPresentable_epi {F : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsConstructible) :
    ∃ (G : X.Sheaf (ModuleCat.{u} Λ)) (f : G ⟶ F), IsFinitelyPresentable.{u} G ∧ Epi f := by
  obtain ⟨J, _, _, p, hp⟩ := ind_isFinitelyPresentable Λ F
  obtain ⟨n, Z, hZ, -, hU, h⟩ := isConstructible_iff.1 hF
  let Φ (i : Fin n) := TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion (Z i))
  have hj (i : Fin n) : ∃ j, Epi ((Φ i).map (p.ι.app j)) := by
    have := (pullbackPushforwardAdjunction (ModuleCat.{u} Λ)
      (subsetInclusion (Z i))).isLeftAdjoint
    have := (hZ i).1.compactSpace
    have := (hZ i).1.quasiSeparatedSpace
    have := (hZ i).1.prespectralSpace
    exact ((h i).isFiniteConstant_pullback (subsetInclusion (Z i))
      fun z ↦ z.property).exists_epi_ι_app (p.map (Φ i))
  choose j hj using hj
  classical
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  have hx (x : X) : ∃ i, ∃ z : Z i, subsetInclusion (Z i) z = x :=
    let ⟨i, hx⟩ := Set.mem_iUnion.1 (hU.ge (Set.mem_univ x))
    ⟨i, ⟨x, hx⟩, rfl⟩
  refine ⟨p.diag.obj k, p.ι.app k, hp k,
    epi_of_forall_epi_pullback_map (fun i ↦ subsetInclusion (Z i)) hx fun i ↦ ?_⟩
  obtain ⟨g⟩ := hk (Finset.mem_image_of_mem j (Finset.mem_univ i))
  have hw : (Φ i).map (p.diag.map g) ≫ (Φ i).map (p.ι.app k) = (Φ i).map (p.ι.app (j i)) := by
    rw [← Functor.map_comp, p.w g]
  exact epi_of_epi_fac hw

variable [IsNoetherianRing Λ]

/-- Over a noetherian ring, on a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets, every constructible sheaf of modules is finitely presentable. -/
theorem IsConstructible.isFinitelyPresentable {F : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsConstructible) : IsFinitelyPresentable.{u} F := by
  obtain ⟨G, f, hG, _⟩ := hF.exists_isFinitelyPresentable_epi
  obtain ⟨H, g, hH, _⟩ :=
    ((isFinitelyPresentable_le_isConstructible Λ _ hG).kernel hF f).exists_isFinitelyPresentable_epi
  -- `F` is the cokernel of the composite `H ⟶ kernel f ⟶ G`.
  have hc : IsColimit (CokernelCofork.ofπ (f := g ≫ kernel.ι f) f (by simp)) :=
    isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f)) g rfl
  have (k : WalkingParallelPair) :
      IsCardinalPresentable ((parallelPair (g ≫ kernel.ι f) 0).obj k) Cardinal.aleph0.{u} := by
    cases k <;> assumption
  exact isCardinalPresentable_of_isColimit _ hc Cardinal.aleph0.{u}
    (hasCardinalLT_aleph0_iff _ |>.2 inferInstance)

/-- **Constructible equals compact.** Over a noetherian ring, on a quasi-compact and quasi-separated
space with a basis of quasi-compact open sets, for example a spectral space, a sheaf of modules `F`
is constructible if and only if it is finitely presentable, that is `Hom(F, -)` preserves filtered
colimits. -/
-- Not `@[simp]`: neither side is simpler, and the lemmas on strata need the left side.
theorem isConstructible_iff_isFinitelyPresentable {F : X.Sheaf (ModuleCat.{u} Λ)} :
    F.IsConstructible ↔ IsFinitelyPresentable.{u} F :=
  ⟨fun hF ↦ hF.isFinitelyPresentable, fun hF ↦ isFinitelyPresentable_le_isConstructible Λ F hF⟩

end Converse

end TopCat.Sheaf
