/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.AlgebraicTopology.DoldKan.Cosimplicial.Normalized
public import TauCeti.Topology.Sheaves.Stalks.Specialization
public import TauCeti.Topology.Spectral.SpecializationChain.Basic

/-!
# Sections of a sheaf on the spaces of specialization chains

Let `X` be a prespectral space and `F` a sheaf on `X`. The first-vertex maps
`γₙ : sp(X) _⦋n⦌ → X` commute with the simplicial operators of the space of specialization chains
only up to specialization. The specialization maps between the inverse images `γₙ⁻¹ F` still make
the global sections `Γ(sp(X) _⦋n⦌, γₙ⁻¹ F)` a cosimplicial object, functorial in `F`: the
simplicial operator `α` sends a section `s` to the section whose germ at a chain `x` is the
specialization to `x₀` of the germ of `s` at `α^* x`.

For sheaves of modules, the cochain complex of this cosimplicial module is
`AlgebraicTopology.alternatingCofaceMapComplex`, and its normalized subcomplex is
`CategoryTheory.CosimplicialObject.normalizedCochainComplex`. A section is a normalized cochain
exactly when it is supported on the nondegenerate chains.

## Main declarations

* `TauCeti.specializationChainSpace.cosimplicialSectionsAugmentation`: the natural monomorphism
  from global sections in every degree.

* `TauCeti.specializationChainSpace.cosimplicialSections`: the cosimplicial object
  `Γ(sp(X) _⦋n⦌, γₙ⁻¹ F)`, as a functor of the sheaf `F`.
* `TauCeti.specializationChainSpace.germ_cosimplicialSections_obj_map_apply`: the simplicial
  operators on germs.
* `TauCeti.specializationChainSpace.cosimplicialSections_δ_eq_iff`: a degree-zero section equalizes
  the two cofaces exactly when its germs respect specialization.
* `TauCeti.specializationChainSpace.sectionSupport_cosimplicialSections_obj_map`: an operator that
  fixes the first vertex pulls back supports.
* `TauCeti.specializationChainSpace.mem_normalizedCochains_cosimplicialSections_iff`: the
  normalized cochains are the sections supported on nondegenerate chains.

## References

* C. Scheiderer, *Quasi-augmented simplicial spaces, with an application to cohomological
  dimension*, J. Pure Appl. Algebra 81 (1992), §2 and §4.
* S. Kelly, S. Saito, G. Tamme, *On pro-cdh descent on derived schemes*, arXiv:2407.04378,
  proof of Lemma 6.6.
-/

public section

open CategoryTheory Limits Opposite Simplicial TopologicalSpace

universe u

noncomputable section

namespace TauCeti.specializationChainSpace

variable {X : Type u} [TopologicalSpace X] [PrespectralSpace X]
variable (A : Type*) [Category.{u} A]

section Concrete

variable {FA : A → A → Type*} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The cosimplicial object of a sheaf `F` on a prespectral space `X`: in degree `n` it is the
object of global sections of the inverse image of `F` along the first-vertex map
`γₙ : sp(X) _⦋n⦌ → X`, and a simplicial operator acts through the specialization maps
`TopCat.Sheaf.pullbackToPushforwardOfSpecializes`. -/
-- The functor laws of `specializationChainSpace X` hold definitionally, so `map_id` and `map_comp`
-- below apply the lemmas for `𝟙 _` and `q ≫ p` to the images of `𝟙 n` and `α ≫ β`. Rewriting with
-- `Functor.map_id` or `Functor.map_comp` fails, because the proofs of specialization depend on the
-- map.
-- Exposed so that its terms unfold to sections of `γₙ⁻¹ F` in the statements about germs and
-- supports.
@[expose] def cosimplicialSections : (TopCat.of X).Sheaf A ⥤ CosimplicialObject A where
  obj F :=
    { obj n := ((TopCat.Sheaf.pullback A (firstVertex X (op n))).obj F).presheaf.obj (op ⊤)
      map α := ((TopCat.Sheaf.pullbackToPushforwardOfSpecializes A
        ((specializationChainSpace X).map α.op)
        (firstVertex_specializes_firstVertex_map α.op)).app F).hom.app (op ⊤)
      map_id n := congr(($(TopCat.Sheaf.pullbackToPushforwardOfSpecializes_id_app
        (f := firstVertex X (op n)) (fun _ ↦ specializes_rfl) F)).hom.app (op ⊤))
      map_comp α β := congr(($(TopCat.Sheaf.pullbackToPushforwardOfSpecializes_comp_app
        ((specializationChainSpace X).map α.op) ((specializationChainSpace X).map β.op)
        (firstVertex_specializes_firstVertex_map β.op)
        (firstVertex_specializes_firstVertex_map α.op) F)).hom.app (op ⊤)) }
  map φ :=
    { app n := ((TopCat.Sheaf.pullback A (firstVertex X (op n))).map φ).hom.app (op ⊤)
      naturality _ _ α := congr(($((TopCat.Sheaf.pullbackToPushforwardOfSpecializes A
        ((specializationChainSpace X).map α.op)
        (firstVertex_specializes_firstVertex_map α.op)).naturality φ)).hom.app (op ⊤)).symm }
  map_id F := NatTrans.ext <| funext fun n ↦
    congr(($((TopCat.Sheaf.pullback A (firstVertex X (op n))).map_id F)).hom.app (op ⊤))
  map_comp φ ψ := NatTrans.ext <| funext fun n ↦
    congr(($((TopCat.Sheaf.pullback A (firstVertex X (op n))).map_comp φ ψ)).hom.app (op ⊤))

variable {A}

-- Not `simp`: the lemmas on germs and supports below are stated for the left side.
/-- A simplicial operator acts on sections by the specialization map of inverse images. -/
theorem cosimplicialSections_obj_map (F : (TopCat.of X).Sheaf A) {m n : SimplexCategory}
    (α : m ⟶ n) :
    ((cosimplicialSections A).obj F).map α =
      ((TopCat.Sheaf.pullbackToPushforwardOfSpecializes A ((specializationChainSpace X).map α.op)
        (firstVertex_specializes_firstVertex_map α.op)).app F).hom.app (op ⊤) :=
  (rfl)

/-- A map of sheaves acts on the cosimplicial sections by its inverse images. -/
theorem cosimplicialSections_map_app {F G : (TopCat.of X).Sheaf A} (φ : F ⟶ G)
    (n : SimplexCategory) :
    ((cosimplicialSections A).map φ).app n =
      ((TopCat.Sheaf.pullback A (firstVertex X (op n))).map φ).hom.app (op ⊤) :=
  (rfl)

variable (A) in
/-- Global sections augment the cosimplicial sections on specialization chains, naturally in the
sheaf. In each degree the map pulls a section back along the first vertex. -/
def cosimplicialSectionsAugmentation :
    (TopCat.Sheaf.forget A (TopCat.of X) ⋙ (evaluation _ A).obj (op ⊤)) ⋙
      Functor.const SimplexCategory ⟶ cosimplicialSections A where
  app F :=
    { app n := ((TopCat.Sheaf.pullbackPushforwardAdjunction A
        (firstVertex X (op n))).unit.app F).hom.app (op ⊤)
      naturality m n α := by
        -- Over the top open the restriction in the specialization formula is the identity.
        refine (Category.id_comp _).trans (Eq.symm ?_)
        refine (TopCat.Sheaf.unit_app_hom_app_comp_pullbackToPushforwardOfSpecializes_app_hom_app
          ((specializationChainSpace X).map α.op)
          (firstVertex_specializes_firstVertex_map α.op) F ⊤).trans ?_
        exact (congrArg (_ ≫ ·) (((TopCat.Sheaf.pullback A
          (firstVertex X (op n))).obj F).presheaf.map_id (op ⊤))).trans (Category.comp_id _) }
  naturality {F G} φ := NatTrans.ext <| funext fun n ↦
    congr(($((TopCat.Sheaf.pullbackPushforwardAdjunction A
      (firstVertex X (op n))).unit.naturality φ)).hom.app (op ⊤))

/-- The augmentation in degree `n` is the adjunction unit evaluated on the top open. -/
@[simp]
theorem cosimplicialSectionsAugmentation_app_app (F : (TopCat.of X).Sheaf A)
    (n : SimplexCategory) :
    ((cosimplicialSectionsAugmentation A).app F).app n =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction A
        (firstVertex X (op n))).unit.app F).hom.app (op ⊤) :=
  (rfl)

/-- Constant chains witness surjectivity of the first vertex, so the augmentation is monic in
every degree. -/
instance mono_cosimplicialSectionsAugmentation_app_app (F : (TopCat.of X).Sheaf A)
    (n : SimplexCategory) : Mono (((cosimplicialSectionsAugmentation A).app F).app n) := by
  rw [cosimplicialSectionsAugmentation_app_app]
  have := TopCat.Sheaf.mono_pullbackPushforwardAdjunction_unit_app A (firstVertex X (op n))
    (fun x ↦ ⟨⟨fun _ ↦ WithTopology.toTopology _ x,
      mem_specializationChains_iff.mpr fun _ _ _ ↦ specializes_rfl⟩,
      firstVertex_apply _⟩) F
  exact (sheafToPresheaf _ A ⋙ (evaluation _ A).obj (op ⊤)).map_mono
    ((TopCat.Sheaf.pullbackPushforwardAdjunction A (firstVertex X (op n))).unit.app F)

/-- **The simplicial operators on germs.** The germ at a chain `x` of the image of a section `s`
under a simplicial operator `α` is the specialization to the first vertex of `x` of the germ of `s`
at the chain `α^* x`. -/
theorem germ_cosimplicialSections_obj_map_apply (F : (TopCat.of X).Sheaf A) {m n : SimplexCategory}
    (α : m ⟶ n) (x : (specializationChainSpace X).obj (op n))
    (s : ToType (((TopCat.Sheaf.pullback A (firstVertex X (op m))).obj F).presheaf.obj (op ⊤))) :
    ((TopCat.Sheaf.pullback A (firstVertex X (op n))).obj F).presheaf.germ ⊤ x trivial
        (((cosimplicialSections A).obj F).map α s) =
      (TopCat.Sheaf.stalkPullbackIso A (firstVertex X (op n)) F x).hom
        (F.presheaf.stalkSpecializes (firstVertex_specializes_firstVertex_map α.op x)
          ((TopCat.Sheaf.stalkPullbackIso A (firstVertex X (op m)) F
            ((specializationChainSpace X).map α.op x)).inv
              (((TopCat.Sheaf.pullback A (firstVertex X (op m))).obj F).presheaf.germ ⊤
                ((specializationChainSpace X).map α.op x) trivial s))) :=
  TopCat.Sheaf.germ_pullbackToPushforwardOfSpecializes_apply
    ((specializationChainSpace X).map α.op) (firstVertex_specializes_firstVertex_map α.op) F
    (V := ⊤) x trivial s

/-- A degree-zero section on the chain space of a prespectral space equalizes the two cofaces
exactly when its germs, viewed in the original stalks of the sheaf, respect every specialization.
For a specialization of vertices, the stalk map sends the later germ to the earlier one. -/
-- This expands an equation of sections to a family of stalk equations, so is not a simp lemma.
theorem cosimplicialSections_δ_eq_iff (F : (TopCat.of X).Sheaf A)
    (s : ToType (((cosimplicialSections A).obj F).obj ⦋0⦌)) :
    ((cosimplicialSections A).obj F).δ (n := 0) 0 s = ((cosimplicialSections A).obj F).δ 1 s ↔
      ∀ a b : (specializationChainSpace X) _⦋0⦌,
        ∀ h : firstVertex X (op ⦋0⦌) a ⤳ firstVertex X (op ⦋0⦌) b,
          let g := fun z : (specializationChainSpace X) _⦋0⦌ ↦
            (TopCat.Sheaf.stalkPullbackIso A (firstVertex X (op ⦋0⦌)) F z).inv
              (((TopCat.Sheaf.pullback A (firstVertex X (op ⦋0⦌))).obj F).presheaf.germ
                ⊤ z trivial s)
          F.presheaf.stalkSpecializes h (g b) = g a := by
  let g := fun z : (specializationChainSpace X) _⦋0⦌ ↦
      (TopCat.Sheaf.stalkPullbackIso A (firstVertex X (op ⦋0⦌)) F z).inv
        (((TopCat.Sheaf.pullback A (firstVertex X (op ⦋0⦌))).obj F).presheaf.germ ⊤ z trivial s)
  let G := (TopCat.Sheaf.pullback A (firstVertex X (op ⦋1⦌))).obj F
  let C := (cosimplicialSections A).obj F
  let face (i : Fin 2) := (specializationChainSpace X).δ i
  let v := firstVertex X (op ⦋0⦌)
  -- The stalks depend on their points. Identify the source of face one before comparing germs.
  have cancel {x a b : TopCat.of X} (ha : a = x) (h₀ : x ⤳ b) (h₁ : x ⤳ a) (h : a ⤳ b)
      (u : ToType (F.presheaf.stalk b)) (w : ToType (F.presheaf.stalk a)) :
      F.presheaf.stalkSpecializes h₀ u = F.presheaf.stalkSpecializes h₁ w ↔
        F.presheaf.stalkSpecializes h u = w := by
    subst a
    have hr : F.presheaf.stalkSpecializes h₁ = 𝟙 _ := F.presheaf.stalkSpecializes_refl x
    rw [hr, ConcreteCategory.id_apply]
  have first (e : (specializationChainSpace X) _⦋1⦌) :
      v (face 1 e) = firstVertex X (op ⦋1⦌) e :=
    firstVertex_map_of_apply_zero (SimplexCategory.δ (1 : Fin 2)).op (by decide) e
  have edge (e : (specializationChainSpace X) _⦋1⦌) (h : v (face 1 e) ⤳ v (face 0 e)) :
      G.presheaf.germ ⊤ e trivial (C.δ 0 s) = G.presheaf.germ ⊤ e trivial (C.δ 1 s) ↔
        F.presheaf.stalkSpecializes h (g (face 0 e)) = g (face 1 e) := by
    simp only [CosimplicialObject.δ]
    have h₀ := germ_cosimplicialSections_obj_map_apply F (SimplexCategory.δ (0 : Fin 2)) e s
    have h₁ := germ_cosimplicialSections_obj_map_apply F (SimplexCategory.δ (1 : Fin 2)) e s
    have inj := (ConcreteCategory.bijective_of_isIso
      (TopCat.Sheaf.stalkPullbackIso A (firstVertex X (op ⦋1⦌)) F e).hom).1
    refine ((congrArg₂ Eq h₀ h₁).to_iff).trans (inj.eq_iff.trans ?_)
    exact cancel (first e)
      (firstVertex_specializes_firstVertex_map (SimplexCategory.δ (0 : Fin 2)).op e)
      (firstVertex_specializes_firstVertex_map (SimplexCategory.δ (1 : Fin 2)).op e)
      h (g (face 0 e)) (g (face 1 e))
  constructor
  · intro h a b hab
    have hab' := hab
    rw [firstVertex_apply, firstVertex_apply] at hab'
    obtain ⟨e, ha, hb⟩ := exists_edge_of_specializes a b hab'
    have he := edge e
    dsimp only [face] at he
    rw [ha, hb] at he
    exact (he hab).mp (congrArg (G.presheaf.germ ⊤ e trivial) h)
  · intro h
    refine TopCat.Presheaf.section_ext G ⊤ _ _ fun e _ ↦ ?_
    have he : v (face 1 e) ⤳ v (face 0 e) := by
      rw [first e]
      exact firstVertex_specializes_firstVertex_map (SimplexCategory.δ (0 : Fin 2)).op e
    exact (edge e he).mpr (h _ _ he)

end Concrete

section Support

variable {A}
variable {FA : A → A → Type u} {CA : A → Type u}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable [∀ B, Zero (CA B)] [∀ B C, ZeroHomClass (FA B C) (CA B) (CA C)]

/-- If a simplicial operator `α` fixes the first vertex, then the support of the image of a
section `s` is the set of the chains `x` such that `α^* x` lies in the support of `s`. -/
theorem sectionSupport_cosimplicialSections_obj_map (F : (TopCat.of X).Sheaf A)
    {m n : SimplexCategory} (α : m ⟶ n) (hα : α.toOrderHom 0 = 0)
    (s : ToType (((TopCat.Sheaf.pullback A (firstVertex X (op m))).obj F).presheaf.obj (op ⊤))) :
    ((TopCat.Sheaf.pullback A (firstVertex X (op n))).obj F).presheaf.sectionSupport (U := ⊤)
        (((cosimplicialSections A).obj F).map α s) =
      (specializationChainSpace X).map α.op ⁻¹'
        ((TopCat.Sheaf.pullback A (firstVertex X (op m))).obj F).presheaf.sectionSupport s :=
  TopCat.Sheaf.sectionSupport_pullbackToPushforwardOfSpecializes
    ((specializationChainSpace X).map α.op)
    (fun x ↦ .of_eq (firstVertex_map_of_apply_zero α.op hα x).symm) F s

end Support

variable {R : Type*} [Ring R]

/-- **Normalized cochains are the sections supported on nondegenerate chains.** For a sheaf `F` of
modules on a prespectral space, a section of `γₙ⁻¹ F` over `sp(X) _⦋n⦌` is killed by every
codegeneracy exactly when its germ at each degenerate chain vanishes. -/
theorem mem_normalizedCochains_cosimplicialSections_iff
    (F : (TopCat.of X).Sheaf (ModuleCat.{u} R)) {n : ℕ}
    (s : ((cosimplicialSections (ModuleCat.{u} R)).obj F).obj ⦋n⦌) :
    s ∈ ((cosimplicialSections (ModuleCat.{u} R)).obj F).normalizedCochains n ↔
      ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (firstVertex X (op ⦋n⦌))).obj
          F).presheaf.sectionSupport (U := ⊤) s ⊆
        SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) n := by
  cases n with
  | zero => exact iff_of_true (by simp) (by simp [SSet.nonDegenerate_zero])
  | succ n =>
    refine (CosimplicialObject.mem_normalizedCochains_succ _).trans ?_
    have hσ (i : Fin (n + 1)) :
        ((cosimplicialSections (ModuleCat.{u} R)).obj F).σ i s = 0 ↔
          (specializationChainSpace X).σ i ⁻¹'
            ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (firstVertex X (op ⦋n + 1⦌))).obj
              F).presheaf.sectionSupport (U := ⊤) s = ∅ := by
      -- By definition `σ i` is the action of `SimplexCategory.σ i`, whose underlying map is
      -- `Fin.predAbove i`; it fixes the first vertex.
      have h := sectionSupport_cosimplicialSections_obj_map F (SimplexCategory.σ i)
        (Fin.predAbove_right_zero (i := i)) s
      exact (TopCat.Presheaf.sectionSupport_eq_empty_iff _).symm.trans (Eq.congr_left h)
    refine (forall_congr' hσ).trans ⟨fun h x hx ↦ ?_, fun h i ↦ ?_⟩
    · by_contra hx'
      rw [← SSet.mem_degenerate_iff_notMem_nonDegenerate, SSet.degenerate_eq_iUnion_range_σ,
        Set.mem_iUnion] at hx'
      obtain ⟨i, y, rfl⟩ := hx'
      exact (Set.eq_empty_iff_forall_notMem.1 (h i) y) hx
    · refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
      exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1
        (SSet.σ_mem_degenerate (X := specializationChainSpace X ⋙ forget TopCat) i y) (h hy)

end TauCeti.specializationChainSpace
