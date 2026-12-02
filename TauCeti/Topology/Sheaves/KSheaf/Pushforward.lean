/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.KSheaf
public import TauCeti.Topology.Sets.Compacts
public import TauCeti.Topology.Sheaves.KSheaf.Equivalence
public import TauCeti.Topology.Sheaves.KSheaf.Homotopy

/-!
# Pushforward of K-sheaves along proper maps

A K-presheaf on a space `X` (`TopCat.KPresheaf`) is a contravariant functor on the compact
subsets of `X`. A proper map `f : X ⟶ Y` pulls compact subsets of `Y` back to compact subsets of
`X` (`TopologicalSpace.Compacts.properPreimage`), so a K-presheaf `P` on `X` pushes forward to
the K-presheaf `f_* P` on `Y` with

`(f_* P)(K) = P(f⁻¹(K))`

(Mathlib's `TopCat.KPresheaf.pushforward`). Mathlib proves that it preserves K-sheaves when `X`
and `Y` are Hausdorff and `Y` is locally compact (`TopCat.KSheaf.isKSheaf_pushforward_obj`), the
K-sheaf case of Pardon's Lemma A.3.3, and packages this as the functor `TopCat.KSheaf.pushforward`.

**Homotopy K-sheaves.** The same argument applies to K-presheaves of cochain complexes: the
pushforward of a homotopy K-sheaf (Pardon, Definition A.2.5) along a proper map is a homotopy
K-sheaf (`TopCat.KPresheaf.IsHomotopyKSheaf.pushforward`), which is the homotopy case of Pardon's
Lemma A.3.3. Taking preimages preserves `⊥`, `⊔` and `⊓`, so its Mayer–Vietoris maps are those of
`F` at the preimages. A colimit of `F` over the compact neighbourhoods of `f⁻¹(K)`, restricted
along the preimages of the compact neighbourhoods of `K`, which are cofinal when `Y` is locally
compact, is a colimit of `f_* F` with the same comparison map to `F(f⁻¹(K))`.

Local compactness of `Y` is needed. In `ℚ` the compact set `{0}` has no compact neighbourhood,
so the third K-sheaf axiom at `{0}` asks for an initial object; but the inclusion `{0} → ℚ` is
proper, and the pushforward along it of a K-sheaf on the point takes its value at the point there.

**Compatibility with the equivalence of sheaves and K-sheaves.** The K-presheaf
`TopCat.Presheaf.toKPresheaf` of a presheaf `P` takes `K` to the germs of `P` along `K`. For a
proper map `f`, the germs of `f_* P` along `K` are the germs of `P` along `f⁻¹(K)`
(`TopCat.Presheaf.toKPresheafPushforwardIso`): a closed map takes the complement of an open
neighbourhood `V` of `f⁻¹(K)` to a closed set missing `K`, so the preimages of the open
neighbourhoods of `K` are cofinal among the open neighbourhoods of `f⁻¹(K)`. This holds for every
presheaf, naturally (`TopCat.Presheaf.pushforwardToKPresheafFunctorIso`), with no separation
hypothesis. On locally compact Hausdorff spaces it says that pushforward of sheaves and pushforward
of K-sheaves correspond under the equivalence `TopCat.sheafEquivKSheaf`
(`TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso`), which is Pardon's Definition A.3.4.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.3, Lemma A.3.3 and
  Definition A.3.4.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat

namespace KPresheaf

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : TopCat.{w}} [T2Space X] [T2Space Y]
  (f : X ⟶ Y) (hf : IsProperMap f)

/-- **Pushforward along a proper map preserves homotopy K-sheaves** (Pardon, Lemma A.3.3). If `X`
and `Y` are Hausdorff, `Y` is locally compact and `F` is a homotopy K-sheaf of cochain complexes
on `X`, then its pushforward `K ↦ F(f⁻¹(K))` along a proper map `f : X ⟶ Y` is a homotopy
K-sheaf on `Y`. -/
theorem IsHomotopyKSheaf.pushforward [LocallyCompactSpace Y]
    {F : KPresheaf (CochainComplex C ℤ) X} (hF : F.IsHomotopyKSheaf) :
    ((KPresheaf.pushforward f hf).obj F).IsHomotopyKSheaf where
  acyclic_bot := by
    simpa only [pushforward_obj_obj, unop_op, Compacts.properPreimage_bot] using hF.acyclic_bot
  quasiIso_mayerVietorisDesc {K₁ K₂ K₃ K₄} h := by
    have := hF.quasiIso_mayerVietorisDesc (K₁ := Compacts.properPreimage hf K₁)
      (K₂ := Compacts.properPreimage hf K₂) (K₃ := Compacts.properPreimage hf K₃)
      (K₄ := Compacts.properPreimage hf K₄)
      ⟨by rw [← Compacts.properPreimage_sup, h.sup_eq],
        by rw [← Compacts.properPreimage_inf, h.inf_eq]⟩
    -- The Mayer–Vietoris map of the pushforward is, by definition of `pushforward`, that of `F`
    -- at the preimages.
    rw [F.mayerVietorisDesc_eq_desc] at this
    rw [mayerVietorisDesc_eq_desc]
    exact this
  exists_isColimit_quasiIso_desc K := by
    obtain ⟨c, hc, _⟩ := hF.exists_isColimit_quasiIso_desc (Compacts.properPreimage hf K)
    -- Whiskered along the cofinal preimages of the compact neighbourhoods of `K`, the colimit `c`
    -- of `F` is a colimit of the pushforward. By definition of `pushforward`, the cocone of the
    -- pushforward at `K` is the cocone of `F` at `f⁻¹(K)` whiskered, so the two comparison maps
    -- agree.
    let hc' := (Functor.Final.isColimitWhiskerEquiv
      (Compacts.baseChangeCompactNhdsByProperPreimage_mono hf K).functor.op c).symm hc
    refine ⟨_, hc', ?_⟩
    rwa [← hc'.uniq (((KPresheaf.pushforward f hf).obj F).coconeOfCompacts K)
      (hc.desc (F.coconeOfCompacts (Compacts.properPreimage hf K))) fun L ↦ hc.fac _ _]

end KPresheaf

/-- Under a proper map `f`, the preimage of a compact set inside an open set `U` lies inside the
preimage of `U`. -/
theorem _root_.TopologicalSpace.Compacts.coe_properPreimage_subset_map_obj {X Y : TopCat.{w}}
    (f : X ⟶ Y) (hf : IsProperMap f) {K : Compacts Y} {U : Opens Y} (h : (K : Set Y) ⊆ U) :
    (Compacts.properPreimage hf K : Set X) ⊆ (Opens.map f).obj U :=
  Set.preimage_mono h

namespace Presheaf

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C] {X Y : TopCat.{w}}
  (f : X ⟶ Y) (hf : IsProperMap f)

/-- The preimages under a proper map `f` of the open neighbourhoods of `K`, as open
neighbourhoods of `f⁻¹(K)`. -/
private def properPreimageOpenNhds (K : Compacts Y) :
    K.openNhds → (Compacts.properPreimage hf K).openNhds :=
  fun U ↦ ⟨(Opens.map f).obj U, Compacts.coe_properPreimage_subset_map_obj f hf U.property⟩

private lemma properPreimageOpenNhds_mono (K : Compacts Y) :
    Monotone (properPreimageOpenNhds f hf K) :=
  fun _ _ h ↦ (Opens.map f).monotone h

/-- The preimages of the open neighbourhoods of `K` are cofinal among the open neighbourhoods of
`f⁻¹(K)`: since `f` is closed, an open neighbourhood `V` of `f⁻¹(K)` contains the preimage of the
open neighbourhood `Set.kernImage f V` of `K`. -/
private instance initial_properPreimageOpenNhds (K : Compacts Y) :
    (properPreimageOpenNhds_mono f hf K).functor.Initial := by
  rw [Monotone.initial_functor_iff]
  exact fun V ↦ ⟨⟨⟨Set.kernImage f V.val, isClosedMap_iff_kernImage.mp hf.isClosedMap V.val.isOpen⟩,
    Set.subset_kernImage_iff.mpr V.property⟩,
    Set.subset_kernImage_iff.mp subset_rfl⟩

/-- The comparison of the germs of `f_* P` along `K` with the germs of `P` along `f⁻¹(K)`: the
diagram of `f_* P` on the open neighbourhoods of `K` is, by definition of `pushforward`, that of
`P` on their preimages, which are cofinal among the open neighbourhoods of `f⁻¹(K)`, so the germs
of `P` along `f⁻¹(K)`, restricted to these preimages, are a colimit of it. -/
private noncomputable def toKPresheafPushforwardIsoApp (P : Presheaf C X) (K : Compacts Y) :
    ((pushforward C f).obj P).toKPresheaf.obj (op K) ≅
      P.toKPresheaf.obj (op (Compacts.properPreimage hf K)) :=
  ((pushforward C f).obj P).isColimitKGermCocone K |>.coconePointUniqueUpToIso <|
    (Functor.Final.isColimitWhiskerEquiv (properPreimageOpenNhds_mono f hf K).functor.op _).symm
      (P.isColimitKGermCocone (Compacts.properPreimage hf K))

@[reassoc]
private lemma kGerm_toKPresheafPushforwardIsoApp_hom (P : Presheaf C X) (K : Compacts Y)
    (U : Opens Y) (h : (K : Set Y) ⊆ U) :
    kGerm ((pushforward C f).obj P) K U h ≫ (toKPresheafPushforwardIsoApp f hf P K).hom =
      P.kGerm (Compacts.properPreimage hf K) ((Opens.map f).obj U)
        (Compacts.coe_properPreimage_subset_map_obj f hf h) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (((pushforward C f).obj P).isColimitKGermCocone K)
    ((Functor.Final.isColimitWhiskerEquiv (properPreimageOpenNhds_mono f hf K).functor.op _).symm
      (P.isColimitKGermCocone (Compacts.properPreimage hf K))) (op (⟨U, h⟩ : ↥K.openNhds))

/-- **Germs of a pushforward along a proper map** (Pardon, Definition A.3.4). For a proper map
`f : X ⟶ Y`, the germs of the pushforward `f_* P` along a compact `K ⊆ Y` are the germs of `P`
along `f⁻¹(K)`: the K-presheaf of `f_* P` is the pushforward of the K-presheaf of `P`. -/
noncomputable def toKPresheafPushforwardIso (P : Presheaf C X) :
    ((pushforward C f).obj P).toKPresheaf ≅ (KPresheaf.pushforward f hf).obj P.toKPresheaf :=
  NatIso.ofComponents (fun K ↦ toKPresheafPushforwardIsoApp f hf P K.unop)
    -- both composites send the germ of a section of `f_* P` along `K` to its germ along `f⁻¹(L)`
    fun {K L} g ↦ toKPresheaf_hom_ext _ fun U hU ↦
      (kGerm_toKPresheaf_map_assoc _ g U hU _).trans <|
        (kGerm_toKPresheafPushforwardIsoApp_hom f hf P L.unop U _).trans <|
          (P.kGerm_toKPresheaf_map _ _ _).symm.trans
            (kGerm_toKPresheafPushforwardIsoApp_hom_assoc f hf P K.unop U hU _).symm

/-- `toKPresheafPushforwardIso` sends the germ along `K` of a section of `f_* P` over `U` to the
germ along `f⁻¹(K)` of the same section of `P` over `f⁻¹(U)`. -/
@[reassoc (attr := simp)]
theorem kGerm_toKPresheafPushforwardIso_hom_app (P : Presheaf C X) (K : Compacts Y) (U : Opens Y)
    (h : (K : Set Y) ⊆ U) :
    kGerm ((pushforward C f).obj P) K U h ≫ (P.toKPresheafPushforwardIso f hf).hom.app (op K) =
      P.kGerm (Compacts.properPreimage hf K) ((Opens.map f).obj U)
        (Compacts.coe_properPreimage_subset_map_obj f hf h) :=
  kGerm_toKPresheafPushforwardIsoApp_hom f hf P K U h

/-- `(toKPresheafPushforwardIso f hf P).inv` sends the germ along `f⁻¹(K)` of a section of `P`
over the preimage of `U` to the germ along `K` of the same section of `f_* P`. -/
@[simp, reassoc]
theorem kGerm_toKPresheafPushforwardIso_inv_app (P : Presheaf C X) (K : Compacts Y) (U : Opens Y)
    (h : (K : Set Y) ⊆ U) :
    P.kGerm (Compacts.properPreimage hf K) ((Opens.map f).obj U)
          (Compacts.coe_properPreimage_subset_map_obj f hf h) ≫
        (P.toKPresheafPushforwardIso f hf).inv.app (op K) =
      kGerm ((pushforward C f).obj P) K U h :=
  (Iso.comp_inv_eq ((P.toKPresheafPushforwardIso f hf).app (op K))).2
    (kGerm_toKPresheafPushforwardIso_hom_app f hf P K U h).symm

/-- **Pushforward commutes with taking K-presheaves.** For a proper map `f : X ⟶ Y`, taking
K-presheaves of presheaves pushed forward along `f` is, naturally, pushing forward their
K-presheaves along `f`. -/
noncomputable def pushforwardToKPresheafFunctorIso :
    pushforward C f ⋙ toKPresheafFunctor C Y ≅
      toKPresheafFunctor C X ⋙ KPresheaf.pushforward f hf :=
  NatIso.ofComponents (fun P ↦ P.toKPresheafPushforwardIso f hf) fun {P Q} φ ↦
    NatTrans.ext <| funext fun ⟨K⟩ ↦ toKPresheaf_hom_ext _ fun U hU ↦
      -- both composites send the germ of a section of `f_* P` along `K` to the germ of its image
      -- under `φ` along `f⁻¹(K)`
      (kGerm_toKPresheafMap_app_assoc _ K U hU _).trans <|
        (congrArg (_ ≫ ·) (kGerm_toKPresheafPushforwardIso_hom_app f hf Q K U hU)).trans <|
          (kGerm_toKPresheafMap_app φ _ _ _).symm.trans
            (kGerm_toKPresheafPushforwardIso_hom_app_assoc f hf P K U hU _).symm

@[simp]
theorem pushforwardToKPresheafFunctorIso_hom_app (P : Presheaf C X) :
    (pushforwardToKPresheafFunctorIso f hf).hom.app P = (P.toKPresheafPushforwardIso f hf).hom :=
  (rfl)

@[simp]
theorem pushforwardToKPresheafFunctorIso_inv_app (P : Presheaf C X) :
    (pushforwardToKPresheafFunctorIso f hf).inv.app P = (P.toKPresheafPushforwardIso f hf).inv :=
  (rfl)

end Presheaf

namespace Sheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] [HasColimitsOfSize.{w, w} C]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(CategoryTheory.forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (CategoryTheory.forget C)]
  [PreservesFilteredColimitsOfSize.{w, w} (CategoryTheory.forget C)] {X Y : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  (f : X ⟶ Y) (hf : IsProperMap f)

/-- **Pushforward commutes with the equivalence of sheaves and K-sheaves** (Pardon,
Definition A.3.4). For a proper map `f : X ⟶ Y` of locally compact Hausdorff spaces, pushing a
sheaf forward along `f` and then taking its K-sheaf is, naturally, taking its K-sheaf and then
pushing that forward along `f`. -/
noncomputable def pushforwardSheafEquivKSheafFunctorIso :
    pushforward C f ⋙ (sheafEquivKSheaf C Y).functor ≅
      (sheafEquivKSheaf C X).functor ⋙ KSheaf.pushforward f hf :=
  NatIso.ofComponents
    (fun P ↦ ObjectProperty.isoMk _ (Presheaf.toKPresheafPushforwardIso f hf P.obj))
    fun φ ↦ ObjectProperty.hom_ext _
      ((Presheaf.pushforwardToKPresheafFunctorIso f hf).hom.naturality φ.hom)

@[simp]
theorem pushforwardSheafEquivKSheafFunctorIso_hom_app_hom (P : Sheaf C X) :
    ((pushforwardSheafEquivKSheafFunctorIso f hf).hom.app P).hom =
      (Presheaf.toKPresheafPushforwardIso f hf P.obj).hom :=
  (rfl)

@[simp]
theorem pushforwardSheafEquivKSheafFunctorIso_inv_app_hom (P : Sheaf C X) :
    ((pushforwardSheafEquivKSheafFunctorIso f hf).inv.app P).hom =
      (Presheaf.toKPresheafPushforwardIso f hf P.obj).inv :=
  (rfl)

end Sheaf

end TopCat
