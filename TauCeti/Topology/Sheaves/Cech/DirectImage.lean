/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.Cech.LongExactSequence
public import TauCeti.Topology.Sheaves.Functors
import TauCeti.Topology.Sheaves.ConnectedFibers
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Godement.Basic

/-!
# Čech cohomology of direct and inverse images

Let `f : X ⟶ Y` be a continuous map. A morphism `α : P ⟶ f_* Q` induces pullback maps
`Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` of open-cover Čech cohomology (`TopCat.Hom.cechCohomologyPullback`). This file
relates them to the long exact sequence, and gives a criterion for `Hⁿ(Y, f_* G) ⟶ Hⁿ(X, G)` to be
an isomorphism which does not mention higher direct images.

* **Connecting maps.** On paracompact normal spaces, pullback commutes with the connecting maps of
  short exact sequences of sheaves of modules
  (`TopCat.Hom.cechCohomologyδ_comp_cechCohomologyPullback`).
* **Dimension shifting.** Let `X` and `Y` be compact and normal, and let `C` be a class of sheaves
  on `X` such that, for every short exact sequence `0 ⟶ G ⟶ E ⟶ Q ⟶ 0` with `G` in `C` and `E`
  flasque, the sheaf `Q` is in `C` and `f_* E ⟶ f_* Q` is an epimorphism. Then
  `Hⁿ(Y, f_* G) ⟶ Hⁿ(X, G)` is an isomorphism for all `G` in `C`
  (`TopCat.Hom.isIso_cechCohomologyPullback_of_forall_shortExact`). In degree `0` this holds for
  every sheaf. Embed `G` in its Godement sheaf `E`. Then `Hⁿ⁺¹(X, G)` is the cokernel of
  `Hⁿ(X, E) ⟶ Hⁿ(X, Q)`, and `Hⁿ⁺¹(Y, f_* G)` is that of `Hⁿ(Y, f_* E) ⟶ Hⁿ(Y, f_* Q)`, as `E` and
  `f_* E` are flasque. So degree `n + 1` for `G` follows from degree `n` for `Q`.
* **Inverse images.** For a sheaf `F`, the unit `F ⟶ f_* f⁻¹ F` induces
  `Hⁿ(Y, F) ⟶ Hⁿ(X, f⁻¹ F)`. These maps are compatible with composition
  (`TopCat.Hom.cechCohomologyPullback_unit_comp`), and for the identity they are isomorphisms
  (`TopCat.Hom.isIso_cechCohomologyPullback_id_unit`).

To verify the hypotheses of the criterion for a class `C` defined by a condition on germs, it is
useful that for a quotient `Q` of a flasque sheaf every germ of `Q` at `x` comes from a germ of
`f_* Q` at `f x` (`TopCat.Sheaf.stalkPushforward_surjective_of_isFlasque`).

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, Chapter II, for
  flasque sheaves and Čech cohomology.
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A.4, which uses pullback
  on Čech cohomology and its long exact sequence for sheaves on compact spaces.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory TauCeti.Topology

universe u

namespace TopCat.Hom

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Type u} [Ring R]

section Presheaf

variable {T : ShortComplex (Y.Presheaf (ModuleCat.{u} R))}
  {S : ShortComplex (X.Presheaf (ModuleCat.{u} R))}

/-- `TopCat.Hom.cechCohomologyδ_comp_cechCohomologyPullback` for short exact sequences of presheaves
of modules on arbitrary spaces. -/
private theorem cechCohomologyδ_comp_cechCohomologyPullback_of_presheaf (hT : T.ShortExact)
    (hS : S.ShortExact)
    (τ₁ : T.X₁ ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₁)
    (τ₂ : T.X₂ ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₂)
    (τ₃ : T.X₃ ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₃)
    (h₁₂ : T.f ≫ τ₂ = τ₁ ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map S.f)
    (h₂₃ : T.g ≫ τ₃ = τ₂ ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map S.g)
    (n : ℕ) :
    TauCeti.CategoryTheory.cechCohomologyδ (S := T) PointOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) (fun U : PointOpenCover Y ↦ hT.map_of_exact (cechComplexFunctor U.opens))
        n ≫ cechCohomologyPullback f (n + 1) τ₁ =
      cechCohomologyPullback f n τ₃ ≫
        TauCeti.CategoryTheory.cechCohomologyδ (S := S) PointOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h)
          (fun U : PointOpenCover X ↦ hS.map_of_exact (cechComplexFunctor U.opens)) n := by
  refine cechCohomology_obj_hom_ext fun U ↦ ?_
  let fU : Y → Opens X := fun i ↦ (Opens.map f).obj (U.opens i)
  have hfU : IsOpenCover fU := U.isOpenCover.comap f.hom
  have hTU := hT.map_of_exact (cechComplexFunctor U.opens)
  have hSU := hS.map_of_exact (cechComplexFunctor fU)
  let ψ : T.map (cechComplexFunctor U.opens) ⟶ S.map (cechComplexFunctor fU) :=
    { τ₁ := Functor.cechComplexPullbackAlong (Opens.map f) U.opens S.X₁
        (fun _ _ ↦ inferInstance) τ₁
      τ₂ := Functor.cechComplexPullbackAlong (Opens.map f) U.opens S.X₂
        (fun _ _ ↦ inferInstance) τ₂
      τ₃ := Functor.cechComplexPullbackAlong (Opens.map f) U.opens S.X₃
        (fun _ _ ↦ inferInstance) τ₃
      comm₁₂ := (Functor.cechComplexPullbackAlong_naturality (Opens.map f) U.opens S.X₁
        (fun _ _ ↦ inferInstance) τ₁ τ₂ T.f S.f h₁₂).symm
      comm₂₃ := (Functor.cechComplexPullbackAlong_naturality (Opens.map f) U.opens S.X₂
        (fun _ _ ↦ inferInstance) τ₂ τ₃ T.g S.g h₂₃).symm }
  have h₁ := HomologicalComplex.HomologySequence.δ_naturality ψ hTU hSU n (n + 1) rfl
  have h₂ : hSU.δ n (n + 1) rfl ≫ (toCechCohomology (ModuleCat.{u} R) (n + 1) fU hfU).app S.X₁ =
      (toCechCohomology (ModuleCat.{u} R) n fU hfU).app S.X₃ ≫
        TauCeti.CategoryTheory.cechCohomologyδ (S := S) PointOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h)
          (fun U : PointOpenCover X ↦ hS.map_of_exact (cechComplexFunctor U.opens)) n := by
    rw [toCechCohomology_def, toCechCohomology_def]
    exact TauCeti.CategoryTheory.δ_comp_toCechCohomology_app (S := S)
      PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
      (fun W : PointOpenCover X ↦ hS.map_of_exact (cechComplexFunctor W.opens))
      (FormalCoproduct.mk Y fU) (PointOpenCover.exists_refinement fU hfU) hSU n
  have h₃ := toCechCohomology_app_comp_cechCohomologyPullback f (n + 1) τ₁ U.opens U.isOpenCover
  have h₄ := toCechCohomology_app_comp_cechCohomologyPullback f n τ₃ U.opens U.isOpenCover
  rw [toCechCohomology_opens] at h₃ h₄
  refine (cechCohomologyι_app_δ_assoc PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun U : PointOpenCover Y ↦ hT.map_of_exact (cechComplexFunctor U.opens)) n U _).trans ?_
  refine (_ ≫= h₃).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (h₁ =≫ _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (_ ≫= h₂).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (h₄.symm =≫ _).trans (Category.assoc _ _ _)

end Presheaf

section Sheaf

variable {T : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R))}
  {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}
  [ParacompactSpace X] [NormalSpace X] [ParacompactSpace Y] [NormalSpace Y]

/-- **Pullback commutes with the connecting maps.** Let `0 ⟶ T₁ ⟶ T₂ ⟶ T₃ ⟶ 0` and
`0 ⟶ S₁ ⟶ S₂ ⟶ S₃ ⟶ 0` be short exact sequences of sheaves of modules on the paracompact normal
spaces `Y` and `X`, and let `τᵢ : Tᵢ ⟶ f_* Sᵢ` be morphisms compatible with the maps of the
sequences. Then the square of the connecting maps `Hⁿ(Y, T₃) ⟶ Hⁿ⁺¹(Y, T₁)` and
`Hⁿ(X, S₃) ⟶ Hⁿ⁺¹(X, S₁)` and the pullback maps induced by `τ₃` and `τ₁` commutes. -/
@[reassoc]
theorem cechCohomologyδ_comp_cechCohomologyPullback (hT : T.ShortExact) (hS : S.ShortExact)
    (τ₁ : T.X₁.obj ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₁.obj)
    (τ₂ : T.X₂.obj ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₂.obj)
    (τ₃ : T.X₃.obj ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₃.obj)
    (h₁₂ : T.f.hom ≫ τ₂ = τ₁ ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map S.f.hom)
    (h₂₃ : T.g.hom ≫ τ₃ = τ₂ ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map S.g.hom)
    (n : ℕ) :
    hT.cechCohomologyδ n ≫ cechCohomologyPullback f (n + 1) τ₁ =
      cechCohomologyPullback f n τ₃ ≫ hS.cechCohomologyδ n := by
  have := hT.mono_f
  have := hS.mono_f
  have : Mono T.f.hom := (sheafToPresheaf _ _).map_mono T.f
  have : Mono S.f.hom := (sheafToPresheaf _ _).map_mono S.f
  -- the connecting maps are computed on the presheaf cokernels `T₂ / T₁` and `S₂ / S₁`
  have hK : (ShortComplex.mk T.f.hom (cokernel.π T.f.hom) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel T.f.hom }
  have hK' : (ShortComplex.mk S.f.hom (cokernel.π S.f.hom) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel S.f.hom }
  let c := cokernel.desc T.f.hom T.g.hom (T.map (sheafToPresheaf _ _)).zero
  let c' := cokernel.desc S.f.hom S.g.hom (S.map (sheafToPresheaf _ _)).zero
  have hc : cokernel.π T.f.hom ≫ c = T.g.hom := cokernel.π_desc _ _ _
  have hc' : cokernel.π S.f.hom ≫ c' = S.g.hom := cokernel.π_desc _ _ _
  let κ : cokernel T.f.hom ⟶
      (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj (cokernel S.f.hom) :=
    cokernel.desc T.f.hom
      (τ₂ ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map (cokernel.π S.f.hom)) (by
      rw [← Category.assoc, h₁₂, Category.assoc, ← Functor.map_comp, cokernel.condition]
      ext U : 2
      exact comp_zero)
  have hκ : cokernel.π T.f.hom ≫ κ =
      τ₂ ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map (cokernel.π S.f.hom) :=
    cokernel.π_desc _ _ _
  have hκc : c ≫ τ₃ = κ ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).map c' := by
    rw [← cancel_epi (cokernel.π T.f.hom), reassoc_of% hc, reassoc_of% hκ, h₂₃,
      ← Functor.map_comp, hc']
  have h₁ := cechCohomologyδ_comp_cechCohomologyPullback_of_presheaf f hK hK' τ₁ τ₂ κ h₁₂ hκ n
  have h₂ := hT.cechCohomologyδ_naturality_of_presheaf hK
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := c, comm₁₂ := by simp, comm₂₃ := by simp [hc] } n
  have h₃ := hS.cechCohomologyδ_naturality_of_presheaf hK'
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := c', comm₁₂ := by simp, comm₂₃ := by simp [hc'] } n
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h₂ h₃
  have h₄ : cechCohomologyPullback f n (c ≫ τ₃) =
      cechCohomologyPullback f n κ ≫ (cechCohomology X (ModuleCat.{u} R) n).map c' := by
    have := cechCohomologyPullback_naturality f n κ (c ≫ τ₃) (𝟙 _) c' (by rw [hκc]; simp)
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at this
  have : IsIso ((cechCohomology Y (ModuleCat.{u} R) n).map c) :=
    hT.isIso_cechCohomology_map_cokernelDesc n
  rw [← cancel_epi ((cechCohomology Y (ModuleCat.{u} R) n).map c),
    cechCohomology_map_comp_cechCohomologyPullback_assoc, h₄, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((h₂.symm =≫ _).trans (h₁.trans (_ ≫= h₃)))

end Sheaf

/-- Whether pullback `Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` along `f` is an isomorphism depends on the coefficient
morphism `P ⟶ f_* Q` only up to isomorphism. -/
private theorem isIso_cechCohomologyPullback_of_id {n : ℕ} {P : Y.Presheaf (ModuleCat.{u} R)}
    {Q : X.Presheaf (ModuleCat.{u} R)}
    (h : IsIso (cechCohomologyPullback f n
      (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q))))
    (α : P ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q) [IsIso α] :
    IsIso (cechCohomologyPullback f n α) := by
  rw [← Category.comp_id α, ← cechCohomology_map_comp_cechCohomologyPullback]
  infer_instance

/-- The case `α = 𝟙` of `TopCat.Hom.isIso_cechCohomologyPullback_zero`. -/
private theorem isIso_cechCohomologyPullback_zero_id (Q : X.Sheaf (ModuleCat.{u} R)) :
    IsIso (cechCohomologyPullback f 0
      (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q.obj))) := by
  let U : PointOpenCover Y := default
  let fU : Y → Opens X := fun i ↦ (Opens.map f).obj (U.opens i)
  have hfU : IsOpenCover fU := U.isOpenCover.comap f.hom
  have h₁ := toCechCohomology_app_comp_cechCohomologyPullback f 0
    (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q.obj)) U.opens U.isOpenCover
  have : IsIso ((toCechCohomology (ModuleCat.{u} R) 0 U.opens U.isOpenCover).app
      ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q.obj)) :=
    isIso_toCechCohomology_app_zero _ U.opens U.isOpenCover
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj Q)
  have h₂ : IsIso ((toCechCohomology (ModuleCat.{u} R) 0 fU hfU).app Q.obj) :=
    isIso_toCechCohomology_app_zero _ fU hfU Q
  -- on a fixed cover, the pullback of Čech complexes along the identity is an isomorphism
  have h₃ : IsIso (Functor.cechComplexPullbackAlong (Opens.map f) U.opens Q.obj
      (fun _ _ ↦ inferInstance)
      (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q.obj))) :=
    have : IsIso ((cechComplexFunctor U.opens).map
        (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q.obj))) :=
      Functor.map_isIso _ _
    Functor.isIso_cechComplexPullbackAlong (Opens.map f) U.opens Q.obj _ _
  have : IsIso ((toCechCohomology (ModuleCat.{u} R) 0 U.opens U.isOpenCover).app _ ≫
      cechCohomologyPullback f 0
        (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q.obj))) := by
    rw [h₁]
    exact IsIso.comp_isIso' inferInstance h₂
  exact IsIso.of_isIso_comp_left
    ((toCechCohomology (ModuleCat.{u} R) 0 U.opens U.isOpenCover).app _) _

/-- In degree `0`, pullback `H⁰(Y, P) ⟶ H⁰(X, Q)` along any map `f` is an isomorphism for a sheaf
`Q` and an isomorphism `P ≅ f_* Q`: both sides are the global sections of `Q`. -/
theorem isIso_cechCohomologyPullback_zero {P : Y.Presheaf (ModuleCat.{u} R)}
    (Q : X.Sheaf (ModuleCat.{u} R))
    (α : P ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q.obj) [IsIso α] :
    IsIso (cechCohomologyPullback f 0 α) :=
  isIso_cechCohomologyPullback_of_id f (isIso_cechCohomologyPullback_zero_id f Q) α

section InverseImage

variable {Z : TopCat.{u}}

/-- **Pullback of inverse images along a composite.** Let `g : X ⟶ Y` be a map of spaces over `Z`,
with structure maps `h` and `f`, and let `F` be a sheaf on `Z`. Then
`Hⁿ(Z, F) ⟶ Hⁿ(Y, f⁻¹ F) ⟶ Hⁿ(X, h⁻¹ F)` is the pullback map of `h`. -/
@[reassoc]
theorem cechCohomologyPullback_unit_comp {g : X ⟶ Y} {f : Y ⟶ Z} {h : X ⟶ Z} (w : g ≫ f = h)
    (F : Z.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    cechCohomologyPullback f n
        ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app F).hom ≫
      cechCohomologyPullback g n (TopCat.Sheaf.pullbackToPushforwardOfCompEq w F).hom =
    cechCohomologyPullback h n
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) h).unit.app F).hom := by
  subst w
  refine (cechCohomologyPullback_comp g n
    (TopCat.Sheaf.pullbackToPushforwardOfCompEq (f := g) (g := f) rfl F).hom f
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).unit.app F).hom).symm.trans ?_
  congr 1
  refine NatTrans.ext (funext fun U ↦ ?_)
  refine (_ ≫= Category.comp_id _).trans ?_
  exact (TopCat.Sheaf.unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app
    (f := g) (g := f) rfl F U.unop).trans
      ((_ ≫= CategoryTheory.Functor.map_id _ _).trans (Category.comp_id _))

/-- Pullback `Hⁿ(X, F) ⟶ Hⁿ(X, (𝟙 X)⁻¹ F)` along the identity is an isomorphism. -/
theorem isIso_cechCohomologyPullback_id_unit (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    IsIso (cechCohomologyPullback (𝟙 X) n
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) (𝟙 X)).unit.app F).hom) := by
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) (𝟙 X)).unit.app F
  let G := ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 X)).obj F).obj
  have : IsIso η := TopCat.Sheaf.isIso_pullbackPushforwardAdjunction_unit_app_of_isClosedMap _ (𝟙 X)
    IsClosedMap.id (fun x ↦ by simpa using isConnected_singleton (x := x)) F
  have hη : IsIso η.hom := (sheafToPresheaf _ _).map_isIso η
  let β : F.obj ⟶ G := η.hom ≫ (TopCat.Presheaf.Pushforward.id G).hom
  have hβ : IsIso β := IsIso.comp_isIso' hη (TopCat.Presheaf.Pushforward.id G).isIso_hom
  have h : cechCohomologyPullback (𝟙 X) n η.hom =
      (cechCohomology X (ModuleCat.{u} R) n).map β := by
    have := cechCohomology_map_comp_cechCohomologyPullback (𝟙 X) n
      (TopCat.Presheaf.Pushforward.id G).inv β
    rw [cechCohomologyPullback_id, Category.comp_id] at this
    exact (this.trans (congrArg (cechCohomologyPullback (𝟙 X) n) ((Category.assoc _ _ _).trans
      ((_ ≫= (TopCat.Presheaf.Pushforward.id G).hom_inv_id).trans (Category.comp_id _))))).symm
  exact h ▸ Functor.map_isIso _ β

end InverseImage

section DimensionShift

variable {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}
  [CompactSpace X] [NormalSpace X] [CompactSpace Y] [NormalSpace Y]

/-- The induction step of `TopCat.Hom.isIso_cechCohomologyPullback_of_forall_shortExact`: if `S.X₂`
is flasque and `f_* S.X₂ ⟶ f_* S.X₃` is an epimorphism, then pullback along `f` is an isomorphism in
degree `n + 1` for `S.X₁` if it is one in degree `n` for `S.X₃`. -/
private theorem isIso_cechCohomologyPullback_succ (hS : S.ShortExact)
    [TopCat.Presheaf.IsFlasque S.X₂.obj]
    (h : Epi ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map S.g)) (n : ℕ)
    [IsIso (cechCohomologyPullback f n
      (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₃.obj)))] :
    IsIso (cechCohomologyPullback f (n + 1)
      (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₁.obj))) := by
  -- the direct image of the sequence is short exact, as `f_*` is a right adjoint
  have := hS.mono_f
  have : (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f).isRightAdjoint
  have hT : (S.map (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f)).ShortExact :=
    .mk' (hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance)
      (Functor.map_mono (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f) S.f) h
  have hTf : TopCat.Presheaf.IsFlasque
      (S.map (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f)).X₂.obj :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque S.X₂.obj f
  have := hS.epi_cechCohomologyδ_of_isFlasque n
  have := hT.epi_cechCohomologyδ_of_isFlasque n
  have hpull : Epi (cechCohomologyPullback f n
      (𝟙 ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj S.X₂.obj))) := by
    obtain _ | n := n
    · have := isIso_cechCohomologyPullback_zero_id f S.X₂
      infer_instance
    · exact ⟨fun _ _ _ ↦ (isZero_cechCohomology_succ_of_isFlasque S.X₂ n).eq_of_src _ _⟩
  have hsq := cechCohomologyδ_comp_cechCohomologyPullback f hT hS (𝟙 _) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) n
  let φ : ShortComplex.mk _ _ (hT.cechCohomology_comp_δ n) ⟶
      ShortComplex.mk _ _ (hS.cechCohomology_comp_δ n) :=
    { τ₁ := cechCohomologyPullback f n (𝟙 _)
      τ₂ := cechCohomologyPullback f n (𝟙 _)
      τ₃ := cechCohomologyPullback f (n + 1) (𝟙 _)
      comm₁₂ := (cechCohomologyPullback_naturality f n _ _ _ S.g.hom
        ((Category.comp_id _).trans (Category.id_comp _).symm)).symm
      comm₂₃ := hsq.symm }
  have : Mono φ.τ₃ := ShortComplex.mono_of_epi_of_epi_of_mono φ (hS.cechCohomology_exact₃ n)
    (inferInstanceAs (Epi (hT.cechCohomologyδ n))) hpull
    (inferInstanceAs (Mono (cechCohomologyPullback f n (𝟙 _))))
  have : Epi φ.τ₃ := by
    have : Epi (hT.cechCohomologyδ n ≫ φ.τ₃) := by
      rw [show hT.cechCohomologyδ n ≫ φ.τ₃ = φ.τ₂ ≫ hS.cechCohomologyδ n from hsq]
      exact @epi_comp _ _ _ _ _ φ.τ₂ (inferInstanceAs (Epi (cechCohomologyPullback f n (𝟙 _)))) _ _
    exact epi_of_epi (hT.cechCohomologyδ n) φ.τ₃
  exact isIso_of_mono_of_epi φ.τ₃

/-- **Dimension shifting for direct images.** Let `f : X ⟶ Y` be a map of compact normal spaces, and
let `C` be a class of sheaves of modules on `X` such that, for every short exact sequence
`0 ⟶ S₁ ⟶ S₂ ⟶ S₃ ⟶ 0` with `S₁` in `C` and `S₂` flasque, the sheaf `S₃` is in `C` and
`f_* S₂ ⟶ f_* S₃` is an epimorphism. Then for `G` in `C` and an isomorphism `P ≅ f_* G`, pullback
`Hⁿ(Y, P) ⟶ Hⁿ(X, G)` is an isomorphism in every degree. -/
theorem isIso_cechCohomologyPullback_of_forall_shortExact
    (C : ObjectProperty (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hC : ∀ S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} R)), S.ShortExact → TopCat.Presheaf.IsFlasque S.X₂.obj → C S.X₁ →
        C S.X₃ ∧ Epi ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map S.g))
    (n : ℕ) (G : X.Sheaf (ModuleCat.{u} R)) (hG : C G) {P : Y.Presheaf (ModuleCat.{u} R)}
    (α : P ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj G.obj) [IsIso α] :
    IsIso (cechCohomologyPullback f n α) := by
  refine isIso_cechCohomologyPullback_of_id f ?_ α
  clear! α
  induction n generalizing G with
  | zero => exact isIso_cechCohomologyPullback_zero_id f G
  | succ n ih =>
    let S := ShortComplex.mk ((toGodement (ModuleCat.{u} R) X).app G) (cokernel.π _)
      (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have hS₂ : TopCat.Presheaf.IsFlasque S.X₂.obj := isFlasque_godement_obj _ _ G
    obtain ⟨hQ, he⟩ := hC S hS hS₂ hG
    have := ih _ hQ
    exact isIso_cechCohomologyPullback_succ f hS he n

end DimensionShift

end TopCat.Hom

namespace TopCat.Sheaf

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Type u} [Ring R]

/-- Let `E ⟶ Q` be an epimorphism of sheaves on `X` with `E` flasque, and let `f : X ⟶ Y`. Then
every germ of `Q` at `x` comes from a germ of `f_* Q` at `f x`: it is the germ of a global
section. -/
theorem stalkPushforward_surjective_of_isFlasque
    {E Q : CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
    (g : E ⟶ Q) [Epi g] [TopCat.Presheaf.IsFlasque E.obj] (x : X) :
    Function.Surjective (TopCat.Presheaf.stalkPushforward (ModuleCat.{u} R) f Q.obj x) := by
  intro c
  obtain ⟨N, hxN, q, rfl⟩ := TopCat.Presheaf.exists_germ_eq Q.obj c
  obtain ⟨N', -, hxN', hN', e, he⟩ := exists_mem_lift_of_epi (B := Set.univ)
    (fun V _ x hx ↦ ⟨V, Set.mem_univ _, hx, le_rfl⟩) g q x hxN
  have := TopCat.Presheaf.IsFlasque.epi (F := E.obj) (homOfLE (le_top : N' ≤ ⊤)).op
  -- extend the local lift `e` to a global section `e'` of the flasque sheaf `E`
  obtain ⟨e', rfl⟩ := (ModuleCat.epi_iff_surjective _).1 this e
  let q' : ToType (Q.obj.obj (op ⊤)) := g.hom.app (op ⊤) e'
  refine ⟨TopCat.Presheaf.germ ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj Q.obj) ⊤
    (f x) (Opens.mem_top _) q', ?_⟩
  refine (ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{u} R) f
    Q.obj ⊤ x (Opens.mem_top _)) q').trans ?_
  refine (TopCat.Presheaf.germ_res_apply Q.obj (homOfLE le_top) x hxN' q').symm.trans ?_
  refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply Q.obj (homOfLE hN') x hxN' q)
  exact congrArg _ ((ConcreteCategory.congr_hom
    (g.hom.naturality (homOfLE (le_top : N' ≤ ⊤)).op) e').symm.trans he)

end TopCat.Sheaf
