/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.Cech.LongExactSequence
public import TauCeti.Topology.Sheaves.Functors
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.Four
import TauCeti.Topology.Sheaves.ConnectedFibers

/-!
# Čech cohomology of direct and inverse images

Let `f : X ⟶ Y` be a continuous map. A morphism `α : P ⟶ f_* Q` induces pullback maps
`Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` of open-cover Čech cohomology (`TopCat.Hom.cechCohomologyPullback`). This file
relates them to the long exact sequence, and gives a criterion for `Hⁿ(Y, f_* G) ⟶ Hⁿ(X, G)` to be
an isomorphism which does not mention higher direct images.

* **Connecting maps.** Pullback commutes with the connecting maps of short exact sequences of
  presheaves of modules (`TopCat.Hom.cechCohomologyδ_comp_cechCohomologyPullback_of_presheaf`),
  and, on paracompact normal spaces, with those of short exact sequences of sheaves of modules
  (`TopCat.Hom.cechCohomologyδ_comp_cechCohomologyPullback`).
* **Degree zero.** For a sheaf `Q` on `X`, pullback `H⁰(Y, f_* Q) ⟶ H⁰(X, Q)` is an isomorphism, as
  both sides are the global sections of `Q` (`TopCat.Hom.isIso_cechCohomologyPullback_zero`).
* **Dimension shifting.** Let `X` and `Y` be compact and normal, and let `C` be a class of sheaves
  on `X` such that every `G` in `C` embeds in a flasque sheaf `E` with quotient `Q` in `C` and
  `f_* E ⟶ f_* Q` an epimorphism. Then `Hⁿ(Y, f_* G) ⟶ Hⁿ(X, G)` is an isomorphism for all `G` in
  `C` (`TopCat.Hom.isIso_cechCohomologyPullback_of_forall_shortExact`). Indeed `Hⁿ⁺¹(X, G)` is the
  cokernel of `Hⁿ(X, E) ⟶ Hⁿ(X, Q)`, and `Hⁿ⁺¹(Y, f_* G)` is that of `Hⁿ(Y, f_* E) ⟶ Hⁿ(Y, f_* Q)`,
  as `E` and `f_* E` are flasque. So degree `n + 1` for `G` follows from degree `n` for `Q`.
* **Inverse images.** For a sheaf `F`, the unit `F ⟶ f_* f⁻¹ F` induces
  `Hⁿ(Y, F) ⟶ Hⁿ(X, f⁻¹ F)`. These maps are compatible with composition
  (`TopCat.Hom.cechCohomologyPullback_unit_comp`), and for the identity they are isomorphisms
  (`TopCat.Sheaf.isIso_cechCohomologyPullback_id_unit`).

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

universe u v w

namespace TopCat.Hom

section Modules

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Type u} [Ring R]

section Presheaf

variable {T : ShortComplex (Y.Presheaf (ModuleCat.{u} R))}
  {S : ShortComplex (X.Presheaf (ModuleCat.{u} R))}

/-- **Pullback commutes with the connecting maps, for presheaves.** Let `0 ⟶ T₁ ⟶ T₂ ⟶ T₃ ⟶ 0` and
`0 ⟶ S₁ ⟶ S₂ ⟶ S₃ ⟶ 0` be short exact sequences of presheaves of modules on `Y` and `X`, and let
`τᵢ : Tᵢ ⟶ f_* Sᵢ` be morphisms compatible with the maps of the sequences. Then the square of the
connecting maps `Hⁿ(Y, T₃) ⟶ Hⁿ⁺¹(Y, T₁)` and `Hⁿ(X, S₃) ⟶ Hⁿ⁺¹(X, S₁)` and the pullback maps
induced by `τ₃` and `τ₁` commutes. -/
@[reassoc]
theorem cechCohomologyδ_comp_cechCohomologyPullback_of_presheaf (hT : T.ShortExact)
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
    TauCeti.cokernelSequence_shortExact T.f.hom
  have hK' : (ShortComplex.mk S.f.hom (cokernel.π S.f.hom) (cokernel.condition _)).ShortExact :=
    TauCeti.cokernelSequence_shortExact S.f.hom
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

end Modules

section DegreeZero

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A]
  [HasZeroObject A] {X Y : TopCat.{u}} [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover Y) A] (f : X ⟶ Y)

omit [HasZeroObject A] in
/-- Whether pullback `Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` along `f` is an isomorphism depends on the coefficient
morphism `P ⟶ f_* Q` only up to isomorphism. -/
private theorem isIso_cechCohomologyPullback_of_id {n : ℕ} {P : Y.Presheaf A} {Q : X.Presheaf A}
    (h : IsIso (cechCohomologyPullback f n (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q))))
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] :
    IsIso (cechCohomologyPullback f n α) := by
  rw [← Category.comp_id α, ← cechCohomology_map_comp_cechCohomologyPullback]
  infer_instance

/-- The case `α = 𝟙` of `TopCat.Hom.isIso_cechCohomologyPullback_zero`. -/
private theorem isIso_cechCohomologyPullback_zero_id (Q : X.Sheaf A) :
    IsIso (cechCohomologyPullback f 0 (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj))) := by
  let U : PointOpenCover Y := default
  let fU : Y → Opens X := fun i ↦ (Opens.map f).obj (U.opens i)
  have hfU : IsOpenCover fU := U.isOpenCover.comap f.hom
  have h₁ := toCechCohomology_app_comp_cechCohomologyPullback f 0
    (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj)) U.opens U.isOpenCover
  have : IsIso ((toCechCohomology A 0 U.opens U.isOpenCover).app
      ((TopCat.Presheaf.pushforward A f).obj Q.obj)) :=
    isIso_toCechCohomology_app_zero _ U.opens U.isOpenCover ((TopCat.Sheaf.pushforward A f).obj Q)
  have h₂ : IsIso ((toCechCohomology A 0 fU hfU).app Q.obj) :=
    isIso_toCechCohomology_app_zero _ fU hfU Q
  -- on a fixed cover, the pullback of Čech complexes along the identity is an isomorphism
  have h₃ : IsIso (Functor.cechComplexPullbackAlong (Opens.map f) U.opens Q.obj
      (fun _ _ ↦ inferInstance) (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj))) :=
    have : IsIso ((cechComplexFunctor U.opens).map
        (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj))) :=
      Functor.map_isIso _ _
    Functor.isIso_cechComplexPullbackAlong (Opens.map f) U.opens Q.obj _ _
  have : IsIso ((toCechCohomology A 0 U.opens U.isOpenCover).app _ ≫
      cechCohomologyPullback f 0 (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj))) := by
    rw [h₁]
    exact IsIso.comp_isIso' inferInstance h₂
  exact IsIso.of_isIso_comp_left ((toCechCohomology A 0 U.opens U.isOpenCover).app _) _

/-- In degree `0`, pullback `H⁰(Y, P) ⟶ H⁰(X, Q)` along any map `f` is an isomorphism for a sheaf
`Q` and an isomorphism `P ≅ f_* Q`: both sides are the global sections of `Q`. -/
theorem isIso_cechCohomologyPullback_zero {P : Y.Presheaf A} (Q : X.Sheaf A)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q.obj) [IsIso α] :
    IsIso (cechCohomologyPullback f 0 α) :=
  isIso_cechCohomologyPullback_of_id f (isIso_cechCohomologyPullback_zero_id f Q) α

end DegreeZero

section DimensionShift

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Type u} [Ring R]
  {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}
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
  let φ : ShortComplex.mk _ _ (hT.cechCohomology_comp_δ n) ⟶
      ShortComplex.mk _ _ (hS.cechCohomology_comp_δ n) :=
    { τ₁ := cechCohomologyPullback f n (𝟙 _)
      τ₂ := cechCohomologyPullback f n (𝟙 _)
      τ₃ := cechCohomologyPullback f (n + 1) (𝟙 _)
      comm₁₂ := (cechCohomologyPullback_naturality f n _ _ _ S.g.hom
        ((Category.comp_id _).trans (Category.id_comp _).symm)).symm
      comm₂₃ := (cechCohomologyδ_comp_cechCohomologyPullback f hT hS (𝟙 _) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) n).symm }
  have : Epi φ.τ₁ := hpull
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (cechCohomologyPullback f n (𝟙 _)))
  have : Epi (ShortComplex.mk _ _ (hT.cechCohomology_comp_δ n)).g :=
    inferInstanceAs (Epi (hT.cechCohomologyδ n))
  have : Epi (ShortComplex.mk _ _ (hS.cechCohomology_comp_δ n)).g :=
    inferInstanceAs (Epi (hS.cechCohomologyδ n))
  exact ShortComplex.isIso_τ₃_of_epi_of_isIso φ (hS.cechCohomology_exact₃ n)

/-- **Dimension shifting for direct images.** Let `f : X ⟶ Y` be a map of compact normal spaces, and
let `C` be a class of sheaves of modules on `X` such that every `G` in `C` is the first term of a
short exact sequence `0 ⟶ G ⟶ E ⟶ Q ⟶ 0` with `E` flasque, `Q` in `C` and `f_* E ⟶ f_* Q` an
epimorphism. Then for `G` in `C` and an isomorphism `P ≅ f_* G`, pullback `Hⁿ(Y, P) ⟶ Hⁿ(X, G)` is
an isomorphism in every degree. -/
theorem isIso_cechCohomologyPullback_of_forall_shortExact
    (C : ObjectProperty (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hC : ∀ G, C G → ∃ (E Q : CategoryTheory.Sheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} R)) (i : G ⟶ E) (π : E ⟶ Q) (w : i ≫ π = 0),
        (ShortComplex.mk i π w).ShortExact ∧ TopCat.Presheaf.IsFlasque E.obj ∧ C Q ∧
          Epi ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map π))
    (n : ℕ) (G : X.Sheaf (ModuleCat.{u} R)) (hG : C G) {P : Y.Presheaf (ModuleCat.{u} R)}
    (α : P ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f).obj G.obj) [IsIso α] :
    IsIso (cechCohomologyPullback f n α) := by
  refine isIso_cechCohomologyPullback_of_id f ?_ α
  clear! α
  induction n generalizing G with
  | zero => exact isIso_cechCohomologyPullback_zero_id f G
  | succ n ih =>
    obtain ⟨E, Q, i, π, w, hS, hE, hQ, he⟩ := hC G hG
    have := ih Q hQ
    exact isIso_cechCohomologyPullback_succ (S := ShortComplex.mk i π w) f hS he n

end DimensionShift

section InverseImage

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] [Preadditive A] [CategoryWithHomology A]
  {X Y Z : TopCat.{u}}

/-- **Pullback of inverse images along a composite.** Let `g : X ⟶ Y` be a map of spaces over `Z`,
with structure maps `h` and `f`, and let `F` be a sheaf on `Z`. Then
`Hⁿ(Z, F) ⟶ Hⁿ(Y, f⁻¹ F) ⟶ Hⁿ(X, h⁻¹ F)` is the pullback map of `h`. -/
@[reassoc]
theorem cechCohomologyPullback_unit_comp {g : X ⟶ Y} {f : Y ⟶ Z} {h : X ⟶ Z} (w : g ≫ f = h)
    (F : Z.Sheaf A) (n : ℕ) :
    cechCohomologyPullback f n ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F).hom ≫
      cechCohomologyPullback g n (TopCat.Sheaf.pullbackToPushforwardOfCompEq w F).hom =
    cechCohomologyPullback h n
      ((TopCat.Sheaf.pullbackPushforwardAdjunction A h).unit.app F).hom := by
  subst w
  refine (cechCohomologyPullback_comp g n
    (TopCat.Sheaf.pullbackToPushforwardOfCompEq (f := g) (g := f) rfl F).hom f
    ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).unit.app F).hom).symm.trans ?_
  congr 1
  refine NatTrans.ext (funext fun U ↦ ?_)
  refine (_ ≫= Category.comp_id _).trans ?_
  exact (TopCat.Sheaf.unit_app_hom_app_comp_pullbackToPushforwardOfCompEq_hom_app
    (f := g) (g := f) rfl F U.unop).trans
      ((_ ≫= CategoryTheory.Functor.map_id _ _).trans (Category.comp_id _))

end InverseImage

end TopCat.Hom

namespace TopCat.Sheaf

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] [Preadditive A] [CategoryWithHomology A]
  {X : TopCat.{u}}

/-- Pullback `Hⁿ(X, F) ⟶ Hⁿ(X, (𝟙 X)⁻¹ F)` along the identity is an isomorphism. -/
theorem isIso_cechCohomologyPullback_id_unit (F : X.Sheaf A) (n : ℕ) :
    IsIso ((𝟙 X : X ⟶ X).cechCohomologyPullback n
      ((pullbackPushforwardAdjunction A (𝟙 X)).unit.app F).hom) := by
  let η := (pullbackPushforwardAdjunction A (𝟙 X)).unit.app F
  let G := ((pullback A (𝟙 X)).obj F).obj
  have : IsIso η := isIso_pullbackPushforwardAdjunction_unit_app_of_isClosedMap _ (𝟙 X)
    IsClosedMap.id (fun x ↦ by simpa using isConnected_singleton (x := x)) F
  have : IsIso η.hom := (sheafToPresheaf _ _).map_isIso η
  -- up to `𝟙_* G ≅ G`, the coefficient morphism is the isomorphism `η`, and pullback along `𝟙 X`
  -- with coefficients `G ≅ 𝟙_* G` is the identity
  have h : η.hom = (η.hom ≫ (TopCat.Presheaf.Pushforward.id G).hom) ≫
      (TopCat.Presheaf.Pushforward.id G).inv :=
    ((Category.assoc _ _ _).trans ((_ ≫= (TopCat.Presheaf.Pushforward.id G).hom_inv_id).trans
      (Category.comp_id _))).symm
  have : IsIso (η.hom ≫ (TopCat.Presheaf.Pushforward.id G).hom) :=
    IsIso.comp_isIso' this (TopCat.Presheaf.Pushforward.id G).isIso_hom
  rw [h, ← TopCat.Hom.cechCohomology_map_comp_cechCohomologyPullback,
    TopCat.Hom.cechCohomologyPullback_id, Category.comp_id]
  exact Functor.map_isIso _ _

end TopCat.Sheaf
