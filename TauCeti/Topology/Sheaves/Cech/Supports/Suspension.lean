/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Topology.Compactness.Paracompact
public import TauCeti.Topology.Maps.IsClosedEmbedding
public import TauCeti.Topology.Sheaves.Cech.ClosedEmbedding
public import TauCeti.Topology.Sheaves.Cech.LongExactSequence
public import TauCeti.Topology.Sheaves.Cech.Supports.OpenEmbedding
public import TauCeti.Topology.Sheaves.Functors
import TauCeti.Algebra.Homology.ShortComplex.Complement
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.Topology.Sheaves.Cech.Supports.ConnectedFibers
import TauCeti.Topology.Sheaves.Cech.Interval
import TauCeti.Topology.Sheaves.ClosedEmbedding
import TauCeti.Topology.Sheaves.Stalks.Specialization

/-!
# The suspension isomorphism for compactly supported Čech cohomology

Let `Y` be a locally compact Hausdorff space, `F` a sheaf of modules on `Y`, and
`p : Y × ℝ ⟶ Y` the projection. This file constructs the suspension isomorphism
`Hⁿ_c(Y; F) ≅ Hⁿ⁺¹_c(Y × ℝ; p⁻¹ F)`,
natural in `F` (`TauCeti.Topology.compactSupportCechCohomologySuspensionIso`), and shows that
`H⁰_c(Y × ℝ; p⁻¹ F) = 0`
(`TauCeti.Topology.isZero_compactSupportCechCohomology_zero_pullback_fst`); this vanishing holds for
every Hausdorff space `Y`. For `Y` a point these say that the compactly supported cohomology of the
line is that of a point, one degree up.

## The construction

Compactify `Y` to `Y⁺ = OnePoint Y` and the line to `EReal`, and let `F⁺` be the extension of `F` by
zero to `Y⁺`. On the compact cylinder `Y⁺ × EReal` let `G` be the inverse image of `F⁺`, and
restrict it to the two ends `Y⁺ × {⊥}` and `Y⁺ × {⊤}`. This gives a short exact sequence of sheaves
`0 ⟶ P ⟶ G ⟶ E_⊥ ⊞ E_⊤ ⟶ 0`,
where `E_⊥` and `E_⊤` are the direct images of `F⁺` from the ends. The cohomology of `G` is that of
`F⁺`, by the interval comparison `TopCat.Hom.isIso_cechCohomologyPullback_of_comp_fst_eq_id`, and
restriction to either end is an isomorphism `Hⁿ(G) ≅ Hⁿ(Y⁺; F⁺)`. So in the long exact sequence the
connecting map restricts to an isomorphism `Hⁿ(E_⊤) ≅ Hⁿ⁺¹(P)`.

The stalks of `P` vanish at the two ends, and also over the point at infinity of `Y⁺`, where the
stalk of `F⁺` is zero. So `P` is carried by the open subset `Y × ℝ` of `Y⁺ × EReal`, on which it is
`p⁻¹ F`, and its cohomology is the compactly supported cohomology of `p⁻¹ F`
(`Topology.IsOpenEmbedding.compactSupportCechCohomologyIso`).

The suspension isomorphism is the connecting map on the end `⊤`. The opposite sign would result from
the end `⊥`.

The degree-0 vanishing is proved separately, without the compactification, by
`TauCeti.Topology.isZero_compactSupportCechCohomology_zero_pullback`: the fibres `{y} × ℝ` of the
projection are connected and not compact.

## Main definitions

* `TauCeti.Topology.compactSupportCechCohomologySuspensionIso`: the natural isomorphism
  `Hⁿ_c(Y; F) ≅ Hⁿ⁺¹_c(Y × ℝ; p⁻¹ F)`.
* `TauCeti.Topology.cylinderToEnds`: the restriction `p⁻¹ F ⟶ i_⊥* F ⊞ i_⊤* F` of a sheaf on the
  cylinder `Z × EReal` to its two ends.

## Main results

* `TauCeti.Topology.compactSupportCechCohomologySuspensionIso_hom_app`: the suspension isomorphism
  is the connecting map of the restriction sequence of `TauCeti.Topology.cylinderToEnds`
  (`TauCeti.Topology.cylinderToEnds_shortExact`) on the end `⊤`, composed with the comparisons
  described above.
* `TauCeti.Topology.isZero_stalk_kernel_cylinderToEnds`: the kernel of the restriction to the ends
  of the cylinder `Y⁺ × EReal` is carried by `Y × ℝ`.
* `TauCeti.Topology.isZero_compactSupportCechCohomology_zero_pullback_fst`: there are no nonzero
  classes of degree `0` with compact support on `Y × ℝ` with coefficients in `p⁻¹ F`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, §4.3 and Appendix A.4.
* B. Iversen, *Cohomology of Sheaves*, Universitext, Springer, 1986, Chapter III.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace _root_.Topology TopCat.Presheaf

universe u

namespace TauCeti.Topology

/-! ### Sheaves on a space with two disjoint sections -/

/-- The stalk functor at `x` on sheaves of `R`-modules. -/
private abbrev stalkAt (R : Type u) [Ring R] {X : TopCat.{u}} (x : X) :
    X.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  TopCat.Sheaf.forget _ _ ⋙ stalkFunctor (ModuleCat.{u} R) x

/-- Čech cohomology of sheaves of `R`-modules. -/
private abbrev sheafCohomology (R : Type u) [Ring R] (X : TopCat.{u}) (n : ℕ) :
    X.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  TopCat.Sheaf.forget _ _ ⋙ cechCohomology X (ModuleCat.{u} R) n

/-- Two sections `i₀` and `i₁` of a map `p`, with disjoint closed images. The example used below is
the pair of ends of a cylinder. The space `X` is kept abstract, rather than a product, because
instance search on sheaves does not see through the type of points of a concrete `TopCat.of`. -/
private structure DisjointSections {X Y : TopCat.{u}} (p : X ⟶ Y) (i₀ i₁ : Y ⟶ X) : Prop where
  comp₀ : i₀ ≫ p = 𝟙 Y
  comp₁ : i₁ ≫ p = 𝟙 Y
  isClosedEmbedding₀ : IsClosedEmbedding i₀
  isClosedEmbedding₁ : IsClosedEmbedding i₁
  disjoint : Disjoint (Set.range i₀) (Set.range i₁)

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}

section Section

variable {p : X ⟶ Y} {i : Y ⟶ X}

variable (R) in
/-- The direct image of sheaves along a section `i`, written with the inverse image along `𝟙 Y` so
that it is the target of `TopCat.Sheaf.pullbackToPushforwardOfCompEq`. -/
private abbrev sectionFunctor (i : Y ⟶ X) :
    Y.Sheaf (ModuleCat.{u} R) ⥤ X.Sheaf (ModuleCat.{u} R) :=
  TopCat.Sheaf.pullback _ (𝟙 Y) ⋙ TopCat.Sheaf.pushforward _ i

variable (R) in
/-- The restriction `p⁻¹ F ⟶ i_* F` to a section `i` of `p`. -/
private abbrev toSection (w : i ≫ p = 𝟙 Y) :
    TopCat.Sheaf.pullback (ModuleCat.{u} R) p ⟶ sectionFunctor R i where
  app F := TopCat.Sheaf.pullbackToPushforwardOfCompEq w F
  naturality _ _ φ := TopCat.Sheaf.pullbackToPushforwardOfCompEq_naturality w φ

private theorem isZero_stalkAt_section (hi : IsClosedEmbedding i) (F : Y.Sheaf (ModuleCat.{u} R))
    {x : X} (hx : x ∉ Set.range i) : IsZero ((stalkAt R x).obj ((sectionFunctor R i).obj F)) :=
  isZero_stalk_pushforward_moduleCat_of_notMem_closure_range i _
    (by rwa [hi.isClosed_range.closure_eq])

private theorem isIso_stalkAt_map_toSection (w : i ≫ p = 𝟙 Y) (hi : IsInducing i)
    (F : Y.Sheaf (ModuleCat.{u} R)) {x : X} (hx : x ∈ Set.range i) :
    IsIso ((stalkAt R x).map ((toSection R w).app F)) := by
  obtain ⟨y, rfl⟩ := hx
  exact TopCat.Sheaf.isIso_stalkFunctor_map_pullbackToPushforwardOfCompEq i hi w F y

/-- If pullback along the section `i` is an isomorphism on cohomology, so is the coefficient map
`p⁻¹ F ⟶ i_* F`. -/
private theorem isIso_sheafCohomology_map_toSection (w : i ≫ p = 𝟙 Y)
    (hi : IsClosedEmbedding i) (F : Y.Sheaf (ModuleCat.{u} R)) (n : ℕ)
    (hF : IsIso (TopCat.Hom.cechCohomologyPullback i n
      (TopCat.Sheaf.pullbackToPushforwardOfCompEq w F).hom)) :
    IsIso ((sheafCohomology R X n).map ((toSection R w).app F)) := by
  have h := TopCat.Hom.cechCohomology_map_comp_cechCohomologyPullback i n (𝟙 _)
    ((toSection R w).app F).hom
  have hpush := (cechCohomologyPushforwardIsoOfSheaf hi.isInducing hi.isClosed_range n
    ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 Y)).obj F)).isIso_hom
  rw [cechCohomologyPushforwardIsoOfSheaf_hom] at hpush
  -- instances are passed by hand: the coefficients are a presheaf direct image in one of them and
  -- the presheaf of a sheaf direct image in the other
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hpush hF
    (h.trans (congrArg _ (Category.comp_id _)))

end Section

namespace DisjointSections

variable {p : X ⟶ Y} {i₀ i₁ : Y ⟶ X} (h : DisjointSections p i₀ i₁)

/-- The restriction `p⁻¹ F ⟶ i₀_* F ⊞ i₁_* F` to the two sections. -/
private abbrev toEnds (F : Y.Sheaf (ModuleCat.{u} R)) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} R) p).obj F ⟶
      (sectionFunctor R i₀).obj F ⊞ (sectionFunctor R i₁).obj F :=
  biprod.lift ((toSection R h.comp₀).app F) ((toSection R h.comp₁).app F)

private theorem toEnds_naturality {F G : Y.Sheaf (ModuleCat.{u} R)} (φ : F ⟶ G) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} R) p).map φ ≫ h.toEnds G =
      h.toEnds F ≫ biprod.map ((sectionFunctor R i₀).map φ) ((sectionFunctor R i₁).map φ) := by
  apply biprod.hom_ext
  · simpa [toEnds] using (toSection R h.comp₀).naturality φ
  · simpa [toEnds] using (toSection R h.comp₁).naturality φ

private theorem epi_stalkAt_map_toEnds (F : Y.Sheaf (ModuleCat.{u} R)) (x : X) :
    Epi ((stalkAt R x).map (h.toEnds F)) := by
  have hepi {i : Y ⟶ X} (w : i ≫ p = 𝟙 Y) (hi : IsClosedEmbedding i) :
      Epi ((stalkAt R x).map ((toSection R w).app F)) := by
    by_cases hx : x ∈ Set.range i
    · have := isIso_stalkAt_map_toSection w hi.isInducing F hx
      infer_instance
    · exact (isZero_stalkAt_section hi F hx).epi _
  -- if `B₂` has zero stalk at `x`, the projection of `B₁ ⊞ B₂` to `B₁` is an isomorphism there
  have hlift {G B₁ B₂ : X.Sheaf (ModuleCat.{u} R)} (a : G ⟶ B₁) (b : G ⟶ B₂)
      (hB : IsZero ((stalkAt R x).obj B₂)) (ha : Epi ((stalkAt R x).map a)) :
      Epi ((stalkAt R x).map (biprod.lift a b)) := by
    have := (stalkAt R x).isIso_map_biprod_fst_of_isZero B₁ B₂ hB
    rw [← epi_comp_iff_of_isIso _ ((stalkAt R x).map (biprod.fst : B₁ ⊞ B₂ ⟶ B₁)),
      ← Functor.map_comp, biprod.lift_fst]
    exact ha
  -- one of the two summands vanishes at `x`, and restriction to the other is onto
  by_cases hx : x ∈ Set.range i₁
  · have := hlift ((toSection R h.comp₁).app F) ((toSection R h.comp₀).app F)
      (isZero_stalkAt_section h.isClosedEmbedding₀ F (h.disjoint.notMem_of_mem_right hx))
      (hepi h.comp₁ h.isClosedEmbedding₁)
    have e : h.toEnds F =
        biprod.lift ((toSection R h.comp₁).app F) ((toSection R h.comp₀).app F) ≫
          (biprod.braiding _ _).hom := by
      apply biprod.hom_ext <;> simp [toEnds]
    rw [e, Functor.map_comp]
    exact epi_comp _ _
  · exact hlift _ _ (isZero_stalkAt_section h.isClosedEmbedding₁ F hx)
      (hepi h.comp₀ h.isClosedEmbedding₀)

private theorem isIso_stalkAt_map_toEnds (F : Y.Sheaf (ModuleCat.{u} R)) {x : X}
    (hx : x ∈ Set.range i₀ ∪ Set.range i₁) : IsIso ((stalkAt R x).map (h.toEnds F)) := by
  have := h.epi_stalkAt_map_toEnds F x
  have : Mono ((stalkAt R x).map (h.toEnds F)) := by
    rcases hx with hx | hx
    · have := isIso_stalkAt_map_toSection h.comp₀ h.isClosedEmbedding₀.isInducing F hx
      have e : (stalkAt R x).map (h.toEnds F) ≫ (stalkAt R x).map biprod.fst =
          (stalkAt R x).map ((toSection R h.comp₀).app F) := by
        rw [← Functor.map_comp, biprod.lift_fst]
      exact mono_of_mono_fac e
    · have := isIso_stalkAt_map_toSection h.comp₁ h.isClosedEmbedding₁.isInducing F hx
      have e : (stalkAt R x).map (h.toEnds F) ≫ (stalkAt R x).map biprod.snd =
          (stalkAt R x).map ((toSection R h.comp₁).app F) := by
        rw [← Functor.map_comp, biprod.lift_snd]
      exact mono_of_mono_fac e
  exact isIso_of_mono_of_epi _

private theorem epi_toEnds (F : Y.Sheaf (ModuleCat.{u} R)) : Epi (h.toEnds F) := by
  have hex : (ShortComplex.mk (h.toEnds F) (0 : _ ⟶ (sectionFunctor R i₀).obj F)
      comp_zero).Exact := by
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    exact fun x ↦ (ShortComplex.exact_iff_epi _ ((stalkAt R x).map_zero _ _)).2
      (h.epi_stalkAt_map_toEnds F x)
  exact hex.epi_f rfl

variable (R) in
/-- The sequence `ker ⟶ p⁻¹ F ⟶ i₀_* F ⊞ i₁_* F`, functorially in `F`. Its first term is the sheaf
of sections of `p⁻¹ F` vanishing on the two sections. -/
@[simps]
private def restrictionSequence :
    Y.Sheaf (ModuleCat.{u} R) ⥤ ShortComplex (X.Sheaf (ModuleCat.{u} R)) where
  obj F := .mk (kernel.ι (h.toEnds F)) (h.toEnds F) (kernel.condition _)
  map φ :=
    { τ₁ := kernel.map _ _ _ _ (h.toEnds_naturality φ).symm
      τ₂ := (TopCat.Sheaf.pullback (ModuleCat.{u} R) p).map φ
      τ₃ := biprod.map ((sectionFunctor R i₀).map φ) ((sectionFunctor R i₁).map φ)
      comm₂₃ := h.toEnds_naturality φ }
  map_id F := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · apply equalizer.hom_ext
      simp
    · simp
    · apply biprod.hom_ext <;> simp
  map_comp φ ψ := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · apply equalizer.hom_ext
      simp
    · simp
    · apply biprod.hom_ext <;> simp

private theorem restrictionSequence_shortExact (F : Y.Sheaf (ModuleCat.{u} R)) :
    ((h.restrictionSequence R).obj F).ShortExact where
  exact := ShortComplex.exact_kernel _
  mono_f := equalizer.ι_mono
  epi_g := h.epi_toEnds F

variable (hF : ∀ (F : Y.Sheaf (ModuleCat.{u} R)) (n : ℕ),
  IsIso (TopCat.Hom.cechCohomologyPullback i₀ n
    (TopCat.Sheaf.pullbackToPushforwardOfCompEq h.comp₀ F).hom))

include hF in
private theorem isIso_map_toEnds_comp_fst (F : Y.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    IsIso ((sheafCohomology R X n).map (h.toEnds F) ≫
      (sheafCohomology R X n).map biprod.fst) := by
  rw [← Functor.map_comp, biprod.lift_fst]
  exact isIso_sheafCohomology_map_toSection h.comp₀ h.isClosedEmbedding₀ F n (hF F n)

include hF in
/-- The kernel of restriction to the two sections maps to zero in the cohomology of `p⁻¹ F`. -/
private theorem map_kernel_ι_eq_zero (F : Y.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    (sheafCohomology R X n).map (kernel.ι (h.toEnds F)) = 0 := by
  have := h.isIso_map_toEnds_comp_fst hF F n
  have : Mono ((sheafCohomology R X n).map (h.toEnds F)) :=
    mono_of_mono _ ((sheafCohomology R X n).map biprod.fst)
  rw [← cancel_mono ((sheafCohomology R X n).map (h.toEnds F)), ← Functor.map_comp,
    kernel.condition, Functor.map_zero, zero_comp]

variable [ParacompactSpace X] [NormalSpace X]

include hF in
/-- The connecting map of the restriction sequence is an isomorphism on the cohomology of the
second section. -/
private theorem isIso_map_inr_comp_cechCohomologyδ (F : Y.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    IsIso ((sheafCohomology R X n).map
        (biprod.inr : _ ⟶ (sectionFunctor R i₀).obj F ⊞ (sectionFunctor R i₁).obj F) ≫
      (h.restrictionSequence_shortExact F).cechCohomologyδ n) := by
  have hS := h.restrictionSequence_shortExact F
  exact (hS.cechCohomology_exact₃ n).isIso_map_biprod_inr_comp (sheafCohomology R X n)
    ((hS.cechCohomology_exact₁ n).epi_f (h.map_kernel_ι_eq_zero hF F (n + 1)))
    (h.isIso_map_toEnds_comp_fst hF F n)

variable (R) in
/-- The cohomology of `F` is that of the kernel of restriction to the two sections, one degree up:
the connecting map on the second section. -/
private def kernelCohomologyIso (n : ℕ) :
    sheafCohomology R Y n ≅
      h.restrictionSequence R ⋙ ShortComplex.π₁ ⋙ sheafCohomology R X (n + 1) :=
  Functor.isoWhiskerRight (TopCat.Sheaf.pullbackIdIso (ModuleCat.{u} R) Y).symm
      (sheafCohomology R Y n) ≪≫
    NatIso.ofComponents (G := sectionFunctor R i₁ ⋙ sheafCohomology R X n)
      (fun F ↦ (cechCohomologyPushforwardIsoOfSheaf h.isClosedEmbedding₁.isInducing
        h.isClosedEmbedding₁.isClosed_range n
        ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 Y)).obj F)).symm)
      (fun φ ↦ cechCohomologyPushforwardIsoOfSheaf_inv_naturality
        h.isClosedEmbedding₁.isInducing h.isClosedEmbedding₁.isClosed_range n _
        ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 Y)).map φ).hom) ≪≫
    NatIso.ofComponents (F := sectionFunctor R i₁ ⋙ sheafCohomology R X n)
      -- the `IsIso` instance is passed by hand: its statement agrees with this composite only up
      -- to definitional unfolding, so instance search does not find it
      (fun F ↦ @asIso _ _ _ _
        ((sheafCohomology R X n).map
            (biprod.inr : _ ⟶ (sectionFunctor R i₀).obj F ⊞ (sectionFunctor R i₁).obj F) ≫
          (h.restrictionSequence_shortExact F).cechCohomologyδ n)
        (h.isIso_map_inr_comp_cechCohomologyδ hF F n))
      (fun {F G} φ ↦ by
        have hδ := (h.restrictionSequence_shortExact F).cechCohomologyδ_naturality
          (h.restrictionSequence_shortExact G) ((h.restrictionSequence R).map φ) n
        have hinr : (sheafCohomology R X n).map ((sectionFunctor R i₁).map φ) ≫
              (sheafCohomology R X n).map biprod.inr =
            (sheafCohomology R X n).map (biprod.inr : _ ⟶ (sectionFunctor R i₀).obj F ⊞ _) ≫
              (sheafCohomology R X n).map
                (biprod.map ((sectionFunctor R i₀).map φ) ((sectionFunctor R i₁).map φ)) := by
          rw [← Functor.map_comp, ← Functor.map_comp, biprod.inr_map]
        exact ((CommSq.mk hinr.symm).horiz_comp (CommSq.mk hδ)).w.symm)

/-- The components of `kernelCohomologyIso`: the closed embedding of the second section, the
inclusion of the second summand and the connecting map. -/
@[reassoc]
private theorem kernelCohomologyIso_hom_app (F : Y.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    (h.kernelCohomologyIso R hF n).hom.app F =
      (sheafCohomology R Y n).map
          ((TopCat.Sheaf.pullbackIdIso (ModuleCat.{u} R) Y).inv.app F) ≫
        (cechCohomologyPushforwardIsoOfSheaf h.isClosedEmbedding₁.isInducing
          h.isClosedEmbedding₁.isClosed_range n
          ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 Y)).obj F)).inv ≫
        (cechCohomology X (ModuleCat.{u} R) n).map
          (biprod.inr : _ ⟶ (sectionFunctor R i₀).obj F ⊞ (sectionFunctor R i₁).obj F).hom ≫
        (h.restrictionSequence_shortExact F).cechCohomologyδ n :=
  (rfl)

end DisjointSections

/-! ### Compactification -/

/-- Compactly supported Čech cohomology of sheaves of `R`-modules. -/
private abbrev sheafCohomologyCompactSupport (R : Type u) [Ring R] (X : TopCat.{u}) [T2Space X]
    (n : ℕ) : X.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  TopCat.Sheaf.forget _ _ ⋙ compactSupportCechCohomology X (ModuleCat.{u} R) n

/-- A map `q : X ⟶ Y` completed to a map `p : X' ⟶ Y'` with two disjoint sections, along open
embeddings `e : X ⟶ X'` and `k : Y ⟶ Y'`: the points added to `X` are those of the two sections
and points over the complement of `Y`. -/
private structure SectionedCompletion {X Y X' Y' : TopCat.{u}} (q : X ⟶ Y) (p : X' ⟶ Y')
    (i₀ i₁ : Y' ⟶ X') (e : X ⟶ X') (k : Y ⟶ Y') : Prop extends DisjointSections p i₀ i₁ where
  isOpenEmbedding_source : IsOpenEmbedding e
  isOpenEmbedding_target : IsOpenEmbedding k
  comm : e ≫ p = q ≫ k
  notMem_range : ∀ x, e x ∉ Set.range i₀ ∪ Set.range i₁
  notMem_range_or_mem : ∀ x ∉ Set.range e, p x ∉ Set.range k ∨ x ∈ Set.range i₀ ∪ Set.range i₁

namespace SectionedCompletion

variable {X' Y' : TopCat.{u}} {q : X ⟶ Y} {p : X' ⟶ Y'} {i₀ i₁ : Y' ⟶ X'} {e : X ⟶ X'}
  {k : Y ⟶ Y'} (h : SectionedCompletion q p i₀ i₁ e k)

include h in
private theorem isIso_pullback_map_kernel_ι (F : Y'.Sheaf (ModuleCat.{u} R)) :
    IsIso ((TopCat.Sheaf.pullback (ModuleCat.{u} R) e).map
      ((h.restrictionSequence R).obj F).f) := by
  refine TopCat.Sheaf.isIso_pullback_map_of_isIso_stalkFunctor_map _ e _ fun x ↦ ?_
  have hS := (h.restrictionSequence_shortExact F).map_of_exact (stalkAt R (e x))
  -- the stalk of the biproduct is that of its first summand, as the second summand has zero stalk
  let π : (stalkAt R (e x)).obj ((sectionFunctor R i₀).obj F ⊞ (sectionFunctor R i₁).obj F) ⟶ _ :=
    (stalkAt R (e x)).map biprod.fst
  have : IsIso π := (stalkAt R (e x)).isIso_map_biprod_fst_of_isZero _ _
    (isZero_stalkAt_section h.isClosedEmbedding₁ F fun hx ↦ h.notMem_range x (Or.inr hx))
  have hX₃ := (isZero_stalkAt_section h.isClosedEmbedding₀ F
    fun hx ↦ h.notMem_range x (Or.inl hx)).of_iso (asIso π)
  exact hS.isIso_f_iff.2 hX₃

variable (R) in
/-- On `X`, which avoids the two sections, the kernel of restriction to them is `p⁻¹ F`. -/
private def kernelCompPullbackIso :
    h.restrictionSequence R ⋙ ShortComplex.π₁ ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} R) e ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} R) p ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} R) e :=
  -- the `IsIso` instance is passed by hand: its statement matches the component only after
  -- unfolding `ShortComplex.π₁` and functor composition, which instance search does not do
  NatIso.ofComponents (fun F ↦ @asIso _ _ _ _ _ (h.isIso_pullback_map_kernel_ι F))
    fun φ ↦ ((TopCat.Sheaf.pullback (ModuleCat.{u} R) e).map_comp _ _).symm.trans
      ((congrArg _ ((h.restrictionSequence R).map φ).comm₁₂).trans
        ((TopCat.Sheaf.pullback (ModuleCat.{u} R) e).map_comp _ _))

variable (R) in
/-- The sheaf on `X'` attached to a sheaf `F` on `Y`: extend `F` by zero to `Y'`, pull back to `X'`
and take the sections vanishing on the two sections of `p`. -/
private abbrev relativeSheaf : Y.Sheaf (ModuleCat.{u} R) ⥤ X'.Sheaf (ModuleCat.{u} R) :=
  h.isOpenEmbedding_target.extendByZero (ModuleCat.{u} R) ⋙ h.restrictionSequence R ⋙
    ShortComplex.π₁

variable (R) in
/-- The relative sheaf attached to `F` restricts to `q⁻¹ F` on `X`. -/
private def relativeSheafRestrictIso :
    h.relativeSheaf R ⋙ h.isOpenEmbedding_source.sheafPullback _ ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} R) q :=
  Functor.isoWhiskerLeft (h.relativeSheaf R)
      (h.isOpenEmbedding_source.sheafPullbackIso (ModuleCat.{u} R)).symm ≪≫
    Functor.isoWhiskerLeft (h.isOpenEmbedding_target.extendByZero _) (h.kernelCompPullbackIso R ≪≫
      TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} R) h.comm ≪≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} R) rfl).symm ≪≫
      Functor.isoWhiskerRight (h.isOpenEmbedding_target.sheafPullbackIso (ModuleCat.{u} R)) _) ≪≫
    Functor.isoWhiskerRight (h.isOpenEmbedding_target.extendByZeroCompSheafPullbackIso _) _

/-- The components of `relativeSheafRestrictIso`, as composites of comparisons of inverse images. -/
private theorem relativeSheafRestrictIso_hom_app (F : Y.Sheaf (ModuleCat.{u} R)) :
    (h.relativeSheafRestrictIso R).hom.app F =
      (h.isOpenEmbedding_source.sheafPullbackIso (ModuleCat.{u} R)).inv.app _ ≫
        (TopCat.Sheaf.pullback (ModuleCat.{u} R) e).map (kernel.ι (h.toEnds _)) ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} R) h.comm).hom.app _ ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} R) rfl).inv.app _ ≫
        (TopCat.Sheaf.pullback (ModuleCat.{u} R) q).map
          ((h.isOpenEmbedding_target.sheafPullbackIso (ModuleCat.{u} R)).hom.app _) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{u} R) q).map
          ((h.isOpenEmbedding_target.extendByZeroCompSheafPullbackIso (ModuleCat.{u} R)).hom.app
            F) := by
  simp only [relativeSheafRestrictIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.assoc]
  -- what is left is to unfold the components of `kernelCompPullbackIso`, given by `asIso`
  rfl

private theorem isZero_stalkAt_relativeSheaf (F : Y.Sheaf (ModuleCat.{u} R)) {x : X'}
    (hx : x ∉ Set.range e) : IsZero ((stalkAt R x).obj ((h.relativeSheaf R).obj F)) := by
  let F' := (h.isOpenEmbedding_target.extendByZero (ModuleCat.{u} R)).obj F
  have hS := (h.restrictionSequence_shortExact F').map_of_exact (stalkAt R x)
  obtain hx' | hx' := h.notMem_range_or_mem x hx
  · -- `hS.mono_f` is passed by hand: the first map of the image short complex is the image of
    -- the kernel inclusion only after unfolding `ShortComplex.map`
    exact @IsZero.of_mono _ _ _ _ _ _ hS.mono_f
      ((h.isOpenEmbedding_target.isZero_stalk_extendByZero_obj F hx').of_iso
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{u} R) p F' x).symm)
  · exact hS.isIso_g_iff.1 (h.isIso_stalkAt_map_toEnds _ hx')

variable [T2Space X] [T2Space Y] [T2Space X'] [T2Space Y'] [CompactSpace X'] [CompactSpace Y']

variable (R) in
/-- The cohomology of the relative sheaf attached to `F` is the compactly supported cohomology of
`q⁻¹ F`. -/
private def relativeSheafCohomologyIso (n : ℕ) :
    h.relativeSheaf R ⋙ sheafCohomology R X' n ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} R) q ⋙ sheafCohomologyCompactSupport R X n :=
  Functor.isoWhiskerLeft (h.relativeSheaf R)
      (compactSupportCechCohomologySheafIso X' (ModuleCat.{u} R) n).symm ≪≫
    (NatIso.ofComponents
      (fun F ↦ h.isOpenEmbedding_source.compactSupportCechCohomologyIso
        Compacts.exists_paracompactSpace_superset_of_paracompactSpace n _
        fun _ hx ↦ h.isZero_stalkAt_relativeSheaf F hx)
      (fun φ ↦ h.isOpenEmbedding_source.compactSupportCechCohomologyIso_hom_naturality
        Compacts.exists_paracompactSpace_superset_of_paracompactSpace n _ _
        ((h.relativeSheaf R).map φ))).symm ≪≫
    Functor.isoWhiskerRight (h.relativeSheafRestrictIso R) (sheafCohomologyCompactSupport R X n)

omit [T2Space Y] [T2Space Y'] [CompactSpace Y'] in
/-- The components of `relativeSheafCohomologyIso`, in terms of those of
`relativeSheafRestrictIso`. -/
private theorem relativeSheafCohomologyIso_hom_app (F : Y.Sheaf (ModuleCat.{u} R)) (n : ℕ) :
    (h.relativeSheafCohomologyIso R n).hom.app F =
      (compactSupportCechCohomologySheafIso X' (ModuleCat.{u} R) n).inv.app
          ((h.relativeSheaf R).obj F) ≫
        (h.isOpenEmbedding_source.compactSupportCechCohomologyIso
          Compacts.exists_paracompactSpace_superset_of_paracompactSpace n _
          fun _ hx ↦ h.isZero_stalkAt_relativeSheaf F hx).inv ≫
        (sheafCohomologyCompactSupport R X n).map ((h.relativeSheafRestrictIso R).hom.app F) :=
  rfl

variable (hF : ∀ (F : Y'.Sheaf (ModuleCat.{u} R)) (n : ℕ),
  IsIso (TopCat.Hom.cechCohomologyPullback i₀ n
    (TopCat.Sheaf.pullbackToPushforwardOfCompEq h.comp₀ F).hom))

variable (R) in
private def suspensionIso (n : ℕ) :
    sheafCohomologyCompactSupport R Y n ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} R) q ⋙ sheafCohomologyCompactSupport R X (n + 1) :=
  h.isOpenEmbedding_target.compactSupportCechCohomologyExtendByZeroIso R
      Compacts.exists_paracompactSpace_superset_of_paracompactSpace n ≪≫
    Functor.isoWhiskerLeft (h.isOpenEmbedding_target.extendByZero (ModuleCat.{u} R))
      (compactSupportCechCohomologySheafIso Y' (ModuleCat.{u} R) n ≪≫
        h.kernelCohomologyIso R hF n) ≪≫
    h.relativeSheafCohomologyIso R (n + 1)

end SectionedCompletion

/-! ### The suspension isomorphism -/

variable (Y)

public section

/-- The slice `Z × {t}` of the cylinder `Z × EReal`; for `t = ⊥` or `⊤` it is an end. -/
abbrev cylinderSlice (Z : TopCat.{u}) (t : EReal) : Z ⟶ TopCat.of (Z × EReal) :=
  TopCat.ofHom ((ContinuousMap.id Z).prodMk (.const Z t))

/-- The slice `Z × {t}` of the cylinder `Z × EReal` is a section of the projection to `Z`. -/
@[reassoc (attr := simp)]
theorem cylinderSlice_comp_fst (Z : TopCat.{u}) (t : EReal) :
    cylinderSlice Z t ≫ TopCat.ofHom (ContinuousMap.fst : C(Z × EReal, Z)) = 𝟙 Z := by
  ext
  simp

/-- The slice `Z × {t}` of the cylinder `Z × EReal` is the set of points with second coordinate
`t`. -/
theorem range_cylinderSlice (Z : TopCat.{u}) (t : EReal) :
    Set.range (cylinderSlice Z t) = {z | z.2 = t} :=
  Set.preimage_snd_singleton_eq_range.symm

end

/-- The two ends of the cylinder `Z × EReal` are disjoint closed sections of the projection. -/
private theorem disjointSections_cylinder (Z : TopCat.{u}) :
    DisjointSections (TopCat.ofHom (ContinuousMap.fst : C(Z × EReal, Z))) (cylinderSlice Z ⊥)
      (cylinderSlice Z ⊤) where
  comp₀ := cylinderSlice_comp_fst Z ⊥
  comp₁ := cylinderSlice_comp_fst Z ⊤
  isClosedEmbedding₀ := isClosedEmbedding_prodMkLeft ⊥
  isClosedEmbedding₁ := isClosedEmbedding_prodMkLeft ⊤
  disjoint := by
    rw [range_cylinderSlice, range_cylinderSlice, Set.disjoint_left]
    exact fun z h h' ↦ bot_ne_top (h.symm.trans h')

public section

variable (R) in
/-- The restriction `p⁻¹ F ⟶ i_⊥* F ⊞ i_⊤* F` of the inverse image of a sheaf `F` on `Z` along the
projection `p : Z × EReal ⟶ Z` to the two ends `i_⊥` and `i_⊤` of the cylinder. Its kernel is the
sheaf of sections of `p⁻¹ F` vanishing on both ends. -/
def cylinderToEnds (Z : TopCat.{u}) (F : Z.Sheaf (ModuleCat.{u} R)) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} R)
        (TopCat.ofHom (ContinuousMap.fst : C(Z × EReal, Z)))).obj F ⟶
      (TopCat.Sheaf.pushforward _ (cylinderSlice Z ⊥)).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 Z)).obj F) ⊞
        (TopCat.Sheaf.pushforward _ (cylinderSlice Z ⊤)).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 Z)).obj F) :=
  biprod.lift (TopCat.Sheaf.pullbackToPushforwardOfCompEq (cylinderSlice_comp_fst Z ⊥) F)
    (TopCat.Sheaf.pullbackToPushforwardOfCompEq (cylinderSlice_comp_fst Z ⊤) F)

/-- The first component of `TauCeti.Topology.cylinderToEnds` is the restriction to the end `⊥`. -/
@[reassoc (attr := simp)]
theorem cylinderToEnds_fst (Z : TopCat.{u}) (F : Z.Sheaf (ModuleCat.{u} R)) :
    cylinderToEnds R Z F ≫ biprod.fst =
      TopCat.Sheaf.pullbackToPushforwardOfCompEq (cylinderSlice_comp_fst Z ⊥) F :=
  biprod.lift_fst _ _

/-- The second component of `TauCeti.Topology.cylinderToEnds` is the restriction to the end `⊤`. -/
@[reassoc (attr := simp)]
theorem cylinderToEnds_snd (Z : TopCat.{u}) (F : Z.Sheaf (ModuleCat.{u} R)) :
    cylinderToEnds R Z F ≫ biprod.snd =
      TopCat.Sheaf.pullbackToPushforwardOfCompEq (cylinderSlice_comp_fst Z ⊤) F :=
  biprod.lift_snd _ _

/-- The restriction sequence `0 ⟶ ker ⟶ p⁻¹ F ⟶ i_⊥* F ⊞ i_⊤* F ⟶ 0` of the cylinder `Z × EReal`
is short exact. -/
theorem cylinderToEnds_shortExact (Z : TopCat.{u}) (F : Z.Sheaf (ModuleCat.{u} R)) :
    (ShortComplex.mk (kernel.ι (cylinderToEnds R Z F)) _ (kernel.condition _)).ShortExact :=
  -- `cylinderToEnds` is, definitionally, `DisjointSections.toEnds` for `disjointSections_cylinder`
  (disjointSections_cylinder Z).restrictionSequence_shortExact F

end

/-- The projection `Y × ℝ ⟶ Y` is completed by the cylinder `Y⁺ × EReal` over the one-point
compactification of `Y`, with its two ends. -/
private theorem sectionedCompletion_cylinder :
    SectionedCompletion (TopCat.ofHom (ContinuousMap.fst : C(Y × ℝ, Y)))
      (TopCat.ofHom (ContinuousMap.fst : C(OnePoint Y × EReal, OnePoint Y)))
      (cylinderSlice (TopCat.of (OnePoint Y)) ⊥) (cylinderSlice (TopCat.of (OnePoint Y)) ⊤)
      (TopCat.ofHom (ContinuousMap.prodMap ⟨_, OnePoint.continuous_coe⟩
        ⟨_, continuous_coe_real_ereal⟩))
      (TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩) where
  toDisjointSections := disjointSections_cylinder (TopCat.of (OnePoint Y))
  isOpenEmbedding_source := OnePoint.isOpenEmbedding_coe.prodMap EReal.isOpenEmbedding_coe
  isOpenEmbedding_target := OnePoint.isOpenEmbedding_coe
  comm := by ext; simp
  notMem_range x := by
    rw [range_cylinderSlice, range_cylinderSlice]
    rintro (h | h)
    · exact EReal.coe_ne_bot _ h
    · exact EReal.coe_ne_top _ h
  notMem_range_or_mem := by
    rintro ⟨y, t⟩ h
    rw [range_cylinderSlice, range_cylinderSlice]
    induction t with
    | bot => exact Or.inr (Or.inl rfl)
    | top => exact Or.inr (Or.inr rfl)
    | coe t => exact Or.inl fun ⟨x, hx⟩ ↦ h ⟨(x, t), Prod.ext hx rfl⟩

variable [T2Space Y] [WeaklyLocallyCompactSpace Y]

public section

variable (R) in
/-- **The suspension isomorphism.** For a locally compact Hausdorff space `Y` and a sheaf `F` of
modules on `Y`, the compactly supported Čech cohomology of the inverse image of `F` on `Y × ℝ` is
that of `F`, one degree up:
`Hⁿ_c(Y; F) ≅ Hⁿ⁺¹_c(Y × ℝ; p⁻¹ F)`,
naturally in `F`. It is the connecting map from the end `+∞` of the line, for the sheaf on
`Y⁺ × [-∞, +∞]` obtained from `F` by extension by zero and pullback, relative to both ends. -/
def compactSupportCechCohomologySuspensionIso (n : ℕ) :
    TopCat.Sheaf.forget (ModuleCat.{u} R) Y ⋙ compactSupportCechCohomology Y (ModuleCat.{u} R) n ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} R)
          (TopCat.ofHom (ContinuousMap.fst : C(Y × ℝ, Y))) ⋙
        TopCat.Sheaf.forget (ModuleCat.{u} R) (TopCat.of (Y × ℝ)) ⋙
          compactSupportCechCohomology (TopCat.of (Y × ℝ)) (ModuleCat.{u} R) (n + 1) :=
  (sectionedCompletion_cylinder Y).suspensionIso R
    (fun F n ↦ have : ConnectedSpace EReal := { toNonempty := inferInstance }
      TopCat.Hom.isIso_cechCohomologyPullback_of_comp_fst_eq_id (L := EReal) _ F n) n

omit [T2Space Y] [WeaklyLocallyCompactSpace Y] in
variable {Y} in
/-- Let `F` be a sheaf of modules on `Y` and `F⁺` its extension by zero to `Y⁺ = OnePoint Y`. The
sheaf of sections of the inverse image of `F⁺` on `Y⁺ × EReal` vanishing on both ends
(the kernel of `TauCeti.Topology.cylinderToEnds`) has zero stalks off the open subset `Y × ℝ`. -/
theorem isZero_stalk_kernel_cylinderToEnds (F : Y.Sheaf (ModuleCat.{u} R))
    (z : OnePoint Y × EReal)
    (hz : z ∉ Set.range (Prod.map ((↑) : Y → OnePoint Y) ((↑) : ℝ → EReal))) :
    IsZero ((kernel (cylinderToEnds R (TopCat.of (OnePoint Y))
      ((IsOpenEmbedding.extendByZero (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩)
        OnePoint.isOpenEmbedding_coe (ModuleCat.{u} R)).obj F))).presheaf.stalk z) :=
  -- `cylinderToEnds` is, definitionally, `DisjointSections.toEnds` for the two ends of the cylinder
  (sectionedCompletion_cylinder Y).isZero_stalkAt_relativeSheaf F hz

variable (R) in
/-- The component of `TauCeti.Topology.compactSupportCechCohomologySuspensionIso` at `F`. Let
`k : Y ⟶ Y⁺` and `e : Y × ℝ ⟶ Y⁺ × EReal` be the inclusions, `F⁺ = k_! F`, and
`t : p⁻¹ F⁺ ⟶ i_⊥* F⁺ ⊞ i_⊤* F⁺` the restriction to the ends (`TauCeti.Topology.cylinderToEnds`).
The map is
`Hⁿ_c(Y; F) ≅ Hⁿ_c(Y⁺; F⁺) ≅ Hⁿ(Y⁺; F⁺) ≅ Hⁿ(Y⁺ × EReal; i_⊤* F⁺)`
`⟶ Hⁿ(Y⁺ × EReal; i_⊥* F⁺ ⊞ i_⊤* F⁺)`
(extension by zero, `TauCeti.Topology.compactSupportCechCohomologySheafIso`, the closed embedding of
the end `⊤`, and the second summand), followed by the connecting map `Hⁿ⁺¹(Y⁺ × EReal; ker t)` of
the restriction sequence and the identification of this with
`Hⁿ⁺¹_c(Y × ℝ; e^* ker t) ≅ Hⁿ⁺¹_c(Y × ℝ; p⁻¹ F)`. -/
theorem compactSupportCechCohomologySuspensionIso_hom_app (n : ℕ) (F : Y.Sheaf (ModuleCat.{u} R)) :
    (compactSupportCechCohomologySuspensionIso R Y n).hom.app F =
      (IsOpenEmbedding.compactSupportCechCohomologyExtendByZeroIso
          (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩) (hk := OnePoint.isOpenEmbedding_coe) R
          Compacts.exists_paracompactSpace_superset_of_paracompactSpace n).hom.app F ≫
        (compactSupportCechCohomologySheafIso (TopCat.of (OnePoint Y)) (ModuleCat.{u} R) n).hom.app
          ((IsOpenEmbedding.extendByZero (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩)
            OnePoint.isOpenEmbedding_coe (ModuleCat.{u} R)).obj F) ≫
        (cechCohomology (TopCat.of (OnePoint Y)) (ModuleCat.{u} R) n).map
          ((TopCat.Sheaf.pullbackIdIso (ModuleCat.{u} R) (TopCat.of (OnePoint Y))).inv.app
            ((IsOpenEmbedding.extendByZero (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩)
              OnePoint.isOpenEmbedding_coe (ModuleCat.{u} R)).obj F)).hom ≫
        (cechCohomologyPushforwardIsoOfSheaf (isInducing_prodMkLeft ⊤)
          (isClosedEmbedding_prodMkLeft ⊤).isClosed_range n
          ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 _)).obj
            ((IsOpenEmbedding.extendByZero (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩)
              OnePoint.isOpenEmbedding_coe (ModuleCat.{u} R)).obj F))).inv ≫
        (cechCohomology (TopCat.of (OnePoint Y × EReal)) (ModuleCat.{u} R) n).map
          (biprod.inr
            (X := (TopCat.Sheaf.pushforward _ (cylinderSlice (TopCat.of (OnePoint Y)) ⊥)).obj
              ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 _)).obj
                ((IsOpenEmbedding.extendByZero (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩)
                  OnePoint.isOpenEmbedding_coe (ModuleCat.{u} R)).obj F)))
            (Y := (TopCat.Sheaf.pushforward _ (cylinderSlice (TopCat.of (OnePoint Y)) ⊤)).obj
              ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (𝟙 _)).obj
                ((IsOpenEmbedding.extendByZero (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩)
                  OnePoint.isOpenEmbedding_coe (ModuleCat.{u} R)).obj F)))).hom ≫
        (cylinderToEnds_shortExact (TopCat.of (OnePoint Y))
          ((IsOpenEmbedding.extendByZero (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩)
            OnePoint.isOpenEmbedding_coe (ModuleCat.{u} R)).obj F)).cechCohomologyδ n ≫
        (compactSupportCechCohomologySheafIso (TopCat.of (OnePoint Y × EReal)) (ModuleCat.{u} R)
          (n + 1)).inv.app (kernel (cylinderToEnds R (TopCat.of (OnePoint Y))
            ((IsOpenEmbedding.extendByZero (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩)
              OnePoint.isOpenEmbedding_coe (ModuleCat.{u} R)).obj F))) ≫
        (IsOpenEmbedding.compactSupportCechCohomologyIso
          (k := TopCat.ofHom (ContinuousMap.prodMap ⟨_, OnePoint.continuous_coe⟩
            ⟨_, continuous_coe_real_ereal⟩))
          (OnePoint.isOpenEmbedding_coe.prodMap EReal.isOpenEmbedding_coe)
          Compacts.exists_paracompactSpace_superset_of_paracompactSpace (n + 1) _
          (isZero_stalk_kernel_cylinderToEnds F)).inv ≫
        (compactSupportCechCohomology (TopCat.of (Y × ℝ)) (ModuleCat.{u} R) (n + 1)).map
          (((OnePoint.isOpenEmbedding_coe.prodMap EReal.isOpenEmbedding_coe).sheafPullbackIso
              (f := TopCat.ofHom (ContinuousMap.prodMap ⟨_, OnePoint.continuous_coe⟩
                ⟨_, continuous_coe_real_ereal⟩)) (ModuleCat.{u} R)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{u} R) (TopCat.ofHom (ContinuousMap.prodMap
              ⟨_, OnePoint.continuous_coe⟩ ⟨_, continuous_coe_real_ereal⟩))).map (kernel.ι _) ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} R) (by rfl)).hom.app _ ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} R) rfl).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{u} R)
              (TopCat.ofHom (ContinuousMap.fst : C(Y × ℝ, Y)))).map
              ((OnePoint.isOpenEmbedding_coe.sheafPullbackIso
                (f := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩) (ModuleCat.{u} R)).hom.app _) ≫
            (TopCat.Sheaf.pullback (ModuleCat.{u} R)
              (TopCat.ofHom (ContinuousMap.fst : C(Y × ℝ, Y)))).map
              ((IsOpenEmbedding.extendByZeroCompSheafPullbackIso
                (k := TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩) OnePoint.isOpenEmbedding_coe
                (ModuleCat.{u} R)).hom.app F)).hom := by
  have hs := sectionedCompletion_cylinder Y
  have hF (F : (TopCat.of (OnePoint Y)).Sheaf (ModuleCat.{u} R)) (n : ℕ) :=
    have : ConnectedSpace EReal := { toNonempty := inferInstance }
    TopCat.Hom.isIso_cechCohomologyPullback_of_comp_fst_eq_id (L := EReal) hs.comp₀ F n
  -- `suspensionIso` is, definitionally, a composite of isomorphisms. It is reassociated by terms,
  -- since `simp` does not apply `Category.assoc` through the functor compositions in its type.
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((hs.toDisjointSections.kernelCohomologyIso_hom_app_assoc hF _ n _).trans ?_)))
  rw [hs.relativeSheafCohomologyIso_hom_app, hs.relativeSheafRestrictIso_hom_app]
  -- the two sides are now the same composite: it remains to unfold functor compositions, and
  -- `cylinderToEnds`, which is `DisjointSections.toEnds` for `disjointSections_cylinder`
  rfl

omit [WeaklyLocallyCompactSpace Y] in
variable {Y} in
/-- For a sheaf `F` of modules on a Hausdorff space `Y`, the inverse image of `F` on `Y × ℝ` has no
nonzero compactly supported Čech cohomology in degree `0`: on each line `{y} × ℝ` a section with
compact support is constant, hence zero. -/
theorem isZero_compactSupportCechCohomology_zero_pullback_fst (F : Y.Sheaf (ModuleCat.{u} R)) :
    IsZero ((compactSupportCechCohomology (TopCat.of (Y × ℝ)) (ModuleCat.{u} R) 0).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{u} R)
        (TopCat.ofHom (ContinuousMap.fst : C(Y × ℝ, Y)))).obj F).obj) := by
  -- the fibre over `y` is the image of the line under `t ↦ (y, t)`, and projects onto the line
  have : ConnectedSpace ℝ := { toNonempty := inferInstance }
  refine isZero_compactSupportCechCohomology_zero_pullback _ F (fun z ↦ ?_) fun z hz ↦ ?_
  · exact Set.preimage_fst_singleton_eq_range (a := z.1) ▸
      isConnected_range (Continuous.prodMk_right z.1)
  · refine noncompact_univ ℝ ((hz.image continuous_snd).of_isClosed_subset isClosed_univ ?_)
    exact fun t _ ↦ ⟨(z.1, t), rfl, rfl⟩

end

end TauCeti.Topology
