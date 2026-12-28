/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Retract.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.IdempotentComplete
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.SpectralProjector.Basic
import TauCeti.CategoryTheory.Preadditive.IdempotentKernel

/-!
# The spectral splitting of a complex vector bundle

Let `f` be an endomorphism of a complex vector bundle `A`, and let `U` be a set of complex numbers
whose frontier contains no spectral value of `f` on any fibre. The image of the spectral projector
of `f` for `U` is a bundle, the *spectral subbundle*
`TauCeti.FiniteRankAtlas.spectralSubbundle`. Its fibre over `x` is the sum of the generalized
eigenspaces of `f x` for the eigenvalues in `U`, so its rank counts these eigenvalues with their
algebraic multiplicities (`TauCeti.FiniteRankAtlas.rank_spectralSubbundle`). The bundle `A` is the
direct sum of the spectral subbundles for `U` and for its complement
(`TauCeti.FiniteRankAtlas.spectralSplitting`), and `f` is the direct sum of its restrictions to
them. All eigenvalues of the first restriction lie in `U`, and none of those of the second
(`TauCeti.FiniteRankAtlas.spectrumAvoids_spectralRestrict`).

The spectral subbundle is compatible with isomorphisms, pullbacks and direct sums. Over a
paracompact Hausdorff base, the spectral subbundles of the pullbacks of `f` along homotopic maps are
isomorphic
(`TauCeti.FiniteRankAtlas.nonempty_spectralSubbundle_pullbackMap_iso_of_homotopic`).

The results hold over every base over which idempotent endomorphisms of bundles split, such as a
compact Hausdorff space (`TauCeti.FiniteRankAtlas.isIdempotentComplete`).

## Main definitions

* `TauCeti.FiniteRankAtlas.spectralSubbundle`: the image of the spectral projector.
* `TauCeti.FiniteRankAtlas.spectralRetract`: its inclusion and the projection onto it.
* `TauCeti.FiniteRankAtlas.spectralSplitting`: the decomposition of `A` for `U` and `Uᶜ`.
* `TauCeti.FiniteRankAtlas.spectralRestrict`: the restriction of `f` to its spectral subbundle.

## Main results

* `TauCeti.FiniteRankAtlas.rank_spectralSubbundle`: the rank counts eigenvalues.
* `TauCeti.FiniteRankAtlas.spectralSubbundleIsoOfIso`,
  `TauCeti.FiniteRankAtlas.spectralSubbundleBiprodIso`,
  `TauCeti.FiniteRankAtlas.spectralSubbundlePullbackIso`: compatibility with isomorphisms, direct
  sums and pullbacks.
* `TauCeti.FiniteRankAtlas.nonempty_spectralSubbundle_pullbackMap_iso_of_homotopic`: homotopy
  invariance.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math. 112
  (1964), 229–247, §4.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.2.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.1.
-/

public section

open CategoryTheory CategoryTheory.Limits Module.End

namespace TauCeti.FiniteRankAtlas

universe u

variable {X : Type u} [TopologicalSpace X] [IsIdempotentComplete (FiniteRankAtlas ℂ X)]
  {A D : FiniteRankAtlas ℂ X} {f : A ⟶ A} {f' : D ⟶ D} {U : Set ℂ}

private theorem hasKernel_id_sub_spectralProjector (h : SpectrumAvoids f (frontier U)) :
    HasKernel (𝟙 A - spectralProjector f U h) :=
  Idempotents.isIdempotentComplete_iff_idempotents_have_kernels (FiniteRankAtlas ℂ X) |>.1 ‹_› _ _
    (Idempotents.idem_of_id_sub_idem _ (spectralProjector_comp_self h))

/-- The **spectral subbundle** of an endomorphism `f` of a complex bundle for a set `U` whose
frontier contains no spectral value of `f`: the image of the spectral projector, whose fibres are
the sums of the generalized eigenspaces of `f` for the eigenvalues in `U`. -/
noncomputable def spectralSubbundle (f : A ⟶ A) (U : Set ℂ) (h : SpectrumAvoids f (frontier U)) :
    FiniteRankAtlas ℂ X :=
  haveI := hasKernel_id_sub_spectralProjector h
  kernel (𝟙 A - spectralProjector f U h)

/-- The inclusion of the spectral subbundle and the projection onto it, whose composite on `A` is
the spectral projector. -/
noncomputable def spectralRetract (h : SpectrumAvoids f (frontier U)) :
    Retract (spectralSubbundle f U h) A :=
  haveI := hasKernel_id_sub_spectralProjector h
  kernelIdSubRetract (spectralProjector_comp_self h)

/-- The spectral projector is the projection onto the spectral subbundle followed by the
inclusion. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_i (h : SpectrumAvoids f (frontier U)) :
    (spectralRetract h).r ≫ (spectralRetract h).i = spectralProjector f U h :=
  haveI := hasKernel_id_sub_spectralProjector h
  (congrArg (_ ≫ ·) (kernelIdSubRetract_i _)).trans
    (kernelIdSubRetract_r_ι (spectralProjector_comp_self h))

private theorem fiberMap_spectralRetract_r_comp_i (h : SpectrumAvoids f (frontier U)) (x : X) :
    (spectralRetract h).r.fiberMap x ∘ₗ (spectralRetract h).i.fiberMap x = LinearMap.id := by
  rw [← fiberMap_comp, Retract.retract, fiberMap_id]

/-- On each fibre, the inclusion of the spectral subbundle has the range of the spectral
projector. -/
private theorem range_fiberMap_spectralRetract_i_eq (h : SpectrumAvoids f (frontier U)) (x : X) :
    ((spectralRetract h).i.fiberMap x).range = ((spectralProjector f U h).fiberMap x).range := by
  rw [← spectralRetract_r_i, fiberMap_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (LinearMap.surjective_of_comp_eq_id _ _
      (fiberMap_spectralRetract_r_comp_i h x)))]

/-- The range of the inclusion of the spectral subbundle on a fibre is the sum of the generalized
eigenspaces for the scalars in `U`. -/
theorem range_fiberMap_spectralRetract_i (h : SpectrumAvoids f (frontier U)) (x : X) :
    ((spectralRetract h).i.fiberMap x).range = ⨆ ν ∈ U, maxGenEigenspace (f.fiberMap x) ν := by
  rw [range_fiberMap_spectralRetract_i_eq, range_fiberMap_spectralProjector]

/-- The rank of the spectral subbundle at `x` is the number of eigenvalues of `f` in `U` on the
fibre over `x`, counted with algebraic multiplicity. -/
theorem rank_spectralSubbundle (h : SpectrumAvoids f (frontier U)) (x : X) :
    (spectralSubbundle f U h).rank x =
      ∑ᶠ ν ∈ U, Module.finrank ℂ (maxGenEigenspace (f.fiberMap x) ν) := by
  rw [← finrank_range_fiberMap_spectralProjector h, ← range_fiberMap_spectralRetract_i_eq,
    LinearMap.finrank_range_of_inj
      (LinearMap.injective_of_comp_eq_id _ _ (fiberMap_spectralRetract_r_comp_i h x))]
  exact (Module.finrank_fin_fun ℂ).symm

/-- **The spectral splitting**: a bundle is the direct sum of the spectral subbundles of an
endomorphism for a set and for its complement. -/
noncomputable def spectralSplitting (h : SpectrumAvoids f (frontier U)) :
    A ≅ spectralSubbundle f U h ⊞ spectralSubbundle f Uᶜ h.compl :=
  isoBiprodOfRetracts (spectralRetract h).i (spectralRetract h).r (spectralRetract h.compl).i
    (spectralRetract h.compl).r (spectralRetract h).retract (spectralRetract h.compl).retract
    (by rw [spectralRetract_r_i, spectralRetract_r_i, spectralProjector_compl h, add_sub_cancel])

/-- The spectral splitting is the pair of the projections onto the two spectral subbundles. -/
@[simp]
theorem spectralSplitting_hom (h : SpectrumAvoids f (frontier U)) :
    (spectralSplitting h).hom = biprod.lift (spectralRetract h).r (spectralRetract h.compl).r :=
  isoBiprodOfRetracts_hom

/-- The inverse of the spectral splitting is given by the inclusions of the two spectral
subbundles. -/
@[simp]
theorem spectralSplitting_inv (h : SpectrumAvoids f (frontier U)) :
    (spectralSplitting h).inv = biprod.desc (spectralRetract h).i (spectralRetract h.compl).i :=
  isoBiprodOfRetracts_inv

/-! ### The restriction of the endomorphism -/

/-- The restriction of the endomorphism `f` to its spectral subbundle for `U`. -/
noncomputable def spectralRestrict (h : SpectrumAvoids f (frontier U)) :
    spectralSubbundle f U h ⟶ spectralSubbundle f U h :=
  (spectralRetract h).i ≫ f ≫ (spectralRetract h).r

/-- The spectral subbundle is invariant: the inclusion intertwines the restriction of `f` with
`f`. -/
@[reassoc (attr := simp)]
theorem spectralRestrict_i (h : SpectrumAvoids f (frontier U)) :
    spectralRestrict h ≫ (spectralRetract h).i = (spectralRetract h).i ≫ f := by
  rw [spectralRestrict, Category.assoc, Category.assoc, spectralRetract_r_i,
    ← spectralProjector_comp_comm, ← spectralRetract_r_i, Category.assoc, Retract.retract_assoc]

/-- The projection onto the spectral subbundle intertwines `f` with its restriction. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_spectralRestrict (h : SpectrumAvoids f (frontier U)) :
    (spectralRetract h).r ≫ spectralRestrict h = f ≫ (spectralRetract h).r := by
  rw [spectralRestrict, spectralRetract_r_i_assoc, spectralProjector_comp_comm_assoc,
    ← spectralRetract_r_i, Category.assoc, Retract.retract, Category.comp_id]

/-- All eigenvalues of the restriction of `f` to its spectral subbundle for `U` lie in `U`. -/
theorem spectrumAvoids_spectralRestrict (h : SpectrumAvoids f (frontier U)) :
    SpectrumAvoids (spectralRestrict h) Uᶜ := by
  have h' : SpectrumAvoids (spectralRestrict h) (frontier U) := h.of_comp_eq (fun x ↦
    LinearMap.injective_of_comp_eq_id _ _ (fiberMap_spectralRetract_r_comp_i h x))
    (spectralRestrict_i h)
  -- By naturality, the spectral projector of the restriction is the identity.
  have hP : spectralProjector (spectralRestrict h) U h' = 𝟙 _ := by
    rw [← cancel_mono (spectralRetract h).i,
      spectralProjector_comp_of_comp_eq h' h (spectralRestrict_i h), ← spectralRetract_r_i,
      Retract.retract_assoc, Category.id_comp]
  exact spectrumAvoids_iff.2 fun x ↦
    Set.disjoint_compl_left_iff_subset.2 ((spectralProjector_eq_id_iff h').1 hP x)

/-- Under the spectral splitting, `f` is the direct sum of its restrictions to the two spectral
subbundles. -/
theorem spectralSplitting_hom_comp_map_spectralRestrict (h : SpectrumAvoids f (frontier U)) :
    (spectralSplitting h).hom ≫ biprod.map (spectralRestrict h) (spectralRestrict h.compl) =
      f ≫ (spectralSplitting h).hom := by
  apply biprod.hom_ext <;> simp

/-! ### Isomorphisms and direct sums -/

/-- An isomorphism of bundles that intertwines two endomorphisms restricts to an isomorphism of
their spectral subbundles. -/
noncomputable def spectralSubbundleIsoOfIso (h : SpectrumAvoids f (frontier U)) (e : A ≅ D)
    (he : f ≫ e.hom = e.hom ≫ f') :
    spectralSubbundle f U h ≅ spectralSubbundle f' U (h.of_iso e he) :=
  (spectralRetract h).isoOfIso (spectralRetract (h.of_iso e he)) e (by
    rw [spectralRetract_r_i, spectralRetract_r_i]
    exact spectralProjector_comp_of_comp_eq h _ he)

/-- The isomorphism of spectral subbundles is the restriction of the given isomorphism. -/
@[reassoc (attr := simp)]
theorem spectralSubbundleIsoOfIso_hom_i (h : SpectrumAvoids f (frontier U)) (e : A ≅ D)
    (he : f ≫ e.hom = e.hom ≫ f') :
    (spectralSubbundleIsoOfIso h e he).hom ≫ (spectralRetract (h.of_iso e he)).i =
      (spectralRetract h).i ≫ e.hom :=
  Retract.isoOfIso_hom_i _ _ _ _

/-- The isomorphism of spectral subbundles is compatible with the projections onto them. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_spectralSubbundleIsoOfIso_hom (h : SpectrumAvoids f (frontier U))
    (e : A ≅ D) (he : f ≫ e.hom = e.hom ≫ f') :
    (spectralRetract h).r ≫ (spectralSubbundleIsoOfIso h e he).hom =
      e.hom ≫ (spectralRetract (h.of_iso e he)).r :=
  Retract.r_isoOfIso_hom _ _ _ _

/-- The spectral subbundle of a direct sum is the direct sum of the spectral subbundles. -/
noncomputable def spectralSubbundleBiprodIso (h : SpectrumAvoids f (frontier U))
    (h' : SpectrumAvoids f' (frontier U)) :
    spectralSubbundle (biprod.map f f') U (h.biprodMap h') ≅
      spectralSubbundle f U h ⊞ spectralSubbundle f' U h' :=
  (spectralRetract (h.biprodMap h')).isoOfIso
    { i := biprod.map (spectralRetract h).i (spectralRetract h').i
      r := biprod.map (spectralRetract h).r (spectralRetract h').r
      retract := by apply biprod.hom_ext <;> simp } (.refl _) (by
    rw [spectralRetract_r_i, spectralProjector_biprodMap h h']
    apply biprod.hom_ext <;> simp)

/-- The isomorphism from the spectral subbundle of a direct sum is compatible with the
inclusions. -/
@[reassoc (attr := simp)]
theorem spectralSubbundleBiprodIso_hom_map_i (h : SpectrumAvoids f (frontier U))
    (h' : SpectrumAvoids f' (frontier U)) :
    (spectralSubbundleBiprodIso h h').hom ≫
        biprod.map (spectralRetract h).i (spectralRetract h').i =
      (spectralRetract (h.biprodMap h')).i :=
  (Retract.isoOfIso_hom_i _ _ _ _).trans (Category.comp_id _)

/-- The isomorphism from the spectral subbundle of a direct sum is compatible with the
projections. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_spectralSubbundleBiprodIso_hom (h : SpectrumAvoids f (frontier U))
    (h' : SpectrumAvoids f' (frontier U)) :
    (spectralRetract (h.biprodMap h')).r ≫ (spectralSubbundleBiprodIso h h').hom =
      biprod.map (spectralRetract h).r (spectralRetract h').r :=
  (Retract.r_isoOfIso_hom _ _ _ _).trans (Category.id_comp _)

/-! ### Pullbacks and homotopic maps -/

section Pullback

variable {Y : Type*} [TopologicalSpace Y] [IsIdempotentComplete (FiniteRankAtlas ℂ Y)]

/-- The spectral subbundle of a pulled-back endomorphism is the pullback of the spectral
subbundle. -/
noncomputable def spectralSubbundlePullbackIso (h : SpectrumAvoids f (frontier U)) (φ : C(Y, X)) :
    spectralSubbundle (pullbackMap φ f) U (h.pullback φ) ≅ (spectralSubbundle f U h).pullback φ :=
  (spectralRetract (h.pullback φ)).isoOfIso ((spectralRetract h).map (pullbackFunctor ℂ φ))
    (.refl _) (by
      rw [spectralRetract_r_i, ← pullbackMap_spectralProjector h, ← spectralRetract_r_i,
        pullbackMap_comp]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isomorphism from the spectral subbundle of a pulled-back endomorphism is compatible with the
inclusions. -/
@[reassoc (attr := simp)]
theorem spectralSubbundlePullbackIso_hom_pullbackMap_i (h : SpectrumAvoids f (frontier U))
    (φ : C(Y, X)) :
    (spectralSubbundlePullbackIso h φ).hom ≫ pullbackMap φ (spectralRetract h).i =
      (spectralRetract (h.pullback φ)).i :=
  (Retract.isoOfIso_hom_i _ _ _ _).trans (Category.comp_id _)

/-- The isomorphism from the spectral subbundle of a pulled-back endomorphism is compatible with the
projections. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_spectralSubbundlePullbackIso_hom (h : SpectrumAvoids f (frontier U))
    (φ : C(Y, X)) :
    (spectralRetract (h.pullback φ)).r ≫ (spectralSubbundlePullbackIso h φ).hom =
      pullbackMap φ (spectralRetract h).r :=
  (Retract.r_isoOfIso_hom _ _ _ _).trans (Category.id_comp _)

variable [R1Space Y] [ParacompactSpace Y]

/-- The spectral subbundles of the pullbacks of an endomorphism along homotopic maps are
isomorphic. -/
theorem nonempty_spectralSubbundle_pullbackMap_iso_of_homotopic
    (h : SpectrumAvoids f (frontier U)) {φ₀ φ₁ : C(Y, X)} (hφ : φ₀.Homotopic φ₁) :
    Nonempty (spectralSubbundle (pullbackMap φ₀ f) U (h.pullback φ₀) ≅
      spectralSubbundle (pullbackMap φ₁ f) U (h.pullback φ₁)) :=
  ((spectralSubbundle f U h).nonempty_pullback_iso_pullback_of_homotopic hφ).map fun e ↦
    spectralSubbundlePullbackIso h φ₀ ≪≫ e ≪≫ (spectralSubbundlePullbackIso h φ₁).symm

end Pullback

end TauCeti.FiniteRankAtlas
