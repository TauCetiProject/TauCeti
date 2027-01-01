/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.Algebra.Homology.ShortComplex.Splitting
public import TauCeti.CategoryTheory.Retract.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.SpectralProjector.Basic
import TauCeti.CategoryTheory.Preadditive.IdempotentKernel

/-!
# The spectral splitting of a complex vector bundle

Let `f` be an endomorphism of a complex vector bundle `A`, and let `U` be a set of complex numbers
whose frontier contains no spectral value of `f` on any fibre. The image of the spectral projector
of `f` for `U` is a bundle, the *spectral subbundle*
`TauCeti.FiniteRankAtlas.spectralSubbundle`. Its inclusion into `A` maps the fibre over `x`
isomorphically onto the sum of the generalized eigenspaces of `f x` for the eigenvalues in `U`
(`TauCeti.FiniteRankAtlas.range_fiberMap_spectralRetract_i`), so its rank counts these eigenvalues
with their algebraic multiplicities (`TauCeti.FiniteRankAtlas.rank_spectralSubbundle`). The bundle
`A` is the
direct sum of the spectral subbundles for `U` and for its complement
(`TauCeti.FiniteRankAtlas.spectralSplitting`), and `f` is the direct sum of its restrictions to
them. All eigenvalues of the first restriction lie in `U`, and none of those of the second
(`TauCeti.FiniteRankAtlas.spectrumAvoids_spectralRestrict_compl_right`,
`TauCeti.FiniteRankAtlas.spectrumAvoids_spectralRestrict_compl_left`). Since no eigenvalue of `f`
lies on the frontier of `U`, those of the first restriction even avoid the closure of the complement
of `U` (`TauCeti.FiniteRankAtlas.spectrumAvoids_spectralRestrict_closure_compl_right`), and those of
the second the closure of `U`
(`TauCeti.FiniteRankAtlas.spectrumAvoids_spectralRestrict_closure_compl_left`).

The spectral subbundle is compatible with isomorphisms, pullbacks, direct sums and split extensions.
For homotopic maps from a paracompact R₁ space over which idempotent endomorphisms of bundles split,
such as a compact Hausdorff space, the spectral subbundles of the pullbacks of `f` are isomorphic
(`TauCeti.FiniteRankAtlas.nonempty_spectralSubbundle_pullbackMap_iso_of_homotopic`).

The results hold over every base over which idempotent endomorphisms of bundles split, such as a
compact Hausdorff space (`TauCeti.FiniteRankAtlas.isIdempotentComplete`).

## Main definitions

* `TauCeti.FiniteRankAtlas.spectralSubbundle`: the image of the spectral projector.
* `TauCeti.FiniteRankAtlas.spectralRetract`: its inclusion and the projection onto it.
* `TauCeti.FiniteRankAtlas.spectralSplitting`: the decomposition of `A` for `U` and `Uᶜ`.
* `TauCeti.FiniteRankAtlas.spectralRestrict`: the restriction of `f` to its spectral subbundle.

## Main results

* `TauCeti.FiniteRankAtlas.range_fiberMap_spectralRetract_i`: the range of the inclusion on each
  fibre.
* `TauCeti.FiniteRankAtlas.rank_spectralSubbundle`: the rank counts eigenvalues.
* `TauCeti.FiniteRankAtlas.spectralSubbundleIsoOfEq`: equal spectral projectors have isomorphic
  spectral subbundles.
* `TauCeti.FiniteRankAtlas.spectralSubbundleIsoOfIso`,
  `TauCeti.FiniteRankAtlas.spectralSubbundleBiprodIso`,
  `TauCeti.FiniteRankAtlas.spectralSubbundlePullbackIso`: compatibility with isomorphisms, direct
  sums and pullbacks.
* `TauCeti.FiniteRankAtlas.nonempty_spectralSubbundle_iso_biprod_of_splitting`: additivity for an
  endomorphism of a split short complex of bundles.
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

/-- The **spectral subbundle** of an endomorphism `f` of a complex bundle for a set `U` whose
frontier contains no spectral value of `f`: the image of the spectral projector. The inclusion
`(spectralRetract h).i` maps its fibres isomorphically onto the sums of the generalized eigenspaces
of `f` for the eigenvalues in `U`. -/
noncomputable def spectralSubbundle (f : A ⟶ A) (U : Set ℂ) (h : SpectrumAvoids f (frontier U)) :
    FiniteRankAtlas ℂ X :=
  haveI := hasKernel_id_sub_of_isIdempotentComplete (spectralProjector_comp_self h)
  kernel (𝟙 A - spectralProjector f U h)

/-- The inclusion of the spectral subbundle and the projection onto it, whose composite on `A` is
the spectral projector. -/
noncomputable def spectralRetract (h : SpectrumAvoids f (frontier U)) :
    Retract (spectralSubbundle f U h) A :=
  haveI := hasKernel_id_sub_of_isIdempotentComplete (spectralProjector_comp_self h)
  kernelIdSubRetract (spectralProjector_comp_self h)

/-- The spectral projector is the projection onto the spectral subbundle followed by the
inclusion. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_i (h : SpectrumAvoids f (frontier U)) :
    (spectralRetract h).r ≫ (spectralRetract h).i = spectralProjector f U h :=
  haveI := hasKernel_id_sub_of_isIdempotentComplete (spectralProjector_comp_self h)
  -- By definition, `spectralRetract h` is the retract `kernelIdSubRetract` of `A` on the kernel
  -- that defines `spectralSubbundle f U h`.
  (congrArg (_ ≫ ·) (kernelIdSubRetract_i _)).trans
    (kernelIdSubRetract_r_ι (spectralProjector_comp_self h))

/-- The spectral projector is the identity on the spectral subbundle. -/
@[reassoc (attr := simp)]
theorem spectralRetract_i_spectralProjector (h : SpectrumAvoids f (frontier U)) :
    (spectralRetract h).i ≫ spectralProjector f U h = (spectralRetract h).i := by
  rw [← spectralRetract_r_i, Retract.retract_assoc]

/-- The projection onto the spectral subbundle factors through the spectral projector. -/
@[reassoc (attr := simp)]
theorem spectralProjector_spectralRetract_r (h : SpectrumAvoids f (frontier U)) :
    spectralProjector f U h ≫ (spectralRetract h).r = (spectralRetract h).r := by
  rw [← spectralRetract_r_i, Category.assoc, Retract.retract, Category.comp_id]

/-- The range of the inclusion of the spectral subbundle on a fibre is the cluster space of `U`, the
sum of the generalized eigenspaces for the scalars in `U`. -/
theorem range_fiberMap_spectralRetract_i (h : SpectrumAvoids f (frontier U)) (x : X) :
    ((spectralRetract h).i.fiberMap x).range = (f.fiberCLM x).clusterSpace U := by
  rw [Retract.finiteRankAtlas_range_fiberMap_i, spectralRetract_r_i,
    range_fiberMap_spectralProjector]

/-- The rank of the spectral subbundle at `x` is the number of eigenvalues of `f` in `U` on the
fibre over `x`, counted with algebraic multiplicity. -/
theorem rank_spectralSubbundle (h : SpectrumAvoids f (frontier U)) (x : X) :
    (spectralSubbundle f U h).rank x =
      ∑ᶠ ν ∈ U, Module.finrank ℂ (maxGenEigenspace (f.fiberMap x) ν) := by
  rw [← finrank_range_fiberMap_spectralProjector h, ← spectralRetract_r_i,
    Retract.finiteRankAtlas_finrank_range_fiberMap_r_comp_i]

/-- **The spectral splitting**: a bundle is the direct sum of the spectral subbundles of an
endomorphism for a set and for its complement. -/
noncomputable def spectralSplitting (h : SpectrumAvoids f (frontier U)) :
    A ≅ spectralSubbundle f U h ⊞ spectralSubbundle f Uᶜ h.frontier_compl :=
  isoBiprodOfRetracts (spectralRetract h).i (spectralRetract h).r
    (spectralRetract h.frontier_compl).i (spectralRetract h.frontier_compl).r
    (spectralRetract h).retract (spectralRetract h.frontier_compl).retract
    (by rw [spectralRetract_r_i, spectralRetract_r_i, spectralProjector_compl h, add_sub_cancel])

/-- The spectral splitting is the pair of the projections onto the two spectral subbundles. -/
@[simp]
theorem spectralSplitting_hom (h : SpectrumAvoids f (frontier U)) :
    (spectralSplitting h).hom =
      biprod.lift (spectralRetract h).r (spectralRetract h.frontier_compl).r :=
  isoBiprodOfRetracts_hom

/-- The inverse of the spectral splitting is given by the inclusions of the two spectral
subbundles. -/
@[simp]
theorem spectralSplitting_inv (h : SpectrumAvoids f (frontier U)) :
    (spectralSplitting h).inv =
      biprod.desc (spectralRetract h).i (spectralRetract h.frontier_compl).i :=
  isoBiprodOfRetracts_inv

/-! ### The restriction of the endomorphism -/

/-- The restriction of the endomorphism `f` to its spectral subbundle for `U`. -/
noncomputable def spectralRestrict (h : SpectrumAvoids f (frontier U)) :
    spectralSubbundle f U h ⟶ spectralSubbundle f U h :=
  (spectralRetract h).i ≫ f ≫ (spectralRetract h).r

/-- The restriction of `f` is the inclusion of the spectral subbundle, followed by `f` and the
projection. -/
theorem spectralRestrict_def (h : SpectrumAvoids f (frontier U)) :
    spectralRestrict h = (spectralRetract h).i ≫ f ≫ (spectralRetract h).r := (rfl)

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
theorem spectrumAvoids_spectralRestrict_compl_right (h : SpectrumAvoids f (frontier U)) :
    SpectrumAvoids (spectralRestrict h) Uᶜ := by
  have h' : SpectrumAvoids (spectralRestrict h) (frontier U) :=
    h.of_comp_eq (spectralRetract h).finiteRankAtlas_fiberMap_i_injective (spectralRestrict_i h)
  -- By naturality, the spectral projector of the restriction is the identity.
  have hP : spectralProjector (spectralRestrict h) U h' = 𝟙 _ := by
    rw [← cancel_mono (spectralRetract h).i,
      spectralProjector_comp_of_comp_eq h' h (spectralRestrict_i h), ← spectralRetract_r_i,
      Retract.retract_assoc, Category.id_comp]
  exact spectrumAvoids_iff.2 fun x ↦
    Set.disjoint_compl_left_iff_subset.2 ((spectralProjector_eq_id_iff h').1 hP x)

/-- No eigenvalue of the restriction of `f` to its spectral subbundle for `Uᶜ` lies in `U`. -/
theorem spectrumAvoids_spectralRestrict_compl_left (h : SpectrumAvoids f (frontier U)) :
    SpectrumAvoids (spectralRestrict h.frontier_compl) U := by
  simpa only [compl_compl] using spectrumAvoids_spectralRestrict_compl_right h.frontier_compl

/-- No eigenvalue of the restriction of `f` to its spectral subbundle for `U` lies in the closure of
the complement of `U`. -/
theorem spectrumAvoids_spectralRestrict_closure_compl_right (h : SpectrumAvoids f (frontier U)) :
    SpectrumAvoids (spectralRestrict h) (closure Uᶜ) := by
  have h' := h.frontier_compl.of_comp_eq
    (spectralRetract h).finiteRankAtlas_fiberMap_i_injective (spectralRestrict_i h)
  rw [closure_eq_self_union_frontier]
  exact spectrumAvoids_iff.2 fun x ↦
    ((spectrumAvoids_spectralRestrict_compl_right h).disjoint x).union_left (h'.disjoint x)

/-- No eigenvalue of the restriction of `f` to its spectral subbundle for `Uᶜ` lies in the closure
of `U`. -/
theorem spectrumAvoids_spectralRestrict_closure_compl_left (h : SpectrumAvoids f (frontier U)) :
    SpectrumAvoids (spectralRestrict h.frontier_compl) (closure U) := by
  simpa only [compl_compl] using
    spectrumAvoids_spectralRestrict_closure_compl_right h.frontier_compl

/-- Under the spectral splitting, `f` is the direct sum of its restrictions to the two spectral
subbundles. -/
theorem spectralSplitting_hom_comp_biprodMap_spectralRestrict (h : SpectrumAvoids f (frontier U)) :
    (spectralSplitting h).hom ≫
        biprod.map (spectralRestrict h) (spectralRestrict h.frontier_compl) =
      f ≫ (spectralSplitting h).hom := by
  apply biprod.hom_ext <;> simp

/-! ### Isomorphisms and direct sums -/

/-- Two endomorphisms of a bundle with the same spectral projector, for sets `U` and `U'`, have
isomorphic spectral subbundles. -/
noncomputable def spectralSubbundleIsoOfEq {f f' : A ⟶ A} {U U' : Set ℂ}
    (h : SpectrumAvoids f (frontier U)) (h' : SpectrumAvoids f' (frontier U'))
    (H : spectralProjector f U h = spectralProjector f' U' h') :
    spectralSubbundle f U h ≅ spectralSubbundle f' U' h' :=
  (spectralRetract h).isoOfIso (spectralRetract h') (.refl A) (by
    rw [spectralRetract_r_i, spectralRetract_r_i, H, Iso.refl_hom, Category.id_comp,
      Category.comp_id])

/-- The isomorphism of spectral subbundles for equal spectral projectors is compatible with the
inclusions. -/
@[reassoc (attr := simp)]
theorem spectralSubbundleIsoOfEq_hom_i {f f' : A ⟶ A} {U U' : Set ℂ}
    (h : SpectrumAvoids f (frontier U)) (h' : SpectrumAvoids f' (frontier U'))
    (H : spectralProjector f U h = spectralProjector f' U' h') :
    (spectralSubbundleIsoOfEq h h' H).hom ≫ (spectralRetract h').i = (spectralRetract h).i := by
  rw [spectralSubbundleIsoOfEq, Retract.isoOfIso_hom_i, Iso.refl_hom, Category.comp_id]

/-- The isomorphism of spectral subbundles for equal spectral projectors is compatible with the
projections. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_spectralSubbundleIsoOfEq_hom {f f' : A ⟶ A} {U U' : Set ℂ}
    (h : SpectrumAvoids f (frontier U)) (h' : SpectrumAvoids f' (frontier U'))
    (H : spectralProjector f U h = spectralProjector f' U' h') :
    (spectralRetract h).r ≫ (spectralSubbundleIsoOfEq h h' H).hom = (spectralRetract h').r := by
  rw [spectralSubbundleIsoOfEq, Retract.r_isoOfIso_hom, Iso.refl_hom, Category.id_comp]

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
    rw [spectralRetract_r_i, spectralProjector_biprodMap]
    apply biprod.hom_ext <;> simp)

/-- The isomorphism from the spectral subbundle of a direct sum is compatible with the
inclusions. -/
@[reassoc (attr := simp)]
theorem spectralSubbundleBiprodIso_hom_biprodMap_i (h : SpectrumAvoids f (frontier U))
    (h' : SpectrumAvoids f' (frontier U)) :
    (spectralSubbundleBiprodIso h h').hom ≫
        biprod.map (spectralRetract h).i (spectralRetract h').i =
      (spectralRetract (h.biprodMap h')).i := by
  rw [spectralSubbundleBiprodIso, Retract.isoOfIso_hom_i, Iso.refl_hom, Category.comp_id]

/-- The isomorphism from the spectral subbundle of a direct sum is compatible with the
projections. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_spectralSubbundleBiprodIso_hom (h : SpectrumAvoids f (frontier U))
    (h' : SpectrumAvoids f' (frontier U)) :
    (spectralRetract (h.biprodMap h')).r ≫ (spectralSubbundleBiprodIso h h').hom =
      biprod.map (spectralRetract h).r (spectralRetract h').r := by
  rw [spectralSubbundleBiprodIso, Retract.r_isoOfIso_hom, Iso.refl_hom, Category.id_comp]

/-- **Additivity of spectral subbundles.** Let `f₁`, `f` and `f₃` be an endomorphism of a split
short complex of bundles. The spectral subbundle of `f` is the direct sum of those of `f₁` and `f₃`.
The splitting need not be compatible with the endomorphisms. -/
theorem nonempty_spectralSubbundle_iso_biprod_of_splitting {S : ShortComplex (FiniteRankAtlas ℂ X)}
    (s : S.Splitting) {f₁ : S.X₁ ⟶ S.X₁} {f : S.X₂ ⟶ S.X₂} {f₃ : S.X₃ ⟶ S.X₃}
    (h₁ : SpectrumAvoids f₁ (frontier U)) (h : SpectrumAvoids f (frontier U))
    (h₃ : SpectrumAvoids f₃ (frontier U)) (hf : f₁ ≫ S.f = S.f ≫ f) (hg : f ≫ S.g = S.g ≫ f₃) :
    Nonempty (spectralSubbundle f U h ≅
      spectralSubbundle f₁ U h₁ ⊞ spectralSubbundle f₃ U h₃) := by
  have hP := spectralProjector_comp_of_comp_eq h₁ h hf
  have hQ := spectralProjector_comp_of_comp_eq h h₃ hg
  have hi₁ : (spectralRetract h₁).i ≫ S.f ≫ spectralProjector f U h =
      (spectralRetract h₁).i ≫ S.f := by
    rw [← hP, spectralRetract_i_spectralProjector_assoc]
  have hi₂ : (spectralRetract h).i ≫ S.g ≫ spectralProjector f₃ U h₃ =
      (spectralRetract h).i ≫ S.g := by
    rw [← hQ, spectralRetract_i_spectralProjector_assoc]
  -- The spectral subbundles form a retract of `S`, hence a split short complex.
  let S' : ShortComplex (FiniteRankAtlas ℂ X) :=
    .mk ((spectralRetract h₁).i ≫ S.f ≫ (spectralRetract h).r)
      ((spectralRetract h).i ≫ S.g ≫ (spectralRetract h₃).r) (by simp [reassoc_of% hi₁])
  let r : Retract S' S :=
    { i := { τ₁ := (spectralRetract h₁).i, τ₂ := (spectralRetract h).i, τ₃ := (spectralRetract h₃).i
             comm₁₂ := by simp [S', hi₁]
             comm₂₃ := by simp [S', hi₂] }
      r := { τ₁ := (spectralRetract h₁).r, τ₂ := (spectralRetract h).r, τ₃ := (spectralRetract h₃).r
             comm₁₂ := by simp [S', reassoc_of% hP]
             comm₂₃ := by simp [S', reassoc_of% hQ] }
      retract := by ext1 <;> simp [S'] }
  exact ⟨(s.ofRetract r).isoBinaryBiproduct⟩

/-! ### Pullbacks and homotopic maps -/

section Pullback

variable {Y : Type*} [TopologicalSpace Y] [IsIdempotentComplete (FiniteRankAtlas ℂ Y)]

/-- The spectral subbundle of a pulled-back endomorphism is the pullback of the spectral
subbundle. -/
noncomputable def spectralSubbundlePullbackIso (h : SpectrumAvoids f (frontier U)) (φ : C(Y, X)) :
    spectralSubbundle (pullbackMap φ f) U (h.pullback φ) ≅ (spectralSubbundle f U h).pullback φ :=
  -- The retract is not given as `(spectralRetract h).map (pullbackFunctor ℂ φ)`, because the lemmas
  -- on `𝟙 (A.pullback φ)` do not apply to maps into `(pullbackFunctor ℂ φ).obj A`.
  (spectralRetract (h.pullback φ)).isoOfIso
    { i := pullbackMap φ (spectralRetract h).i
      r := pullbackMap φ (spectralRetract h).r
      retract := by rw [← pullbackMap_comp, Retract.retract, pullbackMap_id] } (.refl _) (by
    rw [spectralRetract_r_i, ← pullbackMap_spectralProjector h, ← pullbackMap_comp,
      spectralRetract_r_i, Iso.refl_hom, Category.comp_id, Category.id_comp])

/-- The isomorphism from the spectral subbundle of a pulled-back endomorphism is compatible with the
inclusions. -/
@[reassoc (attr := simp)]
theorem spectralSubbundlePullbackIso_hom_pullbackMap_i (h : SpectrumAvoids f (frontier U))
    (φ : C(Y, X)) :
    (spectralSubbundlePullbackIso h φ).hom ≫ pullbackMap φ (spectralRetract h).i =
      (spectralRetract (h.pullback φ)).i := by
  rw [spectralSubbundlePullbackIso, Retract.isoOfIso_hom_i, Iso.refl_hom, Category.comp_id]

/-- The isomorphism from the spectral subbundle of a pulled-back endomorphism is compatible with the
projections. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_spectralSubbundlePullbackIso_hom (h : SpectrumAvoids f (frontier U))
    (φ : C(Y, X)) :
    (spectralRetract (h.pullback φ)).r ≫ (spectralSubbundlePullbackIso h φ).hom =
      pullbackMap φ (spectralRetract h).r := by
  rw [spectralSubbundlePullbackIso, Retract.r_isoOfIso_hom, Iso.refl_hom, Category.id_comp]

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
