/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Eigenspace
public import TauCeti.LinearAlgebra.Eigenspace.ClusterSpace
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.ClusterSpace
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart

/-!
# Spectral projectors of endomorphisms of complex vector bundles

Let `f` be an endomorphism of a complex vector bundle `A` over a space `X`, and let `U` be a set of
complex numbers whose frontier contains no eigenvalue of `f` on any fibre. The Riesz idempotents of
the operators `f x` for the parts of their spectra in `U` form an idempotent endomorphism of `A`,
the *spectral projector* `TauCeti.FiniteRankAtlas.spectralProjector`. On the fibre over `x` it is
the identity on the generalized eigenvectors of `f x` for eigenvalues in `U`, and zero on those for
eigenvalues outside `U`, and it is the only bundle map with this property
(`TauCeti.FiniteRankAtlas.eq_spectralProjector_iff`). When `U` is an open disc it is given on each
fibre by the contour integral `(2πi)⁻¹ ∮ (z - f x)⁻¹ dz` over the boundary circle
(`TauCeti.FiniteRankAtlas.fiberCLM_spectralProjector_ball`).

No operator is assumed normal and no metric on the bundle is chosen, so the projector is in general
not orthogonal. It is natural for all bundle maps `g` with `f ≫ g = g ≫ f'`
(`TauCeti.FiniteRankAtlas.spectralProjector_comp_of_comp_eq`), for pullbacks and for direct sums.
For the unit disc this is the projector that splits the clutching function `z - f` over `X × S¹`, to
which the elementary proof of Bott periodicity reduces the general linear clutching function.

## Main definitions

* `TauCeti.FiniteRankAtlas.SpectrumAvoids`: no fibre of an endomorphism has a spectral value in a
  given set.
* `TauCeti.FiniteRankAtlas.spectralProjector`: the spectral projector of an endomorphism.

## Main results

* `TauCeti.FiniteRankAtlas.eq_spectralProjector_iff`: the characterization by generalized
  eigenvectors.
* `TauCeti.FiniteRankAtlas.range_fiberMap_spectralProjector`,
  `TauCeti.FiniteRankAtlas.ker_fiberMap_spectralProjector`: its range and its kernel on each fibre.
* `TauCeti.FiniteRankAtlas.finrank_range_fiberMap_spectralProjector`: its rank counts the
  eigenvalues in `U` with their algebraic multiplicities.
* `TauCeti.FiniteRankAtlas.spectralProjector_eq_of_maxGenEigenspace_le`: endomorphisms with
  corresponding generalized eigenspaces have the same spectral projectors.
* `TauCeti.FiniteRankAtlas.isIso_smul_add_smul_id_iff`: when `s f + t` is an isomorphism, for
  functions `s` and `t` on the base.
* `TauCeti.FiniteRankAtlas.fiberCLM_spectralProjector_ball`: the contour integral formula.
* `TauCeti.FiniteRankAtlas.spectralProjector_comp_of_comp_eq`,
  `TauCeti.FiniteRankAtlas.pullbackMap_spectralProjector`,
  `TauCeti.FiniteRankAtlas.spectralProjector_biprodMap`: naturality for intertwining bundle maps,
  pullbacks and direct sums.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math. 112
  (1964), 229–247, §4.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.2.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.1.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Metric Module.End Topology

namespace TauCeti.FiniteRankAtlas

universe u

variable {X : Type u} [TopologicalSpace X] {A D : FiniteRankAtlas ℂ X}

/-! ### Endomorphisms whose spectrum avoids a set -/

/-- The spectral values of an endomorphism of a complex bundle on a fibre are its eigenvalues
there. -/
theorem mem_spectrum_fiberCLM_iff {f : A ⟶ A} {x : X} {μ : ℂ} :
    μ ∈ spectrum ℂ (f.fiberCLM x) ↔ HasEigenvalue (f.fiberMap x) μ := by
  rw [ContinuousLinearMap.spectrum_eq, Hom.coe_fiberCLM, hasEigenvalue_iff_mem_spectrum]

/-- The endomorphism `f` has no spectral value in `Z` on any fibre. -/
def SpectrumAvoids (f : A ⟶ A) (Z : Set ℂ) : Prop :=
  ∀ x, Disjoint Z (spectrum ℂ (f.fiberCLM x))

theorem spectrumAvoids_iff {f : A ⟶ A} {Z : Set ℂ} :
    SpectrumAvoids f Z ↔ ∀ x, Disjoint Z (spectrum ℂ (f.fiberCLM x)) := Iff.rfl

/-- The spectrum of `f` avoids `Z` exactly when no element of `Z` is an eigenvalue of `f` on a
fibre. -/
theorem spectrumAvoids_iff_not_hasEigenvalue {f : A ⟶ A} {Z : Set ℂ} :
    SpectrumAvoids f Z ↔ ∀ x, ∀ μ ∈ Z, ¬HasEigenvalue (f.fiberMap x) μ := by
  simp only [spectrumAvoids_iff, Set.disjoint_left, mem_spectrum_fiberCLM_iff]

namespace SpectrumAvoids

variable {f : A ⟶ A} {f' : D ⟶ D} {U Z : Set ℂ}

protected theorem disjoint (h : SpectrumAvoids f Z) (x : X) :
    Disjoint Z (spectrum ℂ (f.fiberCLM x)) := h x

theorem mono {Z' : Set ℂ} (h : SpectrumAvoids f Z) (hZ : Z' ⊆ Z) : SpectrumAvoids f Z' :=
  fun x ↦ (h x).mono_left hZ

/-- The frontiers of a set and of its complement agree, so the spectrum avoids both or neither. -/
theorem frontier_compl (h : SpectrumAvoids f (frontier U)) : SpectrumAvoids f (frontier Uᶜ) := by
  rwa [_root_.frontier_compl]

/-- Pulling back an endomorphism does not create spectral values. -/
theorem pullback (h : SpectrumAvoids f Z) {Y : Type*} [TopologicalSpace Y] (φ : C(Y, X)) :
    SpectrumAvoids (pullbackMap φ f) Z := fun y ↦ by
  rw [fiberCLM_pullbackMap]
  -- The fibre of the pullback at `y` is literally the fibre at `φ y`.
  exact h (φ y)

/-- If an injective bundle map `g` satisfies `f ≫ g = g ≫ f'`, every eigenvalue of `f` is an
eigenvalue of `f'`. -/
theorem of_comp_eq (h : SpectrumAvoids f' Z) {g : A ⟶ D}
    (hg : ∀ x, Function.Injective (g.fiberMap x)) (hfg : f ≫ g = g ≫ f') : SpectrumAvoids f Z := by
  simp only [spectrumAvoids_iff_not_hasEigenvalue, hasEigenvalue_iff, not_not] at h ⊢
  refine fun x μ hμ ↦ (Submodule.eq_bot_iff _).2 fun v hv ↦ (map_eq_zero_iff _ (hg x)).1 ?_
  -- `g` maps eigenvectors of `f` to eigenvectors of `f'`, or to zero.
  exact (Submodule.mem_bot ℂ).1 <| (h x μ hμ).le <| mapsTo_genEigenspace_of_comp _
    (by rw [← fiberMap_comp, ← fiberMap_comp, hfg]) μ 1 hv

/-- Conjugating an endomorphism by an isomorphism does not change its spectral values. -/
theorem of_iso (h : SpectrumAvoids f Z) (e : A ≅ D) (he : f ≫ e.hom = e.hom ≫ f') :
    SpectrumAvoids f' Z :=
  h.of_comp_eq (g := e.inv) (fun x ↦ Function.LeftInverse.injective
      (e.finiteRankAtlas_fiberMap_inv_hom_id_apply x))
    (by rw [← cancel_epi e.hom, ← reassoc_of% he, e.hom_inv_id, e.hom_inv_id_assoc,
      Category.comp_id])

/-- If neither of two endomorphisms has a spectral value in `Z`, neither does their direct sum:
every eigenvalue of `biprod.map f f'` is an eigenvalue of `f` or of `f'`. -/
theorem biprodMap (h : SpectrumAvoids f Z) (h' : SpectrumAvoids f' Z) :
    SpectrumAvoids (biprod.map f f') Z := by
  simp only [spectrumAvoids_iff_not_hasEigenvalue, hasEigenvalue_iff, not_not] at h h' ⊢
  refine fun x μ hμ ↦ (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  -- The projections map eigenvectors of the sum to eigenvectors of the summands, or to zero.
  have h₁ : (biprod.fst : A ⊞ D ⟶ A).fiberMap x v = 0 := (Submodule.mem_bot ℂ).1 <|
    (h x μ hμ).le <| mapsTo_genEigenspace_of_comp _
      (by rw [← fiberMap_comp, ← fiberMap_comp, biprod.map_fst]) μ 1 hv
  have h₂ : (biprod.snd : A ⊞ D ⟶ D).fiberMap x v = 0 := (Submodule.mem_bot ℂ).1 <|
    (h' x μ hμ).le <| mapsTo_genEigenspace_of_comp _
      (by rw [← fiberMap_comp, ← fiberMap_comp, biprod.map_snd]) μ 1 hv
  have ht := LinearMap.congr_fun
    (congrArg (fun k : A ⊞ D ⟶ A ⊞ D ↦ k.fiberMap x) (biprod.total (X := A) (Y := D))) v
  simpa only [fiberMap_add, fiberMap_comp, LinearMap.add_apply, LinearMap.comp_apply, h₁, h₂,
    map_zero, add_zero, fiberMap_id, LinearMap.id_apply] using ht.symm

end SpectrumAvoids

/-- The spectrum of a direct sum of endomorphisms avoids `Z` exactly when the spectra of both
summands do. -/
@[simp]
theorem spectrumAvoids_biprodMap_iff {f : A ⟶ A} {f' : D ⟶ D} {Z : Set ℂ} :
    SpectrumAvoids (biprod.map f f') Z ↔ SpectrumAvoids f Z ∧ SpectrumAvoids f' Z :=
  ⟨fun h ↦ ⟨h.of_comp_eq (Retract.finiteRankAtlas_fiberMap_i_injective
        ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩) (biprod.inl_map f f').symm,
      h.of_comp_eq (Retract.finiteRankAtlas_fiberMap_i_injective
        ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩) (biprod.inr_map f f').symm⟩,
    fun h ↦ h.1.biprodMap h.2⟩

open Polynomial in
/-- For an endomorphism `f` and continuous functions `s` and `t` on the base, `s f + t` is an
isomorphism exactly when `s x * ν + t x ≠ 0` for every eigenvalue `ν` of `f` on the fibre over
`x`. -/
theorem isIso_smul_add_smul_id_iff {f : A ⟶ A} {s t : C(X, ℂ)} :
    IsIso (s • f + t • 𝟙 A) ↔ ∀ x ν, HasEigenvalue (f.fiberMap x) ν → s x * ν + t x ≠ 0 := by
  refine (isIso_iff_bijective _).trans (forall_congr' fun x ↦ ?_)
  have h : (s • f + t • 𝟙 A).fiberMap x =
      aeval (f.fiberMap x) (C (s x) * Polynomial.X + C (t x)) := by
    ext v
    simp [Module.algebraMap_end_apply]
  rw [h, bijective_aeval_iff]
  simp

/-! ### The spectral projector -/

variable {f : A ⟶ A} {f' : D ⟶ D} {U : Set ℂ}

/-- The Riesz idempotents on the fibres form a continuous map of the total space. -/
private theorem continuous_mk_rieszIdempotent (h : SpectrumAvoids f (frontier U)) :
    Continuous fun p : TotalSpace Unit A.Fiber ↦ (⟨p.proj, rieszIdempotent (f.fiberCLM p.proj)
      (spectrumClopensOf (f.fiberCLM p.proj) U) p.snd⟩ : TotalSpace Unit A.Fiber) := by
  refine (continuous_totalSpaceMap_iff (φ := fun x ↦ rieszIdempotent (f.fiberCLM x)
    (spectrumClopensOf (f.fiberCLM x) U))).2 fun z ↦ ?_
  -- Read `f` in the charts at `z`, as a family `T` of matrices.
  obtain ⟨T, hT, hev⟩ := f.exists_continuousAt_chartCLM_comp z
  have hσ : ∀ᶠ x in 𝓝 z, Disjoint (frontier U) (spectrum ℂ (T x)) := by
    filter_upwards [hev, (A.isOpen_chartBaseSet z).mem_nhds (A.mem_chartBaseSet_self z)]
      with x hx hxz
    obtain ⟨e, he⟩ := isInvertible_chartCLM hxz
    have hTx : T x = e.conjContinuousAlgEquiv (f.fiberCLM x) := by
      ext1 v
      have := DFunLike.congr_fun hx (e.symm v)
      rw [← he] at this
      simpa using this.symm
    rw [hTx, AlgEquiv.spectrum_eq]
    exact h.disjoint x
  -- The matrices of the Riesz idempotents are the Riesz idempotents of the matrices.
  refine ⟨fun x ↦ rieszIdempotent (T x) (spectrumClopensOf (T x) U),
    (continuousAt_rieszIdempotent_spectrumClopensOf hσ.self_of_nhds).comp hT, ?_⟩
  filter_upwards [hev, hσ] with x hx hxσ
  exact ContinuousLinearMap.comp_rieszIdempotent_spectrumClopensOf_of_comp_eq (h.disjoint x) hxσ hx

/-- The **spectral projector** of an endomorphism `f` of a complex bundle for a set `U` whose
frontier contains no spectral value of `f`: on each fibre it is the Riesz idempotent of the part of
the spectrum of `f` in `U`. -/
noncomputable def spectralProjector (f : A ⟶ A) (U : Set ℂ) (h : SpectrumAvoids f (frontier U)) :
    A ⟶ A where
  fiberMap x := (rieszIdempotent (f.fiberCLM x) (spectrumClopensOf (f.fiberCLM x) U)).toLinearMap
  continuous_totalSpaceMap := continuous_mk_rieszIdempotent h

/-- On each fibre, the spectral projector is a Riesz idempotent. -/
@[simp]
theorem fiberCLM_spectralProjector (h : SpectrumAvoids f (frontier U)) (x : X) :
    (spectralProjector f U h).fiberCLM x =
      rieszIdempotent (f.fiberCLM x) (spectrumClopensOf (f.fiberCLM x) U) :=
  ContinuousLinearMap.coe_inj.1 (Hom.coe_fiberCLM _ x)

/-- On each fibre, the spectral projector is the linear map underlying a Riesz idempotent. -/
@[simp]
theorem fiberMap_spectralProjector (h : SpectrumAvoids f (frontier U)) (x : X) :
    (spectralProjector f U h).fiberMap x =
      (rieszIdempotent (f.fiberCLM x) (spectrumClopensOf (f.fiberCLM x) U)).toLinearMap := (rfl)

/-- The spectral projector is idempotent. -/
@[reassoc (attr := simp)]
theorem spectralProjector_comp_self (h : SpectrumAvoids f (frontier U)) :
    spectralProjector f U h ≫ spectralProjector f U h = spectralProjector f U h :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_spectralProjector, ← ContinuousLinearMap.mul_def]
    exact (isIdempotentElem_rieszIdempotent _ _).eq

/-- **Naturality of spectral projectors**: a bundle map that intertwines two endomorphisms
intertwines their spectral projectors. -/
@[reassoc]
theorem spectralProjector_comp_of_comp_eq (h : SpectrumAvoids f (frontier U))
    (h' : SpectrumAvoids f' (frontier U)) {g : A ⟶ D} (hg : f ≫ g = g ≫ f') :
    spectralProjector f U h ≫ g = g ≫ spectralProjector f' U h' :=
  hom_ext_fiberCLM fun x ↦ by
    simp only [fiberCLM_comp, fiberCLM_spectralProjector]
    refine ContinuousLinearMap.comp_rieszIdempotent_spectrumClopensOf_of_comp_eq (h.disjoint x)
      (h'.disjoint x) ?_
    simpa only [fiberCLM_comp] using congrArg (fun k : A ⟶ D ↦ k.fiberCLM x) hg

/-- The spectral projector of `f` commutes with `f`. -/
@[reassoc]
theorem spectralProjector_comp_comm (h : SpectrumAvoids f (frontier U)) :
    spectralProjector f U h ≫ f = f ≫ spectralProjector f U h :=
  spectralProjector_comp_of_comp_eq h h rfl

/-- The spectral projectors for a set and for its complement are complementary. -/
theorem spectralProjector_compl (h : SpectrumAvoids f (frontier U)) :
    spectralProjector f Uᶜ h.frontier_compl = 𝟙 A - spectralProjector f U h :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_sub, fiberCLM_id, fiberCLM_spectralProjector, fiberCLM_spectralProjector,
      spectrumClopensOf_compl (h.disjoint x), rieszIdempotent_compl, ContinuousLinearMap.one_def]

/-- The spectral projector is the identity exactly when all spectral values lie in `U`. -/
theorem spectralProjector_eq_id_iff (h : SpectrumAvoids f (frontier U)) :
    spectralProjector f U h = 𝟙 A ↔ ∀ x, spectrum ℂ (f.fiberCLM x) ⊆ U := by
  refine ⟨fun hP x μ hμ ↦ ?_, fun hU ↦ hom_ext_fiberCLM fun x ↦ ?_⟩
  · have hx : rieszIdempotent (f.fiberCLM x) (spectrumClopensOf (f.fiberCLM x) U) = 1 := by
      rw [← fiberCLM_spectralProjector h, hP, fiberCLM_id, ContinuousLinearMap.one_def]
    rw [rieszIdempotent_eq_one_iff] at hx
    rw [← mem_spectrumClopensOf (h.disjoint x) (x := ⟨μ, hμ⟩), hx, ← SetLike.mem_coe,
      TopologicalSpace.Clopens.coe_top]
    exact Set.mem_univ _
  · rw [fiberCLM_spectralProjector, fiberCLM_id, ← ContinuousLinearMap.one_def,
      rieszIdempotent_eq_one_iff]
    ext μ
    simpa [mem_spectrumClopensOf (h.disjoint x)] using hU x μ.property

/-- The spectral projector is zero exactly when no spectral value lies in `U`. -/
theorem spectralProjector_eq_zero_iff (h : SpectrumAvoids f (frontier U)) :
    spectralProjector f U h = 0 ↔ SpectrumAvoids f U := by
  have := spectralProjector_eq_id_iff h.frontier_compl
  rw [spectralProjector_compl h, sub_eq_self] at this
  simp only [this, spectrumAvoids_iff, Set.subset_compl_iff_disjoint_left]

/-! ### Generalized eigenvectors -/

/-- On each fibre, the range of the spectral projector is the cluster space of `U`, the sum of the
generalized eigenspaces for the scalars in `U`. -/
theorem range_fiberMap_spectralProjector (h : SpectrumAvoids f (frontier U)) (x : X) :
    ((spectralProjector f U h).fiberMap x).range = (f.fiberCLM x).clusterSpace U := by
  rw [fiberMap_spectralProjector]
  exact ContinuousLinearMap.range_rieszIdempotent_spectrumClopensOf_eq_clusterSpace (h.disjoint x)

/-- On each fibre, the kernel of the spectral projector is the cluster space of `Uᶜ`, the sum of the
generalized eigenspaces for the scalars outside `U`. -/
theorem ker_fiberMap_spectralProjector (h : SpectrumAvoids f (frontier U)) (x : X) :
    ((spectralProjector f U h).fiberMap x).ker = (f.fiberCLM x).clusterSpace Uᶜ := by
  rw [fiberMap_spectralProjector]
  exact ContinuousLinearMap.ker_rieszIdempotent_spectrumClopensOf_eq_clusterSpace_compl
    (h.disjoint x)

open ContinuousLinearMap in
/-- On each fibre, the rank of the spectral projector is the number of eigenvalues in `U`, counted
with algebraic multiplicity. -/
theorem finrank_range_fiberMap_spectralProjector (h : SpectrumAvoids f (frontier U)) (x : X) :
    Module.finrank ℂ ((spectralProjector f U h).fiberMap x).range =
      ∑ᶠ ν ∈ U, Module.finrank ℂ (maxGenEigenspace (f.fiberMap x) ν) := by
  rw [fiberMap_spectralProjector, ← Hom.coe_fiberCLM]
  exact finrank_range_rieszIdempotent_spectrumClopensOf_eq_finsum_finrank_maxGenEigenspace _
    (h.disjoint x)

/-- The spectral projector fixes the generalized eigenvectors for scalars in `U`. -/
theorem fiberMap_spectralProjector_apply_of_mem (h : SpectrumAvoids f (frontier U)) {x : X} {ν : ℂ}
    (hν : ν ∈ U) {v : A.Fiber x} (hv : v ∈ maxGenEigenspace (f.fiberMap x) ν) :
    (spectralProjector f U h).fiberMap x v = v := by
  have hv' : v ∈ ((spectralProjector f U h).fiberMap x).range := by
    rw [← Hom.coe_fiberCLM] at hv
    rw [range_fiberMap_spectralProjector]
    exact ContinuousLinearMap.maxGenEigenspace_le_clusterSpace hν hv
  obtain ⟨w, rfl⟩ := hv'
  rw [← LinearMap.comp_apply, ← fiberMap_comp, spectralProjector_comp_self]

/-- The spectral projector vanishes on the generalized eigenvectors for scalars outside `U`. -/
theorem fiberMap_spectralProjector_apply_of_notMem (h : SpectrumAvoids f (frontier U)) {x : X}
    {ν : ℂ} (hν : ν ∉ U) {v : A.Fiber x} (hv : v ∈ maxGenEigenspace (f.fiberMap x) ν) :
    (spectralProjector f U h).fiberMap x v = 0 := by
  rw [← Hom.coe_fiberCLM] at hv
  rw [← LinearMap.mem_ker, ker_fiberMap_spectralProjector]
  exact ContinuousLinearMap.maxGenEigenspace_le_clusterSpace hν hv

/-- **Characterization of the spectral projector**: it is the only bundle map that is the identity
on the generalized eigenvectors of `f` for scalars in `U` and zero on those for scalars outside
`U`. -/
theorem eq_spectralProjector_iff (h : SpectrumAvoids f (frontier U)) {p : A ⟶ A} :
    p = spectralProjector f U h ↔ ∀ x ν, ∀ v ∈ maxGenEigenspace (f.fiberMap x) ν,
      (ν ∈ U → p.fiberMap x v = v) ∧ (ν ∉ U → p.fiberMap x v = 0) := by
  refine ⟨?_, fun hp ↦ hom_ext fun x ↦ ?_⟩
  · rintro rfl x ν v hv
    exact ⟨fun hν ↦ fiberMap_spectralProjector_apply_of_mem h hν hv,
      fun hν ↦ fiberMap_spectralProjector_apply_of_notMem h hν hv⟩
  -- The generalized eigenvectors span the fibre.
  rw [← sub_eq_zero, ← LinearMap.ker_eq_top, eq_top_iff,
    ← iSup_maxGenEigenspace_eq_top (f.fiberMap x)]
  refine iSup_le fun ν v hv ↦ ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  by_cases hν : ν ∈ U
  · rw [(hp x ν v hv).1 hν, fiberMap_spectralProjector_apply_of_mem h hν hv]
  · rw [(hp x ν v hv).2 hν, fiberMap_spectralProjector_apply_of_notMem h hν hv]

/-- Let `f` and `f'` be endomorphisms of the same bundle. If every generalized eigenspace of `f` for
an eigenvalue `ν` lies in one of `f'` for a scalar `ν'` that is in `U'` exactly when `ν` is in `U`,
the spectral projectors of `f` for `U` and of `f'` for `U'` agree. For instance `f'` can be a
function of `f` that maps `U` to `U'` and the complement of `U` to that of `U'`. -/
theorem spectralProjector_eq_of_maxGenEigenspace_le {f f' : A ⟶ A} {U U' : Set ℂ}
    (h : SpectrumAvoids f (frontier U)) (h' : SpectrumAvoids f' (frontier U'))
    (H : ∀ x ν, HasEigenvalue (f.fiberMap x) ν → ∃ ν', (ν' ∈ U' ↔ ν ∈ U) ∧
      maxGenEigenspace (f.fiberMap x) ν ≤ maxGenEigenspace (f'.fiberMap x) ν') :
    spectralProjector f U h = spectralProjector f' U' h' := by
  refine ((eq_spectralProjector_iff h).2 fun x ν v hv ↦ ?_).symm
  by_cases hν : HasEigenvalue (f.fiberMap x) ν
  · obtain ⟨ν', hU, hle⟩ := H x ν hν
    exact ⟨fun hν ↦ fiberMap_spectralProjector_apply_of_mem h' (hU.2 hν) (hle hv),
      fun hν ↦ fiberMap_spectralProjector_apply_of_notMem h' (mt hU.1 hν) (hle hv)⟩
  · -- A scalar that is not an eigenvalue has no generalized eigenvectors besides zero.
    obtain rfl : v = 0 := by
      by_contra hv0
      exact hν (maxGenEigenspace_ne_bot_iff.1 fun h0 ↦ hv0 (by simpa [h0] using hv))
    simp

/-! ### Contour integrals, pullbacks and direct sums -/

open Complex Real in
/-- **Contour integral formula.** If no spectral value of `f` lies on the circle `|z - c| = r`, the
spectral projector for the open disc inside it is `(2πi)⁻¹ ∮_{|z - c| = r} (z - f x)⁻¹ dz` on the
fibre over `x`. -/
theorem fiberCLM_spectralProjector_ball {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : SpectrumAvoids f (sphere c r)) (x : X) :
    (spectralProjector f (ball c r) (h.mono frontier_ball_subset_sphere)).fiberCLM x =
      (2 * π * I)⁻¹ • ∮ z in C(c, r), resolvent (f.fiberCLM x) z := by
  rw [fiberCLM_spectralProjector, ← spectrumBallClopens_def,
    rieszIdempotent_spectrumBallClopens hr (h.disjoint x)]

/-- The spectral projector commutes with pullback along continuous maps. -/
@[simp]
theorem pullbackMap_spectralProjector (h : SpectrumAvoids f (frontier U)) {Y : Type*}
    [TopologicalSpace Y] (φ : C(Y, X)) :
    pullbackMap φ (spectralProjector f U h) =
      spectralProjector (pullbackMap φ f) U (h.pullback φ) :=
  hom_ext_fiberCLM fun y ↦ by
    rw [fiberCLM_pullbackMap, fiberCLM_spectralProjector, fiberCLM_spectralProjector,
      fiberCLM_pullbackMap]
    -- The fibre of the pullback at `y` is literally the fibre at `φ y`.
    rfl

/-- The spectral projector of a direct sum is the direct sum of the spectral projectors. -/
@[simp]
theorem spectralProjector_biprodMap (h : SpectrumAvoids (biprod.map f f') (frontier U)) :
    spectralProjector (biprod.map f f') U h =
      biprod.map (spectralProjector f U (spectrumAvoids_biprodMap_iff.1 h).1)
        (spectralProjector f' U (spectrumAvoids_biprodMap_iff.1 h).2) := by
  apply biprod.hom_ext
  · rw [biprod.map_fst]
    exact spectralProjector_comp_of_comp_eq _ _ (biprod.map_fst f f')
  · rw [biprod.map_snd]
    exact spectralProjector_comp_of_comp_eq _ _ (biprod.map_snd f f')

end TauCeti.FiniteRankAtlas
