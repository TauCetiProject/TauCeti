/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.GroupTheory.CrossedCocycle.DenseExtension
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Inflation of L-homomorphisms along a dense homomorphism

Let `W` act on two affine groups `G₁` and `G₂` through homomorphisms with open kernel, and let
`ι : W' → W` be a continuous homomorphism with dense image. An example is the map from the Weil
group of a local field to the absolute Galois group. Every L-homomorphism over `W` pulls back to one
over `W'`, by `TauCeti.Langlands.LHom.comap`, and is determined by its pull-back, by
`TauCeti.Langlands.LHom.comap_injective`. This file says which L-homomorphisms `(f, a)` over `W'`
are pull-backs.

If `a` is trivial on `ι⁻¹(U)` for a neighbourhood `U` of `1` in `W`, then `(f, a)` is the pull-back
of an L-homomorphism over `W` with locally constant crossed cocycle, and conversely. If `W` is
nonarchimedean and `G₂(E)` has no small subgroups, then all crossed cocycles over `W` are locally
constant, and this describes all pull-backs. The group `G₂(E)` has no small subgroups if `E` is `ℝ`
or `ℂ` and `G₂` is of finite type (`TauCeti.PointTopology.hasNoSmallSubgroups`).

## Main results

* `TauCeti.Langlands.LHom.isLocallyConstant_cocycle`: the crossed cocycle of an L-homomorphism is
  locally constant if `W` is nonarchimedean and `G₂(E)` has no small subgroups.
* `TauCeti.Langlands.LHom.exists_isLocallyConstant_comap_eq_iff`: the pull-backs of L-homomorphisms
  with locally constant crossed cocycle.
* `TauCeti.Langlands.LHom.exists_comap_eq_iff`: all pull-backs, if `W` is nonarchimedean and `G₂(E)`
  has no small subgroups.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory WithConv TauCeti.CommHopfAlgCat Topology

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B : _root_.CommHopfAlgCat.{u} E}
  {W W' : Type*} [Group W] [TopologicalSpace W] [Group W'] [TopologicalSpace W']
  {σ : W →* Aut A} {τ : W →* Aut B} {ι : W' →ₜ* W}

/-- The crossed cocycle of an L-homomorphism is locally constant if the group `W` is nonarchimedean,
for example profinite, the action on the target has open kernel and the points of the target have no
small subgroups. -/
theorem isLocallyConstant_cocycle [NonarchimedeanGroup W]
    (hB : HasNoSmallSubgroups (WithConv (B →ₐ[E] E))) (hτ : IsOpen (τ.ker : Set W))
    (φ : LHom σ τ) : IsLocallyConstant φ.cocycle :=
  CrossedCocycle.isLocallyConstant_of_isOpen_of_hasNoSmallSubgroups φ.continuous_cocycle hB hτ
    fun γ hγ δ _ ↦ by
      rw [φ.cocycle.apply_mul, MonoidHom.mem_ker.mp (ker_le_ker_pointsAction τ E hγ),
        MulAut.one_apply]

/-- **L-homomorphisms that are pull-backs along a dense homomorphism.** Let `ι : W' → W` have dense
image. An L-homomorphism over `W'` is the pull-back of one over `W` with locally constant crossed
cocycle exactly when its crossed cocycle is trivial at the elements `w` with `ι w` near `1`. -/
theorem exists_isLocallyConstant_comap_eq_iff [IsTopologicalGroup W]
    (hι : DenseRange ι) (hσ : IsOpen (σ.ker : Set W))
    (hτ : IsOpen (τ.ker : Set W)) {φ : LHom (σ.comp (ι : W' →* W)) (τ.comp (ι : W' →* W))} :
    (∃ ψ : LHom σ τ, IsLocallyConstant ψ.cocycle ∧ ψ.comap ι = φ) ↔
      ∀ᶠ w in Filter.comap ι (𝓝 1), φ.cocycle w = 1 := by
  refine ⟨?_, fun hφ ↦ ?_⟩
  · rintro ⟨ψ, hψ, rfl⟩
    refine Filter.eventually_comap.mpr ?_
    filter_upwards [hψ.eventually_eq 1] with w hw w' hw'
    rw [comap_cocycle_apply, hw', hw, ψ.cocycle.apply_one]
  obtain ⟨a, ha, haφ⟩ := CrossedCocycle.exists_isLocallyConstant_comap_eq_of_denseRange
    (ι := (ι : W' →* W)) hι (Subgroup.isOpen_mono (ker_le_ker_pointsAction τ E) hτ)
    (φ.cocycle.comapOfEq (.id W') (pointsAction_comp τ (ι : W' →* W) E))
    (Filter.eventually_comap.mp hφ) fun w hw ↦ by simpa using hw w rfl
  have haφ' (w : W') : a (ι w) = φ.cocycle w := by
    simpa using DFunLike.congr_fun haφ w
  have key (w : W) : a w • (((τ w)⁻¹).asIso.hom ≫ φ.hom) = φ.hom ≫ ((σ w)⁻¹).asIso.hom := by
    -- All three maps are locally constant, so `w` can be moved into the image of `ι`.
    have hστ := (σ.isLocallyConstant_of_isOpen_ker hσ).prodMk (τ.isLocallyConstant_of_isOpen_ker hτ)
    obtain ⟨w', hw'⟩ := hι.exists_mem_open ((ha.prodMk hστ).isOpen_fiber (a w, σ w, τ w)) ⟨w, rfl⟩
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hw'
    rw [← hw'.1, ← hw'.2.1, ← hw'.2.2, haφ']
    exact φ.cocycle_smul w'
  exact ⟨⟨φ.hom, a, ha.continuous, key⟩, ha, LHom.ext (comap_hom ..)
    (CrossedCocycle.ext fun w ↦ by simpa using haφ' w)⟩

/-- **L-homomorphisms that are pull-backs along a dense homomorphism to a nonarchimedean group.**
If `W` is nonarchimedean and the points of the target have no small subgroups, then an
L-homomorphism over `W'` is a pull-back exactly when its crossed cocycle is trivial at the elements
`w` with `ι w` near `1`. -/
theorem exists_comap_eq_iff [NonarchimedeanGroup W]
    (hB : HasNoSmallSubgroups (WithConv (B →ₐ[E] E))) (hι : DenseRange ι)
    (hσ : IsOpen (σ.ker : Set W)) (hτ : IsOpen (τ.ker : Set W))
    {φ : LHom (σ.comp (ι : W' →* W)) (τ.comp (ι : W' →* W))} :
    (∃ ψ : LHom σ τ, ψ.comap ι = φ) ↔ ∀ᶠ w in Filter.comap ι (𝓝 1), φ.cocycle w = 1 := by
  simp only [← exists_isLocallyConstant_comap_eq_iff hι hσ hτ,
    isLocallyConstant_cocycle hB hτ, true_and]

end TauCeti.Langlands.LHom
