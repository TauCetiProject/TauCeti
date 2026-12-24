/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.SeparatedMap
public import TauCeti.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Limit
import TauCeti.Topology.Algebra.Group.Covering
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Integral morphisms are proper on points

Let `K` be an algebraically closed normed field, for instance an algebraic closure of `ℚ_ℓ`, which
is neither complete nor locally compact. An integral homomorphism `φ : A → B` of `k`-algebras
induces a proper map `x ↦ x ∘ φ` from the `K`-points of `B` to those of `A`, for the topology of
pointwise convergence. In particular the map is closed. No finiteness assumption on `A` or `B` is
needed, and properness does not come from compactness of anything in `K`: it is continuity of roots.

Indeed let the points `x ∘ φ` converge to `y` along an ultrafilter. An element `b` of `B` satisfies
a monic equation over `A`, so `x b` is a root of a monic polynomial whose coefficients converge to
those of a monic polynomial over `K`. As this limit polynomial splits, `x b` converges to one of its
roots (`Polynomial.Monic.exists_mem_roots_tendsto_of_ultrafilter`). The limits for all `b` together
form a point of `B` over `y`.

A finite homomorphism to a Hopf algebra has finite kernel on points with values in a domain. If the
domain is a Hausdorff topological ring this kernel is discrete, so the map on points is locally
injective; here no norm and no algebraic closedness are needed.

## Main results

* `TauCeti.PointTopology.isProperMap_comap_of_isIntegral`: an integral homomorphism of algebras
  induces a proper map on points.
* `BialgHom.isProperMap_mapDomain_of_isIntegral`: the same for the convolution points of
  bialgebras.
* `BialgHom.isLocallyInjective_mapDomain`: a finite homomorphism from a bialgebra to a Hopf algebra
  is locally injective on convolution points.
-/

public section

open Filter Topology Polynomial TauCeti.PointTopology

namespace TauCeti.PointTopology

variable {k A B K : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [NormedField K] [IsAlgClosed K] [Algebra k K]

/-- **Integral morphisms are proper on points.** An integral homomorphism of `k`-algebras induces a
proper map on points with values in an algebraically closed normed field. The field need not be
complete or locally compact. -/
theorem isProperMap_comap_of_isIntegral {φ : A →ₐ[k] B} (hφ : φ.toRingHom.IsIntegral) :
    IsProperMap fun x : B →ₐ[k] K ↦ x.comp φ := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr ⟨continuous_comap φ, fun 𝒰 y hy ↦ ?_⟩
  -- the values of the points at each `b : B` are roots of the specialisations of a monic relation
  have key (b : B) : ∃ l, Tendsto (fun x : B →ₐ[k] K ↦ x b) 𝒰 (𝓝 l) := by
    obtain ⟨p, hp, hpb⟩ := hφ b
    have hroot (x : B →ₐ[k] K) : (p.map (x.comp φ : A →+* K)).IsRoot (x b) := by
      have h := congrArg x hpb
      rw [map_zero, ← AlgHom.coe_toRingHom, hom_eval₂] at h
      rwa [IsRoot.def, eval_map]
    obtain ⟨l, -, hl⟩ := (hp.map (y : A →+* K)).exists_mem_roots_tendsto_of_ultrafilter
      (IsAlgClosed.splits _) (𝒰 := 𝒰) (F := fun x ↦ p.map (x.comp φ : A →+* K))
      (a := fun x ↦ x b) (.of_forall fun x ↦ hp.map _)
      (.of_forall fun x ↦ by simp [hp.natDegree_map])
      (fun i _ ↦ by
        simpa [Function.comp_def] using ((continuous_eval (p.coeff i)).tendsto y).comp hy)
      (.of_forall hroot)
    exact ⟨l, hl⟩
  choose l hl using key
  -- the pointwise limits form a point, as the points are closed in the space of all functions
  have hemb := isClosedEmbedding_eval_generators (k := k) (R := K) (a := (id : B → B)) (by simp)
  have hlim : Tendsto (fun (x : B →ₐ[k] K) (b : B) ↦ x b) 𝒰 (𝓝 l) := tendsto_pi_nhds.2 hl
  obtain ⟨z, rfl⟩ := hemb.isClosed_range.mem_of_tendsto hlim (.of_forall Set.mem_range_self)
  exact ⟨z, hemb.isInducing.tendsto_nhds_iff.2 hlim⟩

end TauCeti.PointTopology

namespace BialgHom

section Integral

variable {k H₁ H₂ K : Type*} [CommRing k] [CommRing H₁] [Bialgebra k H₁] [CommRing H₂]
  [Bialgebra k H₂] [NormedField K] [IsAlgClosed K] [Algebra k K]

/-- An integral homomorphism of commutative bialgebras induces a proper map on convolution points
with values in an algebraically closed normed field. -/
theorem isProperMap_mapDomain_of_isIntegral {φ : H₁ →ₐc[k] H₂}
    (hφ : φ.toAlgHom.toRingHom.IsIntegral) : IsProperMap (mapDomain (A := K) φ) := by
  let e₁ := (isHomeomorph_ofConv (k := k) (A := H₁) (R := K)).homeomorph _
  let e₂ := (isHomeomorph_ofConv (k := k) (A := H₂) (R := K)).homeomorph _
  have h : e₁ ∘ mapDomain (A := K) φ = (fun x : H₂ →ₐ[k] K ↦ x.comp φ.toAlgHom) ∘ e₂ :=
    ofConv_comp_mapDomain φ
  rw [← e₁.comp_isProperMap_iff, h]
  exact (isProperMap_comap_of_isIntegral hφ).comp e₂.isProperMap

end Integral

section Finite

variable {k H₁ H₂ K : Type*} [CommRing k] [CommRing H₁] [Bialgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [CommRing K] [IsDomain K] [Algebra k K]

/-- A finite homomorphism from a commutative bialgebra to a commutative Hopf algebra induces a
locally injective homomorphism on points with values in a Hausdorff topological domain. -/
theorem isLocallyInjective_mapDomain [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {φ : H₁ →ₐc[k] H₂} (hφ : φ.toAlgHom.Finite) :
    IsLocallyInjective (mapDomain (A := K) φ) :=
  have := finite_ker_mapDomain (K := K) hφ
  MonoidHom.isLocallyInjective_of_isDiscrete_ker _ (Set.toFinite _).isDiscrete

end Finite

end BialgHom
