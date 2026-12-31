/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.StarProjection.Basic
public import TauCeti.Topology.VectorBundle.Pullback
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.Hom

/-!
# Orthogonal duality on finite Grassmannians

The homeomorphism `TauCeti.finiteGrassmannian.orthogonalHomeomorph` transports
`Euclidean.grassmannianOrthogonalHomeomorph` from projections to coordinate subspaces.
The tautological bundle on the complementary Grassmannian pulls back to the orthogonal
complement bundle. This realizes the universal quotient by choosing the unique representative
of each coset perpendicular to the plane.

Over the complex numbers the complement uses the Hermitian inner product. The identification
of perpendicular vectors with linear forms annihilating the plane is conjugate-linear.
-/

public noncomputable section

open Bundle Module Euclidean Euclidean.grassmannian

namespace TauCeti.finiteGrassmannian

variable {𝕜 : Type*} [RCLike 𝕜] {k q N : ℕ}

/-- Orthogonal complementation from the Grassmannian of `k`-planes to that of `q`-planes. -/
def orthogonalHomeomorph (h : k + q = N) :
    finiteGrassmannian 𝕜 k N ≃ₜ finiteGrassmannian 𝕜 q N :=
  let e := LinearIsometryEquiv.refl 𝕜 (EuclideanSpace 𝕜 (Fin N))
  (finiteGrassmannianHomeomorph k e).trans
    ((grassmannianOrthogonalHomeomorph (by simpa using h)).trans
      (finiteGrassmannianHomeomorph q e).symm)

/-- In Euclidean coordinates the image plane is the orthogonal complement. -/
@[simp] theorem toEuclidean_orthogonalHomeomorph (h : k + q = N)
    (V : finiteGrassmannian 𝕜 k N) :
    (orthogonalHomeomorph h V).toEuclidean = V.toEuclideanᗮ := by
  simp only [orthogonalHomeomorph, Homeomorph.trans_apply,
    toEuclidean_finiteGrassmannianHomeomorph_symm, range_coe_grassmannianOrthogonalHomeomorph,
    coe_finiteGrassmannianHomeomorph_apply, LinearIsometryEquiv.conjStarAlgEquiv_starProjection,
    Submodule.range_starProjection]
  simp

/-- The inverse takes orthogonal complements in the other direction. -/
@[simp] theorem orthogonalHomeomorph_symm (h : k + q = N) :
    (orthogonalHomeomorph (𝕜 := 𝕜) h).symm =
      orthogonalHomeomorph ((add_comm q k).trans h) := by
  ext V : 1
  apply (orthogonalHomeomorph h).injective
  rw [Homeomorph.apply_symm_apply]
  exact toEuclidean_injective (by simp)

/-- The complementary bundle fibre over `V` is the tautological fibre at `Vᗮ`. -/
def orthogonalTautologicalEquiv (h : k + q = N) (V : finiteGrassmannian 𝕜 k N) :
    TautologicalOrthogonal 𝕜 k N V ≃L[𝕜] Tautological 𝕜 q N (orthogonalHomeomorph h V) :=
  ContinuousLinearEquiv.ofEq _ _ (by
    rw [range_one_sub_starProjection_toEuclidean, Submodule.range_starProjection,
      toEuclidean_orthogonalHomeomorph])

@[simp] theorem coe_orthogonalTautologicalEquiv_apply (h : k + q = N)
    (V : finiteGrassmannian 𝕜 k N) (x : TautologicalOrthogonal 𝕜 k N V) :
    (orthogonalTautologicalEquiv h V x).val = x.val := (rfl)

@[simp] theorem coe_orthogonalTautologicalEquiv_symm_apply (h : k + q = N)
    (V : finiteGrassmannian 𝕜 k N) (x : Tautological 𝕜 q N (orthogonalHomeomorph h V)) :
    ((orthogonalTautologicalEquiv h V).symm x).val = x.val := (rfl)

/-- The orthogonal complement bundle is the pullback of the tautological bundle
along orthogonal complementation, linearly on each fibre. -/
def orthogonalTautologicalHomeomorph (h : k + q = N) :
    TotalSpace (Fin (N - k) → 𝕜) (TautologicalOrthogonal 𝕜 k N) ≃ₜ
      TotalSpace (Fin q → 𝕜) (orthogonalHomeomorph h *ᵖ (Tautological 𝕜 q N)) := by
  refine bundleHomeomorph (E₂ := orthogonalHomeomorph h *ᵖ (Tautological 𝕜 q N))
    (orthogonalTautologicalEquiv h) ?_
  have hc := (isEmbedding_totalSpace_range (Fin (N - k) → 𝕜)
    (fun V : finiteGrassmannian 𝕜 k N ↦ 1 - V.toEuclidean.starProjection)).continuous
  refine Pullback.continuous_iff.2 ⟨continuous_fst.comp hc, ?_⟩
  apply (isEmbedding_totalSpace_range _ _).continuous_iff.mpr
  exact ((orthogonalHomeomorph h).continuous.comp (continuous_fst.comp hc)).prodMk
    (continuous_snd.comp hc)

@[simp] theorem orthogonalTautologicalHomeomorph_apply (h : k + q = N)
    (p : TotalSpace (Fin (N - k) → 𝕜) (TautologicalOrthogonal 𝕜 k N)) :
    orthogonalTautologicalHomeomorph (𝕜 := 𝕜) h p =
      TotalSpace.mk' (Fin q → 𝕜) p.proj (orthogonalTautologicalEquiv h p.proj p.snd) := by
  unfold orthogonalTautologicalHomeomorph
  apply bundleHomeomorph_apply

@[simp] theorem orthogonalTautologicalHomeomorph_symm_apply (h : k + q = N)
    (p : TotalSpace (Fin q → 𝕜) (orthogonalHomeomorph h *ᵖ (Tautological 𝕜 q N))) :
    (orthogonalTautologicalHomeomorph (𝕜 := 𝕜) h).symm p =
      TotalSpace.mk' (Fin (N - k) → 𝕜) p.proj
        ((orthogonalTautologicalEquiv h p.proj).symm p.snd) := by
  unfold orthogonalTautologicalHomeomorph
  apply bundleHomeomorph_symm_apply

/-- The universal quotient map, with values in the complement bundle. It sends a
coordinate vector to its perpendicular component. -/
def quotientProjection (V : finiteGrassmannian 𝕜 k N) :
    (Fin N → 𝕜) →L[𝕜] TautologicalOrthogonal 𝕜 k N V :=
  (1 - V.toEuclidean.starProjection).rangeRestrict.comp
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin N ↦ 𝕜)).symm.toContinuousLinearMap

@[simp] theorem coe_quotientProjection_apply (V : finiteGrassmannian 𝕜 k N)
    (x : Fin N → 𝕜) :
    (V.quotientProjection x).val =
      WithLp.toLp 2 x - V.toEuclidean.starProjection (WithLp.toLp 2 x) := (rfl)

/-- The universal quotient is continuous on the total space of the trivial bundle. -/
@[fun_prop] theorem continuous_quotientProjection :
    Continuous fun p : finiteGrassmannian 𝕜 k N × (Fin N → 𝕜) ↦
      TotalSpace.mk' (Fin (N - k) → 𝕜) p.1 (p.1.quotientProjection p.2) := by
  apply (isEmbedding_totalSpace_range _ _).continuous_iff.mpr
  exact continuous_fst.prodMk
    ((continuous_one_sub_starProjection_toEuclidean.comp continuous_fst).clm_apply
      ((PiLp.continuous_toLp 2 _).comp continuous_snd))

/-- The kernel of the quotient projection is exactly the original coordinate plane. -/
@[simp] theorem ker_quotientProjection (V : finiteGrassmannian 𝕜 k N) :
    V.quotientProjection.ker = V.val := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.ext_iff, coe_quotientProjection_apply,
    Submodule.coe_zero, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
  simp

/-- The quotient projection fixes vectors already in the complementary fibre. -/
@[simp] theorem quotientProjection_ofLp (V : finiteGrassmannian 𝕜 k N)
    (x : TautologicalOrthogonal 𝕜 k N V) :
    V.quotientProjection (WithLp.ofLp x.val) = x := by
  apply Subtype.ext
  rw [coe_quotientProjection_apply, WithLp.toLp_ofLp, ← Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff]
  rw [← range_one_sub_starProjection_toEuclidean]
  exact x.property

/-- Every complementary vector represents a quotient class. -/
theorem quotientProjection_surjective (V : finiteGrassmannian 𝕜 k N) :
    Function.Surjective V.quotientProjection :=
  fun x ↦ ⟨WithLp.ofLp x.val, V.quotientProjection_ofLp x⟩

/-- The coordinate quotient by the plane is canonically isomorphic to the complementary
bundle fibre. This equivalence uses the quotient of the coordinate space with its sup norm,
so it need not be isometric. -/
def quotientEquivTautologicalOrthogonal (V : finiteGrassmannian 𝕜 k N) :
    ((Fin N → 𝕜) ⧸ V.val) ≃L[𝕜] TautologicalOrthogonal 𝕜 k N V :=
  letI : IsClosed (V.val : Set (Fin N → 𝕜)) := V.val.isClosed_of_finiteDimensional
  ((Submodule.quotEquivOfEq _ _ V.ker_quotientProjection.symm).trans
    (V.quotientProjection.toLinearMap.quotKerEquivOfSurjective
      V.quotientProjection_surjective)).toContinuousLinearEquiv

@[simp] theorem quotientEquivTautologicalOrthogonal_mk (V : finiteGrassmannian 𝕜 k N)
    (x : Fin N → 𝕜) :
    V.quotientEquivTautologicalOrthogonal (Submodule.Quotient.mk x) =
      V.quotientProjection x := by
  -- Both quotient equivalences compute on representatives.
  exact LinearMap.quotKerEquivOfSurjective_apply_mk V.quotientProjection.toLinearMap
    V.quotientProjection_surjective x

@[simp] theorem quotientEquivTautologicalOrthogonal_symm_apply (V : finiteGrassmannian 𝕜 k N)
    (x : TautologicalOrthogonal 𝕜 k N V) :
    V.quotientEquivTautologicalOrthogonal.symm x = Submodule.Quotient.mk (WithLp.ofLp x.val) := by
  apply V.quotientEquivTautologicalOrthogonal.injective
  simp

/-- The topology on the complementary bundle is the quotient topology from the trivial
bundle. Thus maps out of the universal quotient can be tested on coordinate representatives. -/
theorem isQuotientMap_quotientProjection :
    Topology.IsQuotientMap fun p : finiteGrassmannian 𝕜 k N × (Fin N → 𝕜) ↦
      TotalSpace.mk' (Fin (N - k) → 𝕜) p.1 (p.1.quotientProjection p.2) := by
  have hc := (isEmbedding_totalSpace_range (Fin (N - k) → 𝕜)
    (fun V : finiteGrassmannian 𝕜 k N ↦ 1 - V.toEuclidean.starProjection)).continuous
  refine Topology.IsQuotientMap.of_inverse
    ((continuous_fst.comp hc).prodMk ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hc)))
    continuous_quotientProjection ?_
  rintro ⟨V, x⟩
  simp [Function.comp_def]

end TauCeti.finiteGrassmannian
