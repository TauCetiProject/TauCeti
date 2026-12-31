/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Topology.Grassmannian.Map
public import TauCeti.Topology.Grassmannian.Orthonormal
public import TauCeti.Topology.VectorBundle.IdempotentRange

/-!
# The tautological bundle of a finite Grassmannian and its orthogonal complement

Let `𝕜` be `ℝ` or `ℂ` (more generally `RCLike 𝕜`). A point `V` of the finite Grassmannian
`TauCeti.finiteGrassmannian 𝕜 r N` is an `r`-dimensional subspace of `Fin N → 𝕜`; transported
along the native coordinate identification `WithLp.toLp 2`, it is the subspace
`V.toEuclidean` of `EuclideanSpace 𝕜 (Fin N)`. The orthogonal projections
`V.toEuclidean.starProjection` form a continuous family of idempotent operators on
`EuclideanSpace 𝕜 (Fin N)` (`TauCeti.finiteGrassmannian.continuous_starProjection_toEuclidean`).
Continuity is checked on orthonormal frames: the finite Grassmannian carries the quotient
topology of the span map on orthonormal frames, and for an orthonormal frame `f` the projection
onto its span is `x ↦ ∑ i, ⟪f i, x⟫ • f i` (`Orthonormal.starProjection_apply_eq_sum`).

The image bundle of this family of projections is the tautological bundle
`TauCeti.finiteGrassmannian.Tautological 𝕜 r N`: its fibre over `V` is the range of the
orthogonal projection onto `V`, which is `V.toEuclidean` itself (Mathlib's
`Submodule.range_starProjection`). The complementary projections `1 - p` give the orthogonal
complement bundle `TauCeti.finiteGrassmannian.TautologicalOrthogonal 𝕜 r N`, whose fibre over `V`
is `V.toEuclideanᗮ` (`TauCeti.finiteGrassmannian.range_one_sub_starProjection_toEuclidean`).
They are topological vector bundles of ranks `r` and `N - r`, with model fibres `Fin r → 𝕜` and
`Fin (N - r) → 𝕜` and with the topology of subspaces of the trivial bundle
`finiteGrassmannian 𝕜 r N × EuclideanSpace 𝕜 (Fin N)`. Adding the two components identifies their
direct sum with that trivial bundle
(`TauCeti.finiteGrassmannian.tautologicalProdOrthogonalHomeomorph`): `γ ⊕ γ⊥ ≅ 𝕜ᴺ`.
A frame spanning `V` is a basis of the fibre over `V`
(`TauCeti.finiteGrassmannian.frameBasis`), and its vectors vary continuously with the frame in
the total space (`TauCeti.finiteGrassmannian.continuous_mk_frameBasis`).
These are the bundles whose pullbacks along maps into finite Grassmannians represent vector
bundles in the classification of bundles over compact bases; that classification is not proved
here.

The bundle structures are those of `TauCeti.rangeFiberBundle` and `TauCeti.rangeVectorBundle`,
and the direct-sum comparison is `TauCeti.rangeProdRangeOneSubHomeomorph`, applied to this
continuous family of projections.

## Main definitions

* `TauCeti.finiteGrassmannian.toEuclidean`: a point of the Grassmannian as a subspace of
  `EuclideanSpace 𝕜 (Fin N)`.
* `TauCeti.finiteGrassmannian.mapEuclidean`: the image of a point under a linear automorphism
  of `EuclideanSpace 𝕜 (Fin N)`, read on `Fin N → 𝕜` through `TauCeti.finiteGrassmannian.map`.
* `TauCeti.finiteGrassmannian.Tautological`: the tautological bundle `γ`.
* `TauCeti.finiteGrassmannian.TautologicalOrthogonal`: its orthogonal complement `γ⊥`.
* `TauCeti.finiteGrassmannian.tautologicalProdOrthogonalHomeomorph`: `γ ⊕ γ⊥` is homeomorphic to
  the trivial bundle with fibre `EuclideanSpace 𝕜 (Fin N)`, linearly on each fibre.
* `TauCeti.finiteGrassmannian.quotientProjection`: projection onto the complementary fibre,
  inducing `TauCeti.finiteGrassmannian.quotientEquivTautologicalOrthogonal` on the quotient.
* `TauCeti.finiteGrassmannian.frameBasis`: the basis of a fibre of `γ` given by a frame spanning
  it.

## References

* J. Milnor and J. Stasheff, *Characteristic Classes*, §5, for the tautological bundle
  `γ^r(ℝ^N)` over the Grassmannian and its orthogonal complement.
* A. Hatcher, *Vector Bundles and K-Theory*, §1.2, where local triviality of the tautological
  bundle is likewise proved with orthogonal projections.
-/

public section

open Bundle Module Set

namespace TauCeti

namespace finiteGrassmannian

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- A point `V` of the finite Grassmannian, an `r`-dimensional subspace of `Fin N → 𝕜`,
transported to a subspace of `EuclideanSpace 𝕜 (Fin N)` by the coordinate identification. -/
def toEuclidean (V : finiteGrassmannian 𝕜 r N) : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) :=
  V.val.comap (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).toLinearMap

@[simp] theorem mem_toEuclidean {V : finiteGrassmannian 𝕜 r N} {x : EuclideanSpace 𝕜 (Fin N)} :
    x ∈ V.toEuclidean ↔ WithLp.ofLp x ∈ V.val := Iff.rfl

/-- Distinct points of the Grassmannian give distinct Euclidean subspaces. -/
theorem toEuclidean_injective :
    Function.Injective (toEuclidean : finiteGrassmannian 𝕜 r N → _) := fun V W h ↦ by
  refine Subtype.ext <| Submodule.ext fun x ↦ ?_
  simpa using SetLike.ext_iff.1 h (WithLp.toLp 2 x)

/-- Every `r`-dimensional subspace of `EuclideanSpace 𝕜 (Fin N)` is the transport of a point of the
finite Grassmannian. -/
theorem exists_toEuclidean_eq {U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N))}
    (hU : finrank 𝕜 U = r) : ∃ V : finiteGrassmannian 𝕜 r N, V.toEuclidean = U := by
  refine ⟨⟨U.map (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).toLinearMap,
    ((WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).finrank_map_eq U).trans hU⟩, ?_⟩
  ext x
  rw [mem_toEuclidean, Submodule.mem_map_equiv]
  simp

/-- The image of a point `V` of the finite Grassmannian under a linear automorphism `O` of
`EuclideanSpace 𝕜 (Fin N)`: `TauCeti.finiteGrassmannian.map` of `O` read on `Fin N → 𝕜` through
the coordinate identification `WithLp.linearEquiv`. In coordinates it is `O(V)`
(`TauCeti.finiteGrassmannian.toEuclidean_mapEuclidean`). -/
noncomputable def mapEuclidean (O : EuclideanSpace 𝕜 (Fin N) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (V : finiteGrassmannian 𝕜 r N) : finiteGrassmannian 𝕜 r N :=
  V.map ((WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm ≪≫ₗ O ≪≫ₗ
    WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).toLinearMap (LinearEquiv.injective _)

/-- Read in coordinates, `V.mapEuclidean O` is the image `O(V)`. -/
@[simp]
theorem toEuclidean_mapEuclidean
    (O : EuclideanSpace 𝕜 (Fin N) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (V : finiteGrassmannian 𝕜 r N) :
    (V.mapEuclidean O).toEuclidean =
      V.toEuclidean.map (O : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] _) := by
  ext x
  simp [mapEuclidean]

/-- Moving a point of the finite Grassmannian by the identity leaves it in place. -/
@[simp]
theorem mapEuclidean_refl (V : finiteGrassmannian 𝕜 r N) :
    V.mapEuclidean (LinearEquiv.refl 𝕜 _) = V := by
  rw [mapEuclidean]
  convert map_id V
  exact LinearMap.ext fun x ↦ by simp

/-- Moving a point of the finite Grassmannian by `O` and then by `O'` is moving it by the
composite `O.trans O'`. -/
theorem mapEuclidean_trans
    (O O' : EuclideanSpace 𝕜 (Fin N) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (V : finiteGrassmannian 𝕜 r N) :
    V.mapEuclidean (O.trans O') = (V.mapEuclidean O).mapEuclidean O' := by
  apply toEuclidean_injective
  simp [← Submodule.map_comp]

/-- Moving a point of the finite Grassmannian by `O⁻¹` and then by `O` gives it back. -/
@[simp]
theorem mapEuclidean_mapEuclidean_symm
    (O : EuclideanSpace 𝕜 (Fin N) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (V : finiteGrassmannian 𝕜 r N) : (V.mapEuclidean O.symm).mapEuclidean O = V := by
  rw [← mapEuclidean_trans, LinearEquiv.symm_trans_self, mapEuclidean_refl]

/-- Moving a point of the finite Grassmannian by `O` and then by `O⁻¹` gives it back. -/
@[simp]
theorem mapEuclidean_symm_mapEuclidean
    (O : EuclideanSpace 𝕜 (Fin N) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (V : finiteGrassmannian 𝕜 r N) : (V.mapEuclidean O).mapEuclidean O.symm = V := by
  rw [← mapEuclidean_trans, LinearEquiv.self_trans_symm, mapEuclidean_refl]

/-- The transported subspace still has dimension `r`. -/
@[simp] theorem finrank_toEuclidean (V : finiteGrassmannian 𝕜 r N) :
    finrank 𝕜 V.toEuclidean = r := by
  rw [toEuclidean, Submodule.comap_equiv_eq_map_symm]
  exact ((WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.finrank_map_eq V.val).trans V.property

/-- The orthogonal complement of `V` in `EuclideanSpace 𝕜 (Fin N)` has dimension `N - r`. -/
@[simp] theorem finrank_orthogonal_toEuclidean (V : finiteGrassmannian 𝕜 r N) :
    finrank 𝕜 V.toEuclideanᗮ = N - r := by
  have h := V.toEuclidean.finrank_add_finrank_orthogonal
  rw [finrank_toEuclidean, finrank_euclideanSpace_fin] at h
  omega

/-- The span of a frame, transported to `EuclideanSpace 𝕜 (Fin N)`, is the span of the transported
vectors. -/
theorem toEuclidean_frameSpan (f : finiteFullRankFrame 𝕜 r N) :
    (frameSpan f).toEuclidean =
      Submodule.span 𝕜 (range fun i ↦ (WithLp.toLp 2 (f.val i) : EuclideanSpace 𝕜 (Fin N))) := by
  rw [toEuclidean, coe_frameSpan, Submodule.comap_equiv_eq_map_symm, Submodule.map_span,
    ← range_comp]
  simp [Function.comp_def]

/-- The orthogonal projection onto a point of the finite Grassmannian depends continuously on
the point. -/
@[fun_prop]
theorem continuous_starProjection_toEuclidean :
    Continuous fun V : finiteGrassmannian 𝕜 r N ↦ V.toEuclidean.starProjection := by
  -- Test continuity on orthonormal frames `f`, where the projection onto the span is
  -- `x ↦ ∑ i, ⟪f i, x⟫ • f i`; the Grassmannian is a quotient of the orthonormal frames.
  refine isQuotientMap_frameSpan_toFullRankFrame.continuous_iff.2 <|
    Orthonormal.continuous_starProjection
      (f := fun f : finiteOrthonormalFrame 𝕜 r N ↦ fun i ↦
        (WithLp.toLp 2 (f.val i) : EuclideanSpace 𝕜 (Fin N)))
      (continuous_pi fun i ↦
        (PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp continuous_subtypeVal))
      (fun f ↦ f.property) fun f ↦ ?_
  rw [toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]

/-- The range of the complementary projection is the orthogonal complement. -/
theorem range_one_sub_starProjection_toEuclidean (V : finiteGrassmannian 𝕜 r N) :
    (1 - V.toEuclidean.starProjection).range = V.toEuclideanᗮ := by
  simp

/-- The complementary projections `1 - p` depend continuously on the point of the Grassmannian. -/
theorem continuous_one_sub_starProjection_toEuclidean :
    Continuous fun V : finiteGrassmannian 𝕜 r N ↦ 1 - V.toEuclidean.starProjection :=
  continuous_const.sub continuous_starProjection_toEuclidean

variable (𝕜 r N)

/-- The **tautological bundle** `γ` over the finite Grassmannian: its fibre over `V` is the range
of the orthogonal projection onto `V`, that is, `V` itself as a subspace of
`EuclideanSpace 𝕜 (Fin N)` (`Submodule.range_starProjection`). -/
abbrev Tautological : finiteGrassmannian 𝕜 r N → Type _ :=
  fun V ↦ V.toEuclidean.starProjection.range

/-- The tautological fibre identified with the original coordinate subspace. -/
noncomputable def tautologicalEquiv (V : finiteGrassmannian 𝕜 r N) :
    Tautological 𝕜 r N V ≃ₗ[𝕜] V.val :=
  (LinearEquiv.ofEq _ _ (Submodule.range_starProjection V.toEuclidean)).trans
    ((WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).ofSubmodule' V.val)

@[simp] theorem tautologicalEquiv_apply (V : finiteGrassmannian 𝕜 r N)
    (v : Tautological 𝕜 r N V) : (tautologicalEquiv 𝕜 r N V v : Fin N → 𝕜) =
      WithLp.ofLp v.val := (rfl)

@[simp] theorem tautologicalEquiv_symm_apply (V : finiteGrassmannian 𝕜 r N) (v : V.val) :
    ((tautologicalEquiv 𝕜 r N V).symm v : EuclideanSpace 𝕜 (Fin N)) =
      WithLp.toLp 2 v.val := (rfl)

/-- The fibres of the tautological bundle are finite-dimensional and Hausdorff, so their subspace
topology is the module topology. With it, a linear equivalence onto a fibre is continuous
(`LinearEquiv.toContinuousLinearEquivOfIsModuleTopology`). -/
instance (V : finiteGrassmannian 𝕜 r N) : IsModuleTopology 𝕜 (Tautological 𝕜 r N V) :=
  isModuleTopologyOfFiniteDimensional

/-- The orthogonal complement `γ⊥` of the tautological bundle over the finite Grassmannian: its
fibre over `V` is the range of `1 - p`, for `p` the orthogonal projection onto `V`, that is, the
orthogonal complement of `V` in `EuclideanSpace 𝕜 (Fin N)`
(`TauCeti.finiteGrassmannian.range_one_sub_starProjection_toEuclidean`). -/
abbrev TautologicalOrthogonal : finiteGrassmannian 𝕜 r N → Type _ :=
  fun V ↦ (1 - V.toEuclidean.starProjection).range

/- The fibre dimensions are computed through `LinearEquiv.ofEq`: neither `simp` nor `rw` can
rewrite the submodule inside the dependent type `↥(p V).range`. -/
/-- Every fibre of the tautological bundle is isomorphic to the model fibre `Fin r → 𝕜`. -/
theorem nonempty_continuousLinearEquiv_tautological (V : finiteGrassmannian 𝕜 r N) :
    Nonempty ((Fin r → 𝕜) ≃L[𝕜] Tautological 𝕜 r N V) :=
  FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq <| (finrank_fin_fun 𝕜).trans <|
    (finrank_toEuclidean V).symm.trans
      (LinearEquiv.ofEq _ _ (Submodule.range_starProjection _)).finrank_eq.symm

/-- Every fibre of the orthogonal complement of the tautological bundle is isomorphic to the model
fibre `Fin (N - r) → 𝕜`. -/
theorem nonempty_continuousLinearEquiv_tautologicalOrthogonal (V : finiteGrassmannian 𝕜 r N) :
    Nonempty ((Fin (N - r) → 𝕜) ≃L[𝕜] TautologicalOrthogonal 𝕜 r N V) :=
  FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq <| (finrank_fin_fun 𝕜).trans <|
    (finrank_orthogonal_toEuclidean V).symm.trans
      (LinearEquiv.ofEq _ _ (range_one_sub_starProjection_toEuclidean V)).finrank_eq.symm

/-- The tautological bundle is a fibre bundle with model fibre `Fin r → 𝕜`, its total space
carrying the topology of a subspace of `finiteGrassmannian 𝕜 r N × EuclideanSpace 𝕜 (Fin N)`. -/
noncomputable instance : FiberBundle (Fin r → 𝕜) (Tautological 𝕜 r N) :=
  rangeFiberBundle continuous_starProjection_toEuclidean
    (fun V ↦ V.toEuclidean.isIdempotentElem_starProjection)
    (nonempty_continuousLinearEquiv_tautological 𝕜 r N)

/-- The tautological bundle is a topological vector bundle of rank `r`. -/
instance : VectorBundle 𝕜 (Fin r → 𝕜) (Tautological 𝕜 r N) :=
  rangeVectorBundle continuous_starProjection_toEuclidean
    (fun V ↦ V.toEuclidean.isIdempotentElem_starProjection)
    (nonempty_continuousLinearEquiv_tautological 𝕜 r N)

/-- The orthogonal complement of the tautological bundle is a fibre bundle with model fibre
`Fin (N - r) → 𝕜`, its total space carrying the topology of a subspace of
`finiteGrassmannian 𝕜 r N × EuclideanSpace 𝕜 (Fin N)`. -/
noncomputable instance : FiberBundle (Fin (N - r) → 𝕜) (TautologicalOrthogonal 𝕜 r N) :=
  rangeFiberBundle continuous_one_sub_starProjection_toEuclidean
    (fun V ↦ V.toEuclidean.isIdempotentElem_starProjection.one_sub)
    (nonempty_continuousLinearEquiv_tautologicalOrthogonal 𝕜 r N)

/-- The orthogonal complement of the tautological bundle is a topological vector bundle of rank
`N - r`. -/
instance : VectorBundle 𝕜 (Fin (N - r) → 𝕜) (TautologicalOrthogonal 𝕜 r N) :=
  rangeVectorBundle continuous_one_sub_starProjection_toEuclidean
    (fun V ↦ V.toEuclidean.isIdempotentElem_starProjection.one_sub)
    (nonempty_continuousLinearEquiv_tautologicalOrthogonal 𝕜 r N)

/-- **The tautological bundle and its orthogonal complement sum to a trivial bundle**:
`γ ⊕ γ⊥ ≅ 𝕜ᴺ`. Adding the two components is a homeomorphism from the total space of the direct
sum onto `finiteGrassmannian 𝕜 r N × EuclideanSpace 𝕜 (Fin N)`, over the identity of the
Grassmannian and linear on each fibre. -/
noncomputable def tautologicalProdOrthogonalHomeomorph :
    TotalSpace ((Fin r → 𝕜) × (Fin (N - r) → 𝕜))
        (Tautological 𝕜 r N ×ᵇ TautologicalOrthogonal 𝕜 r N) ≃ₜ
      finiteGrassmannian 𝕜 r N × EuclideanSpace 𝕜 (Fin N) :=
  rangeProdRangeOneSubHomeomorph _ _ continuous_starProjection_toEuclidean
    fun V ↦ V.toEuclidean.isIdempotentElem_starProjection

variable {𝕜 r N}

/- The two evaluation lemmas are not `simp` lemmas, for the reason given at
`TauCeti.rangeProdRangeOneSubHomeomorph_apply`: `simp` would rewrite inside the fibre types. -/

/-- The comparison `γ ⊕ γ⊥ ≅ 𝕜ᴺ` adds the two components of a vector of the direct sum. -/
theorem tautologicalProdOrthogonalHomeomorph_apply
    (v : TotalSpace ((Fin r → 𝕜) × (Fin (N - r) → 𝕜))
      (Tautological 𝕜 r N ×ᵇ TautologicalOrthogonal 𝕜 r N)) :
    tautologicalProdOrthogonalHomeomorph 𝕜 r N v =
      (v.proj, (v.snd.1 : EuclideanSpace 𝕜 (Fin N)) + v.snd.2) :=
  rangeProdRangeOneSubHomeomorph_apply _ _ _ _ v

/-- The inverse of `γ ⊕ γ⊥ ≅ 𝕜ᴺ` splits a vector by the orthogonal projections onto `V` and onto
its orthogonal complement. -/
theorem tautologicalProdOrthogonalHomeomorph_symm_apply
    (q : finiteGrassmannian 𝕜 r N × EuclideanSpace 𝕜 (Fin N)) :
    (tautologicalProdOrthogonalHomeomorph 𝕜 r N).symm q =
      ⟨q.1, (q.1.toEuclidean.starProjection.rangeRestrict q.2,
        (1 - q.1.toEuclidean.starProjection).rangeRestrict q.2)⟩ :=
  rangeProdRangeOneSubHomeomorph_symm_apply _ _ _ _ q

/-- The universal quotient map, with values in the complement bundle. It sends a
coordinate vector to its perpendicular component. -/
noncomputable def quotientProjection (V : finiteGrassmannian 𝕜 r N) :
    (Fin N → 𝕜) →L[𝕜] TautologicalOrthogonal 𝕜 r N V :=
  (1 - V.toEuclidean.starProjection).rangeRestrict.comp
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin N ↦ 𝕜)).symm.toContinuousLinearMap

@[simp] theorem coe_quotientProjection_apply (V : finiteGrassmannian 𝕜 r N)
    (x : Fin N → 𝕜) :
    (V.quotientProjection x).val =
      WithLp.toLp 2 x - V.toEuclidean.starProjection (WithLp.toLp 2 x) := by
  simp only [quotientProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.rangeRestrict,
    ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv]
  simp

/-- The universal quotient is continuous on the total space of the trivial bundle. -/
@[fun_prop] theorem continuous_quotientProjection :
    Continuous fun p : finiteGrassmannian 𝕜 r N × (Fin N → 𝕜) ↦
      TotalSpace.mk' (Fin (N - r) → 𝕜) p.1 (p.1.quotientProjection p.2) := by
  apply (isEmbedding_totalSpace_range _ _).continuous_iff.mpr
  simp only [Function.comp_def, coe_quotientProjection_apply]
  have hx : Continuous fun p : finiteGrassmannian 𝕜 r N × (Fin N → 𝕜) ↦ WithLp.toLp 2 p.2 :=
    (PiLp.continuous_toLp 2 _).comp continuous_snd
  exact continuous_fst.prodMk (hx.sub
    ((continuous_starProjection_toEuclidean.comp continuous_fst).clm_apply hx))

/-- The kernel of the quotient projection is exactly the original coordinate plane. -/
@[simp] theorem ker_quotientProjection (V : finiteGrassmannian 𝕜 r N) :
    V.quotientProjection.ker = V.val := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.ext_iff,
    coe_quotientProjection_apply, Submodule.coe_zero, sub_eq_zero]
  rw [eq_comm, Submodule.starProjection_eq_self_iff]
  simp

/-- The quotient projection fixes vectors already in the complementary fibre. -/
@[simp] theorem quotientProjection_ofLp (V : finiteGrassmannian 𝕜 r N)
    (x : TautologicalOrthogonal 𝕜 r N V) :
    V.quotientProjection (WithLp.ofLp x.val) = x := by
  apply Subtype.ext
  rw [coe_quotientProjection_apply, WithLp.toLp_ofLp, ← Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff]
  rw [← range_one_sub_starProjection_toEuclidean]
  exact x.property

/-- Every complementary vector represents a quotient class. -/
theorem quotientProjection_surjective (V : finiteGrassmannian 𝕜 r N) :
    Function.Surjective V.quotientProjection :=
  fun x ↦ ⟨WithLp.ofLp x.val, V.quotientProjection_ofLp x⟩

/-- The coordinate quotient by the plane is canonically isomorphic to the complementary
bundle fibre. This equivalence uses the quotient of the coordinate space with its sup norm,
so it need not be isometric. -/
noncomputable def quotientEquivTautologicalOrthogonal (V : finiteGrassmannian 𝕜 r N) :
    ((Fin N → 𝕜) ⧸ V.val) ≃L[𝕜] TautologicalOrthogonal 𝕜 r N V :=
  letI : IsClosed (V.val : Set (Fin N → 𝕜)) := V.val.isClosed_of_finiteDimensional
  ((Submodule.quotEquivOfEq _ _ V.ker_quotientProjection.symm).trans
    (V.quotientProjection.toLinearMap.quotKerEquivOfSurjective
      V.quotientProjection_surjective)).toContinuousLinearEquiv

@[simp] theorem quotientEquivTautologicalOrthogonal_mk (V : finiteGrassmannian 𝕜 r N)
    (x : Fin N → 𝕜) :
    V.quotientEquivTautologicalOrthogonal (Submodule.Quotient.mk x) =
      V.quotientProjection x := by
  unfold quotientEquivTautologicalOrthogonal
  simp only [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk,
    ContinuousLinearMap.coe_coe]

@[simp] theorem quotientEquivTautologicalOrthogonal_symm_apply (V : finiteGrassmannian 𝕜 r N)
    (x : TautologicalOrthogonal 𝕜 r N V) :
    V.quotientEquivTautologicalOrthogonal.symm x = Submodule.Quotient.mk (WithLp.ofLp x.val) := by
  apply V.quotientEquivTautologicalOrthogonal.injective
  simp

/-- The topology on the complementary bundle is the quotient topology from the trivial
bundle. Thus maps out of the universal quotient can be tested on coordinate representatives. -/
theorem isQuotientMap_quotientProjection :
    Topology.IsQuotientMap fun p : finiteGrassmannian 𝕜 r N × (Fin N → 𝕜) ↦
      TotalSpace.mk' (Fin (N - r) → 𝕜) p.1 (p.1.quotientProjection p.2) := by
  have hc := (isEmbedding_totalSpace_range (Fin (N - r) → 𝕜)
    (fun V : finiteGrassmannian 𝕜 r N ↦ 1 - V.toEuclidean.starProjection)).continuous
  refine Topology.IsQuotientMap.of_inverse
    ((continuous_fst.comp hc).prodMk ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hc)))
    continuous_quotientProjection ?_
  rintro ⟨V, x⟩
  simp [Function.comp_def]

/-- A frame `f` spanning `V` is a basis of the fibre of the tautological bundle over `V`. The
point `V` is a parameter, with a proof `hV` that `f` spans it, so that frames with the same
span give bases of the same fibre type. -/
noncomputable def frameBasis (f : finiteFullRankFrame 𝕜 r N) {V : finiteGrassmannian 𝕜 r N}
    (hV : frameSpan f = V) : Basis (Fin r) 𝕜 (Tautological 𝕜 r N V) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i ↦ ⟨WithLp.toLp 2 (f.val i), by
      rw [Submodule.range_starProjection, ← hV, toEuclidean_frameSpan]
      exact Submodule.subset_span ⟨i, rfl⟩⟩)
    (.of_comp (Submodule.subtype _) f.linearIndependent_toLp) <| (Fintype.card_fin r).trans <|
      (finrank_toEuclidean V).symm.trans
        (LinearEquiv.ofEq _ _ (Submodule.range_starProjection _)).finrank_eq.symm

/-- The vectors of `frameBasis f hV` are the vectors of the frame `f`. -/
@[simp]
theorem coe_frameBasis_apply (f : finiteFullRankFrame 𝕜 r N) {V : finiteGrassmannian 𝕜 r N}
    (hV : frameSpan f = V) (i : Fin r) :
    (frameBasis f hV i : EuclideanSpace 𝕜 (Fin N)) = WithLp.toLp 2 (f.val i) := by
  simp [frameBasis]

/-- Acting on a frame by a matrix `A` changes the basis of the tautological fibre by `A`. -/
theorem frameBasis_smul_apply (A : GL (Fin r) 𝕜) (f : finiteFullRankFrame 𝕜 r N)
    {V : finiteGrassmannian 𝕜 r N} (hV : frameSpan f = V) (hV' : frameSpan (A • f) = V)
    (j : Fin r) :
    frameBasis (A • f) hV' j = ∑ i, (A : Matrix (Fin r) (Fin r) 𝕜) j i • frameBasis f hV i := by
  ext1
  simp [WithLp.toLp_sum, WithLp.toLp_smul]

/-- The determinant of the basis given by `A • f` against the basis given by `f` is the
determinant of `A`. -/
theorem det_frameBasis_smul (A : GL (Fin r) 𝕜) (f : finiteFullRankFrame 𝕜 r N)
    {V : finiteGrassmannian 𝕜 r N} (hV : frameSpan f = V) (hV' : frameSpan (A • f) = V) :
    (frameBasis f hV).det (frameBasis (A • f) hV') = (A : Matrix (Fin r) (Fin r) 𝕜).det := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Basis.toMatrix_apply, frameBasis_smul_apply A f hV hV',
    Basis.repr_sum_self]

/-- Each vector of a frame, as a point of the total space of the tautological bundle over the
span of the frame, depends continuously on the frame. -/
theorem continuous_mk_frameBasis (i : Fin r) :
    Continuous fun f : finiteFullRankFrame 𝕜 r N ↦
      (⟨frameSpan f, frameBasis f rfl i⟩ : TotalSpace (Fin r → 𝕜) (Tautological 𝕜 r N)) :=
  (isEmbedding_totalSpace_range _ _).continuous_iff.2 <| by
    simp only [Function.comp_def, coe_frameBasis_apply]
    exact continuous_frameSpan.prodMk <| (PiLp.continuous_toLp 2 _).comp <|
      (continuous_apply i).comp continuous_subtypeVal

end finiteGrassmannian

end TauCeti
