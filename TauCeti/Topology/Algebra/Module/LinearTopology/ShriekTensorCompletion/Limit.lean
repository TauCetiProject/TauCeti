/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Topology.Algebra.Module.LinearTopology.ShriekTensorCompletion.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Topology.Algebra.IsUniformGroup.DiscreteQuotients
import TauCeti.Topology.UniformSpace.DiscreteUniformity

/-!
# The completed tensor product as an inverse limit

Let `V` and `W` be topological modules over a commutative ring `R`. The completed tensor product
`V ⊗^! W`, that is `TauCeti.ShriekTensorCompletion R V W`, has a projection to the discrete module
`(V / U) ⊗ (W / T)` for every pair of open submodules `U ⊆ V` and `T ⊆ W`. This file proves that
these projections identify `V ⊗^! W` with the inverse limit of the modules `(V / U) ⊗ (W / T)`,
as topological modules, and that it suffices to take the limit over any family of pairs `(U i, T i)`
that is cofinal among all pairs of open submodules. For example, for Laurent series one may take the
pairs `(tⁿ R⟦t⟧, tⁿ R⟦t⟧)`.

Here `(V / U) ⊗ (W / T)` carries the topology of `ShriekTensorCompletion.Basic` for the quotient
topologies on `V / U` and `W / T`, which is discrete by
`TauCeti.ShriekTensorCompletion.discreteTopology_tensorProduct_quotient`. The inverse limit has the
subspace topology of the product of these modules. To use these topologies elsewhere, open the scope
`TauCeti.ShriekTensorCompletion`.

## Main definitions

* `TauCeti.ShriekTensorCompletion.proj`: the projection to `(V / U) ⊗ (W / T)`.
* `TauCeti.ShriekTensorCompletion.limit`: the inverse limit of the modules `(V / U i) ⊗ (W / T i)`.
* `TauCeti.ShriekTensorCompletion.toLimit`: the canonical map to the inverse limit.
* `TauCeti.ShriekTensorCompletion.limitEquiv`: the identification of the completed tensor product
  with the inverse limit.

## Main results

* `TauCeti.ShriekTensorCompletion.hasBasis_nhds_zero_ker_proj`: the kernels of the projections form
  a basis of neighbourhoods of zero.

## References

* A. Beilinson, *Remarks on topological algebras*, Mosc. Math. J. 8 (2008), §1.1.
-/

public section

open Filter Topology TensorProduct UniformSpace

namespace TauCeti

namespace ShriekTensorCompletion

section Limit

variable {R V W ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {U : ι → Submodule R V} {T : ι → Submodule R W}

variable (U T) in
/-- The inverse limit of the modules `(V / U i) ⊗ (W / T i)` along the inclusions between the pairs
`(U i, T i)`: the families `y` for which `y i` is sent to `y j` whenever `U i ≤ U j` and
`T i ≤ T j`. -/
def limit : Submodule R (∀ i, (V ⧸ U i) ⊗[R] (W ⧸ T i)) where
  carrier := {y | ∀ i j (h : U i ≤ U j) (h' : T i ≤ T j),
    TensorProduct.map (Submodule.factor h) (Submodule.factor h') (y i) = y j}
  add_mem' hy hz i j h h' := by simp [hy i j h h', hz i j h h']
  zero_mem' i j h h' := by simp
  smul_mem' r y hy i j h h' := by simp [hy i j h h']

/-- Membership in the inverse limit is compatibility with the transition maps. -/
@[simp]
theorem mem_limit {y : ∀ i, (V ⧸ U i) ⊗[R] (W ⧸ T i)} :
    y ∈ limit U T ↔ ∀ i j (h : U i ≤ U j) (h' : T i ≤ T j),
      TensorProduct.map (Submodule.factor h) (Submodule.factor h') (y i) = y j :=
  Iff.rfl

end Limit

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]

/-- The tensor product `(V / U) ⊗ (W / T)` is discrete for open submodules `U` and `T`. -/
theorem discreteTopology_tensorProduct_quotient {U : Submodule R V} {T : Submodule R W}
    (hU : IsOpen (U : Set V)) (hT : IsOpen (T : Set W)) :
    DiscreteTopology ((V ⧸ U) ⊗[R] (W ⧸ T)) := by
  have hU' : U.mkQ ⁻¹' {0} = U := by ext; simp
  have hT' : T.mkQ ⁻¹' {0} = T := by ext; simp
  exact discreteTopology_tensorProduct_of_isOpen_singleton_zero
    (U.isQuotientMap_mkQ.isOpen_preimage.1 (hU' ▸ hU))
    (T.isQuotientMap_mkQ.isOpen_preimage.1 (hT' ▸ hT))

/-- The projection of the completed tensor product to the discrete module `(V / U) ⊗ (W / T)`, for
open submodules `U` and `T`. -/
noncomputable def proj {U : Submodule R V} {T : Submodule R W} (hU : IsOpen (U : Set V))
    (hT : IsOpen (T : Set W)) : ShriekTensorCompletion R V W →L[R] (V ⧸ U) ⊗[R] (W ⧸ T) :=
  have := discreteTopology_tensorProduct_quotient hU hT
  have : DiscreteUniformity ((V ⧸ U) ⊗[R] (W ⧸ T)) := IsRightUniformAddGroup.discreteUniformity
  ContinuousLinearMap.fromCompletion
    ⟨TensorProduct.map U.mkQ T.mkQ, continuous_tensorMap U.mkQL T.mkQL⟩

section Proj

variable {U U' : Submodule R V} {T T' : Submodule R W} (hU : IsOpen (U : Set V))
  (hT : IsOpen (T : Set W))

/-- On `V ⊗[R] W` the projection is the quotient map in both factors. -/
@[simp]
theorem proj_coe (z : V ⊗[R] W) : proj hU hT z = TensorProduct.map U.mkQ T.mkQ z :=
  have := discreteTopology_tensorProduct_quotient hU hT
  have : DiscreteUniformity ((V ⧸ U) ⊗[R] (W ⧸ T)) := IsRightUniformAddGroup.discreteUniformity
  ContinuousLinearMap.fromCompletion_apply_coe _ z

/-- The projections of the completed tensor product to its discrete quotients are surjective. -/
theorem proj_surjective : Function.Surjective (proj hU hT) := fun y ↦ by
  obtain ⟨z, rfl⟩ := TensorProduct.map_surjective U.mkQ_surjective T.mkQ_surjective y
  exact ⟨z, proj_coe hU hT z⟩

/-- The kernels of the projections are open. -/
theorem isOpen_ker_proj :
    IsOpen (LinearMap.ker (proj hU hT).toLinearMap : Set (ShriekTensorCompletion R V W)) := by
  have := discreteTopology_tensorProduct_quotient hU hT
  convert (isOpen_discrete {0}).preimage (proj hU hT).continuous
  ext
  simp

/-- The components of an induced map: if `f` maps `U` into `U'` and `g` maps `T` into `T'`, then the
projection of `map f g x` to `(V' / U') ⊗ (W' / T')` is the image of the projection of `x` to
`(V / U) ⊗ (W / T)`. -/
theorem proj_map {V' W' : Type*} [AddCommGroup V'] [Module R V'] [TopologicalSpace V']
    [AddCommGroup W'] [Module R W'] [TopologicalSpace W']
    {U' : Submodule R V'} {T' : Submodule R W'} (hU' : IsOpen (U' : Set V'))
    (hT' : IsOpen (T' : Set W')) (f : V →L[R] V') (g : W →L[R] W')
    (hf : U ≤ U'.comap (f : V →ₗ[R] V')) (hg : T ≤ T'.comap (g : W →ₗ[R] W'))
    (x : ShriekTensorCompletion R V W) :
    proj hU' hT' (map f g x) =
      TensorProduct.map (U.mapQ U' (f : V →ₗ[R] V') hf) (T.mapQ T' (g : W →ₗ[R] W') hg)
        (proj hU hT x) := by
  have := discreteTopology_tensorProduct_quotient hU hT
  have := discreteTopology_tensorProduct_quotient hU' hT'
  refine DFunLike.congr_fun (continuousLinearMap_ext (f := proj hU' hT' ∘L map f g)
    (g := ContinuousLinearMap.comp ⟨TensorProduct.map (U.mapQ U' (f : V →ₗ[R] V') hf)
      (T.mapQ T' (g : W →ₗ[R] W') hg), continuous_of_discreteTopology⟩ (proj hU hT))
    fun v w ↦ ?_) x
  simp

/-- The projections are compatible with the transition maps. -/
@[simp]
theorem tensorMap_factor_proj (hU' : IsOpen (U' : Set V)) (hT' : IsOpen (T' : Set W)) (h : U ≤ U')
    (h' : T ≤ T') (x : ShriekTensorCompletion R V W) :
    TensorProduct.map (Submodule.factor h) (Submodule.factor h') (proj hU hT x) =
      proj hU' hT' x := by
  simpa using (proj_map hU hT hU' hT' (.id R V) (.id R W) h h' x).symm

end Proj

section Cofinal

variable {ι : Type*} {U : ι → Submodule R V} {T : ι → Submodule R W}
  (hU : ∀ i, IsOpen (U i : Set V)) (hT : ∀ i, IsOpen (T i : Set W))
  (hUT : ∀ (U' : Submodule R V) (T' : Submodule R W), IsOpen (U' : Set V) → IsOpen (T' : Set W) →
    ∃ i, U i ≤ U' ∧ T i ≤ T')

include hUT in
/-- For a family of pairs of open submodules `(U i, T i)` that is cofinal among all such pairs, the
kernels of the projections to `(V / U i) ⊗ (W / T i)` form a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero_ker_proj :
    (𝓝 (0 : ShriekTensorCompletion R V W)).HasBasis (fun _ ↦ True)
      fun i ↦ (LinearMap.ker (proj (hU i) (hT i)).toLinearMap :
        Set (ShriekTensorCompletion R V W)) := by
  have hb := (hasBasis_nhds_zero_tensorProduct R V W).hasBasis_of_isDenseInducing
    Completion.isDenseInducing_coe
  rw [Completion.coe_zero] at hb
  refine hb.to_hasBasis (fun ⟨U', T'⟩ ⟨hU', hT'⟩ ↦ ?_) fun i _ ↦ ?_
  · obtain ⟨i, hi, hi'⟩ := hUT U' T' hU' hT'
    refine ⟨i, trivial, (Completion.denseRange_coe.open_subset_closure_inter
      (isOpen_ker_proj (hU i) (hT i))).trans (closure_mono ?_)⟩
    rintro _ ⟨hx, z, rfl⟩
    exact ⟨z, TensorProduct.ker_map_mkQ_mono hi hi' (by simpa using hx), rfl⟩
  · exact hb.mem_iff.1 ((isOpen_ker_proj (hU i) (hT i)).mem_nhds (zero_mem _))

include hUT in
/-- For a cofinal family of pairs of open submodules, every family in the inverse limit is the
family of projections of an element of the completed tensor product. -/
theorem exists_forall_proj_eq {y : ∀ i, (V ⧸ U i) ⊗[R] (W ⧸ T i)} (hy : y ∈ limit U T) :
    ∃ x, ∀ i, proj (hU i) (hT i) x = y i := by
  refine exists_forall_addMonoidHom_eq_of_hasBasis_ker
    (fun i ↦ (proj (hU i) (hT i)).toLinearMap.toAddMonoidHom)
    (fun i ↦ proj_surjective (hU i) (hT i)) ?_ y
    fun i j hij x hx ↦ ?_
  · convert hasBasis_nhds_zero_ker_proj hU hT hUT using 2 with i
    exact Set.ext fun x ↦ by simp [AddMonoidHom.mem_ker]
  -- The kernels may be nested without `U i ≤ U j`, so compare with an index `k` below both.
  obtain ⟨k, hkU, hkT⟩ := hUT (U i ⊓ U j) (T i ⊓ T j) ((hU i).inter (hU j)) ((hT i).inter (hT j))
  obtain ⟨z, hz⟩ := proj_surjective (hU k) (hT k) (y k)
  have hzi : proj (hU i) (hT i) z = y i := by
    rw [← hy k i (hkU.trans inf_le_left) (hkT.trans inf_le_left), ← hz, tensorMap_factor_proj]
  have hzj : proj (hU j) (hT j) z = y j := by
    rw [← hy k j (hkU.trans inf_le_right) (hkT.trans inf_le_right), ← hz, tensorMap_factor_proj]
  have := hij (x := x - z) (by simpa [AddMonoidHom.mem_ker, sub_eq_zero, hzi] using hx)
  simpa [AddMonoidHom.mem_ker, sub_eq_zero, hzj] using this

variable (U T) in
/-- The canonical map from the completed tensor product to the inverse limit of the modules
`(V / U i) ⊗ (W / T i)`, for open submodules `U i` and `T i`. Its components are the projections. -/
noncomputable def toLimit : ShriekTensorCompletion R V W →L[R] limit U T :=
  (ContinuousLinearMap.pi fun i ↦ proj (hU i) (hT i)).codRestrict (limit U T) fun x ↦
    mem_limit.2 fun i j h h' ↦ tensorMap_factor_proj (hU i) (hT i) (hU j) (hT j) h h' x

/-- The components of the canonical map to the inverse limit are the projections. -/
@[simp]
theorem toLimit_apply_val (x : ShriekTensorCompletion R V W) (i : ι) :
    (toLimit U T hU hT x).val i = proj (hU i) (hT i) x := (rfl)

include hUT in
/-- For a cofinal family of pairs of open submodules, the canonical map to the inverse limit is
surjective. -/
theorem toLimit_surjective : Function.Surjective (toLimit U T hU hT) := fun y ↦
  have ⟨x, hx⟩ := exists_forall_proj_eq hU hT hUT y.property
  ⟨x, Subtype.ext <| funext fun i ↦ (toLimit_apply_val hU hT x i).trans (hx i)⟩

include hUT in
/-- For a cofinal family of pairs of open submodules, the completed tensor product has the topology
induced from the inverse limit. -/
theorem isInducing_toLimit : IsInducing (toLimit U T hU hT) := by
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_)
  · simpa using ((toLimit U T hU hT).continuous.tendsto 0).le_comap
  · refine (hasBasis_nhds_zero_ker_proj hU hT hUT).ge_iff.2 fun i _ ↦ ?_
    have := discreteTopology_tensorProduct_quotient (hU i) (hT i)
    have hi : Continuous fun y : limit U T ↦ y.val i :=
      (continuous_apply i).comp continuous_subtypeVal
    refine mem_comap.2 ⟨_, ((isOpen_discrete {0}).preimage hi).mem_nhds (by simp), fun x hx ↦ ?_⟩
    simpa using hx

include hUT in
/-- For a cofinal family of pairs of open submodules, the canonical map to the inverse limit is a
homeomorphism. -/
theorem isHomeomorph_toLimit : IsHomeomorph (toLimit U T hU hT) :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨(isInducing_toLimit hU hT hUT).isEmbedding, toLimit_surjective hU hT hUT⟩

/-- **The completed tensor product is the inverse limit of its discrete quotients.** For a family
of pairs of open submodules `(U i, T i)` that is cofinal among all such pairs, the projections
identify `V ⊗^! W` with the inverse limit of the discrete modules `(V / U i) ⊗ (W / T i)`. In
particular the limit does not depend on the cofinal family. -/
noncomputable def limitEquiv : ShriekTensorCompletion R V W ≃L[R] limit U T :=
  .ofIsHomeomorph (.ofBijective (toLimit U T hU hT).toLinearMap
    (by simpa using (isHomeomorph_toLimit hU hT hUT).bijective))
    (by
      convert isHomeomorph_toLimit hU hT hUT using 1
      exact funext fun x ↦ by simp)

/-- The isomorphism with the inverse limit is the canonical map. -/
theorem limitEquiv_apply (x : ShriekTensorCompletion R V W) :
    limitEquiv hU hT hUT x = toLimit U T hU hT x := by
  simp [limitEquiv]

/-- The components of the isomorphism with the inverse limit are the projections. -/
@[simp]
theorem limitEquiv_apply_val (x : ShriekTensorCompletion R V W) (i : ι) :
    (limitEquiv hU hT hUT x).val i = proj (hU i) (hT i) x := by
  rw [limitEquiv_apply, toLimit_apply_val]

/-- The projections of the element with components `y` are the `y i`. -/
@[simp]
theorem proj_limitEquiv_symm (y : limit U T) (i : ι) :
    proj (hU i) (hT i) ((limitEquiv hU hT hUT).symm y) = y.val i := by
  rw [← limitEquiv_apply_val hU hT hUT, ContinuousLinearEquiv.apply_symm_apply]

end Cofinal

end ShriekTensorCompletion

end TauCeti
