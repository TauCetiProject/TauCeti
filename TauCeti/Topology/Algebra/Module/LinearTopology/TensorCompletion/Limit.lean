/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearTopology.TensorCompletion.Basic
import TauCeti.Topology.Algebra.Module.LinearTopology.Completion
import TauCeti.Topology.Algebra.Module.Quotient
import TauCeti.Topology.UniformSpace.DiscreteUniformity

/-!
# The completed tensor product as an inverse limit

Let `V` and `W` be topological modules over a commutative ring `R`. The completed tensor product
`V ⊗^! W`, that is `TauCeti.TensorCompletion R V W`, has a projection to the discrete module
`(V / U) ⊗ (W / T)` for every pair of open submodules `U ⊆ V` and `T ⊆ W`. This file proves that
these projections identify `V ⊗^! W` with the inverse limit of the modules `(V / U) ⊗ (W / T)`,
as topological modules, and that it suffices to take the limit over any family of pairs `(U i, T i)`
that is cofinal among all pairs of open submodules. For example, for Laurent series one may take the
pairs `(tⁿ R⟦t⟧, tⁿ R⟦t⟧)`.

## Main definitions

* `TauCeti.TensorCompletion.proj`: the projection to `(V / U) ⊗ (W / T)`.
* `TauCeti.TensorCompletion.limit`: the inverse limit of the modules `(V / U i) ⊗ (W / T i)`.
* `TauCeti.TensorCompletion.limitEquiv`: the identification of the completed tensor product with the
  inverse limit.

## Main results

* `TauCeti.TensorCompletion.hasBasis_nhds_zero_ker_proj`: the kernels of the projections form a
  basis of neighbourhoods of zero.

## References

* A. Beilinson, *Remarks on topological algebras*, Mosc. Math. J. 8 (2008), §1.1.
-/

public section

open Filter Topology TensorProduct UniformSpace

namespace TauCeti

namespace TensorCompletion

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
theorem mem_limit {y : ∀ i, (V ⧸ U i) ⊗[R] (W ⧸ T i)} :
    y ∈ limit U T ↔ ∀ i j (h : U i ≤ U j) (h' : T i ≤ T j),
      TensorProduct.map (Submodule.factor h) (Submodule.factor h') (y i) = y j :=
  Iff.rfl

end Limit

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]

/-- The tensor product `(V / U) ⊗ (W / T)` is discrete for open submodules `U` and `T`. -/
theorem discreteTopology_quotient_tmul {U : Submodule R V} {T : Submodule R W}
    (hU : IsOpen (U : Set V)) (hT : IsOpen (T : Set W)) :
    DiscreteTopology ((V ⧸ U) ⊗[R] (W ⧸ T)) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  rw [← Submodule.bot_coe (R := R), isOpen_iff]
  refine ⟨⊥, ⊥, ?_, ?_, by simp, by simp⟩
  · exact U.isQuotientMap_mkQ.isOpen_preimage.1 (by simpa [Set.preimage] using hU)
  · exact T.isQuotientMap_mkQ.isOpen_preimage.1 (by simpa [Set.preimage] using hT)

/-- The projection of the completed tensor product to the discrete module `(V / U) ⊗ (W / T)`, for
open submodules `U` and `T`. -/
noncomputable def proj {U : Submodule R V} {T : Submodule R W} (hU : IsOpen (U : Set V))
    (hT : IsOpen (T : Set W)) : TensorCompletion R V W →L[R] (V ⧸ U) ⊗[R] (W ⧸ T) :=
  have := discreteTopology_quotient_tmul hU hT
  have : DiscreteUniformity ((V ⧸ U) ⊗[R] (W ⧸ T)) := IsRightUniformAddGroup.discreteUniformity
  ContinuousLinearMap.fromCompletion
    ⟨TensorProduct.map U.mkQ T.mkQ, continuous_map U.mkQL T.mkQL⟩

section Proj

variable {U U' : Submodule R V} {T T' : Submodule R W} (hU : IsOpen (U : Set V))
  (hT : IsOpen (T : Set W))

/-- On `V ⊗[R] W` the projection is the quotient map in both factors. -/
@[simp]
theorem proj_coe (z : V ⊗[R] W) : proj hU hT z = TensorProduct.map U.mkQ T.mkQ z :=
  have := discreteTopology_quotient_tmul hU hT
  have : DiscreteUniformity ((V ⧸ U) ⊗[R] (W ⧸ T)) := IsRightUniformAddGroup.discreteUniformity
  ContinuousLinearMap.fromCompletion_apply_coe _ z

/-- The projections of the completed tensor product to its discrete quotients are surjective. -/
theorem proj_surjective : Function.Surjective (proj hU hT) := fun y ↦ by
  obtain ⟨z, rfl⟩ := TensorProduct.map_surjective U.mkQ_surjective T.mkQ_surjective y
  exact ⟨z, proj_coe hU hT z⟩

/-- The kernels of the projections are open. -/
theorem isOpen_ker_proj : 
    IsOpen (LinearMap.ker (proj hU hT).toLinearMap : Set (TensorCompletion R V W)) :=
  have := discreteTopology_quotient_tmul hU hT
  (isOpen_discrete {0}).preimage (proj hU hT).continuous

/-- The projections are compatible with the transition maps. -/
@[simp]
theorem map_factor_proj (hU' : IsOpen (U' : Set V)) (hT' : IsOpen (T' : Set W)) (h : U ≤ U')
    (h' : T ≤ T') (x : TensorCompletion R V W) :
    TensorProduct.map (Submodule.factor h) (Submodule.factor h') (proj hU hT x) =
      proj hU' hT' x := by
  have := discreteTopology_quotient_tmul hU hT
  have := discreteTopology_quotient_tmul hU' hT'
  refine DFunLike.congr_fun (continuousLinearMap_ext (f := ContinuousLinearMap.comp
    ⟨TensorProduct.map (Submodule.factor h) (Submodule.factor h'), continuous_of_discreteTopology⟩
    (proj hU hT)) (g := proj hU' hT') fun v w ↦ ?_) x
  simp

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
    (𝓝 (0 : TensorCompletion R V W)).HasBasis (fun _ ↦ True)
      fun i ↦ (LinearMap.ker (proj (hU i) (hT i)).toLinearMap : Set (TensorCompletion R V W)) := by
  refine ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨i, _, hi⟩ ↦
    mem_of_superset ((isOpen_ker_proj (hU i) (hT i)).mem_nhds (zero_mem _)) hi⟩⟩
  obtain ⟨C, ⟨hC, hCc⟩, hCS⟩ := (closed_nhds_basis _).mem_iff.1 hS
  obtain ⟨⟨U', T'⟩, ⟨hU', hT'⟩, h⟩ := (hasBasis_nhds_zero R V W).mem_iff.1
    ((Completion.continuous_coe (V ⊗[R] W)).continuousAt.preimage_mem_nhds
      (by simpa [Completion.coe_zero] using hC))
  obtain ⟨i, hi, hi'⟩ := hUT U' T' hU' hT'
  refine ⟨i, trivial, .trans ?_ hCS⟩
  refine (Completion.denseRange_coe.open_subset_closure_inter
    (isOpen_ker_proj (hU i) (hT i))).trans (closure_minimal ?_ hCc)
  rintro _ ⟨hx, z, rfl⟩
  exact h (ker_map_mkQ_mono hi hi' (by simpa using hx))

include hUT in
/-- A family in the inverse limit is the family of projections of an element of the completed tensor
product. -/
theorem exists_forall_proj_eq {y : ∀ i, (V ⧸ U i) ⊗[R] (W ⧸ T i)} (hy : y ∈ limit U T) :
    ∃ x, ∀ i, proj (hU i) (hT i) x = y i := by
  refine AddMonoidHom.exists_forall_eq_of_hasBasis_ker
    (fun i ↦ (proj (hU i) (hT i)).toLinearMap.toAddMonoidHom)
    (fun i ↦ proj_surjective (hU i) (hT i)) (hasBasis_nhds_zero_ker_proj hU hT hUT) y
    fun i j hij x hx ↦ ?_
  -- The kernels may be nested without `U i ≤ U j`, so compare with an index `k` below both.
  obtain ⟨k, hkU, hkT⟩ := hUT (U i ⊓ U j) (T i ⊓ T j) ((hU i).inter (hU j)) ((hT i).inter (hT j))
  obtain ⟨z, hz⟩ := proj_surjective (hU k) (hT k) (y k)
  have hzi : proj (hU i) (hT i) z = y i := by
    rw [← hy k i (hkU.trans inf_le_left) (hkT.trans inf_le_left), ← hz, map_factor_proj]
  have hzj : proj (hU j) (hT j) z = y j := by
    rw [← hy k j (hkU.trans inf_le_right) (hkT.trans inf_le_right), ← hz, map_factor_proj]
  have := @hij (x - z) (by simpa [sub_eq_zero, hzi] using hx)
  simpa [sub_eq_zero, hzj] using this

/-- **The completed tensor product is the inverse limit of its discrete quotients.** For a family
of pairs of open submodules `(U i, T i)` that is cofinal among all such pairs, the projections
identify `V ⊗^! W` with the inverse limit of the discrete modules `(V / U i) ⊗ (W / T i)`. In
particular the limit does not depend on the cofinal family. -/
noncomputable def limitEquiv :
    TensorCompletion R V W ≃L[R] limit U T := by
  let p : TensorCompletion R V W →L[R] limit U T :=
    (ContinuousLinearMap.pi fun i ↦ proj (hU i) (hT i)).codRestrict (limit U T)
      fun x i j h h' ↦ map_factor_proj (hU i) (hT i) (hU j) (hT j) h h' x
  have hb := hasBasis_nhds_zero_ker_proj hU hT hUT
  have hinj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx ↦
    (hb.specializes_iff.2 fun i _ ↦ congr_fun (congr_arg Subtype.val hx) i).eq
  have hsurj : Function.Surjective p := fun y ↦
    have ⟨x, hx⟩ := exists_forall_proj_eq hU hT hUT y.property
    ⟨x, Subtype.ext (funext hx)⟩
  let e := LinearEquiv.ofBijective p.toLinearMap ⟨hinj, hsurj⟩
  exact
    { e with
      continuous_toFun := p.continuous
      continuous_invFun := by
        refine continuous_of_continuousAt_zero e.symm ?_
        rw [ContinuousAt, map_zero, hb.tendsto_right_iff]
        intro i _
        have := discreteTopology_quotient_tmul (hU i) (hT i)
        have hi : Continuous fun y : limit U T ↦ y.val i :=
          (continuous_apply i).comp continuous_subtypeVal
        filter_upwards [((isOpen_discrete {0}).preimage hi).mem_nhds rfl] with y hy
        exact (congr_fun (congr_arg Subtype.val (e.apply_symm_apply y)) i).trans hy }

/-- The components of the isomorphism with the inverse limit are the projections. -/
@[simp]
theorem limitEquiv_apply_val (x : TensorCompletion R V W) (i : ι) :
    (limitEquiv hU hT hUT x).val i = proj (hU i) (hT i) x := (rfl)

/-- The projections of the element with components `y` are the `y i`. -/
@[simp]
theorem proj_limitEquiv_symm (y : limit U T) (i : ι) :
    proj (hU i) (hT i) ((limitEquiv hU hT hUT).symm y) = y.val i := by
  rw [← limitEquiv_apply_val hU hT hUT, ContinuousLinearEquiv.apply_symm_apply]

end Cofinal

end TensorCompletion

end TauCeti
