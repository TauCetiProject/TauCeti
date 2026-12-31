/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Topology.Algebra.Module.LinearTopology.ShriekTensorCompletion.Monoidal
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Topology.Algebra.LinearMapCompletion
import TauCeti.Topology.Algebra.LinearTopology
import TauCeti.Topology.Algebra.Module.LinearTopology.Completion
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Completed base change of topological modules

Let `S` be an algebra over a commutative ring `R`, equipped with a topology for which
multiplication by each element is continuous, for example the discrete topology. For a topological
`R`-module `M` the completed tensor product `S ⊗^! M`, that is
`TauCeti.ShriekTensorCompletion R S M`, is an `S`-module. This file develops it as a functor from
topological `R`-modules to topological `S`-modules. For discrete `S` it is the completion of
`S ⊗[R] M` in the topology with basis of neighbourhoods of zero the images of the `S ⊗[R] U`, for
`U` an open submodule of `M`, and it is also written `S ⊗̂_R M`.

More generally, scalars which act on the first factor of `V ⊗^! W`, continuously and commuting with
`R`, act on `V ⊗^! W`.

For discrete commutative `S`, continuous `R`-linear maps from `M` to a complete Hausdorff linearly
topologized `S`-module `N` extend uniquely to continuous `S`-linear maps `S ⊗^! M → N`. This
universal property gives the identity law `R ⊗^! N ≃ N`, for `N` complete, Hausdorff and linearly
topologized, and the transitivity `T ⊗^!_S (S ⊗^!_R M) ≃ T ⊗^!_R M`.

## Main definitions

* `TauCeti.ShriekTensorCompletion.baseChange S f`: the continuous `S`-linear map
  `S ⊗^! M → S ⊗^! N` induced by `f : M →L[R] N`.
* `TauCeti.ShriekTensorCompletion.toBaseChange S R M`: the map `M → S ⊗^! M`, `m ↦ 1 ⊗ m`.
* `TauCeti.ShriekTensorCompletion.baseChangeProd`: base change commutes with binary products.
* `TauCeti.ShriekTensorCompletion.baseChangeDiscreteEquiv`: for discrete `S` and `M`, the base
  change is `S ⊗[R] M`.
* `TauCeti.ShriekTensorCompletion.baseChangeEquivOfIsDenseInducing`: a complete Hausdorff module
  in which `S ⊗[R] M` is dense, with the induced topology, is the completed base change.
* `TauCeti.ShriekTensorCompletion.liftBaseChangeEquiv`: the universal property.
* `TauCeti.ShriekTensorCompletion.lid`: the identity law.
* `TauCeti.ShriekTensorCompletion.cancelBaseChange`: transitivity.

## Main results

* `TauCeti.ShriekTensorCompletion.baseChange_id`, `TauCeti.ShriekTensorCompletion.baseChange_comp`:
  functoriality.
* `TauCeti.ShriekTensorCompletion.continuousLinearMap_ext_baseChange`: a continuous `S`-linear map
  from `S ⊗^! M` to a Hausdorff module is determined by its values on the elements `1 ⊗ m`.
* `TauCeti.ShriekTensorCompletion.cancelBaseChange_baseChange`,
  `TauCeti.ShriekTensorCompletion.cancelBaseChange_cancelBaseChange`: transitivity is natural in
  `M` and coherent for four rings.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.
* A. Beilinson, *Remarks on topological algebras*, Mosc. Math. J. 8 (2008), §1.1.
-/

public section

open Filter Topology TensorProduct UniformSpace

namespace TauCeti

namespace ShriekTensorCompletion

section Scalars

variable {A R V W : Type*} [CommRing R] [Ring A]
  [AddCommGroup V] [Module R V] [Module A V] [SMulCommClass R A V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]

omit [TopologicalSpace V] [TopologicalSpace W] in
/-- The action of `a : A` on `V ⊗[R] W` is induced by its action on `V`. -/
private theorem map_toModuleEnd_id_apply [SMulCommClass A R V] (a : A)
    (z : V ⊗[R] W) : TensorProduct.map (Module.toModuleEnd R V a) .id z = a • z := by
  induction z with
  | tmul v w => simp [smul_tmul']
  | add y z hy hz => rw [map_add, hy, hz, smul_add]

/-- If the elements of `A` act continuously on `V`, they act continuously on `V ⊗[R] W`. -/
scoped instance instContinuousConstSMulLeft [ContinuousConstSMul A V] :
    ContinuousConstSMul A (V ⊗[R] W) where
  continuous_const_smul a := by
    have := SMulCommClass.symm R A V
    have h := continuous_tensorMap (W := W) (W' := W)
      (⟨Module.toModuleEnd R V a, continuous_const_smul a⟩ : V →L[R] V) (.id R W)
    exact h.congr (map_toModuleEnd_id_apply a)

/-- If the topology of `V` is linear over `A`, then so is the topology of `V ⊗[R] W`. -/
scoped instance instIsLinearTopologyLeft [ContinuousAdd V] [IsLinearTopology A V] :
    IsLinearTopology A (V ⊗[R] W) := by
  have := SMulCommClass.symm R A V
  -- The open `R`-submodules of `V` which are stable under `A` are cofinal, and for these the
  -- submodules defining the topology of `V ⊗[R] W` are stable under `A`.
  refine .mk_of_hasBasis' A (S := Submodule A (V ⊗[R] W))
    (ι := {p : Submodule R V × Submodule R W //
      ∀ a : A, p.1 ≤ p.1.comap (Module.toModuleEnd R V a)})
    (p := fun p ↦ IsOpen (p.val.1 : Set V) ∧ IsOpen (p.val.2 : Set W))
    (s := fun p ↦
      { toAddSubmonoid := (LinearMap.ker (TensorProduct.map p.val.1.mkQ p.val.2.mkQ)).toAddSubmonoid
        smul_mem' := fun a z hz ↦ ?_ }) ?_ fun N a _ ↦ N.smul_mem a
  · have hU (v : V) (hv : v ∈ p.val.1) : a • v ∈ p.val.1 := by simpa using p.property a hv
    have h : LinearMap.ker (TensorProduct.map p.val.1.mkQ p.val.2.mkQ) ≤
        (LinearMap.ker (TensorProduct.map p.val.1.mkQ p.val.2.mkQ)).comap
          (TensorProduct.map (Module.toModuleEnd R V a) .id) :=
      TensorProduct.ker_map_mkQ_le_iff.2
        ⟨fun v hv w ↦ by simp [(Submodule.Quotient.mk_eq_zero _).2 (hU v hv)],
          fun v w hw ↦ by simp [(Submodule.Quotient.mk_eq_zero _).2 hw]⟩
    exact map_toModuleEnd_id_apply a z ▸ h hz
  · refine (hasBasis_nhds_zero_tensorProduct R V W).to_hasBasis (fun ⟨U, T⟩ ⟨hU, hT⟩ ↦ ?_)
      fun p hp ↦ ⟨p.val, hp, subset_rfl⟩
    obtain ⟨N, hN, hNU⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.1
      (hU.mem_nhds U.zero_mem)
    refine ⟨⟨(Submodule.span R N, T), fun a ↦ Submodule.span_le.2 fun n hn ↦
      Submodule.subset_span (N.smul_mem a hn)⟩, ⟨?_, hT⟩,
      TensorProduct.ker_map_mkQ_mono (Submodule.span_le.2 hNU) le_rfl⟩
    exact AddSubgroup.isOpen_mono (H₁ := N.toAddSubgroup)
      (H₂ := (Submodule.span R (N : Set V)).toAddSubgroup) Submodule.subset_span hN

/-- If the elements of `A` act continuously on `V`, they act uniformly continuously on
`V ⊗[R] W`. -/
scoped instance instUniformContinuousConstSMulLeft [ContinuousConstSMul A V] :
    UniformContinuousConstSMul A (V ⊗[R] W) :=
  uniformContinuousConstSMul_of_continuousConstSMul A _

/-! As for the action of `R`, the following instances make the action of `A` on `V ⊗^! W`
available outside the scope in which `V ⊗[R] W` is topologized. -/

noncomputable instance instModuleLeft [ContinuousConstSMul A V] :
    Module A (ShriekTensorCompletion R V W) :=
  inferInstance

instance instUniformContinuousConstSMulLeftShriekTensorCompletion :
    UniformContinuousConstSMul A (ShriekTensorCompletion R V W) :=
  inferInstance

instance instIsLinearTopologyLeftShriekTensorCompletion [ContinuousConstSMul A V]
    [ContinuousAdd V] [IsLinearTopology A V] :
    IsLinearTopology A (ShriekTensorCompletion R V W) :=
  inferInstance

instance instIsScalarTowerLeft [SMul R A] [IsScalarTower R A V] [ContinuousConstSMul A V] :
    IsScalarTower R A (ShriekTensorCompletion R V W) :=
  inferInstance

instance instIsScalarTowerLeftOfTower {B : Type*} [Ring B] [Module B V] [SMulCommClass R B V]
    [SMul A B] [IsScalarTower A B V] [ContinuousConstSMul A V] [ContinuousConstSMul B V] :
    IsScalarTower A B (ShriekTensorCompletion R V W) :=
  inferInstance

/-- The scalar action of `A` on `V ⊗^! W` is through the first factor. -/
theorem smul_coe_tmul [ContinuousConstSMul A V] (a : A) (v : V) (w : W) :
    a • ((v ⊗ₜ[R] w : V ⊗[R] W) : ShriekTensorCompletion R V W) =
      ((a • v) ⊗ₜ[R] w : V ⊗[R] W) := by
  rw [← smul_tmul', Completion.coe_smul]

/-- An induced map is linear for scalar actions on the first factors with which the map of the first
factors is compatible. -/
theorem map_smul_left_of_forall {V' W' : Type*} [AddCommGroup V'] [Module R V'] [Module A V']
    [SMulCommClass R A V'] [TopologicalSpace V'] [AddCommGroup W'] [Module R W']
    [TopologicalSpace W'] [ContinuousConstSMul A V] [ContinuousConstSMul A V'] {f : V →L[R] V'}
    (a : A) (hf : ∀ v, f (a • v) = a • f v) (g : W →L[R] W') (x : ShriekTensorCompletion R V W) :
    map f g (a • x) = a • map f g x :=
  DFunLike.congr_fun (continuousLinearMap_ext (f := map f g ∘L (a • .id R _))
    (g := a • map f g) fun v w ↦ by simp [smul_coe_tmul, hf]) x

end Scalars

section Functor

variable (S : Type*) {R M N P : Type*} [CommRing R] [Ring S] [Algebra R S] [TopologicalSpace S]
  [ContinuousConstSMul S S] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [AddCommGroup P] [Module R P] [TopologicalSpace P]

/-- The completed base change `S ⊗^! M → S ⊗^! N` of a continuous linear map `M → N`. -/
noncomputable def baseChange (f : M →L[R] N) :
    ShriekTensorCompletion R S M →L[S] ShriekTensorCompletion R S N where
  __ := map (.id R S) f
  map_smul' a := map_smul_left_of_forall a (by simp) f

/-- The completed base change of `f` is the map induced by the identity of `S` and `f`. -/
theorem baseChange_apply (f : M →L[R] N) (x : ShriekTensorCompletion R S M) :
    baseChange S f x = map (.id R S) f x := (rfl)

@[simp]
theorem baseChange_coe (f : M →L[R] N) (z : S ⊗[R] M) :
    baseChange S f z = f.toLinearMap.baseChange S z := by
  rw [baseChange_apply, map_coe, LinearMap.baseChange_eq_lTensor]
  -- `LinearMap.lTensor S f` is by definition the tensor product of the identity of `S` with `f`.
  rfl

variable {S} in
/-- Continuous `S`-linear maps from `S ⊗^! M` to a Hausdorff module agree if they agree on the
elements `1 ⊗ m`. -/
@[ext high]
theorem continuousLinearMap_ext_baseChange {E : Type*} [AddCommMonoid E] [Module S E]
    [TopologicalSpace E] [T2Space E] {f g : ShriekTensorCompletion R S M →L[S] E}
    (h : ∀ m, f (1 ⊗ₜ[R] m : S ⊗[R] M) = g (1 ⊗ₜ[R] m : S ⊗[R] M)) : f = g := by
  refine ContinuousLinearMap.ext_completion fun z ↦ ?_
  induction z with
  | tmul s m =>
    have hs := congr_arg (s • ·) (h m)
    simpa only [← map_smul, smul_coe_tmul, smul_eq_mul, mul_one] using hs
  | add a b ha hb => simp only [Completion.coe_add, map_add, ha, hb]

@[simp]
theorem baseChange_id : baseChange S (.id R M) = .id S (ShriekTensorCompletion R S M) := by
  ext; simp

theorem baseChange_comp (g : N →L[R] P) (f : M →L[R] N) :
    baseChange S (g ∘L f) = baseChange S g ∘L baseChange S f := by
  ext; simp

@[simp]
theorem baseChange_zero : baseChange S (0 : M →L[R] N) = 0 := by
  ext; simp

theorem baseChange_add [ContinuousAdd N] (f g : M →L[R] N) :
    baseChange S (f + g) = baseChange S f + baseChange S g := by
  ext; simp [Completion.coe_add]

theorem baseChange_smul [ContinuousConstSMul R N] (r : R) (f : M →L[R] N) :
    baseChange S (r • f) = r • baseChange S f := by
  ext; simp [Completion.coe_smul]

variable (R M) in
/-- The continuous linear map `M → S ⊗^! M`, `m ↦ 1 ⊗ m`. -/
noncomputable def toBaseChange [SeparatelyContinuousAdd M] :
    M →L[R] ShriekTensorCompletion R S M where
  toLinearMap := mk R S M 1
  cont := ((Completion.continuous_coe (S ⊗[R] M)).comp (continuous_const_tmul M (1 : S)))
    |>.congr fun m ↦ (mk_apply 1 m).symm

omit [ContinuousConstSMul S S] in
@[simp]
theorem toBaseChange_apply [SeparatelyContinuousAdd M] (m : M) :
    toBaseChange S R M m = (1 ⊗ₜ[R] m : S ⊗[R] M) :=
  mk_apply 1 m

/-- The map `M → S ⊗^! M` is natural in `M`. -/
theorem baseChange_comp_toBaseChange [SeparatelyContinuousAdd M] [SeparatelyContinuousAdd N]
    (f : M →L[R] N) :
    (baseChange S f).restrictScalars R ∘L toBaseChange S R M = toBaseChange S R N ∘L f := by
  ext; simp

/-- The isomorphism `S ⊗^! M ≃ S ⊗^! N` induced by an isomorphism `M ≃ N`. -/
noncomputable def baseChangeCongr (e : M ≃L[R] N) :
    ShriekTensorCompletion R S M ≃L[S] ShriekTensorCompletion R S N :=
  .ofContinuousLinearMap (baseChange S (e : M →L[R] N)) (baseChange S (e.symm : N →L[R] M))
    (by rw [← baseChange_comp]; simp) (by rw [← baseChange_comp]; simp)

@[simp]
theorem baseChangeCongr_apply (e : M ≃L[R] N) (x : ShriekTensorCompletion R S M) :
    baseChangeCongr S e x = baseChange S (e : M →L[R] N) x := (rfl)

@[simp]
theorem baseChangeCongr_symm (e : M ≃L[R] N) :
    (baseChangeCongr S e).symm = baseChangeCongr S e.symm := (rfl)

variable (R M N) in
/-- Completed base change commutes with binary products: `S ⊗^! (M × N) ≃ S ⊗^! M × S ⊗^! N`. -/
noncomputable def baseChangeProd : ShriekTensorCompletion R S (M × N) ≃L[S]
    ShriekTensorCompletion R S M × ShriekTensorCompletion R S N where
  __ := prodRight R S M N
  map_smul' a x := by
    simp [← baseChange_apply]

@[simp]
theorem baseChangeProd_apply (x : ShriekTensorCompletion R S (M × N)) :
    baseChangeProd S R M N x =
      (baseChange S (.fst R M N) x, baseChange S (.snd R M N) x) :=
  prodRight_apply x

@[simp]
theorem baseChangeProd_symm_apply
    (x : ShriekTensorCompletion R S M × ShriekTensorCompletion R S N) :
    (baseChangeProd S R M N).symm x =
      baseChange S (.inl R M N) x.1 + baseChange S (.inr R M N) x.2 :=
  prodRight_symm_apply x

end Functor

section Discrete

variable (S : Type*) {R M : Type*} [CommRing R] [Ring S] [Algebra R S] [TopologicalSpace S]
  [DiscreteTopology S] [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]

variable (R M) in
/-- For discrete `S` and `M`, the completed base change `S ⊗^! M` is the discrete module
`S ⊗[R] M`. -/
noncomputable def baseChangeDiscreteEquiv :
    ShriekTensorCompletion R S M ≃L[S] S ⊗[R] M where
  __ := discreteEquiv R S M
  map_smul' a x := by
    obtain ⟨z, rfl⟩ := (discreteEquiv R S M).symm.surjective x
    simp [← Completion.coe_smul]

@[simp]
theorem baseChangeDiscreteEquiv_apply
    (x : ShriekTensorCompletion R S M) :
    baseChangeDiscreteEquiv S R M x = discreteEquiv R S M x := (rfl)

@[simp]
theorem baseChangeDiscreteEquiv_symm_apply
    (z : S ⊗[R] M) : (baseChangeDiscreteEquiv S R M).symm z = z :=
  discreteEquiv_symm_apply z

end Discrete

section IsDenseInducing

variable (S : Type*) {R M N : Type*} [CommRing R] [Ring S] [Algebra R S] [TopologicalSpace S]
  [ContinuousConstSMul S S] [AddCommGroup M] [Module R M] [TopologicalSpace M] [AddCommGroup N]
  [Module S N] [UniformSpace N] [IsUniformAddGroup N] [ContinuousConstSMul S N] [CompleteSpace N]
  [T0Space N]

/-- A complete Hausdorff `S`-module `N` with a dense inducing `S`-linear map `S ⊗[R] M → N` is the
completed base change of `M`. -/
noncomputable def baseChangeEquivOfIsDenseInducing (g : S ⊗[R] M →ₗ[S] N) (hg : IsDenseInducing g) :
    ShriekTensorCompletion R S M ≃L[S] N :=
  have := uniformContinuousConstSMul_of_continuousConstSMul S N
  (ContinuousLinearEquiv.completionOfIsDenseInducing ⟨g, hg.continuous⟩ hg).trans
    (Completion.continuousLinearEquivSelf S N)

@[simp]
theorem baseChangeEquivOfIsDenseInducing_coe (g : S ⊗[R] M →ₗ[S] N) (hg : IsDenseInducing g)
    (z : S ⊗[R] M) : baseChangeEquivOfIsDenseInducing S g hg z = g z := by
  simp [baseChangeEquivOfIsDenseInducing]

@[simp]
theorem baseChangeEquivOfIsDenseInducing_symm_apply (g : S ⊗[R] M →ₗ[S] N)
    (hg : IsDenseInducing g) (z : S ⊗[R] M) :
    (baseChangeEquivOfIsDenseInducing S g hg).symm (g z) = z := by
  simp [ContinuousLinearEquiv.symm_apply_eq]

end IsDenseInducing

section Lift

variable (S : Type*) {R M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [TopologicalSpace S]
  [DiscreteTopology S] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- The `S`-linear extension `S ⊗[R] M → N`, `s ⊗ m ↦ s • f m`, of an `R`-linear map `f : M → N` to
a linearly topologized `S`-module is continuous if the preimages of the open `S`-submodules of `N`
contain open `R`-submodules of `M`. -/
private theorem continuous_liftBaseChange_of_forall [TopologicalSpace N] [ContinuousAdd N]
    [IsLinearTopology S N] (f : M →ₗ[R] N)
    (hf : ∀ P : Submodule S N, IsOpen (P : Set N) →
      ∃ U : Submodule R M, IsOpen (U : Set M) ∧ U ≤ (P.restrictScalars R).comap f) :
    Continuous (f.liftBaseChange S) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (IsLinearTopology.hasBasis_open_submodule S).tendsto_right_iff]
  intro P hP
  obtain ⟨U, hU, hUP⟩ := hf P hP
  have h := isOpen_ker_tensorMap_mkQ (R := R) (U := (⊥ : Submodule R S)) (isOpen_discrete _) hU
  refine mem_of_superset (h.mem_nhds (zero_mem _)) ?_
  refine TensorProduct.ker_map_mkQ_le_iff
    (K := (P.comap (f.liftBaseChange S)).restrictScalars R).2 ⟨?_, fun s m hm ↦ ?_⟩
  · rintro _ rfl m
    simp
  · simpa using P.smul_mem s (hUP hm)

/-- The `S`-linear extension `S ⊗[R] M → N`, `s ⊗ m ↦ s • f m`, of a continuous `R`-linear map
`f : M → N` to a linearly topologized `S`-module is continuous. -/
theorem continuous_liftBaseChange [TopologicalSpace N] [ContinuousAdd N] [IsLinearTopology S N]
    (f : M →L[R] N) : Continuous (f.toLinearMap.liftBaseChange S) :=
  continuous_liftBaseChange_of_forall S f.toLinearMap fun P hP ↦
    ⟨(P.restrictScalars R).comap f.toLinearMap, hP.preimage f.continuous, le_rfl⟩

variable [UniformSpace N] [IsUniformAddGroup N] [IsLinearTopology S N] [CompleteSpace N] [T0Space N]

/-- The continuous `S`-linear extension to `S ⊗^! M` of a linear map satisfying the condition of
`continuous_liftBaseChange_of_forall`. -/
private noncomputable def liftBaseChangeOfForall (f : M →ₗ[R] N)
    (hf : ∀ P : Submodule S N, IsOpen (P : Set N) →
      ∃ U : Submodule R M, IsOpen (U : Set M) ∧ U ≤ (P.restrictScalars R).comap f) :
    ShriekTensorCompletion R S M →L[S] N :=
  have := IsLinearTopology.continuousConstSMul S N
  have := uniformContinuousConstSMul_of_continuousConstSMul S N
  ContinuousLinearMap.fromCompletion
    ⟨f.liftBaseChange S, continuous_liftBaseChange_of_forall S f hf⟩

private theorem liftBaseChangeOfForall_coe (f : M →ₗ[R] N) (hf) (z : S ⊗[R] M) :
    liftBaseChangeOfForall S f hf z = f.liftBaseChange S z :=
  have := IsLinearTopology.continuousConstSMul S N
  have := uniformContinuousConstSMul_of_continuousConstSMul S N
  ContinuousLinearMap.fromCompletion_apply_coe _ z

/-- The continuous `S`-linear extension `S ⊗^! M → N`, `s ⊗ m ↦ s • f m`, of a continuous `R`-linear
map `f : M → N` to a complete Hausdorff linearly topologized `S`-module. -/
noncomputable def liftBaseChange (f : M →L[R] N) : ShriekTensorCompletion R S M →L[S] N :=
  liftBaseChangeOfForall S f.toLinearMap fun P hP ↦
    ⟨(P.restrictScalars R).comap f.toLinearMap, hP.preimage f.continuous, le_rfl⟩

@[simp]
theorem liftBaseChange_coe (f : M →L[R] N) (z : S ⊗[R] M) :
    liftBaseChange S f z = f.toLinearMap.liftBaseChange S z :=
  liftBaseChangeOfForall_coe S _ _ z

theorem liftBaseChange_one_tmul (f : M →L[R] N) (m : M) :
    liftBaseChange S f (1 ⊗ₜ[R] m : S ⊗[R] M) = f m := by
  simp

/-- The universal property of `S ⊗^! M`: extending `R`-linear maps to `S`-linear maps is a
bijection from the continuous `R`-linear maps `M → N` to the continuous `S`-linear maps
`S ⊗^! M → N`, for `N` a complete Hausdorff linearly topologized `S`-module. The inverse restricts a
map along `m ↦ 1 ⊗ m`. -/
noncomputable def liftBaseChangeEquiv [SeparatelyContinuousAdd M] :
    (M →L[R] N) ≃ (ShriekTensorCompletion R S M →L[S] N) where
  toFun := liftBaseChange S
  invFun g := g.restrictScalars R ∘L toBaseChange S R M
  left_inv f := by ext; simp
  right_inv g := by ext; simp

@[simp]
theorem liftBaseChangeEquiv_apply [SeparatelyContinuousAdd M] (f : M →L[R] N) :
    liftBaseChangeEquiv S f = liftBaseChange S f := (rfl)

@[simp]
theorem liftBaseChangeEquiv_symm_apply [SeparatelyContinuousAdd M]
    (g : ShriekTensorCompletion R S M →L[S] N) (m : M) :
    (liftBaseChangeEquiv S).symm g m = g (1 ⊗ₜ[R] m : S ⊗[R] M) :=
  congrArg g (toBaseChange_apply S m)

/-- Extending `f` is natural in the source of `f`. -/
theorem liftBaseChange_comp_baseChange {M' : Type*} [AddCommGroup M'] [Module R M']
    [TopologicalSpace M'] (f : M →L[R] N) (g : M' →L[R] M) :
    liftBaseChange S f ∘L baseChange S g = liftBaseChange S (f ∘L g) := by
  ext; simp

/-- Extending `f` is natural in the target of `f`. -/
theorem comp_liftBaseChange {N' : Type*} [AddCommGroup N'] [Module R N'] [Module S N']
    [IsScalarTower R S N'] [UniformSpace N'] [IsUniformAddGroup N'] [IsLinearTopology S N']
    [CompleteSpace N'] [T0Space N'] (g : N →L[S] N') (f : M →L[R] N) :
    g ∘L liftBaseChange S f = liftBaseChange S (g.restrictScalars R ∘L f) := by
  ext; simp

variable (R N) in
/-- The identity law: `R ⊗^! N ≃ N`, `r ⊗ x ↦ r • x`, for a complete Hausdorff linearly topologized
`R`-module `N` and the discrete topology on `R`. -/
noncomputable def lid [TopologicalSpace R] [DiscreteTopology R] [IsLinearTopology R N] :
    ShriekTensorCompletion R R N ≃L[R] N :=
  .ofContinuousLinearMap (liftBaseChange R (.id R N)) (toBaseChange R R N)
    (by ext; simp) (by ext; simp)

@[simp]
theorem lid_coe [TopologicalSpace R] [DiscreteTopology R] [IsLinearTopology R N] (z : R ⊗[R] N) :
    lid R N z = TensorProduct.lid R N z := by
  refine (liftBaseChange_coe R (.id R N) z).trans ?_
  induction z with
  | tmul r x => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]

@[simp]
theorem lid_symm_apply [TopologicalSpace R] [DiscreteTopology R] [IsLinearTopology R N] (x : N) :
    (lid R N).symm x = (1 ⊗ₜ[R] x : R ⊗[R] N) :=
  toBaseChange_apply R x

/-- The identity law is natural. -/
theorem lid_baseChange [TopologicalSpace R] [DiscreteTopology R] [IsLinearTopology R N]
    {N' : Type*} [AddCommGroup N'] [Module R N'] [UniformSpace N'] [IsUniformAddGroup N']
    [IsLinearTopology R N'] [CompleteSpace N'] [T0Space N'] (f : N →L[R] N')
    (x : ShriekTensorCompletion R R N) : lid R N' (baseChange R f x) = f (lid R N x) := by
  have h : (lid R N').toContinuousLinearMap ∘L baseChange R f =
      f ∘L (lid R N).toContinuousLinearMap := by
    ext; simp
  exact DFunLike.congr_fun h x

end Lift

section Preimage

variable (R S M : Type*) [CommRing R] [Ring S] [Algebra R S] [TopologicalSpace S]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- The preimage of an open submodule of `S ⊗^! M` under `m ↦ 1 ⊗ m` contains an open submodule.
The map is continuous if addition in `M` is separately continuous, which is not assumed here. -/
private theorem exists_isOpen_le_comap_mk (P : Submodule R (ShriekTensorCompletion R S M))
    (hP : IsOpen (P : Set (ShriekTensorCompletion R S M))) :
    ∃ U : Submodule R M, IsOpen (U : Set M) ∧ U ≤ P.comap (mk R S M 1) := by
  have h := (hP.preimage (Completion.continuous_coe (S ⊗[R] M))).mem_nhds
    (show ((0 : S ⊗[R] M) : ShriekTensorCompletion R S M) ∈ P by simp)
  obtain ⟨⟨V, U⟩, ⟨-, hU⟩, hVU⟩ := (hasBasis_nhds_zero_tensorProduct R S M).mem_iff.1 h
  refine ⟨U, hU, fun m hm ↦ ?_⟩
  rw [Submodule.mem_comap, mk_apply]
  exact hVU (LinearMap.mem_ker.2 (by simp [(Submodule.Quotient.mk_eq_zero U).2 hm]))

end Preimage

section Trans

variable (R S T M : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] [TopologicalSpace S] [DiscreteTopology S]
  [TopologicalSpace T] [DiscreteTopology T] [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- Transitivity of completed base change along `R → S → T`: the isomorphism
`T ⊗^!_S (S ⊗^!_R M) ≃ T ⊗^!_R M`, `t ⊗ (s ⊗ m) ↦ (s • t) ⊗ m`. -/
noncomputable def cancelBaseChange :
    ShriekTensorCompletion S T (ShriekTensorCompletion R S M) ≃L[T]
      ShriekTensorCompletion R T M :=
  let f : ShriekTensorCompletion R S M →L[S] ShriekTensorCompletion R T M :=
    liftBaseChangeOfForall S (mk R T M 1) fun P hP ↦
      exists_isOpen_le_comap_mk R T M (P.restrictScalars R) hP
  let g : ShriekTensorCompletion R T M →L[T]
      ShriekTensorCompletion S T (ShriekTensorCompletion R S M) :=
    liftBaseChangeOfForall T
      ((toBaseChange T S (ShriekTensorCompletion R S M)).toLinearMap.restrictScalars R ∘ₗ
        mk R S M 1) fun P hP ↦
      exists_isOpen_le_comap_mk R S M
        (((P.restrictScalars S).comap (toBaseChange T S _).toLinearMap).restrictScalars R)
        (hP.preimage (toBaseChange T S _).continuous)
  have hf (m : M) : f (1 ⊗ₜ[R] m : S ⊗[R] M) = (1 ⊗ₜ[R] m : T ⊗[R] M) := by
    simp [f, liftBaseChangeOfForall_coe]
  have hg (m : M) : g (1 ⊗ₜ[R] m : T ⊗[R] M) =
      (1 ⊗ₜ[S] ((1 ⊗ₜ[R] m : S ⊗[R] M) : ShriekTensorCompletion R S M) :
        T ⊗[S] ShriekTensorCompletion R S M) :=
    (liftBaseChangeOfForall_coe T _ _ _).trans (by simp)
  have hgf : g.restrictScalars S ∘L f = toBaseChange T S (ShriekTensorCompletion R S M) := by
    ext; simp [hf, hg]
  .ofContinuousLinearMap (liftBaseChange T f) g (by ext; simp [hf, hg])
    (continuousLinearMap_ext_baseChange fun x ↦ by simpa using DFunLike.congr_fun hgf x)

variable {R S T M}

/-- On elements `t ⊗ z` with `z` in `S ⊗[R] M`, the isomorphism `cancelBaseChange` is the one of the
algebraic tensor products. -/
@[simp]
theorem cancelBaseChange_coe_tmul_coe (t : T) (z : S ⊗[R] M) :
    cancelBaseChange R S T M (t ⊗ₜ[S] (z : ShriekTensorCompletion R S M) :
      T ⊗[S] ShriekTensorCompletion R S M) =
      AlgebraTensorModule.cancelBaseChange R S T T M (t ⊗ₜ[S] z) := by
  refine (liftBaseChange_coe T _ _).trans ?_
  induction z with
  | tmul s m => simp [smul_coe_tmul, liftBaseChangeOfForall_coe]
  | add x y hx hy => simp_all [Completion.coe_add, tmul_add]

@[simp]
theorem cancelBaseChange_symm_coe_tmul (t : T) (m : M) :
    (cancelBaseChange R S T M).symm (t ⊗ₜ[R] m : T ⊗[R] M) =
      (t ⊗ₜ[S] ((1 ⊗ₜ[R] m : S ⊗[R] M) : ShriekTensorCompletion R S M) :
        T ⊗[S] ShriekTensorCompletion R S M) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  simp

/-- The isomorphism `cancelBaseChange` is natural in `M`. -/
theorem cancelBaseChange_baseChange {N : Type*} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] (f : M →L[R] N)
    (x : ShriekTensorCompletion S T (ShriekTensorCompletion R S M)) :
    cancelBaseChange R S T N (baseChange T (baseChange S f) x) =
      baseChange T f (cancelBaseChange R S T M x) := by
  have h : baseChange T (baseChange S f) ∘L ((cancelBaseChange R S T M).symm : _ →L[T] _) =
      ((cancelBaseChange R S T N).symm : _ →L[T] _) ∘L baseChange T f := by
    ext; simp
  simpa [← ContinuousLinearEquiv.eq_symm_apply] using
    DFunLike.congr_fun h (cancelBaseChange R S T M x)

/-- The transitivity isomorphisms along `R → S → T → U` are coherent: the two ways of contracting
`U ⊗^!_T (T ⊗^!_S (S ⊗^!_R M))` to `U ⊗^!_R M` agree. -/
theorem cancelBaseChange_cancelBaseChange {U : Type*} [CommRing U] [Algebra R U] [Algebra S U]
    [Algebra T U] [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]
    [TopologicalSpace U] [DiscreteTopology U]
    (x : ShriekTensorCompletion T U (ShriekTensorCompletion S T (ShriekTensorCompletion R S M))) :
    cancelBaseChange R S U M (cancelBaseChange S T U (ShriekTensorCompletion R S M) x) =
      cancelBaseChange R T U M
        (baseChange U (cancelBaseChange R S T M).toContinuousLinearMap x) := by
  let e := (cancelBaseChange S T U (ShriekTensorCompletion R S M)).trans (cancelBaseChange R S U M)
  let e' := (baseChangeCongr U (cancelBaseChange R S T M)).trans (cancelBaseChange R T U M)
  have h : e.symm.toContinuousLinearMap = e'.symm.toContinuousLinearMap := by
    ext; simp [e, e']
  have h' : e' x = e x := by
    rw [← ContinuousLinearEquiv.eq_symm_apply]
    simpa using DFunLike.congr_fun h (e x)
  simpa [e, e'] using h'.symm

end Trans

end ShriekTensorCompletion

end TauCeti
