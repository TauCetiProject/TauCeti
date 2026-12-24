/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import TauCeti.Topology.Algebra.Module.LinearTopology.TensorCompletion.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Topology.Algebra.Module.Span
import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Basic
import TauCeti.Topology.UniformSpace.DiscreteUniformity

/-!
# Symmetry, associativity and direct sums for the completed tensor product

This file constructs the standard isomorphisms for the completed tensor product
`TauCeti.TensorCompletion R V W`, written `V ⊗^! W` below, of topological modules over a
commutative ring.

* It is symmetric and associative, naturally in the factors, and compatible with binary direct sums
  in each factor.
* If both factors are discrete, it is the algebraic tensor product.
* It does not change under suitably dense maps of the factors. Let `f : V → V'` and `g : W → W'` be
  continuous linear maps such that the range of `f` together with any open submodule spans `V'`,
  and the preimages of the open submodules of `V'` are cofinal among the open submodules of `V`;
  suppose the same for `g`. Then `V ⊗^! W → V' ⊗^! W'` is an isomorphism, since each quotient
  `(V' / U) ⊗ (W' / T)` is identified with `(V / f⁻¹ U) ⊗ (W / g⁻¹ T)`.

The last statement implies that replacing a factor by its completion does not change the completed
tensor product. Applied to the factor `V ⊗[R] W`, this is how associativity is deduced from the
associativity of the algebraic tensor product, which is a homeomorphism for the topologies on the
two iterated tensor products. No assumption on the topologies of the factors is needed.

## Main definitions

* `TauCeti.TensorCompletion.comm`: symmetry.
* `TauCeti.TensorCompletion.assoc`: associativity.
* `TauCeti.TensorCompletion.prodLeft`, `TauCeti.TensorCompletion.prodRight`: compatibility with
  binary direct sums.
* `TauCeti.TensorCompletion.discreteEquiv`: the case of discrete factors.
* `TauCeti.TensorCompletion.equivOfCofinal`: invariance under maps of the factors as above.
* `TauCeti.TensorCompletion.completionLeft`, `TauCeti.TensorCompletion.completionRight`: invariance
  under completion of a factor.

## References

* A. Beilinson, *Remarks on topological algebras*, Mosc. Math. J. 8 (2008), §1.1.
-/

public section

open Filter Topology TensorProduct UniformSpace

namespace TauCeti

namespace TensorCompletion

section Symmetry

variable (R V V' W W' : Type*) [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [AddCommGroup V'] [Module R V'] [TopologicalSpace V']
  [AddCommGroup W'] [Module R W'] [TopologicalSpace W']

/-- The symmetry of the algebraic tensor product is continuous. -/
theorem continuous_tensorComm : Continuous (TensorProduct.comm R V W) := by
  refine (continuous_tensorProduct_iff
    (f := (TensorProduct.comm R V W).toLinearMap)).2 fun P hP ↦ ?_
  obtain ⟨T, U, hT, hU, hTP, hUP⟩ := isOpen_tensorProduct_iff.1 hP
  exact ⟨U, T, hU, hT, fun u hu w ↦ by simpa using hUP w u hu,
    fun v t ht ↦ by simpa using hTP t ht v⟩

/-- The symmetry isomorphism `V ⊗^! W ≃ W ⊗^! V`. -/
noncomputable def comm : TensorCompletion R V W ≃L[R] TensorCompletion R W V :=
  ContinuousLinearEquiv.completion
    { TensorProduct.comm R V W with
      continuous_toFun := continuous_tensorComm R V W
      continuous_invFun := continuous_tensorComm R W V }

variable {R V V' W W'}

/-- On `V ⊗[R] W` the symmetry isomorphism is that of the algebraic tensor product. -/
@[simp]
theorem comm_coe (z : V ⊗[R] W) : comm R V W z = TensorProduct.comm R V W z :=
  ContinuousLinearEquiv.completion_apply_coe _ z

/-- The inverse of the symmetry isomorphism is the symmetry isomorphism. -/
@[simp]
theorem comm_symm : (comm R V W).symm = comm R W V := by
  refine ContinuousLinearEquiv.ext <| congr_arg (⇑) (continuousLinearMap_ext
    (f := (comm R V W).symm.toContinuousLinearMap) (g := (comm R W V).toContinuousLinearMap)
    fun w v ↦ ?_)
  simp [ContinuousLinearEquiv.symm_apply_eq]

/-- Applying the symmetry isomorphism twice gives the identity. -/
@[simp]
theorem comm_comm (x : TensorCompletion R V W) : comm R W V (comm R V W x) = x := by
  rw [← comm_symm, ContinuousLinearEquiv.symm_apply_apply]

/-- The symmetry isomorphism is natural in both factors. -/
theorem comm_comp_map (f : V →L[R] V') (g : W →L[R] W') :
    (comm R V' W').toContinuousLinearMap ∘L map f g =
      map g f ∘L (comm R V W).toContinuousLinearMap :=
  continuousLinearMap_ext fun v w ↦ by simp

end Symmetry

section Discrete

variable (R V W : Type*) [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [DiscreteTopology V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [DiscreteTopology W]

/-- The completed tensor product of two discrete modules is their algebraic tensor product. -/
noncomputable def discreteEquiv : TensorCompletion R V W ≃L[R] V ⊗[R] W :=
  have : DiscreteUniformity (V ⊗[R] W) := IsRightUniformAddGroup.discreteUniformity
  Completion.continuousLinearEquivSelf R (V ⊗[R] W)

variable {R V W}

/-- The comparison for discrete modules is the identity on `V ⊗[R] W`. -/
@[simp]
theorem discreteEquiv_coe (z : V ⊗[R] W) : discreteEquiv R V W z = z :=
  have : DiscreteUniformity (V ⊗[R] W) := IsRightUniformAddGroup.discreteUniformity
  Completion.continuousLinearEquivSelf_coe R z

/-- The inverse of the comparison for discrete modules is the canonical map to the completion. -/
@[simp]
theorem discreteEquiv_symm_apply (z : V ⊗[R] W) : (discreteEquiv R V W).symm z = z := by
  rw [ContinuousLinearEquiv.symm_apply_eq, discreteEquiv_coe]

end Discrete

section Prod

variable (R V V' W : Type*) [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [AddCommGroup V'] [Module R V'] [TopologicalSpace V']

/-- The completed tensor product commutes with binary direct sums in the first factor. -/
noncomputable def prodLeft :
    TensorCompletion R (V × V') W ≃L[R] TensorCompletion R V W × TensorCompletion R V' W :=
  .ofContinuousLinearMap
    ((map (.fst R V V') (.id R W)).prod (map (.snd R V V') (.id R W)))
    ((map (.inl R V V') (.id R W)).coprod (map (.inr R V V') (.id R W)))
    (by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp)
    (by
      refine continuousLinearMap_ext fun v w ↦ ?_
      simp [← Completion.coe_add, ← add_tmul])

variable {R V V' W}

/-- The components of the direct sum decomposition are induced by the two projections. -/
@[simp]
theorem prodLeft_apply (x : TensorCompletion R (V × V') W) :
    prodLeft R V V' W x = (map (.fst R V V') (.id R W) x, map (.snd R V V') (.id R W) x) := (rfl)

/-- The inverse of the direct sum decomposition is induced by the two inclusions. -/
@[simp]
theorem prodLeft_symm_apply (x : TensorCompletion R V W × TensorCompletion R V' W) :
    (prodLeft R V V' W).symm x =
      map (.inl R V V') (.id R W) x.1 + map (.inr R V V') (.id R W) x.2 := (rfl)

/-- The completed tensor product commutes with binary direct sums in the second factor. -/
noncomputable def prodRight (R W V V' : Type*) [CommRing R]
    [AddCommGroup W] [Module R W] [TopologicalSpace W]
    [AddCommGroup V] [Module R V] [TopologicalSpace V]
    [AddCommGroup V'] [Module R V'] [TopologicalSpace V'] :
    TensorCompletion R W (V × V') ≃L[R] TensorCompletion R W V × TensorCompletion R W V' :=
  (comm R W (V × V')).trans <| (prodLeft R V V' W).trans <| .prodCongr (comm R V W) (comm R V' W)

/-- The components of the direct sum decomposition are induced by the two projections. -/
@[simp]
theorem prodRight_apply (x : TensorCompletion R W (V × V')) :
    prodRight R W V V' x = (map (.id R W) (.fst R V V') x, map (.id R W) (.snd R V V') x) :=
  DFunLike.congr_fun (continuousLinearMap_ext (f := (prodRight R W V V').toContinuousLinearMap)
    (g := (map (.id R W) (.fst R V V')).prod (map (.id R W) (.snd R V V'))) fun w v ↦ by
      simp [prodRight]) x

/-- The inverse of the direct sum decomposition is induced by the two inclusions. -/
@[simp]
theorem prodRight_symm_apply (x : TensorCompletion R W V × TensorCompletion R W V') :
    (prodRight R W V V').symm x =
      map (.id R W) (.inl R V V') x.1 + map (.id R W) (.inr R V V') x.2 := by
  simp [ContinuousLinearEquiv.symm_apply_eq]

end Prod

section Cofinal

variable {R V W V' W' : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [AddCommGroup V'] [Module R V'] [TopologicalSpace V']
  [AddCommGroup W'] [Module R W'] [TopologicalSpace W']
  {f : V →L[R] V'} {g : W →L[R] W'}

/-- If the ranges of `f` and `g` together with any open submodule span the targets, then the range
of `f ⊗ g` is dense. -/
theorem denseRange_tensorMap
    (hf : ∀ U : Submodule R V', IsOpen (U : Set V') → LinearMap.range (f : V →ₗ[R] V') ⊔ U = ⊤)
    (hg : ∀ T : Submodule R W', IsOpen (T : Set W') → LinearMap.range (g : W →ₗ[R] W') ⊔ T = ⊤) :
    DenseRange (TensorProduct.map (f : V →ₗ[R] V') (g : W →ₗ[R] W')) := by
  refine fun x ↦ mem_closure_iff_nhds.2 fun S hS ↦ ?_
  have hS' : (fun y ↦ x + y) ⁻¹' S ∈ 𝓝 0 :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hS)
  obtain ⟨⟨U, T⟩, ⟨hU, hT⟩, h⟩ := (hasBasis_nhds_zero_tensorProduct R V' W').mem_iff.1 hS'
  obtain ⟨z, hz⟩ := ((TensorProduct.quotientComapEquivOfSupEqTop (f : V →ₗ[R] V')
    (g : W →ₗ[R] W') U T (hf U hU) (hg T hT)).surjective.comp (TensorProduct.map_surjective
      (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _))) (TensorProduct.map U.mkQ T.mkQ x)
  refine ⟨_, ?_, z, rfl⟩
  have := @h (TensorProduct.map (f : V →ₗ[R] V') (g : W →ₗ[R] W') z - x) <| by
    simpa [sub_eq_zero] using hz
  simpa using this

/-- If moreover the preimages of open submodules under `f` and `g` are cofinal among the open
submodules, then `f ⊗ g` induces the topology of `V ⊗[R] W`. -/
theorem isInducing_tensorMap
    (hf : ∀ U : Submodule R V', IsOpen (U : Set V') → LinearMap.range (f : V →ₗ[R] V') ⊔ U = ⊤)
    (hf' : ∀ U : Submodule R V, IsOpen (U : Set V) →
      ∃ U' : Submodule R V', IsOpen (U' : Set V') ∧ U'.comap (f : V →ₗ[R] V') ≤ U)
    (hg : ∀ T : Submodule R W', IsOpen (T : Set W') → LinearMap.range (g : W →ₗ[R] W') ⊔ T = ⊤)
    (hg' : ∀ T : Submodule R W, IsOpen (T : Set W) →
      ∃ T' : Submodule R W', IsOpen (T' : Set W') ∧ T'.comap (g : W →ₗ[R] W') ≤ T) :
    IsInducing (TensorProduct.map (f : V →ₗ[R] V') (g : W →ₗ[R] W')) := by
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_)
  · simpa using ((continuous_tensorMap f g).tendsto 0).le_comap
  · refine (hasBasis_nhds_zero_tensorProduct R V W).ge_iff.2 fun ⟨U, T⟩ ⟨hU, hT⟩ ↦ ?_
    obtain ⟨U', hU', hU'U⟩ := hf' U hU
    obtain ⟨T', hT', hT'T⟩ := hg' T hT
    refine mem_comap.2 ⟨_, (isOpen_ker_tensorMap_mkQ hU' hT').mem_nhds (zero_mem _), fun z hz ↦ ?_⟩
    refine TensorProduct.ker_map_mkQ_mono hU'U hT'T ?_
    rw [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ← TensorProduct.quotientComapEquivOfSupEqTop_map_mkQ _ _ _ _ (hf U' hU') (hg T' hT'),
      LinearEquiv.map_eq_zero_iff] at hz
    exact LinearMap.mem_ker.2 hz

/-- Continuous linear maps `f` and `g` induce an isomorphism `V ⊗^! W ≃ V' ⊗^! W'` if their ranges
together with any open submodule span the targets, and the preimages of the open submodules of the
targets are cofinal among the open submodules of the sources. For example, `f` may be the map to the
completion (`TauCeti.TensorCompletion.completionLeft`). -/
noncomputable def equivOfCofinal (f : V →L[R] V') (g : W →L[R] W')
    (hf : ∀ U : Submodule R V', IsOpen (U : Set V') → LinearMap.range (f : V →ₗ[R] V') ⊔ U = ⊤)
    (hf' : ∀ U : Submodule R V, IsOpen (U : Set V) →
      ∃ U' : Submodule R V', IsOpen (U' : Set V') ∧ U'.comap (f : V →ₗ[R] V') ≤ U)
    (hg : ∀ T : Submodule R W', IsOpen (T : Set W') → LinearMap.range (g : W →ₗ[R] W') ⊔ T = ⊤)
    (hg' : ∀ T : Submodule R W, IsOpen (T : Set W) →
      ∃ T' : Submodule R W', IsOpen (T' : Set W') ∧ T'.comap (g : W →ₗ[R] W') ≤ T) :
    TensorCompletion R V W ≃L[R] TensorCompletion R V' W' :=
  .completionOfIsDenseInducing
    ⟨TensorProduct.map (f : V →ₗ[R] V') (g : W →ₗ[R] W'), continuous_tensorMap f g⟩
    ⟨isInducing_tensorMap hf hf' hg hg', denseRange_tensorMap hf hg⟩

/-- As a continuous linear map, `equivOfCofinal f g` is the map induced by `f` and `g`. -/
@[simp]
theorem coe_equivOfCofinal (f : V →L[R] V') (g : W →L[R] W') (hf hf' hg hg') :
    (equivOfCofinal f g hf hf' hg hg').toContinuousLinearMap = map f g :=
  continuousLinearMap_ext fun v w ↦ by simp [equivOfCofinal]

/-- The isomorphism `equivOfCofinal f g` is given by the map induced by `f` and `g`. -/
@[simp]
theorem equivOfCofinal_apply (f : V →L[R] V') (g : W →L[R] W') (hf hf' hg hg')
    (x : TensorCompletion R V W) : equivOfCofinal f g hf hf' hg hg' x = map f g x :=
  DFunLike.congr_fun (coe_equivOfCofinal f g hf hf' hg hg') x

/-- The inverse of `equivOfCofinal f g` sends `f v ⊗ g w` to `v ⊗ w`. -/
@[simp]
theorem equivOfCofinal_symm_coe_tmul (f : V →L[R] V') (g : W →L[R] W') (hf hf' hg hg') (v : V)
    (w : W) : (equivOfCofinal f g hf hf' hg hg').symm (f v ⊗ₜ[R] g w : V' ⊗[R] W') =
      (v ⊗ₜ[R] w : V ⊗[R] W) := by
  simp [ContinuousLinearEquiv.symm_apply_eq]

end Cofinal

section CompleteFactor

variable (R V W : Type*) [CommRing R]
  [AddCommGroup V] [Module R V] [UniformSpace V] [IsUniformAddGroup V]
  [UniformContinuousConstSMul R V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]

/-- Completing the first factor does not change the completed tensor product. -/
noncomputable def completionLeft :
    TensorCompletion R V W ≃L[R] TensorCompletion R (Completion V) W :=
  equivOfCofinal Completion.toComplL (.id R W)
    (fun _ ↦ LinearMap.range_sup_eq_top_of_denseRange _ Completion.denseRange_coe)
    (fun U hU ↦ ⟨(U.map
        (Completion.toComplL : V →L[R] Completion V).toLinearMap).topologicalClosure,
      by simpa using Completion.isOpen_closure_image_coe (G := U.toAddSubgroup) hU,
      SetLike.coe_subset_coe.1 <| by
        simpa using (Completion.preimage_closure_image_coe (G := U.toAddSubgroup) hU).subset⟩)
    (fun _ _ ↦ by simp) (fun T hT ↦ ⟨T, hT, le_rfl⟩)

/-- Completing the second factor does not change the completed tensor product. -/
noncomputable def completionRight :
    TensorCompletion R W V ≃L[R] TensorCompletion R W (Completion V) :=
  (comm R W V).trans <| (completionLeft R V W).trans <| comm R (Completion V) W

variable {R V W}

/-- The isomorphism `completionLeft` is the map induced by `V → Completion V`. -/
theorem completionLeft_apply (x : TensorCompletion R V W) :
    completionLeft R V W x = map Completion.toComplL (.id R W) x := by
  simp [completionLeft]

/-- On `V ⊗[R] W` the isomorphism `completionLeft` completes the first factor. -/
@[simp]
theorem completionLeft_coe (z : V ⊗[R] W) :
    completionLeft R V W z =
      TensorProduct.map (Completion.toComplL (S := R) (α := V)).toLinearMap
        (.id : W →ₗ[R] W) z := by
  simp [completionLeft_apply]

/-- On pure tensors the inverse of `completionLeft` is `v ⊗ w ↦ v ⊗ w`, for `v` in the module
before completion. -/
@[simp]
theorem completionLeft_symm_coe_tmul (v : V) (w : W) :
    (completionLeft R V W).symm ((v : Completion V) ⊗ₜ[R] w : Completion V ⊗[R] W) =
      (v ⊗ₜ[R] w : V ⊗[R] W) := by
  simp [ContinuousLinearEquiv.symm_apply_eq]

/-- The isomorphism `completionRight` is the map induced by `V → Completion V`. -/
theorem completionRight_apply (x : TensorCompletion R W V) :
    completionRight R V W x = map (.id R W) Completion.toComplL x :=
  DFunLike.congr_fun (continuousLinearMap_ext (f := (completionRight R V W).toContinuousLinearMap)
    (g := map (.id R W) Completion.toComplL) fun w v ↦ by simp [completionRight]) x

/-- On `W ⊗[R] V` the isomorphism `completionRight` completes the second factor. -/
@[simp]
theorem completionRight_coe (z : W ⊗[R] V) :
    completionRight R V W z =
      TensorProduct.map (.id : W →ₗ[R] W)
        (Completion.toComplL (S := R) (α := V)).toLinearMap z := by
  simp [completionRight_apply]

/-- On pure tensors the inverse of `completionRight` is `w ⊗ v ↦ w ⊗ v`, for `v` in the module
before completion. -/
@[simp]
theorem completionRight_symm_coe_tmul (w : W) (v : V) :
    (completionRight R V W).symm (w ⊗ₜ[R] (v : Completion V) : W ⊗[R] Completion V) =
      (w ⊗ₜ[R] v : W ⊗[R] V) := by
  simp [ContinuousLinearEquiv.symm_apply_eq]

end CompleteFactor

section Assoc

variable (R V W X : Type*) {V' W' X' : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [AddCommGroup X] [Module R X] [TopologicalSpace X]
  [AddCommGroup V'] [Module R V'] [TopologicalSpace V']
  [AddCommGroup W'] [Module R W'] [TopologicalSpace W']
  [AddCommGroup X'] [Module R X'] [TopologicalSpace X']

/-- The associativity isomorphism of the algebraic tensor product is continuous. -/
theorem continuous_tensorAssoc : Continuous (TensorProduct.assoc R V W X) := by
  refine (continuous_tensorProduct_iff
    (f := (TensorProduct.assoc R V W X).toLinearMap)).2 fun P hP ↦ ?_
  obtain ⟨U, S, hU, hS, hUP, hSP⟩ := isOpen_tensorProduct_iff.1 hP
  obtain ⟨T, Y, hT, hY, hTS, hYS⟩ := isOpen_tensorProduct_iff.1 hS
  refine ⟨LinearMap.ker (TensorProduct.map U.mkQ T.mkQ), Y, isOpen_ker_tensorMap_mkQ hU hT, hY,
    fun z hz x ↦ ?_, fun z y hy ↦ ?_⟩
  · have h : LinearMap.ker (TensorProduct.map U.mkQ T.mkQ) ≤ P.comap
        ((TensorProduct.assoc R V W X).toLinearMap ∘ₗ (TensorProduct.mk R (V ⊗[R] W) X).flip x) :=
      TensorProduct.ker_map_mkQ_le_iff.2 ⟨fun u hu w ↦ by simpa using hUP u hu (w ⊗ₜ x),
        fun v t ht ↦ by simpa using hSP v _ (hTS t ht x)⟩
    exact h hz
  · induction z with
    | tmul v w => simpa using hSP v _ (hYS w y hy)
    | add a b ha hb => simpa [add_tmul] using add_mem ha hb

/-- The inverse of the associativity isomorphism of the algebraic tensor product is continuous. -/
theorem continuous_tensorAssoc_symm : Continuous (TensorProduct.assoc R V W X).symm := by
  -- Reversing the order of the three factors turns the inverse into the direct map.
  have h : ⇑(TensorProduct.assoc R V W X).symm =
      (TensorProduct.map (TensorProduct.comm R W V).toLinearMap (.id : X →ₗ[R] X) ∘
        TensorProduct.comm R X (W ⊗[R] V) ∘ TensorProduct.assoc R X W V ∘
          TensorProduct.map (TensorProduct.comm R W X).toLinearMap (.id : V →ₗ[R] V) ∘
            TensorProduct.comm R V (W ⊗[R] X)) := by
    funext z
    induction z with
    | tmul v y =>
      induction y with
      | tmul w x => simp
      | add a b ha hb => simp_all [tmul_add]
    | add a b ha hb => simp_all
  rw [h]
  exact (continuous_tensorMap ⟨_, continuous_tensorComm R W V⟩ (.id R X)).comp <|
    (continuous_tensorComm R X (W ⊗[R] V)).comp <| (continuous_tensorAssoc R X W V).comp <|
      (continuous_tensorMap ⟨_, continuous_tensorComm R W X⟩ (.id R V)).comp <|
        continuous_tensorComm R V (W ⊗[R] X)

/-- The associativity isomorphism `(V ⊗^! W) ⊗^! X ≃ V ⊗^! (W ⊗^! X)`: both sides are completions of
the algebraic threefold tensor product. -/
noncomputable def assoc : TensorCompletion R (TensorCompletion R V W) X ≃L[R]
    TensorCompletion R V (TensorCompletion R W X) :=
  (completionLeft R (V ⊗[R] W) X).symm.trans <|
    (ContinuousLinearEquiv.completion
      { TensorProduct.assoc R V W X with
        continuous_toFun := continuous_tensorAssoc R V W X
        continuous_invFun := continuous_tensorAssoc_symm R V W X }).trans <|
    completionRight R (W ⊗[R] X) V

variable {R V W X}

/-- On threefold pure tensors the associativity isomorphism is `(v ⊗ w) ⊗ x ↦ v ⊗ (w ⊗ x)`. -/
@[simp]
theorem assoc_coe_tmul (v : V) (w : W) (x : X) :
    assoc R V W X (((v ⊗ₜ[R] w : V ⊗[R] W) : TensorCompletion R V W) ⊗ₜ[R] x :
      TensorCompletion R V W ⊗[R] X) =
      (v ⊗ₜ[R] ((w ⊗ₜ[R] x : W ⊗[R] X) : TensorCompletion R W X) :
        V ⊗[R] TensorCompletion R W X) := by
  simp [assoc]

/-- A continuous linear map from `(V ⊗^! W) ⊗^! X` to a Hausdorff module is determined by its values
on threefold pure tensors. -/
theorem continuousLinearMap_ext_threefold {M : Type*} [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [T2Space M]
    {f g : TensorCompletion R (TensorCompletion R V W) X →L[R] M}
    (h : ∀ v w x, f (((v ⊗ₜ[R] w : V ⊗[R] W) : TensorCompletion R V W) ⊗ₜ[R] x :
        TensorCompletion R V W ⊗[R] X) =
      g (((v ⊗ₜ[R] w : V ⊗[R] W) : TensorCompletion R V W) ⊗ₜ[R] x :
        TensorCompletion R V W ⊗[R] X)) : f = g := by
  refine continuousLinearMap_ext fun z x ↦ ?_
  have hc := (Completion.continuous_coe _).comp
    (continuous_tmul_const (R := R) (TensorCompletion R V W) x)
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (f.continuous.comp hc) (g.continuous.comp hc)
  | ih z =>
    induction z with
    | tmul v w => exact h v w x
    | add a b ha hb => simp_all [Completion.coe_add, add_tmul]

/-- On threefold pure tensors the inverse of the associativity isomorphism is
`v ⊗ (w ⊗ x) ↦ (v ⊗ w) ⊗ x`. -/
@[simp]
theorem assoc_symm_coe_tmul (v : V) (w : W) (x : X) :
    (assoc R V W X).symm (v ⊗ₜ[R] ((w ⊗ₜ[R] x : W ⊗[R] X) : TensorCompletion R W X) :
        V ⊗[R] TensorCompletion R W X) =
      (((v ⊗ₜ[R] w : V ⊗[R] W) : TensorCompletion R V W) ⊗ₜ[R] x :
        TensorCompletion R V W ⊗[R] X) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, assoc_coe_tmul]

/-- Associativity is natural in all three factors. -/
theorem assoc_comp_map_map (f : V →L[R] V') (g : W →L[R] W') (h : X →L[R] X') :
    (assoc R V' W' X').toContinuousLinearMap ∘L map (map f g) h =
      map f (map g h) ∘L (assoc R V W X).toContinuousLinearMap :=
  continuousLinearMap_ext_threefold fun v w x ↦ by simp

end Assoc

end TensorCompletion

end TauCeti
