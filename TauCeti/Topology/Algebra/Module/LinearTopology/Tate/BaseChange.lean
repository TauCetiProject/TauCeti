/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Topology.Algebra.Module.LinearTopology.ShriekTensorCompletion.BaseChange
public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Contraction
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.Topology.Algebra.LinearMapCompletion
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Base change of Tate modules

Let `S` be a commutative algebra over a commutative ring `R`, with the discrete topology. This file
shows that the completed base change `S ⊗^! M` of a Tate module `M` over `R`, that is
`TauCeti.ShriekTensorCompletion R S M`, is a Tate module over `S`.

The point is that completed base change commutes with the duals of discrete projective modules: for
`Q` projective, the base change of functionals `Q* → (S ⊗[R] Q)*` extends to an isomorphism
`S ⊗^! Q* ≃ (S ⊗[R] Q)*`. Without completion this fails for infinite `Q`: for `Q` free on a set `J`
the map `S ⊗[R] Q* → (S ⊗[R] Q)*` is `S ⊗[R] R^J → S^J`, which need not be surjective. Hence the
base change of an elementary Tate module `P × Q*` is `(S ⊗[R] P) × (S ⊗[R] Q)*`, and the general
case follows by passing to retracts.

Since `S ⊗^! M` is defined for all topological modules `M`, it does not depend on the choice of
such a presentation.

## Main definitions

* `TauCeti.DiscreteDual.baseChange S`: the continuous map `Q* → (S ⊗[R] Q)*`.
* `TauCeti.DiscreteDual.baseChangeEquiv S R Q`: the isomorphism `S ⊗^! Q* ≃ (S ⊗[R] Q)*` for `Q`
  projective.
* `TauCeti.baseChangeProdDiscreteDualEquiv`: the isomorphism
  `S ⊗^! (P × Q*) ≃ (S ⊗[R] P) × (S ⊗[R] Q)*` for `P` discrete and `Q` projective.

## Main results

* `TauCeti.IsElementaryTate.baseChange`, `TauCeti.IsTate.baseChange`: the completed base change of
  an elementary Tate module is an elementary Tate module, and the same for Tate modules.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.
-/

public section

open Filter Topology TensorProduct UniformSpace

namespace TauCeti

open ShriekTensorCompletion

variable (S : Type*) {R M Q : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [AddCommGroup Q] [Module R Q]

namespace DiscreteDual

/-- The base change `Q* → (S ⊗[R] Q)*` of functionals, as a continuous linear map. It sends `f` to
the functional `s ⊗ q ↦ f q • s`. This is `Module.Dual.baseChange` for the topologies of pointwise
evaluation. -/
noncomputable def baseChange : DiscreteDual R Q →L[R] DiscreteDual S (S ⊗[R] Q) where
  toLinearMap := ((linearEquiv S (S ⊗[R] Q)).symm.restrictScalars R).toLinearMap ∘ₗ
    Module.Dual.baseChange S ∘ₗ (linearEquiv R Q).toLinearMap
  cont := continuous_iff.mpr fun z ↦ by
    induction z with
    | tmul s q => simpa [Function.comp_def] using
        (isLocallyConstant_apply (R := R) q).comp fun r : R ↦ r • s
    | add x y hx hy =>
      simp only [map_add]
      exact hx.add hy

@[simp]
theorem baseChange_apply_tmul (f : DiscreteDual R Q) (s : S) (q : Q) :
    baseChange S f (s ⊗ₜ[R] q) = f q • s := by
  simp [baseChange]

/-- The base change of functionals is natural in `Q`. -/
@[simp]
theorem dualMap_baseChange {Q' : Type*} [AddCommGroup Q'] [Module R Q'] (φ : Q →ₗ[R] Q')
    (f : DiscreteDual R Q') :
    dualMap (φ.baseChange S) (baseChange S f) = baseChange S (dualMap φ f) :=
  (linearEquiv S _).injective (LinearMap.ext_one_tmul fun q ↦ by simp)

/-- The value of the base change of `f` at `z` is the contraction of `z` with `f`. -/
private theorem baseChange_apply_eq_tensorComponent (f : DiscreteDual R Q) (z : S ⊗[R] Q) :
    baseChange S f z = LinearMap.tensorComponent (linearEquiv R Q f) z := by
  rw [LinearMap.tensorComponent_eq_restrictScalars_baseChange]
  simp [baseChange]

/-- The value at `1 ⊗ q` of the functional defined by `z` is the contraction of `z` with the
evaluation at `q`. -/
private theorem liftBaseChange_baseChange_apply_one_tmul (z : S ⊗[R] DiscreteDual R Q) (q : Q) :
    (baseChange S).toLinearMap.liftBaseChange S z (1 ⊗ₜ[R] q) =
      LinearMap.tensorComponent (FunLike.evalLinearMap R (DiscreteDual R Q) q) z := by
  rw [LinearMap.tensorComponent_eq_liftBaseChange]
  exact LinearMap.congr_fun (f := FunLike.evalLinearMap S (DiscreteDual S (S ⊗[R] Q)) (1 ⊗ₜ[R] q) ∘ₗ
    (baseChange S).toLinearMap.liftBaseChange S)
    (LinearMap.ext_one_tmul fun f ↦ by simp [Algebra.smul_def]) z

section Projective

open scoped ShriekTensorCompletion

variable [TopologicalSpace S] [DiscreteTopology S]

/-- For `Q` projective, the topology of `S ⊗[R] Q*` is induced from `(S ⊗[R] Q)*`. -/
theorem isInducing_liftBaseChange_baseChange [Module.Projective R Q] :
    IsInducing ((baseChange S (R := R) (Q := Q)).toLinearMap.liftBaseChange S) := by
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_)
  · simpa using ((continuous_liftBaseChange S (baseChange S (R := R) (Q := Q))).tendsto 0).le_comap
  refine (hasBasis_nhds_zero_tensorProduct R S (DiscreteDual R Q)).ge_iff.2
    fun ⟨U, T⟩ ⟨_, hT⟩ ↦ ?_
  obtain ⟨P, hP, hPT⟩ := hasBasis_nhds_zero.mem_iff.mp (hT.mem_nhds T.zero_mem)
  have := Module.Finite.iff_fg.mpr hP
  obtain ⟨n, b, a, hab⟩ := P.subtype.exists_comp_comp_eq_self_of_projective
  let v (j : Fin n) : Q := a (Pi.single j 1)
  let p : DiscreteDual R Q →ₗ[R] DiscreteDual R Q := ∑ j,
    (FunLike.evalLinearMap R (DiscreteDual R Q) (v j)).smulRight
      ((linearEquiv R Q).symm (.proj j ∘ₗ b))
  -- The map `p` is restriction along `a ∘ b`, which is the identity on `P`, so it is the identity
  -- modulo `T`. It factors through the values at the `v j`.
  have hp : T.mkQ ∘ₗ p = T.mkQ := by
    refine LinearMap.ext fun f ↦ (Submodule.Quotient.eq T).2
      (hPT (mem_dualAnnihilator.mpr fun q hq ↦ ?_))
    have h : f (a (b q)) = f q := by simpa using congr_arg f (LinearMap.congr_fun hab ⟨q, hq⟩)
    rw [pi_eq_sum_univ' (b q)] at h
    simpa [p, v, sum_apply, sub_eq_zero, mul_comm] using h
  refine mem_comap.2 ⟨_, (isOpen_dualAnnihilator (Submodule.fg_span
    (Set.finite_range fun j ↦ (1 : S) ⊗ₜ[R] v j))).mem_nhds (zero_mem _), fun z hz ↦ ?_⟩
  have hz' := Set.forall_mem_range.mp (mem_dualAnnihilator_span.mp hz)
  have hpz : p.lTensor S z = 0 := by
    simp [p, LinearMap.lTensor_sum, LinearMap.lTensor_smulRight_apply,
      ← liftBaseChange_baseChange_apply_one_tmul, hz']
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hp, ← LinearMap.map_comp_lTensor, LinearMap.comp_apply,
    hpz, map_zero]

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- For `Q` projective, the range of `S ⊗[R] Q* → (S ⊗[R] Q)*` is dense. -/
theorem denseRange_liftBaseChange_baseChange [Module.Projective R Q] :
    DenseRange ((baseChange S (R := R) (Q := Q)).toLinearMap.liftBaseChange S) := by
  refine fun φ ↦ mem_closure_iff_nhds_zero.2 fun V hV ↦ ?_
  obtain ⟨P', ⟨t, rfl⟩, hPV⟩ := hasBasis_nhds_zero.mem_iff.mp hV
  obtain ⟨P, hP, htP⟩ := exists_finite_submodule_right_of_setFinite (t : Set (S ⊗[R] Q))
    t.finite_toSet
  obtain ⟨n, v, c, h⟩ := (Module.Finite.iff_fg.mp hP).exists_forall_sum_tensorComponent_tmul_eq
  refine ⟨_, ⟨∑ j, φ (1 ⊗ₜ[R] v j) ⊗ₜ[R] (linearEquiv R Q).symm (c j), rfl⟩,
    hPV (mem_dualAnnihilator_span.mpr fun z hz ↦ ?_)⟩
  rw [sub_apply, sub_eq_zero]
  -- Apply `φ` to the reconstruction of `z` from its contractions with the functionals `c j`.
  have hz' := congr_arg φ (h (htP hz))
  simp only [map_sum, tmul_eq_smul_one_tmul (LinearMap.tensorComponent _ _), map_smul] at hz'
  simp [sum_apply, baseChange_apply_eq_tensorComponent, ← hz', mul_comm]

variable (R Q) in
/-- For `Q` projective, the completed base change of the dual `Q*` is the dual of `S ⊗[R] Q`. -/
noncomputable def baseChangeEquiv [Module.Projective R Q] :
    ShriekTensorCompletion R S (DiscreteDual R Q) ≃L[S] DiscreteDual S (S ⊗[R] Q) :=
  have := IsLinearTopology.continuousConstSMul S (DiscreteDual S (S ⊗[R] Q))
  ContinuousLinearMap.fromCompletionEquiv
    ⟨(baseChange S).toLinearMap.liftBaseChange S, continuous_liftBaseChange S (baseChange S)⟩
    ⟨isInducing_liftBaseChange_baseChange S, denseRange_liftBaseChange_baseChange S⟩

/-- On the dense submodule `S ⊗[R] Q*`, the isomorphism `S ⊗^! Q* ≃ (S ⊗[R] Q)*` is the `S`-linear
extension of the base change of functionals. -/
@[simp]
theorem baseChangeEquiv_coe [Module.Projective R Q] (z : S ⊗[R] DiscreteDual R Q) :
    baseChangeEquiv S R Q z = (baseChange S).toLinearMap.liftBaseChange S z := by
  simp [baseChangeEquiv]

@[simp]
theorem baseChangeEquiv_symm_baseChange [Module.Projective R Q] (f : DiscreteDual R Q) :
    (baseChangeEquiv S R Q).symm (baseChange S f) = (1 ⊗ₜ[R] f : S ⊗[R] DiscreteDual R Q) := by
  simp [ContinuousLinearEquiv.symm_apply_eq]

/-- The isomorphism `S ⊗^! Q* ≃ (S ⊗[R] Q)*` is natural in `Q`. -/
@[simp]
theorem baseChangeEquiv_baseChange_dualMap {Q' : Type*} [AddCommGroup Q'] [Module R Q']
    [Module.Projective R Q] [Module.Projective R Q'] (φ : Q →ₗ[R] Q')
    (x : ShriekTensorCompletion R S (DiscreteDual R Q')) :
    baseChangeEquiv S R Q (ShriekTensorCompletion.baseChange S (dualMap φ) x) =
      dualMap (φ.baseChange S) (baseChangeEquiv S R Q' x) := by
  have h : (baseChangeEquiv S R Q : _ →L[S] _) ∘L ShriekTensorCompletion.baseChange S (dualMap φ) =
      dualMap (φ.baseChange S) ∘L (baseChangeEquiv S R Q' : _ →L[S] _) := by
    ext f : 1
    simp
  exact DFunLike.congr_fun h x

end Projective

end DiscreteDual

section Tate

open scoped ShriekTensorCompletion

variable [TopologicalSpace S] [DiscreteTopology S]

variable (R Q) in
/-- The completed base change of `P × Q*`, for `P` discrete and `Q` projective, is
`(S ⊗[R] P) × (S ⊗[R] Q)*`. -/
noncomputable def baseChangeProdDiscreteDualEquiv (P : Type*) [AddCommGroup P] [Module R P]
    [TopologicalSpace P] [DiscreteTopology P] [Module.Projective R Q] :
    ShriekTensorCompletion R S (P × DiscreteDual R Q) ≃L[S]
      (S ⊗[R] P) × DiscreteDual S (S ⊗[R] Q) :=
  (baseChangeProd S R P (DiscreteDual R Q)).trans
    ((baseChangeDiscreteEquiv S R P).prodCongr (DiscreteDual.baseChangeEquiv S R Q))

/-- The components of `baseChangeProdDiscreteDualEquiv` are the base changes of the two projections,
followed by the isomorphisms for the discrete module `P` and for the dual `Q*`. -/
@[simp]
theorem baseChangeProdDiscreteDualEquiv_apply {P : Type*} [AddCommGroup P] [Module R P]
    [TopologicalSpace P] [DiscreteTopology P] [Module.Projective R Q]
    (x : ShriekTensorCompletion R S (P × DiscreteDual R Q)) :
    baseChangeProdDiscreteDualEquiv S R Q P x =
      (baseChangeDiscreteEquiv S R P (ShriekTensorCompletion.baseChange S (.fst R P _) x),
        DiscreteDual.baseChangeEquiv S R Q
          (ShriekTensorCompletion.baseChange S (.snd R P _) x)) := by
  simp [baseChangeProdDiscreteDualEquiv]

/-- The inverse of `baseChangeProdDiscreteDualEquiv` is induced by the two inclusions. -/
@[simp]
theorem baseChangeProdDiscreteDualEquiv_symm_apply {P : Type*} [AddCommGroup P] [Module R P]
    [TopologicalSpace P] [DiscreteTopology P] [Module.Projective R Q]
    (y : (S ⊗[R] P) × DiscreteDual S (S ⊗[R] Q)) :
    (baseChangeProdDiscreteDualEquiv S R Q P).symm y =
      ShriekTensorCompletion.baseChange S (.inl R P _) ((baseChangeDiscreteEquiv S R P).symm y.1) +
        ShriekTensorCompletion.baseChange S (.inr R P _)
          ((DiscreteDual.baseChangeEquiv S R Q).symm y.2) := by
  simp [baseChangeProdDiscreteDualEquiv]

/-- The completed base change of an elementary Tate module is an elementary Tate module. -/
theorem IsElementaryTate.baseChange (h : IsElementaryTate R M) :
    IsElementaryTate S (ShriekTensorCompletion R S M) := by
  obtain ⟨P, Q, _, _, _, _, _, _, _, _, ⟨e⟩⟩ := isElementaryTate_iff.mp h
  exact isElementaryTate_of_equiv_prod
    ((baseChangeCongr S e).trans (baseChangeProdDiscreteDualEquiv S R Q P))

/-- The completed base change of a Tate module is a Tate module. -/
instance IsTate.baseChange [IsTate R M] : IsTate S (ShriekTensorCompletion R S M) := by
  obtain ⟨E, _, _, _, i, r, hE, h⟩ := IsTate.exists_retract (R := R) (M := M)
  have := (hE.baseChange S).isTate
  exact .of_retract (ShriekTensorCompletion.baseChange S i) (ShriekTensorCompletion.baseChange S r)
    (by rw [← baseChange_comp, h, baseChange_id])

end Tate

end TauCeti
