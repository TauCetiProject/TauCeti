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
import TauCeti.Algebra.Module.Projective.FiniteSubmodule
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
theorem dualMap_baseChange {Q' : Type*} [AddCommGroup Q'] [Module R Q'] (φ : Q →ₗ[R] Q')
    (f : DiscreteDual R Q') :
    dualMap (φ.baseChange S) (baseChange S f) = baseChange S (dualMap φ f) := by
  ext z
  induction z with
  | tmul s q => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The coordinates of a finitely generated submodule `P` of a projective module, as elements of the
dual with its topology. -/
private theorem exists_finset_sum_apply_smul_eq [Module.Projective R Q] {P : Submodule R Q}
    (hP : P.FG) :
    ∃ (F : Finset Q) (e : Q → DiscreteDual R Q), ∀ q ∈ P, ∑ j ∈ F, e j q • j = q := by
  obtain ⟨F, e, he⟩ := Module.Projective.exists_finset_sum_smul_eq hP
  exact ⟨F, fun j ↦ (linearEquiv R Q).symm (e j), by simpa using he⟩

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
  obtain ⟨F, e, he⟩ := exists_finset_sum_apply_smul_eq hP
  refine mem_comap.2 ⟨_, (isOpen_dualAnnihilator (Submodule.fg_span
    (F.finite_toSet.image fun j ↦ (1 : S) ⊗ₜ[R] j))).mem_nhds (zero_mem _), fun z hz ↦ ?_⟩
  have hz' := mem_dualAnnihilator_span.mp hz
  -- An element of the tensor product differs from the one built from its values at `1 ⊗ j`, for `j`
  -- in `F`, by an element of the image of `S ⊗ P^⊥`.
  have key (z : S ⊗[R] DiscreteDual R Q) :
      z - ∑ j ∈ F, (baseChange S).toLinearMap.liftBaseChange S z (1 ⊗ₜ[R] j) ⊗ₜ[R] e j ∈
        LinearMap.ker (TensorProduct.map U.mkQ T.mkQ) := by
    induction z with
    | tmul s f =>
      have hf : f - ∑ j ∈ F, f j • e j ∈ T := by
        refine hPT (mem_dualAnnihilator.mpr fun q hq ↦ ?_)
        have h := congr_arg f (he q hq)
        simp only [map_sum, map_smul, smul_eq_mul] at h
        simp [sum_apply, ← h, mul_comm]
      have h : s ⊗ₜ[R] f - ∑ j ∈ F, (baseChange S).toLinearMap.liftBaseChange S (s ⊗ₜ[R] f)
          (1 ⊗ₜ[R] j) ⊗ₜ[R] e j = s ⊗ₜ[R] (f - ∑ j ∈ F, f j • e j) := by
        simp [tmul_sub, tmul_sum, smul_tmul, Algebra.mul_smul_comm]
      rw [h, LinearMap.mem_ker, map_tmul, Submodule.mkQ_apply T,
        (Submodule.Quotient.mk_eq_zero T).2 hf, tmul_zero]
    | add x y hx hy =>
      convert add_mem hx hy using 1
      simp only [map_add, add_apply, add_tmul, Finset.sum_add_distrib]
      abel
  have := key z
  rwa [Finset.sum_eq_zero fun j hj ↦ by rw [hz' _ ⟨j, hj, rfl⟩, zero_tmul], sub_zero] at this

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- For `Q` projective, the range of `S ⊗[R] Q* → (S ⊗[R] Q)*` is dense. -/
theorem denseRange_liftBaseChange_baseChange [Module.Projective R Q] :
    DenseRange ((baseChange S (R := R) (Q := Q)).toLinearMap.liftBaseChange S) := by
  refine fun φ ↦ mem_closure_iff_nhds_zero.2 fun V hV ↦ ?_
  obtain ⟨P', ⟨t, rfl⟩, hPV⟩ := hasBasis_nhds_zero.mem_iff.mp hV
  obtain ⟨P, hP, htP⟩ := exists_finite_submodule_right_of_setFinite (t : Set (S ⊗[R] Q))
    t.finite_toSet
  obtain ⟨F, e, he⟩ := exists_finset_sum_apply_smul_eq (Module.Finite.iff_fg.mp hP)
  refine ⟨_, ⟨∑ j ∈ F, φ (1 ⊗ₜ[R] j) ⊗ₜ[R] e j, rfl⟩,
    hPV (mem_dualAnnihilator_span.mpr ?_)⟩
  have hφ (r : R) (z : S ⊗[R] Q) : φ (r • z) = r • φ z :=
    LinearMapClass.map_smul_of_tower φ r z
  intro z hz
  obtain ⟨z, rfl⟩ := htP hz
  clear hz
  rw [sub_apply, sub_eq_zero]
  induction z with
  | tmul s q =>
    have : φ (s ⊗ₜ[R] (q : Q)) = s * φ (1 ⊗ₜ[R] (q : Q)) := by
      rw [← smul_eq_mul, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
    have h := congr_arg (fun q ↦ φ (1 ⊗ₜ[R] q)) (he q q.property)
    simp only [tmul_sum, map_sum, tmul_smul, hφ] at h
    simp [sum_apply, this, ← h, Finset.mul_sum, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable (R Q) in
/-- For `Q` projective, the completed base change of the dual `Q*` is the dual of `S ⊗[R] Q`. -/
noncomputable def baseChangeEquiv [Module.Projective R Q] :
    ShriekTensorCompletion R S (DiscreteDual R Q) ≃L[S] DiscreteDual S (S ⊗[R] Q) :=
  have := IsLinearTopology.continuousConstSMul S (DiscreteDual S (S ⊗[R] Q))
  baseChangeEquivOfIsDenseInducing S ((baseChange S).toLinearMap.liftBaseChange S)
    ⟨isInducing_liftBaseChange_baseChange S, denseRange_liftBaseChange_baseChange S⟩

@[simp]
theorem baseChangeEquiv_coe_tmul_apply_tmul [Module.Projective R Q] (s t : S) (f : DiscreteDual R Q)
    (q : Q) : baseChangeEquiv S R Q (s ⊗ₜ[R] f : S ⊗[R] DiscreteDual R Q) (t ⊗ₜ[R] q) =
      f q • (s * t) := by
  simp [baseChangeEquiv]

@[simp]
theorem baseChangeEquiv_symm_baseChange [Module.Projective R Q] (f : DiscreteDual R Q) :
    (baseChangeEquiv S R Q).symm (baseChange S f) = (1 ⊗ₜ[R] f : S ⊗[R] DiscreteDual R Q) := by
  simp [ContinuousLinearEquiv.symm_apply_eq, baseChangeEquiv]

/-- The isomorphism `S ⊗^! Q* ≃ (S ⊗[R] Q)*` is natural in `Q`. -/
theorem baseChangeEquiv_baseChange_dualMap {Q' : Type*} [AddCommGroup Q'] [Module R Q']
    [Module.Projective R Q] [Module.Projective R Q'] (φ : Q →ₗ[R] Q')
    (x : ShriekTensorCompletion R S (DiscreteDual R Q')) :
    baseChangeEquiv S R Q (ShriekTensorCompletion.baseChange S (dualMap φ) x) =
      dualMap (φ.baseChange S) (baseChangeEquiv S R Q' x) := by
  have h : (baseChangeEquiv S R Q : _ →L[S] _) ∘L ShriekTensorCompletion.baseChange S (dualMap φ) =
      dualMap (φ.baseChange S) ∘L (baseChangeEquiv S R Q' : _ →L[S] _) := by
    ext f : 1
    simp [baseChangeEquiv, dualMap_baseChange]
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

@[simp]
theorem baseChangeProdDiscreteDualEquiv_coe_tmul {P : Type*} [AddCommGroup P] [Module R P]
    [TopologicalSpace P] [DiscreteTopology P] [Module.Projective R Q] (s : S) (p : P)
    (f : DiscreteDual R Q) :
    baseChangeProdDiscreteDualEquiv S R Q P (s ⊗ₜ[R] (p, f) : S ⊗[R] (P × DiscreteDual R Q)) =
      (s ⊗ₜ[R] p, s • DiscreteDual.baseChange S f) := by
  simp [baseChangeProdDiscreteDualEquiv, DiscreteDual.baseChangeEquiv]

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
