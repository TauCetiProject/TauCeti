/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic
public import TauCeti.Topology.Algebra.Group.AugmentedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Discrete
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RingTheory.Flat.Balanced.Projective
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Coset bases and special cases of the augmented group algebra

Let `G` be a topological group with separately continuous multiplication, `U ≤ G` a compact open
subgroup, and `R` a commutative ring. Through the canonical algebra homomorphism
`ofCompleted R U : R[[U]] →ₐ[R] R⟨G, U⟩`, `R⟨G, U⟩` is a right `R[[U]]`-module (that is, a
module over `R[[U]]ᵐᵒᵖ` acting by `op x • f = f * ofCompleted R U x`).

This file proves that for any left transversal `S` of `U` in `G` (`Subgroup.IsComplement S U`),
the group elements `ofGroup R U s` for `s ∈ S` form a basis of `R⟨G, U⟩` over `R[[U]]ᵐᵒᵖ`
(`basisLeftTransversal`), so `R⟨G, U⟩` is free (`free_mulOpposite`) and flat
(`balancedFlat_mulOpposite`) as a right `R[[U]]`-module, and `ofCompleted R U` is injective
(`ofCompleted_injective`). The right module action is characterized by `op_smul_eq_mul_ofCompleted`.

It also establishes the basic special cases:
* when `U = ⊤` (in particular, when `G` is compact and `U = ⊤`), `R⟨G, U⟩ ≃ₐ[R] R[[G]]`
  (`equivCompletedOfEqTop`);
* when `U` has the discrete topology, `R⟨G, U⟩ ≃ₐ[R] R[G]` (`equivMonoidAlgebra`);
* when `G` is a subsingleton, `R⟨G, U⟩ ≃ₐ[R] R` (`equivBaseRingOfSubsingleton`).

## References

* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Lemma 3.3.
-/

public section

namespace TauCeti.augmentedGroupAlgebra

universe u v

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [TopologicalSpace G]
  (U : CompactOpenSubgroup G)

/-! ### Coefficient formulas for multiplication -/

section CoeffMul

variable {R U} [SeparatelyContinuousMul G]

@[simp]
theorem coeff_mul_ofCompleted (f : augmentedGroupAlgebra R U)
    (y : completedGroupAlgebra R U.toSubgroup) (g : G) :
    coeff (f * ofCompleted R U y) g = coeff f g * y := by
  induction f using induction_on with
  | zero => simp
  | tmul h x =>
    classical
    simp only [tmul_mul_ofCompleted, coeff_tmul]
    split_ifs <;> simp [mul_assoc]
  | add a b ha hb => simp [add_mul, ha, hb]

@[simp]
theorem coeff_ofGroup_mul (h : G) (f : augmentedGroupAlgebra R U) (k : G) :
    coeff (ofGroup R U h * f) k = coeff f (h⁻¹ * k) := by
  induction f using induction_on with
  | zero => simp
  | tmul g x => rw [ofGroup_mul_tmul, coeff_tmul_mul_left]
  | add a b ha hb => simp [mul_add, ha, hb]

end CoeffMul

/-! ### Right `R[[U]]`-module structure and coset basis -/

section CosetBasis

variable [SeparatelyContinuousMul G]

/-- Right `R[[U]]`-module structure on `R⟨G, U⟩` via right multiplication by `ofCompleted R U`. -/
@[instance_reducible]
noncomputable def rightModule :
    Module (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ (augmentedGroupAlgebra R U) :=
  Module.compHom (augmentedGroupAlgebra R U) (ofCompleted R U).toRingHom.op

/-- Scoped right `R[[U]]`-module structure on `R⟨G, U⟩` via `rightModule`. -/
noncomputable scoped instance :
    Module (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ (augmentedGroupAlgebra R U) :=
  rightModule R U

variable {R U} in
/-- The scoped right `R[[U]]`-action on `R⟨G, U⟩` is right multiplication through
`ofCompleted R U`. -/
@[simp]
theorem op_smul_eq_mul_ofCompleted (c : (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ)
    (f : augmentedGroupAlgebra R U) :
    c • f = f * ofCompleted R U c.unop :=
  (rfl)

omit [SeparatelyContinuousMul G] in
private theorem finite_cosetSupport_preimage {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G)) (f : augmentedGroupAlgebra R U) :
    Set.Finite {s : S | coeff f s ≠ 0} := by
  have hbij := Subgroup.isComplement_subgroup_right_iff_bijective.mp hS
  refine (f.finite_cosetSupport.preimage hbij.injective.injOn).subset fun s hs ↦ ?_
  rw [Set.mem_preimage, Set.domRestrict_apply]
  exact (mk_mem_cosetSupport_iff f s).mpr hs

private noncomputable def coeffFinsupp {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G)) (f : augmentedGroupAlgebra R U) :
    S →₀ (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ :=
  Finsupp.ofSupportFinite (fun s ↦ MulOpposite.op (coeff f s))
    (by simpa [Function.support, MulOpposite.op_eq_zero_iff] using
      finite_cosetSupport_preimage R U hS f)

omit [SeparatelyContinuousMul G] in
@[simp]
private theorem coeffFinsupp_apply {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G)) (f : augmentedGroupAlgebra R U)
    (s : S) : coeffFinsupp R U hS f s = MulOpposite.op (coeff f s) :=
  rfl

private theorem coeff_finsupp_sum {S : Set G}
    (a : S →₀ (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ) (k : G) :
    coeff (a.sum fun s c ↦ tmul R U (s : G) c.unop) k =
      a.sum fun s c ↦ coeff (tmul R U (s : G) c.unop) k :=
  by simpa only [coeffAddMonoidHom_apply] using map_finsuppSum (coeffAddMonoidHom k) a _

private theorem leftCoordinates_left_inv {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G)) (f : augmentedGroupAlgebra R U) :
    (coeffFinsupp R U hS f).sum (fun s c ↦ tmul R U (s : G) c.unop) = f := by
  refine ext fun k ↦ ?_
  obtain ⟨⟨s₀, u₀⟩, hku, huniq⟩ := hS.existsUnique k
  rw [coeff_finsupp_sum, Finsupp.sum_eq_single s₀]
  · have hk : k = (s₀ : G) * (u₀ : U.toSubgroup) := hku.symm
    rw [hk, coeff_mul_mem, coeff_mul_mem, coeff_tmul_self, coeffFinsupp_apply,
      MulOpposite.unop_op]
  · intro s _ hs
    apply coeff_tmul_of_notMem
    intro hm
    exact hs (congrArg Prod.fst (huniq ⟨s, ⟨k⁻¹ * (s : G), hm⟩⁻¹⟩ (by simp)))
  · intro _; simp

private theorem leftCoordinates_right_inv {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G))
    (a : S →₀ (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ) :
    coeffFinsupp R U hS (a.sum fun s c ↦ tmul R U (s : G) c.unop) = a := by
  refine Finsupp.ext fun s ↦ ?_
  rw [coeffFinsupp_apply, coeff_finsupp_sum, Finsupp.sum_eq_single s]
  · simp
  · intro s' _ hs'
    rw [coeff_tmul_of_notMem]
    intro hm
    exact hs' ((Subgroup.isComplement_subgroup_right_iff_bijective.mp hS).injective <| by
      simpa only [Set.domRestrict_apply] using (QuotientGroup.eq.mpr hm).symm)
  · intro _; simp

/-- Coordinate linear equivalence from `R⟨G, U⟩` (as a right `R[[U]]`-module) onto
`S →₀ R[[U]]ᵐᵒᵖ` for any left transversal `S` of `U` in `G`. -/
private noncomputable def leftCoordinates {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G)) :
    augmentedGroupAlgebra R U ≃ₗ[(completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ]
      (S →₀ (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ) :=
  { toFun := coeffFinsupp R U hS
    invFun a := a.sum fun s c ↦ tmul R U (s : G) c.unop
    map_add' f₁ f₂ := by ext s; simp
    map_smul' c f := by
      ext s
      rw [op_smul_eq_mul_ofCompleted, RingHom.id_apply, coeffFinsupp_apply,
        coeff_mul_ofCompleted, smul_apply, coeffFinsupp_apply, smul_eq_mul,
        MulOpposite.op_mul, MulOpposite.op_unop]
    left_inv := leftCoordinates_left_inv R U hS
    right_inv := leftCoordinates_right_inv R U hS }

/-- **The coset basis of `R⟨G, U⟩` over `R[[U]]` on the right.** For any left transversal `S` of
`U` in `G`, the elements `ofGroup R U s` (`s ∈ S`) form a basis of `R⟨G, U⟩` as a module over
`R[[U]]ᵐᵒᵖ` acting by right multiplication through `ofCompleted`. -/
noncomputable def basisLeftTransversal {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G)) :
    Module.Basis S (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ (augmentedGroupAlgebra R U) :=
  Module.Basis.ofRepr (leftCoordinates R U hS)

@[simp]
theorem basisLeftTransversal_apply {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G)) (s : S) :
    basisLeftTransversal R U hS s = ofGroup R U (s : G) := by
  rw [basisLeftTransversal, Module.Basis.coe_ofRepr, leftCoordinates, LinearEquiv.coe_symm_mk]
  dsimp only
  rw [Finsupp.sum_single_index (by simp), MulOpposite.unop_one, ofGroup_eq_tmul]

@[simp]
theorem basisLeftTransversal_repr_apply {S : Set G}
    (hS : Subgroup.IsComplement S (U.toSubgroup : Set G)) (f : augmentedGroupAlgebra R U)
    (s : S) : (basisLeftTransversal R U hS).repr f s = MulOpposite.op (coeff f s) :=
  (rfl)

/-- `R⟨G, U⟩` is a free right `R[[U]]`-module. -/
scoped instance free_mulOpposite :
    Module.Free (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ (augmentedGroupAlgebra R U) := by
  obtain ⟨S, hS, -⟩ := U.toSubgroup.exists_isComplement_left 1
  exact Module.Free.of_basis (basisLeftTransversal R U hS)

/-- `R⟨G, U⟩` is a flat right `R[[U]]`-module, stated via `TauCeti.Module.BalancedFlat` since
`R[[U]]` is generally noncommutative (when `U` is commutative, Mathlib's `Module.Flat.of_free`
also synthesizes `Module.Flat` from `free_mulOpposite`). -/
scoped instance balancedFlat_mulOpposite :
    TauCeti.Module.BalancedFlat (completedGroupAlgebra R U.toSubgroup)ᵐᵒᵖ
      (augmentedGroupAlgebra R U) :=
  inferInstance

/-- The canonical algebra map `ofCompleted R U : R[[U]] →ₐ[R] R⟨G, U⟩` is injective. -/
theorem ofCompleted_injective : Function.Injective (ofCompleted R U) := by
  intro x y hxy
  have h1 := congrArg (fun f ↦ coeff f 1) hxy
  rw [ofCompleted_eq_tmul, ofCompleted_eq_tmul, coeff_tmul_self, coeff_tmul_self] at h1
  exact h1

end CosetBasis

/-! ### Special cases: compact `G`, discrete `U`, and trivial `G` -/

section SpecialCases

variable [SeparatelyContinuousMul G]

private theorem bijective_ofCompleted_of_eq_top (hU : U.toSubgroup = ⊤) :
    Function.Bijective (ofCompleted R U) := by
  refine ⟨ofCompleted_injective R U, fun f ↦ ⟨coeff f 1, ?_⟩⟩
  refine ext fun k ↦ ?_
  let u : U.toSubgroup := ⟨k, hU ▸ Subgroup.mem_top k⟩
  have hk : k = 1 * (u : G) := (one_mul k).symm
  rw [hk, ofCompleted_eq_tmul, coeff_mul_mem, coeff_mul_mem, coeff_tmul_self]

/-- When `U = ⊤`, `ofCompleted` is bijective, and inverting it and transporting along
`U ≃ₜ* G` gives an `R`-algebra isomorphism `R⟨G, U⟩ ≃ₐ[R] R[[G]]`. -/
noncomputable def equivCompletedOfEqTop (hU : U.toSubgroup = ⊤) :
    augmentedGroupAlgebra R U ≃ₐ[R] completedGroupAlgebra R G :=
  let e : U.toSubgroup ≃ₜ* G :=
    ((ContinuousMulEquiv.refl G).ofSubgroups U.toSubgroup ⊤
      (Subgroup.ext fun x ↦ by simp [hU])).trans Subgroup.topContinuousMulEquiv
  (AlgEquiv.ofBijective (ofCompleted R U) (bijective_ofCompleted_of_eq_top R U hU)).symm.trans
    (completedGroupAlgebra.domCongr R e)

@[simp]
theorem equivCompletedOfEqTop_ofCompleted (hU : U.toSubgroup = ⊤)
    (x : completedGroupAlgebra R U.toSubgroup) :
    equivCompletedOfEqTop R U hU (ofCompleted R U x) =
      completedGroupAlgebra.map R U.toSubgroup.subtype U.toSubgroup.continuous_subtype x := by
  rw [equivCompletedOfEqTop, AlgEquiv.trans_apply, AlgEquiv.ofBijective_symm_apply_apply,
    completedGroupAlgebra.coe_domCongr]
  exact AlgHom.congr_fun
    (completedGroupAlgebra.map_congr R (hf₂ := U.toSubgroup.continuous_subtype) fun _ ↦ by simp)
    x

@[simp]
theorem equivCompletedOfEqTop_ofGroup (hU : U.toSubgroup = ⊤) (g : G) :
    equivCompletedOfEqTop R U hU (ofGroup R U g) = completedGroupAlgebra.of R G g := by
  let u : U.toSubgroup := ⟨g, hU ▸ Subgroup.mem_top g⟩
  have hg : g = (u : G) := rfl
  rw [hg, ofGroup_coe, equivCompletedOfEqTop_ofCompleted, completedGroupAlgebra.map_of,
    Subgroup.coe_subtype]

/-- Under `equivCompletedOfEqTop`, an elementary tensor `g ⊗ x` maps to `g * x` in `R[[G]]`. -/
@[simp]
theorem equivCompletedOfEqTop_tmul (hU : U.toSubgroup = ⊤) (g : G)
    (x : completedGroupAlgebra R U.toSubgroup) :
    equivCompletedOfEqTop R U hU (tmul R U g x) =
      completedGroupAlgebra.of R G g *
        completedGroupAlgebra.map R U.toSubgroup.subtype U.toSubgroup.continuous_subtype x := by
  rw [← ofGroup_mul_ofCompleted, map_mul, equivCompletedOfEqTop_ofGroup,
    equivCompletedOfEqTop_ofCompleted]

private noncomputable def toMAAlg [DiscreteTopology U.toSubgroup] :
    completedGroupAlgebra R U.toSubgroup →ₐ[R] MonoidAlgebra R G :=
  (MonoidAlgebra.mapDomainAlgHom R R U.toSubgroup.subtype).comp
    (completedGroupAlgebra.equivMonoidAlgebra R U.toSubgroup).toAlgHom

private noncomputable def discreteToMA [DiscreteTopology U.toSubgroup] :
    augmentedGroupAlgebra R U →ₗ[R] MonoidAlgebra R G :=
  liftLinear R U
    (fun g ↦ (LinearMap.mulLeft R (MonoidAlgebra.single g (1 : R))).comp
      (toMAAlg R U).toLinearMap)
    fun g u x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul]
      have hof : toMAAlg R U (completedGroupAlgebra.of R U.toSubgroup u) =
          MonoidAlgebra.single (u : G) (1 : R) := by
        simp [toMAAlg, completedGroupAlgebra.equivMonoidAlgebra_of]
      rw [hof, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

private theorem discreteToMA_ofGroup [DiscreteTopology U.toSubgroup] (g : G) :
    discreteToMA R U (ofGroup R U g) = MonoidAlgebra.single g 1 := by
  rw [ofGroup_eq_tmul, discreteToMA, liftLinear_tmul, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_one, mul_one]

private theorem discreteToMA_comp_ofMonoidAlgebra [DiscreteTopology U.toSubgroup] :
    (discreteToMA R U).comp (ofMonoidAlgebra R U).toLinearMap = LinearMap.id := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  refine LinearMap.ext fun r ↦ ?_
  simp [ofMonoidAlgebra_single, discreteToMA_ofGroup, MonoidAlgebra.smul_single]

private theorem ofMonoidAlgebra_comp_toMAAlg [DiscreteTopology U.toSubgroup] :
    (ofMonoidAlgebra R U).comp (toMAAlg R U) = ofCompleted R U := by
  refine AlgHom.ext fun x ↦ ?_
  let y := completedGroupAlgebra.equivMonoidAlgebra R U.toSubgroup x
  have hx : x = (completedGroupAlgebra.equivMonoidAlgebra R U.toSubgroup).symm y :=
    (AlgEquiv.symm_apply_apply _ x).symm
  have halg :
      ((ofMonoidAlgebra R U).comp
          (MonoidAlgebra.mapDomainAlgHom R R U.toSubgroup.subtype)).toLinearMap =
        ((ofCompleted R U).comp
          (completedGroupAlgebra.equivMonoidAlgebra R U.toSubgroup).symm.toAlgHom
          ).toLinearMap := by
    apply MonoidAlgebra.lhom_ext'
    intro u
    refine LinearMap.ext fun r ↦ ?_
    simp [ofMonoidAlgebra_single, completedGroupAlgebra.equivMonoidAlgebra_symm_single,
      ofGroup_coe]
  rw [hx]
  simpa [toMAAlg] using LinearMap.congr_fun halg y

private theorem ofMonoidAlgebra_comp_discreteToMA [DiscreteTopology U.toSubgroup] :
    (ofMonoidAlgebra R U).toLinearMap.comp (discreteToMA R U) = LinearMap.id :=
  linearMap_ext fun g x ↦ by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      discreteToMA, liftLinear_tmul, LinearMap.mulLeft_apply, map_mul,
      ofMonoidAlgebra_single, one_smul]
    rw [show ofMonoidAlgebra R U (toMAAlg R U x) = ofCompleted R U x from
      AlgHom.congr_fun (ofMonoidAlgebra_comp_toMAAlg R U) x, ofGroup_mul_ofCompleted]

/-- When `U` has the discrete topology, `ofMonoidAlgebra R U : R[G] →ₐ[R] R⟨G, U⟩` is an
`R`-algebra isomorphism, giving `R⟨G, U⟩ ≃ₐ[R] R[G]`. -/
noncomputable def equivMonoidAlgebra [DiscreteTopology U.toSubgroup] :
    augmentedGroupAlgebra R U ≃ₐ[R] MonoidAlgebra R G :=
  (AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (ofMonoidAlgebra R U).toLinearMap (discreteToMA R U)
      (ofMonoidAlgebra_comp_discreteToMA R U) (discreteToMA_comp_ofMonoidAlgebra R U))
    (map_mul (ofMonoidAlgebra R U))).symm

@[simp]
theorem equivMonoidAlgebra_symm_apply [DiscreteTopology U.toSubgroup] (a : MonoidAlgebra R G) :
    (equivMonoidAlgebra R U).symm a = ofMonoidAlgebra R U a := by
  rw [equivMonoidAlgebra, AlgEquiv.symm_symm]
  exact (AlgEquiv.ofLinearEquiv_apply _ _ a).trans <|
    (congrFun (LinearEquiv.coe_ofLinearMap _ _ _ _) a).trans (AlgHom.toLinearMap_apply _ a)

@[simp]
theorem equivMonoidAlgebra_ofGroup [DiscreteTopology U.toSubgroup] (g : G) :
    equivMonoidAlgebra R U (ofGroup R U g) = MonoidAlgebra.single g 1 := by
  have h : (equivMonoidAlgebra R U).symm (MonoidAlgebra.single g 1) = ofGroup R U g := by
    rw [equivMonoidAlgebra_symm_apply, ofMonoidAlgebra_single, one_smul]
  rw [← h, AlgEquiv.apply_symm_apply]

@[simp]
theorem equivMonoidAlgebra_ofMonoidAlgebra [DiscreteTopology U.toSubgroup]
    (a : MonoidAlgebra R G) :
    equivMonoidAlgebra R U (ofMonoidAlgebra R U a) = a := by
  rw [← equivMonoidAlgebra_symm_apply, AlgEquiv.apply_symm_apply]

/-- Under `equivMonoidAlgebra`, an element of `R[[U]]` maps to the corresponding element of
`R[U]`, embedded into `R[G]` along `U ↪ G`. -/
@[simp]
theorem equivMonoidAlgebra_ofCompleted [DiscreteTopology U.toSubgroup]
    (x : completedGroupAlgebra R U.toSubgroup) :
    equivMonoidAlgebra R U (ofCompleted R U x) =
      MonoidAlgebra.mapDomain U.toSubgroup.subtype
        (completedGroupAlgebra.equivMonoidAlgebra R U.toSubgroup x) := by
  rw [ofCompleted_eq_tmul]
  simp [equivMonoidAlgebra, discreteToMA, toMAAlg, ← MonoidAlgebra.one_def]

/-- Under `equivMonoidAlgebra`, an elementary tensor `g ⊗ x` maps to `single g 1` times the
image of `x` in `R[G]`. -/
@[simp]
theorem equivMonoidAlgebra_tmul [DiscreteTopology U.toSubgroup] (g : G)
    (x : completedGroupAlgebra R U.toSubgroup) :
    equivMonoidAlgebra R U (tmul R U g x) =
      MonoidAlgebra.single g 1 *
        MonoidAlgebra.mapDomain U.toSubgroup.subtype
          (completedGroupAlgebra.equivMonoidAlgebra R U.toSubgroup x) := by
  rw [← ofGroup_mul_ofCompleted, map_mul, equivMonoidAlgebra_ofGroup,
    equivMonoidAlgebra_ofCompleted]

/-- When `G` is a subsingleton, `algebraMap R R⟨G, U⟩` is bijective. -/
theorem algebraMap_bijective_of_subsingleton [Subsingleton G] :
    Function.Bijective (algebraMap R (augmentedGroupAlgebra R U)) := by
  have hU : U.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    rw [Subsingleton.elim g 1]; exact U.toSubgroup.one_mem
  have he := equivCompletedOfEqTop R U hU
  have halg : (he.symm.toAlgHom.comp (Algebra.ofId R (completedGroupAlgebra R G))).toRingHom =
      algebraMap R (augmentedGroupAlgebra R U) :=
    congrArg AlgHom.toRingHom (Subsingleton.elim _ (Algebra.ofId R _))
  rw [← halg]
  exact he.symm.bijective.comp (completedGroupAlgebra.algebraMap_bijective_of_subsingleton R G)

/-- When `G` is a subsingleton, `R⟨G, U⟩` is canonically `R`-algebra isomorphic to `R`. -/
noncomputable def equivBaseRingOfSubsingleton [Subsingleton G] :
    augmentedGroupAlgebra R U ≃ₐ[R] R :=
  (AlgEquiv.ofBijective (Algebra.ofId R (augmentedGroupAlgebra R U))
    (algebraMap_bijective_of_subsingleton R U)).symm

@[simp]
theorem equivBaseRingOfSubsingleton_symm_apply [Subsingleton G] (r : R) :
    (equivBaseRingOfSubsingleton R U).symm r = algebraMap R (augmentedGroupAlgebra R U) r :=
  AlgEquiv.ofBijective_apply (Algebra.ofId R (augmentedGroupAlgebra R U))
    (algebraMap_bijective_of_subsingleton R U) r

@[simp]
theorem equivBaseRingOfSubsingleton_ofGroup [Subsingleton G] (g : G) :
    equivBaseRingOfSubsingleton R U (ofGroup R U g) = 1 := by
  rw [Subsingleton.elim g 1, map_one, map_one]

/-- Under `equivBaseRingOfSubsingleton`, an element of `R[[U]]` maps to its scalar in `R`
under the canonical isomorphism `R[[U]] ≃ₐ[R] R`. -/
@[simp]
theorem equivBaseRingOfSubsingleton_ofCompleted [Subsingleton G]
    (x : completedGroupAlgebra R U.toSubgroup) :
    equivBaseRingOfSubsingleton R U (ofCompleted R U x) =
      completedGroupAlgebra.equivBaseRingOfSubsingleton R U.toSubgroup x := by
  obtain ⟨r, hr⟩ :=
    (completedGroupAlgebra.algebraMap_bijective_of_subsingleton R U.toSubgroup).surjective x
  rw [← hr, AlgHom.commutes, ← equivBaseRingOfSubsingleton_symm_apply, AlgEquiv.apply_symm_apply,
    ← completedGroupAlgebra.equivBaseRingOfSubsingleton_symm_apply, AlgEquiv.apply_symm_apply]

/-- Under `equivBaseRingOfSubsingleton`, an elementary tensor `g ⊗ x` maps to the scalar
corresponding to `x` in `R`. -/
@[simp]
theorem equivBaseRingOfSubsingleton_tmul [Subsingleton G] (g : G)
    (x : completedGroupAlgebra R U.toSubgroup) :
    equivBaseRingOfSubsingleton R U (tmul R U g x) =
      completedGroupAlgebra.equivBaseRingOfSubsingleton R U.toSubgroup x := by
  rw [← ofGroup_mul_ofCompleted, map_mul, equivBaseRingOfSubsingleton_ofGroup,
    equivBaseRingOfSubsingleton_ofCompleted, one_mul]

end SpecialCases

end TauCeti.augmentedGroupAlgebra
