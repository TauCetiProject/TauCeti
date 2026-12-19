/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.AugmentedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.AugmentedGroupAlgebra.CosetBasis
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Restrict

/-!
# Comparison isomorphisms for the augmented group algebra

Let `G` be a topological group with separately continuous multiplication and `R` a commutative ring.
This file constructs the canonical `R`-algebra comparison isomorphisms
`TauCeti.augmentedGroupAlgebra.equiv R U V : R⟨G, U⟩ ≃ₐ[R] R⟨G, V⟩` between the augmented group
algebras attached to different compact open subgroups `U, V ≤ G`.

* When `V ≤ U`, the inclusion induces an algebra isomorphism
  `ofLE R h : R⟨G, V⟩ →ₐ[R] R⟨G, U⟩` (`ofLE_bijective`, packaged as `equivOfLE`).
* For arbitrary `U` and `V`, intersecting at `U ⊓ V` yields the canonical isomorphism
  `equiv R U V`, which is uniquely characterized by preserving `G` and `R[[U ⊓ V]]`
  (`equiv_unique`), and satisfies reflexivity, symmetry, and the cocycle identity `equiv_trans`.
* When `G` is compact, every `R⟨G, U⟩` is canonically isomorphic to `R[[G]]`
  (`equivCompletedOfCompact`).

## References

* J. Kohlhaase, *Smooth duality in natural characteristic*, Adv. Math. 317 (2017), 1–49.
* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Proposition 3.2 (due to Kohlhaase) and its proof
  (arXiv:1710.06003v3, pp. 7–8).
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.1, p. 10.
-/

public section

namespace TauCeti.augmentedGroupAlgebra

universe u v

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [TopologicalSpace G]

section Inclusion

variable [SeparatelyContinuousMul G]

private noncomputable def inclMap {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    completedGroupAlgebra R V.toSubgroup →ₐ[R] completedGroupAlgebra R U.toSubgroup :=
  completedGroupAlgebra.map R (Subgroup.inclusion h) (Subgroup.continuous_inclusion h)

private noncomputable def ofLELinear {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    augmentedGroupAlgebra R V →ₗ[R] augmentedGroupAlgebra R U :=
  liftLinear R V
    (fun g ↦ (LinearMap.mulLeft R (ofGroup R U g)).comp
      ((ofCompleted R U).comp (inclMap R h)).toLinearMap)
    fun g v x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
        AlgHom.coe_comp, Function.comp_apply, map_mul, inclMap, completedGroupAlgebra.map_of]
      rw [← Subgroup.coe_inclusion h v, ofGroup_coe, mul_assoc]

@[simp]
private theorem ofLELinear_tmul {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G)
    (x : completedGroupAlgebra R V.toSubgroup) :
    ofLELinear R h (tmul R V g x) = ofGroup R U g * ofCompleted R U (inclMap R h x) :=
  liftLinear_tmul R V _ _ g x

private theorem ofLELinear_ofCompleted {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (x : completedGroupAlgebra R V.toSubgroup) :
    ofLELinear R h (ofCompleted R V x) = ofCompleted R U (inclMap R h x) := by
  rw [ofCompleted_eq_tmul, ofLELinear_tmul, map_one, one_mul]

private theorem ofLELinear_ofGroup_mul {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G)
    (a : augmentedGroupAlgebra R V) :
    ofLELinear R h (ofGroup R V g * a) = ofGroup R U g * ofLELinear R h a := by
  induction a using induction_on with
  | zero => simp
  | tmul g' y =>
    rw [ofGroup_mul_tmul, ofLELinear_tmul, map_mul (ofGroup R U), mul_assoc, ← ofLELinear_tmul]
  | add a b ha hb => simp [mul_add, map_add, ha, hb]

private theorem ofLELinear_mul_ofCompleted {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (a : augmentedGroupAlgebra R V) (x : completedGroupAlgebra R V.toSubgroup) :
    ofLELinear R h (a * ofCompleted R V x) =
      ofLELinear R h a * ofCompleted R U (inclMap R h x) := by
  induction a using induction_on with
  | zero => simp
  | tmul g y =>
    rw [tmul_mul_ofCompleted, ofLELinear_tmul, map_mul (inclMap R h),
      map_mul (ofCompleted R U), ← mul_assoc, ← ofLELinear_tmul]
  | add a b ha hb => simp [add_mul, map_add, ha, hb]

private noncomputable def conjInterMapEquiv {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G) :
    (V.toOpenSubgroup.conjInter g).toSubgroup ≃ₜ*
      ((V.toOpenSubgroup.conjInter g).toSubgroup.map (Subgroup.inclusion h)) where
  __ := (V.toOpenSubgroup.conjInter g).toSubgroup.equivMapOfInjective
    (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  continuous_toFun := continuous_induced_rng.mpr <|
    ((Subgroup.continuous_inclusion h).comp continuous_subtypeVal).congr fun v ↦
      (Subgroup.coe_equivMapOfInjective_apply _ (Subgroup.inclusion h)
        (Subgroup.inclusion_injective h) v).symm
  continuous_invFun := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    (continuous_subtypeVal.comp continuous_subtypeVal).congr fun w ↦ by
      let e := (V.toOpenSubgroup.conjInter g).toSubgroup.equivMapOfInjective
        (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
      have hw := congrArg
        (fun x : (V.toOpenSubgroup.conjInter g).toSubgroup.map (Subgroup.inclusion h) ↦
          ((x : U.toSubgroup) : G))
        (e.apply_symm_apply w)
      simp only [Function.comp_apply, MulEquiv.invFun_eq_symm]
      rw [← Subgroup.coe_inclusion h ((e.symm w : V.toOpenSubgroup) : V.toSubgroup),
        ← Subgroup.coe_equivMapOfInjective_apply _ (Subgroup.inclusion h)
          (Subgroup.inclusion_injective h)]
      exact hw.symm

private theorem coe_conjInterMapEquiv_symm {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G)
    (w : (V.toOpenSubgroup.conjInter g).toSubgroup.map (Subgroup.inclusion h)) :
    ((conjInterMapEquiv h g).symm w : G) = ((w : U.toSubgroup) : G) := by
  have hw := congrArg
    (fun x : (V.toOpenSubgroup.conjInter g).toSubgroup.map (Subgroup.inclusion h) ↦
      ((x : U.toSubgroup) : G))
    ((conjInterMapEquiv h g).apply_symm_apply w)
  rw [← Subgroup.coe_inclusion h
      (((conjInterMapEquiv h g).symm w : V.toOpenSubgroup) : V.toSubgroup),
    ← Subgroup.coe_equivMapOfInjective_apply _ (Subgroup.inclusion h)
      (Subgroup.inclusion_injective h)]
  exact hw

private theorem ofLELinear_ofCompleted_mul_ofGroup_conj {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (g : G) (r : completedGroupAlgebra R (V.toOpenSubgroup.conjInter g).toSubgroup) :
    ofLELinear R h (ofCompleted R V (completedGroupAlgebra.map R
        (V.toOpenSubgroup.conjInter g).toSubgroup.subtype
        (V.toOpenSubgroup.conjInter g).toSubgroup.continuous_subtype r) *
        ofGroup R V g) =
      ofCompleted R U ((completedGroupAlgebra.map R (Subgroup.inclusion h)
          (Subgroup.continuous_inclusion h))
        (completedGroupAlgebra.map R (V.toOpenSubgroup.conjInter g).toSubgroup.subtype
          (V.toOpenSubgroup.conjInter g).toSubgroup.continuous_subtype r)) * ofGroup R U g := by
  rw [ofCompleted_map_mul_ofGroup g (V.toOpenSubgroup.conjInterHom g)
    (V.toOpenSubgroup.continuous_conjInterHom g)
    (fun v ↦ V.toOpenSubgroup.coe_conjInterHom g v) r,
    ofLELinear_ofGroup_mul, ofLELinear_ofCompleted]
  let Wsub : Subgroup U.toSubgroup :=
    (V.toOpenSubgroup.conjInter g).toSubgroup.map (Subgroup.inclusion h)
  let heVW := conjInterMapEquiv h g
  -- Transport `V.conjInterHom g` along `heVW` to conjugate `Wsub ≤ U` into `U`.
  let conjU : Wsub →* U.toSubgroup :=
    ((Subgroup.inclusion h).comp (V.toOpenSubgroup.conjInterHom g)).comp
      (heVW.symm : Wsub →* _)
  have hconjU_cont : Continuous conjU :=
    ((Subgroup.continuous_inclusion h).comp (V.toOpenSubgroup.continuous_conjInterHom g)).comp
      (map_continuous heVW.symm)
  have hconjU_coe : ∀ w : Wsub, (conjU w : G) = g⁻¹ * ((w : U.toSubgroup) : G) * g := fun w ↦ by
    dsimp only [conjU, heVW]
    simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, OpenSubgroup.coe_conjInterHom,
      MonoidHom.coe_ofClass]
    rw [coe_conjInterMapEquiv_symm h g w]
  let z := completedGroupAlgebra.domCongr R heVW r
  have hsub : completedGroupAlgebra.map R (Subgroup.inclusion h) (Subgroup.continuous_inclusion h)
      (completedGroupAlgebra.map R (V.toOpenSubgroup.conjInter g).toSubgroup.subtype
        (V.toOpenSubgroup.conjInter g).toSubgroup.continuous_subtype r) =
      completedGroupAlgebra.map R Wsub.subtype Wsub.continuous_subtype z := by
    dsimp only [z]
    rw [completedGroupAlgebra.coe_domCongr,
      completedGroupAlgebra.map_map_of_comp_eq R _ _ _ _ (Wsub.subtype.comp (heVW : _ →* _))
        (Wsub.continuous_subtype.comp (map_continuous heVW))
        (fun v ↦ by simp [heVW, conjInterMapEquiv, Subgroup.coe_equivMapOfInjective_apply]),
      completedGroupAlgebra.map_map]
  have hconj : inclMap R h (completedGroupAlgebra.map R (V.toOpenSubgroup.conjInterHom g)
      (V.toOpenSubgroup.continuous_conjInterHom g) r) =
      completedGroupAlgebra.map R conjU hconjU_cont z := by
    dsimp only [z]
    rw [inclMap, completedGroupAlgebra.coe_domCongr,
      completedGroupAlgebra.map_map_of_comp_eq R _ _ _ _
        (conjU.comp (heVW : _ →* _)) (hconjU_cont.comp (map_continuous heVW))
        (fun v ↦ by simp [conjU, heVW]),
      completedGroupAlgebra.map_map]
  rw [hsub, ofCompleted_map_mul_ofGroup g conjU hconjU_cont hconjU_coe, ← hconj]

private theorem ofLELinear_ofCompleted_mul_ofGroup {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (x : completedGroupAlgebra R V.toSubgroup) (g : G) :
    ofLELinear R h (ofCompleted R V x * ofGroup R V g) =
      ofCompleted R U (inclMap R h x) * ofGroup R U g := by
  have := V.compactSpace_toSubgroup
  induction x using completedGroupAlgebra.induction_on_of_mul_map_subtype R
      (V.toOpenSubgroup.conjInter g).isOpen with
  | zero => simp
  | of_mul_map s r =>
    rw [map_mul (ofCompleted R V), ← ofGroup_coe (s : V.toSubgroup), mul_assoc,
      ofLELinear_ofGroup_mul, map_mul (inclMap R h), map_mul (ofCompleted R U),
      inclMap, completedGroupAlgebra.map_of, ← ofGroup_coe (Subgroup.inclusion h s), mul_assoc]
    exact congrArg (ofGroup R U (s : G) * ·) (ofLELinear_ofCompleted_mul_ofGroup_conj R h g r)
  | add a b ha hb => simp [add_mul, map_add, ha, hb]

/-- For compact open subgroups `V ≤ U`, the canonical `R`-algebra homomorphism
`R⟨G, V⟩ →ₐ[R] R⟨G, U⟩` induced by the inclusion `V ↪ U`. -/
noncomputable def ofLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    augmentedGroupAlgebra R V →ₐ[R] augmentedGroupAlgebra R U where
  toFun := ofLELinear R h
  map_zero' := map_zero (ofLELinear R h)
  map_add' := map_add (ofLELinear R h)
  map_one' := by
    rw [one_def, ofLELinear_tmul, map_one, map_one, one_mul, map_one]
  map_mul' f₁ f₂ := by
    induction f₁ using induction_on with
    | zero => simp
    | tmul g₁ x₁ =>
      induction f₂ using induction_on with
      | zero => simp
      | tmul g₂ x₂ =>
        conv_lhs =>
          rw [← ofGroup_mul_ofCompleted, ← ofGroup_mul_ofCompleted, mul_assoc (ofGroup R V g₁),
            ← mul_assoc (ofCompleted R V x₁), ofLELinear_ofGroup_mul, ofLELinear_mul_ofCompleted,
            ofLELinear_ofCompleted_mul_ofGroup]
        simp only [ofLELinear_tmul, mul_assoc]
      | add a b ha hb => simp [mul_add, map_add, ha, hb]
    | add a b ha hb => simp [add_mul, map_add, ha, hb]
  commutes' r := by
    rw [algebraMap_apply, ofLELinear_tmul, map_one, one_mul, inclMap, AlgHom.commutes,
      ofCompleted_eq_tmul, ← algebraMap_apply]

private theorem ofLE_apply {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (f : augmentedGroupAlgebra R V) : ofLE R h f = ofLELinear R h f := rfl

@[simp]
theorem ofLE_ofGroup {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G) :
    ofLE R h (ofGroup R V g) = ofGroup R U g := by
  rw [ofLE_apply, ofGroup_eq_tmul, ofLELinear_tmul, map_one, map_one, mul_one]

@[simp]
theorem ofLE_ofCompleted {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (x : completedGroupAlgebra R V.toSubgroup) :
    ofLE R h (ofCompleted R V x) =
      ofCompleted R U (completedGroupAlgebra.map R (Subgroup.inclusion h)
        (Subgroup.continuous_inclusion h) x) := by
  rw [ofLE_apply, ofCompleted_eq_tmul, ofLELinear_tmul, map_one, one_mul, inclMap]

theorem ofLE_tmul {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G)
    (x : completedGroupAlgebra R V.toSubgroup) :
    ofLE R h (tmul R V g x) = ofGroup R U g *
      ofCompleted R U (completedGroupAlgebra.map R (Subgroup.inclusion h)
        (Subgroup.continuous_inclusion h) x) := by
  simp [← ofGroup_mul_ofCompleted]

private instance finiteIndex_subgroupOf (V U : CompactOpenSubgroup G) :
    (V.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex :=
  (Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact V.isOpen
    U.isCompact).to_finiteIndex_subgroupOf

private noncomputable def invOfLECoset {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (g : G) (q : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) :
    completedGroupAlgebra R U.toSubgroup →ₗ[R] augmentedGroupAlgebra R V :=
  let W := V.toSubgroup.subgroupOf U.toSubgroup
  let hW : IsOpen (W : Set U.toSubgroup) := U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen
  let eWV := Subgroup.subgroupOfContinuousMulEquivOfLe (show V.toSubgroup ≤ U.toSubgroup from h)
  Quotient.liftOn' q
    (fun a ↦
      { toFun x := tmul R V (g * a) (completedGroupAlgebra.domCongr R eWV
          (completedGroupAlgebra.restrict R hW (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x)))
        map_add' x₁ x₂ := by simp [mul_add, map_add, tmul_add]
        map_smul' r x := by simp [tmul_smul] })
    fun a b hrel ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, completedGroupAlgebra.coe_domCongr]
      have h1 := tmul_map_restrict_eq_of_leftRel (R := R) hW
        (eWV : W →* V.toSubgroup) (map_continuous eWV) x 1 hrel
        (g₁ := g * a) (g₂ := g * b) (by
          dsimp only [eWV, W]
          rw [MonoidHom.coe_ofClass, Subgroup.subgroupOfContinuousMulEquivOfLe_apply,
            Subgroup.subgroupOfEquivOfLe_apply_coe]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group)
      simpa only [mul_one] using h1

private theorem invOfLECoset_mk {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (g : G) (a : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup) :
    invOfLECoset R h g (a : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) x =
      tmul R V (g * a) (completedGroupAlgebra.domCongr R
        (Subgroup.subgroupOfContinuousMulEquivOfLe (show V.toSubgroup ≤ U.toSubgroup from h))
        (completedGroupAlgebra.restrict R (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen)
          (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x))) :=
  rfl

private noncomputable def invOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    augmentedGroupAlgebra R U →ₗ[R] augmentedGroupAlgebra R V :=
  let W := V.toSubgroup.subgroupOf U.toSubgroup
  letI := Fintype.ofFinite (U.toSubgroup ⧸ W)
  liftLinear R U
    (fun g ↦ ∑ q : U.toSubgroup ⧸ W, invOfLECoset R h g q)
    fun g u x ↦ by
      simp only [LinearMap.sum_apply]
      let e : Equiv.Perm (U.toSubgroup ⧸ W) := MulAction.toPerm u⁻¹
      refine (Fintype.sum_bijective e e.bijective _ _ fun q ↦ ?_).symm
      induction q using QuotientGroup.induction_on with | H a =>
      rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, smul_eq_mul,
        invOfLECoset_mk, invOfLECoset_mk]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, map_mul, mul_assoc]
      rw [mul_inv_cancel_left]

private theorem invOfLE_tmul {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G)
    (x : completedGroupAlgebra R U.toSubgroup) :
    invOfLE R h (tmul R U g x) =
      ∑ᶠ q : U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup, invOfLECoset R h g q x := by
  classical
  let W := V.toSubgroup.subgroupOf U.toSubgroup
  let _ := Fintype.ofFinite (U.toSubgroup ⧸ W)
  dsimp only [invOfLE]
  rw [liftLinear_tmul, LinearMap.sum_apply]
  convert (finsum_eq_sum_of_fintype _).symm

private theorem invOfLE_ofLE {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (f : augmentedGroupAlgebra R V) : invOfLE R h (ofLE R h f) = f := by
  let W := V.toSubgroup.subgroupOf U.toSubgroup
  have hW : IsOpen (W : Set U.toSubgroup) := U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen
  have := U.compactSpace_toSubgroup
  let eWV := Subgroup.subgroupOfContinuousMulEquivOfLe (show V.toSubgroup ≤ U.toSubgroup from h)
  have hid : (invOfLE R h).comp (ofLE R h).toLinearMap = LinearMap.id :=
    linearMap_ext fun g x ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, ofLE_tmul,
        ofGroup_mul_ofCompleted, invOfLE_tmul]
      have hsub : completedGroupAlgebra.map R (Subgroup.inclusion h)
          (Subgroup.continuous_inclusion h) x =
          completedGroupAlgebra.map R W.subtype W.continuous_subtype
            (completedGroupAlgebra.domCongr R eWV.symm x) := by
        rw [completedGroupAlgebra.coe_domCongr]
        exact (completedGroupAlgebra.map_map_of_comp_eq R (eWV.symm : V.toSubgroup →* W)
          (map_continuous eWV.symm) W.subtype W.continuous_subtype (Subgroup.inclusion h)
          (Subgroup.continuous_inclusion h) (fun _ ↦ rfl) x).symm
      rw [hsub]
      refine (completedGroupAlgebra.finsum_quotient_eq_of_restrict_of_mul_map R hW
        (fun q ↦ invOfLECoset R h g q _)
        (fun a z ↦ tmul R V (g * (a : G)) (completedGroupAlgebra.domCongr R eWV z)) 1
        (completedGroupAlgebra.domCongr R eWV.symm x)
        (fun a ↦ by rw [invOfLECoset_mk, map_one, one_mul]) (fun a ↦ by simp)).trans ?_
      simp [← completedGroupAlgebra.domCongr_symm]
  exact LinearMap.congr_fun hid f

private theorem ofLE_invOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (f : augmentedGroupAlgebra R U) : ofLE R h (invOfLE R h f) = f := by
  let W := V.toSubgroup.subgroupOf U.toSubgroup
  have hW : IsOpen (W : Set U.toSubgroup) := U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen
  have := U.compactSpace_toSubgroup
  let eWV := Subgroup.subgroupOfContinuousMulEquivOfLe (show V.toSubgroup ≤ U.toSubgroup from h)
  have hid : (ofLE R h).toLinearMap.comp (invOfLE R h) = LinearMap.id :=
    linearMap_ext fun g x ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, invOfLE_tmul]
      obtain ⟨S, hS, -⟩ := W.exists_isComplement_left 1
      have := hS.finite_left.fintype
      have heS := Subgroup.isComplement_subgroup_right_iff_bijective.mp hS
      let eS : S ≃ (U.toSubgroup ⧸ W) := Equiv.ofBijective _ heS
      rw [(finsum_eq_of_bijective eS eS.bijective (fun _ ↦ rfl)).symm,
        finsum_eq_sum_of_fintype, map_sum]
      simp only [eS, Equiv.ofBijective_apply, Set.domRestrict_apply]
      conv_rhs => rw [← completedGroupAlgebra.sum_of_mul_map_restrict R hW hS x,
        ← ofGroup_mul_ofCompleted, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [invOfLECoset_mk, ofLE_tmul, map_mul (ofGroup R U), mul_assoc, map_mul (ofCompleted R U),
        ← ofGroup_coe (s : U.toSubgroup), completedGroupAlgebra.coe_domCongr,
        completedGroupAlgebra.map_map_of_comp_eq R (eWV : W →* V.toSubgroup) (map_continuous eWV)
          (Subgroup.inclusion h) (Subgroup.continuous_inclusion h) W.subtype W.continuous_subtype
          (fun _ ↦ rfl)]
  exact LinearMap.congr_fun hid f

/-- For compact open subgroups `V ≤ U`, the canonical homomorphism `ofLE R h` is bijective. -/
theorem ofLE_bijective {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    Function.Bijective (ofLE R h) :=
  ⟨Function.LeftInverse.injective (invOfLE_ofLE R h),
    Function.RightInverse.surjective (ofLE_invOfLE R h)⟩

/-- For compact open subgroups `V ≤ U`, the canonical `R`-algebra isomorphism
`R⟨G, V⟩ ≃ₐ[R] R⟨G, U⟩`. -/
noncomputable def equivOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    augmentedGroupAlgebra R V ≃ₐ[R] augmentedGroupAlgebra R U :=
  AlgEquiv.ofBijective (ofLE R h) (ofLE_bijective R h)

@[simp]
theorem equivOfLE_apply {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (f : augmentedGroupAlgebra R V) : equivOfLE R h f = ofLE R h f :=
  AlgEquiv.ofBijective_apply _ _ f

@[simp]
theorem equivOfLE_toAlgHom {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    (equivOfLE R h : augmentedGroupAlgebra R V →ₐ[R] augmentedGroupAlgebra R U) = ofLE R h :=
  AlgHom.ext fun _ ↦ rfl

theorem ofLE_refl (U : CompactOpenSubgroup G) : ofLE R (le_refl U) = AlgHom.id R _ := by
  refine algHom_ext (MonoidHom.ext fun _ ↦ by simp) (AlgHom.ext fun x ↦ ?_)
  have hid_eq : ∀ u : U.toSubgroup, Subgroup.inclusion (le_refl U) u = MonoidHom.id _ u :=
    fun _ ↦ rfl
  have hid : completedGroupAlgebra.map R (Subgroup.inclusion (le_refl U))
      (Subgroup.continuous_inclusion (le_refl U)) = AlgHom.id R _ := by
    rw [completedGroupAlgebra.map_congr R (hf₂ := continuous_id) hid_eq,
      completedGroupAlgebra.map_id]
  simp [hid]

theorem ofLE_comp {W V U : CompactOpenSubgroup G} (hWV : W ≤ V) (hVU : V ≤ U) :
    (ofLE R hVU).comp (ofLE R hWV) = ofLE R (hWV.trans hVU) := by
  refine algHom_ext (MonoidHom.ext fun _ ↦ by simp) (AlgHom.ext fun x ↦ ?_)
  simp only [AlgHom.comp_apply, ofLE_ofCompleted]
  congr 1
  exact completedGroupAlgebra.map_map_of_comp_eq R (Subgroup.inclusion hWV)
    (Subgroup.continuous_inclusion hWV) (Subgroup.inclusion hVU)
    (Subgroup.continuous_inclusion hVU) (Subgroup.inclusion (hWV.trans hVU))
    (Subgroup.continuous_inclusion (hWV.trans hVU)) (fun _ ↦ rfl) x

end Inclusion

section Comparison

variable [SeparatelyContinuousMul G]

/-- The canonical `R`-algebra comparison isomorphism `R⟨G, U⟩ ≃ₐ[R] R⟨G, V⟩` between the
augmented group algebras attached to any two compact open subgroups `U, V ≤ G`. -/
noncomputable def equiv (U V : CompactOpenSubgroup G) :
    augmentedGroupAlgebra R U ≃ₐ[R] augmentedGroupAlgebra R V :=
  (equivOfLE R (inf_le_left : U ⊓ V ≤ U)).symm.trans (equivOfLE R (inf_le_right : U ⊓ V ≤ V))

@[simp]
theorem equiv_ofGroup (U V : CompactOpenSubgroup G) (g : G) :
    equiv R U V (ofGroup R U g) = ofGroup R V g := by
  have h1 : (equivOfLE R (inf_le_left : U ⊓ V ≤ U)).symm (ofGroup R U g) =
      ofGroup R (U ⊓ V) g := by
    rw [AlgEquiv.symm_apply_eq, equivOfLE_apply]
    exact (ofLE_ofGroup R _ g).symm
  rw [equiv, AlgEquiv.trans_apply, h1, equivOfLE_apply]
  exact ofLE_ofGroup R _ g

theorem equiv_ofCompleted_of_le {U V : CompactOpenSubgroup G} (h : U ≤ V)
    (x : completedGroupAlgebra R U.toSubgroup) :
    equiv R U V (ofCompleted R U x) =
      ofCompleted R V (completedGroupAlgebra.map R (Subgroup.inclusion h)
        (Subgroup.continuous_inclusion h) x) := by
  let xW : completedGroupAlgebra R (U ⊓ V).toSubgroup :=
    completedGroupAlgebra.map R (Subgroup.inclusion (le_inf le_rfl h))
      (Subgroup.continuous_inclusion _) x
  have hxL : equivOfLE R (inf_le_left : U ⊓ V ≤ U) (ofCompleted R (U ⊓ V) xW) =
      ofCompleted R U x := by
    rw [equivOfLE_apply, ofLE_ofCompleted]
    congr 1
    rw [completedGroupAlgebra.map_map_of_comp_eq R _ _ _ _ (MonoidHom.id _) continuous_id
        (fun _ ↦ rfl),
      completedGroupAlgebra.map_id, AlgHom.id_apply]
  rw [equiv, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).mpr hxL.symm, equivOfLE_apply,
    ofLE_ofCompleted]
  congr 1
  exact completedGroupAlgebra.map_map_of_comp_eq R _ _ _ _ (Subgroup.inclusion h)
    (Subgroup.continuous_inclusion h) (fun _ ↦ rfl) x

theorem equiv_ofCompleted_of_inf (U V : CompactOpenSubgroup G)
    (x : completedGroupAlgebra R (U ⊓ V).toSubgroup) :
    equiv R U V (ofCompleted R U (completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (Subgroup.continuous_inclusion _) x)) =
      ofCompleted R V (completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right)
        (Subgroup.continuous_inclusion _) x) := by
  rw [equiv, AlgEquiv.trans_apply, ← ofLE_ofCompleted (R := R) (inf_le_left : U ⊓ V ≤ U),
    ← equivOfLE_apply (R := R) (inf_le_left : U ⊓ V ≤ U), AlgEquiv.symm_apply_apply,
    equivOfLE_apply]
  exact ofLE_ofCompleted R _ x

/-- Uniqueness of the comparison isomorphism: any `R`-algebra homomorphism `R⟨G, U⟩ →ₐ[R] R⟨G, V⟩`
that intertwines `ofGroup` and agrees with `ofCompleted` on the intersection `U ⊓ V` coincides
with `equiv R U V`. -/
theorem equiv_unique {U V : CompactOpenSubgroup G}
    (φ : augmentedGroupAlgebra R U →ₐ[R] augmentedGroupAlgebra R V)
    (hg : ∀ g : G, φ (ofGroup R U g) = ofGroup R V g)
    (hx : ∀ x : completedGroupAlgebra R (U ⊓ V).toSubgroup,
      φ (ofCompleted R U (completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (Subgroup.continuous_inclusion _) x)) =
        ofCompleted R V (completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right)
          (Subgroup.continuous_inclusion _) x)) :
    φ = (equiv R U V).toAlgHom := by
  have hcomp : φ.comp (ofLE R (inf_le_left : U ⊓ V ≤ U)) =
      ofLE R (inf_le_right : U ⊓ V ≤ V) := by
    refine algHom_ext (MonoidHom.ext fun g ↦ by simp [hg]) (AlgHom.ext fun x ↦ by simp [hx])
  refine AlgHom.ext fun f ↦ ?_
  have h1 := AlgHom.congr_fun hcomp ((equivOfLE R (inf_le_left : U ⊓ V ≤ U)).symm f)
  simp only [AlgHom.comp_apply, ← equivOfLE_apply (R := R) (inf_le_left : U ⊓ V ≤ U),
    AlgEquiv.apply_symm_apply, AlgEquiv.coe_toAlgHom] at h1 ⊢
  exact h1

theorem equiv_eq_equivOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    equiv R V U = equivOfLE R h := by
  refine AlgEquiv.ext fun f ↦ ?_
  have h1 := AlgHom.congr_fun (equiv_unique R (equivOfLE R h).toAlgHom (fun _ ↦ by simp)
    (fun x ↦ by
      simp only [equivOfLE_toAlgHom, ofLE_ofCompleted]
      congr 1
      exact completedGroupAlgebra.map_map_of_comp_eq R _ _ _ _
        (Subgroup.inclusion (inf_le_right : V ⊓ U ≤ U))
        (Subgroup.continuous_inclusion _) (fun _ ↦ rfl) x)) f
  exact h1.symm

@[simp]
theorem equiv_refl (U : CompactOpenSubgroup G) : equiv R U U = AlgEquiv.refl := by
  refine AlgEquiv.ext fun f ↦ ?_
  have h1 := AlgEquiv.ext_iff.mp (equiv_eq_equivOfLE R (le_refl U)) f
  have h2 : (equivOfLE R (le_refl U)) f = f := by
    rw [equivOfLE_apply, ofLE_refl, AlgHom.id_apply]
  exact h1.trans h2

@[simp]
theorem equiv_symm (U V : CompactOpenSubgroup G) : (equiv R U V).symm = equiv R V U := by
  let e := ContinuousMulEquiv.subgroupCongr (inf_comm U.toSubgroup V.toSubgroup)
  have hagree : (equiv R V U).toAlgHom.comp (ofLE R (inf_le_right : U ⊓ V ≤ V)) =
      ofLE R (inf_le_left : U ⊓ V ≤ U) := by
    refine algHom_ext (MonoidHom.ext fun g ↦ by simp) (AlgHom.ext fun x ↦ ?_)
    have hL : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_right : U ⊓ V ≤ V))
        (Subgroup.continuous_inclusion _) x =
        completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left : V ⊓ U ≤ V))
          (Subgroup.continuous_inclusion _) (completedGroupAlgebra.domCongr R e x) := by
      rw [completedGroupAlgebra.coe_domCongr]
      exact (completedGroupAlgebra.map_map_of_comp_eq R (e : _ →* _) (map_continuous e)
        (Subgroup.inclusion (inf_le_left : V ⊓ U ≤ V)) (Subgroup.continuous_inclusion _)
        (Subgroup.inclusion (inf_le_right : U ⊓ V ≤ V)) (Subgroup.continuous_inclusion _)
        (fun u ↦ Subtype.ext (by simp [e])) x).symm
    have hR : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left : U ⊓ V ≤ U))
        (Subgroup.continuous_inclusion _) x =
        completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_right : V ⊓ U ≤ U))
          (Subgroup.continuous_inclusion _) (completedGroupAlgebra.domCongr R e x) := by
      rw [completedGroupAlgebra.coe_domCongr]
      exact (completedGroupAlgebra.map_map_of_comp_eq R (e : _ →* _) (map_continuous e)
        (Subgroup.inclusion (inf_le_right : V ⊓ U ≤ U)) (Subgroup.continuous_inclusion _)
        (Subgroup.inclusion (inf_le_left : U ⊓ V ≤ U)) (Subgroup.continuous_inclusion _)
        (fun u ↦ Subtype.ext (by simp [e])) x).symm
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ofLE_ofCompleted]
    rw [hL, equiv_ofCompleted_of_inf, ← hR]
  refine AlgEquiv.ext fun f ↦ (AlgEquiv.symm_apply_eq _).mpr ?_
  obtain ⟨w, rfl⟩ := (equivOfLE R (inf_le_right : U ⊓ V ≤ V)).surjective f
  have hw := AlgHom.congr_fun hagree w
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← equivOfLE_apply] at hw
  rw [hw, equiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

private theorem equiv_trans_triple (U V W : CompactOpenSubgroup G)
    (z : completedGroupAlgebra R (U ⊓ V ⊓ W).toSubgroup) :
    ((equiv R U V).trans (equiv R V W)) (ofCompleted R U
        (completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left.trans inf_le_left))
          (Subgroup.continuous_inclusion _) z)) =
      ofCompleted R W (completedGroupAlgebra.map R
        (Subgroup.inclusion (le_inf (inf_le_left.trans inf_le_right) inf_le_right |>.trans
          inf_le_right))
        (Subgroup.continuous_inclusion _) z) := by
  let K := U ⊓ V ⊓ W
  let zUV : completedGroupAlgebra R (U ⊓ V).toSubgroup :=
    completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left : K ≤ U ⊓ V))
      (Subgroup.continuous_inclusion _) z
  let zVW : completedGroupAlgebra R (V ⊓ W).toSubgroup :=
    completedGroupAlgebra.map R (Subgroup.inclusion (le_inf (inf_le_left.trans inf_le_right)
      inf_le_right : K ≤ V ⊓ W)) (Subgroup.continuous_inclusion _) z
  have hzL : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left.trans inf_le_left))
      (Subgroup.continuous_inclusion _) z =
      completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (Subgroup.continuous_inclusion _) zUV :=
    (completedGroupAlgebra.map_map_of_comp_eq R _ _ _ _
      (Subgroup.inclusion (inf_le_left.trans inf_le_left))
      (Subgroup.continuous_inclusion _) (fun _ ↦ rfl) z).symm
  have hzM : completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right)
      (Subgroup.continuous_inclusion _) zUV =
      completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (Subgroup.continuous_inclusion _) zVW := by
    let hKVW : K.toSubgroup ≤ (V ⊓ W).toSubgroup :=
      le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have hk_cont : Continuous
        ((Subgroup.inclusion (inf_le_left : (V ⊓ W).toSubgroup ≤ V.toSubgroup)).comp
          (Subgroup.inclusion hKVW)) :=
      (Subgroup.continuous_inclusion (inf_le_left : (V ⊓ W).toSubgroup ≤ V.toSubgroup)).comp
        (Subgroup.continuous_inclusion hKVW)
    rw [completedGroupAlgebra.map_map_of_comp_eq R
        (Subgroup.inclusion (inf_le_left : K ≤ U ⊓ V)) (Subgroup.continuous_inclusion _)
        (Subgroup.inclusion (inf_le_right : U ⊓ V ≤ V)) (Subgroup.continuous_inclusion _)
        ((Subgroup.inclusion (inf_le_left : (V ⊓ W).toSubgroup ≤ V.toSubgroup)).comp
          (Subgroup.inclusion hKVW))
        hk_cont (fun _ ↦ rfl) z,
      completedGroupAlgebra.map_map]
  rw [hzL, AlgEquiv.trans_apply, equiv_ofCompleted_of_inf, hzM, equiv_ofCompleted_of_inf]
  congr 1
  exact completedGroupAlgebra.map_map_of_comp_eq R _ _ _ _
    (Subgroup.inclusion (le_inf (inf_le_left.trans inf_le_right) inf_le_right |>.trans
      inf_le_right))
    (Subgroup.continuous_inclusion _) (fun _ ↦ rfl) z

/-- **Cocycle identity**: `(equiv R U V).trans (equiv R V W) = equiv R U W`. -/
@[simp]
theorem equiv_trans (U V W : CompactOpenSubgroup G) :
    (equiv R U V).trans (equiv R V W) = equiv R U W := by
  refine AlgEquiv.ext fun f ↦ AlgHom.congr_fun
    (equiv_unique R (((equiv R U V).trans (equiv R V W)).toAlgHom) (fun g ↦ by simp) fun x ↦ by
      let K := U ⊓ V ⊓ W
      have hKUV : K ≤ U ⊓ V := inf_le_left
      have hKVW : K ≤ V ⊓ W := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      have hKUW : K ≤ U ⊓ W := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      obtain ⟨y, hy⟩ := (ofLE_bijective R (hKUW : K ≤ U ⊓ W)).surjective (ofCompleted R (U ⊓ W) x)
      have hagree : ((equiv R U V).trans (equiv R V W)).toAlgHom.comp
          (ofLE R (hKUV.trans inf_le_left)) = ofLE R (hKVW.trans inf_le_right) := by
        refine algHom_ext (MonoidHom.ext fun g ↦ by simp) (AlgHom.ext fun z ↦ ?_)
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ofLE_ofCompleted]
        exact equiv_trans_triple R U V W z
      have hcon := AlgHom.congr_fun hagree y
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcon
      rw [← ofLE_comp R hKUW inf_le_left, ← ofLE_comp R hKUW inf_le_right,
        AlgHom.comp_apply, AlgHom.comp_apply, hy] at hcon
      simpa [ofLE_ofCompleted] using hcon) f

/-- When `G` is compact, any `R⟨G, U⟩` is canonically `R`-algebra isomorphic to `R[[G]]`. -/
noncomputable def equivCompletedOfCompact [CompactSpace G] (U : CompactOpenSubgroup G) :
    augmentedGroupAlgebra R U ≃ₐ[R] completedGroupAlgebra R G :=
  (equiv R U ⊤).trans (equivCompletedOfEqTop R ⊤ rfl)

@[simp]
theorem equivCompletedOfCompact_ofGroup [CompactSpace G] (U : CompactOpenSubgroup G) (g : G) :
    equivCompletedOfCompact R U (ofGroup R U g) = completedGroupAlgebra.of R G g := by
  simp [equivCompletedOfCompact]

@[simp]
theorem equivCompletedOfCompact_ofCompleted [CompactSpace G] (U : CompactOpenSubgroup G)
    (x : completedGroupAlgebra R U.toSubgroup) :
    equivCompletedOfCompact R U (ofCompleted R U x) =
      completedGroupAlgebra.map R U.toSubgroup.subtype U.toSubgroup.continuous_subtype x := by
  rw [equivCompletedOfCompact, AlgEquiv.trans_apply,
    equiv_ofCompleted_of_le R (le_top : U ≤ ⊤) x, equivCompletedOfEqTop_ofCompleted]
  exact completedGroupAlgebra.map_map_of_comp_eq R (Subgroup.inclusion (le_top : U ≤ ⊤))
    (Subgroup.continuous_inclusion _) (⊤ : CompactOpenSubgroup G).toSubgroup.subtype
    (⊤ : CompactOpenSubgroup G).toSubgroup.continuous_subtype U.toSubgroup.subtype
    U.toSubgroup.continuous_subtype (fun _ ↦ rfl) x

end Comparison

end TauCeti.augmentedGroupAlgebra
