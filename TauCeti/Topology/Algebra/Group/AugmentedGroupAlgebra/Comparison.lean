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
      have hvg : (v : G) = ((Subgroup.inclusion h v : U.toSubgroup) : G) := rfl
      rw [hvg, ofGroup_coe, mul_assoc]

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
  | hzero => simp
  | htmul g' y =>
    rw [ofGroup_mul_tmul, ofLELinear_tmul, map_mul (ofGroup R U), mul_assoc, ← ofLELinear_tmul]
  | hadd a b ha hb => simp [mul_add, map_add, ha, hb]

private theorem ofLELinear_mul_ofCompleted {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (a : augmentedGroupAlgebra R V) (x : completedGroupAlgebra R V.toSubgroup) :
    ofLELinear R h (a * ofCompleted R V x) =
      ofLELinear R h a * ofCompleted R U (inclMap R h x) := by
  induction a using induction_on with
  | hzero => simp
  | htmul g y =>
    rw [tmul_mul_ofCompleted, ofLELinear_tmul, map_mul (inclMap R h),
      map_mul (ofCompleted R U), ← mul_assoc, ← ofLELinear_tmul]
  | hadd a b ha hb => simp [add_mul, map_add, ha, hb]

private def conjSubgroupHomU {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G) :
    ((V.toOpenSubgroup.conjInter g).toSubgroup.map (Subgroup.inclusion h)) →* U.toSubgroup where
  toFun w := Subgroup.inclusion h ⟨g⁻¹ * (w : G) * g, by
    obtain ⟨v, hv, hvw⟩ := w.property
    have : (v : G) = (w : G) := congrArg Subtype.val hvw
    rw [← this]
    exact OpenSubgroup.mem_conjInter.mp hv⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x₁ x₂ := Subtype.ext (by
    simp only [Subgroup.coe_inclusion, Subgroup.coe_mul]
    group)

private def conjSubgroupMapEquiv {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G) :
    (V.toOpenSubgroup.conjInter g).toSubgroup ≃*
      ((V.toOpenSubgroup.conjInter g).toSubgroup.map (Subgroup.inclusion h) :
        Subgroup U.toSubgroup) where
  toFun v := ⟨Subgroup.inclusion h v, v, v.property, rfl⟩
  invFun w :=
    have hv : ((w : U.toSubgroup) : G) ∈ V := by
      obtain ⟨v, _, hvw⟩ := w.property
      exact (congrArg (fun x : U.toSubgroup ↦ (x : G)) hvw) ▸ v.property
    ⟨⟨(w : U.toSubgroup).val, hv⟩, by
      obtain ⟨v, hvg, hvw⟩ := w.property
      have hsub : v = ⟨(w : U.toSubgroup).val, hv⟩ :=
        Subtype.ext (congrArg (fun x : U.toSubgroup ↦ (x : G)) hvw)
      exact hsub ▸ hvg⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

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
  let heVW := conjSubgroupMapEquiv h g
  have heVW_cont : Continuous heVW.toMonoidHom :=
    ((Subgroup.continuous_inclusion h).comp' continuous_subtypeVal).subtype_mk _
  have hconjU_cont : Continuous (conjSubgroupHomU h g) :=
    continuous_induced_rng.mpr ((continuous_mul_const g).comp' ((continuous_const_mul g⁻¹).comp'
      (continuous_subtypeVal.comp' continuous_subtypeVal)))
  have hL : ∀ v : (V.toOpenSubgroup.conjInter g).toSubgroup,
      ((Subgroup.inclusion h).comp (V.toOpenSubgroup.conjInter g).toSubgroup.subtype) v =
      (Wsub.subtype.comp heVW.toMonoidHom) v := fun v ↦
    Subtype.ext (by simp [heVW, conjSubgroupMapEquiv]; rfl)
  have hR : ∀ v : (V.toOpenSubgroup.conjInter g).toSubgroup,
      ((Subgroup.inclusion h).comp (V.toOpenSubgroup.conjInterHom g)) v =
      ((conjSubgroupHomU h g).comp heVW.toMonoidHom) v := fun v ↦
    Subtype.ext (by simp [heVW, conjSubgroupMapEquiv, conjSubgroupHomU]; rfl)
  have hmapL :
      (completedGroupAlgebra.map R (Subgroup.inclusion h) (Subgroup.continuous_inclusion h))
        (completedGroupAlgebra.map R (V.toOpenSubgroup.conjInter g).toSubgroup.subtype
          (V.toOpenSubgroup.conjInter g).toSubgroup.continuous_subtype r) =
      completedGroupAlgebra.map R Wsub.subtype Wsub.continuous_subtype
        (completedGroupAlgebra.map R heVW.toMonoidHom heVW_cont r) := by
    rw [completedGroupAlgebra.map_map, completedGroupAlgebra.map_map]
    exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hL) r
  have hmapR : inclMap R h (completedGroupAlgebra.map R (V.toOpenSubgroup.conjInterHom g)
        (V.toOpenSubgroup.continuous_conjInterHom g) r) =
      completedGroupAlgebra.map R (conjSubgroupHomU h g) hconjU_cont
        (completedGroupAlgebra.map R heVW.toMonoidHom heVW_cont r) := by
    rw [inclMap, completedGroupAlgebra.map_map, completedGroupAlgebra.map_map]
    exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hR) r
  rw [hmapL, hmapR, ofCompleted_map_mul_ofGroup g (conjSubgroupHomU h g) hconjU_cont
    (fun _ ↦ rfl)]

private theorem ofLELinear_ofCompleted_mul_ofGroup {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (x : completedGroupAlgebra R V.toSubgroup) (g : G) :
    ofLELinear R h (ofCompleted R V x * ofGroup R V g) =
      ofCompleted R U (inclMap R h x) * ofGroup R U g := by
  have := V.compactSpace_toSubgroup
  obtain ⟨S, hS, -⟩ := (V.toOpenSubgroup.conjInter g).toSubgroup.exists_isComplement_left 1
  have := hS.finite_left.fintype
  conv_lhs =>
    rw [← completedGroupAlgebra.sum_of_mul_map_restrict R
      (V.toOpenSubgroup.conjInter g).isOpen hS x]
  conv_rhs =>
    rw [← completedGroupAlgebra.sum_of_mul_map_restrict R
      (V.toOpenSubgroup.conjInter g).isOpen hS x]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul (ofCompleted R V), ← ofGroup_coe (s : V.toSubgroup), mul_assoc,
    ofLELinear_ofGroup_mul, map_mul (inclMap R h), map_mul (ofCompleted R U),
    inclMap, completedGroupAlgebra.map_of, ← ofGroup_coe (Subgroup.inclusion h s), mul_assoc]
  exact congrArg (ofGroup R U (s : G) * ·) (ofLELinear_ofCompleted_mul_ofGroup_conj R h g _)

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
    | hzero => simp
    | htmul g₁ x₁ =>
      induction f₂ using induction_on with
      | hzero => simp
      | htmul g₂ x₂ =>
        conv_lhs =>
          rw [← ofGroup_mul_ofCompleted, ← ofGroup_mul_ofCompleted, mul_assoc (ofGroup R V g₁),
            ← mul_assoc (ofCompleted R V x₁), ofLELinear_ofGroup_mul, ofLELinear_mul_ofCompleted,
            ofLELinear_ofCompleted_mul_ofGroup]
        simp only [ofLELinear_tmul, mul_assoc]
      | hadd a b ha hb => simp [mul_add, map_add, ha, hb]
    | hadd a b ha hb => simp [add_mul, map_add, ha, hb]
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

private def openSubgroupOfLE (V U : CompactOpenSubgroup G) :
    OpenSubgroup U.toSubgroup :=
  V.toOpenSubgroup.comap U.toSubgroup.subtype U.toSubgroup.continuous_subtype

private def topEquivSubgroupOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    (openSubgroupOfLE V U).toSubgroup ≃ₜ* V.toSubgroup where
  toFun w := ⟨(w : U.toSubgroup).val, w.property⟩
  invFun v := ⟨Subgroup.inclusion h v, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

omit [SeparatelyContinuousMul G] in
private theorem coe_topEquivSubgroupOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (w : (openSubgroupOfLE V U).toSubgroup) :
    (((topEquivSubgroupOfLE h : (openSubgroupOfLE V U).toSubgroup →* V.toSubgroup) w :
      V.toSubgroup) : G) = ((w : U.toSubgroup) : G) :=
  rfl

private noncomputable def invOfLECoset {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (g : G) (q : U.toSubgroup ⧸ (openSubgroupOfLE V U).toSubgroup)
    (x : completedGroupAlgebra R U.toSubgroup) : augmentedGroupAlgebra R V :=
  let W := openSubgroupOfLE V U
  let eWV := topEquivSubgroupOfLE h
  Quotient.liftOn' q
    (fun a ↦ tmul R V (g * a) (completedGroupAlgebra.domCongr R eWV
      (completedGroupAlgebra.restrict R W.isOpen
        (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x))))
    fun a b hrel ↦ by
      simp only [completedGroupAlgebra.coe_domCongr]
      have h1 := tmul_map_restrict_eq_of_leftRel (R := R) W (eWV : W.toSubgroup →* V.toSubgroup)
        (map_continuous eWV) x 1 hrel (g₁ := g * a) (g₂ := g * b) (by
          dsimp only [eWV, W]
          rw [coe_topEquivSubgroupOfLE h]
          simp [Subgroup.coe_mul, mul_assoc])
      simpa only [mul_one] using h1

private noncomputable def invOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    augmentedGroupAlgebra R U →ₗ[R] augmentedGroupAlgebra R V :=
  let W := openSubgroupOfLE V U
  liftLinear R U
    (fun g ↦
      { toFun x := by
          have := U.compactSpace_toSubgroup
          have := W.finiteIndex_toSubgroup
          exact ∑ᶠ q : U.toSubgroup ⧸ W.toSubgroup, invOfLECoset R h g q x
        map_add' x y := by
          have := U.compactSpace_toSubgroup
          have := W.finiteIndex_toSubgroup
          have : Finite (U.toSubgroup ⧸ W.toSubgroup) := inferInstance
          rw [← finsum_add_distrib (Set.finite_univ.subset (Set.subset_univ _))
            (Set.finite_univ.subset (Set.subset_univ _))]
          refine finsum_congr fun q ↦ ?_
          induction q using QuotientGroup.induction_on with | H a =>
          simp [invOfLECoset, mul_add, map_add, tmul_add]
        map_smul' r x := by
          have := U.compactSpace_toSubgroup
          have := W.finiteIndex_toSubgroup
          have : Finite (U.toSubgroup ⧸ W.toSubgroup) := inferInstance
          rw [RingHom.id_apply, smul_finsum' r (Set.finite_univ.subset (Set.subset_univ _))]
          refine finsum_congr fun q ↦ ?_
          induction q using QuotientGroup.induction_on with | H a =>
          simp [invOfLECoset, tmul_smul] })
    fun g u x ↦ by
      have := U.compactSpace_toSubgroup
      have := W.finiteIndex_toSubgroup
      have : Finite (U.toSubgroup ⧸ W.toSubgroup) := inferInstance
      let e : Equiv.Perm (U.toSubgroup ⧸ W.toSubgroup) := MulAction.toPerm u⁻¹
      refine (finsum_eq_of_bijective e e.bijective fun q ↦ ?_).symm
      induction q using QuotientGroup.induction_on with | H a =>
      rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, smul_eq_mul, invOfLECoset,
        invOfLECoset, Quotient.liftOn'_mk'', Quotient.liftOn'_mk'']
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, map_mul, mul_assoc]
      rw [mul_inv_cancel_left]

private theorem invOfLE_ofLE {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (f : augmentedGroupAlgebra R V) : invOfLE R h (ofLE R h f) = f := by
  let W := openSubgroupOfLE V U
  let eWV := topEquivSubgroupOfLE h
  have := U.compactSpace_toSubgroup
  have := W.finiteIndex_toSubgroup
  have hid : (invOfLE R h).comp (ofLE R h).toLinearMap = LinearMap.id :=
    linearMap_ext R V fun g x ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, ofLE_tmul,
        ofGroup_mul_ofCompleted]
      simp only [invOfLE, liftLinear_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsub_eq : ∀ v : V.toSubgroup, Subgroup.inclusion h v =
          (W.toSubgroup.subtype.comp (eWV.symm : V.toSubgroup →* W.toSubgroup)) v := fun _ ↦ rfl
      have hsub : completedGroupAlgebra.map R (Subgroup.inclusion h)
          (Subgroup.continuous_inclusion h) x =
          completedGroupAlgebra.map R W.toSubgroup.subtype W.toSubgroup.continuous_subtype
            (completedGroupAlgebra.domCongr R eWV.symm x) := by
        rw [completedGroupAlgebra.coe_domCongr, completedGroupAlgebra.map_map]
        exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hsub_eq) x
      rw [finsum_eq_single _ ((1 : U.toSubgroup) : U.toSubgroup ⧸ W.toSubgroup)]
      · simp only [invOfLECoset, Quotient.liftOn'_mk'', OneMemClass.coe_one, mul_one, inv_one,
          map_one, one_mul]
        have hid_eq : ∀ v : V.toSubgroup,
            ((eWV : W.toSubgroup →* V.toSubgroup).comp (eWV.symm : V.toSubgroup →* W.toSubgroup))
              v = MonoidHom.id V.toSubgroup v := fun _ ↦ rfl
        rw [hsub, completedGroupAlgebra.restrict_map, completedGroupAlgebra.coe_domCongr,
          completedGroupAlgebra.coe_domCongr, completedGroupAlgebra.map_map,
          completedGroupAlgebra.map_congr R (hf₂ := continuous_id) hid_eq,
          completedGroupAlgebra.map_id, AlgHom.id_apply]
      · intro q hq
        induction q using QuotientGroup.induction_on with | H a =>
        have ha : a⁻¹ ∉ W := fun hm ↦
          hq (QuotientGroup.eq.mpr (by simpa using W.toSubgroup.inv_mem hm))
        rw [invOfLECoset, Quotient.liftOn'_mk'', hsub, completedGroupAlgebra.restrict_mul_map,
          completedGroupAlgebra.restrict_of_notMem R W.isOpen ha, zero_mul, map_zero, tmul_zero]
  exact LinearMap.congr_fun hid f

private theorem ofLE_invOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (f : augmentedGroupAlgebra R U) : ofLE R h (invOfLE R h f) = f := by
  let W := openSubgroupOfLE V U
  have := U.compactSpace_toSubgroup
  have := W.finiteIndex_toSubgroup
  have hid : (ofLE R h).toLinearMap.comp (invOfLE R h) = LinearMap.id :=
    linearMap_ext R U fun g x ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply]
      obtain ⟨S, hS, -⟩ := W.toSubgroup.exists_isComplement_left 1
      have := hS.finite_left.fintype
      have heS := Subgroup.isComplement_subgroup_right_iff_bijective.mp hS
      let eS : S ≃ (U.toSubgroup ⧸ W.toSubgroup) := Equiv.ofBijective _ heS
      simp only [invOfLE, liftLinear_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [(finsum_eq_of_bijective eS eS.bijective (fun _ ↦ rfl)).symm,
        finsum_eq_sum_of_fintype, map_sum]
      simp only [eS, Equiv.ofBijective_apply, Set.domRestrict_apply, invOfLECoset,
        Quotient.liftOn'_mk'', ofLE_tmul]
      conv_rhs => rw [← completedGroupAlgebra.sum_of_mul_map_restrict R W.isOpen hS x,
        ← ofGroup_mul_ofCompleted, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_mul (ofGroup R U), mul_assoc, map_mul (ofCompleted R U),
        ← ofGroup_coe (s : U.toSubgroup)]
      have hcomp : ∀ w : W.toSubgroup,
          ((Subgroup.inclusion h).comp (topEquivSubgroupOfLE h : W.toSubgroup →* V.toSubgroup)) w
            = W.toSubgroup.subtype w := fun _ ↦ rfl
      rw [completedGroupAlgebra.coe_domCongr, completedGroupAlgebra.map_map,
        AlgHom.congr_fun (completedGroupAlgebra.map_congr R hcomp) _]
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
  refine algHom_ext (fun _ ↦ by simp) (fun x ↦ ?_)
  have hid_eq : ∀ u : U.toSubgroup, Subgroup.inclusion (le_refl U) u = MonoidHom.id _ u :=
    fun _ ↦ rfl
  have hid : completedGroupAlgebra.map R (Subgroup.inclusion (le_refl U))
      (Subgroup.continuous_inclusion (le_refl U)) = AlgHom.id R _ := by
    rw [completedGroupAlgebra.map_congr R (hf₂ := continuous_id) hid_eq,
      completedGroupAlgebra.map_id]
  simp [hid]

theorem ofLE_comp {W V U : CompactOpenSubgroup G} (hWV : W ≤ V) (hVU : V ≤ U) :
    (ofLE R hVU).comp (ofLE R hWV) = ofLE R (hWV.trans hVU) := by
  refine algHom_ext (fun _ ↦ by simp) (fun x ↦ ?_)
  simp only [AlgHom.comp_apply, ofLE_ofCompleted]
  congr 1
  have hcomp : ∀ w : W.toSubgroup,
      ((Subgroup.inclusion hVU).comp (Subgroup.inclusion hWV)) w =
      Subgroup.inclusion (hWV.trans hVU) w := fun _ ↦ rfl
  rw [completedGroupAlgebra.map_map]
  exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hcomp) x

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
  have hL_eq : ∀ u : U.toSubgroup,
      ((Subgroup.inclusion (inf_le_left : U ⊓ V ≤ U)).comp
        (Subgroup.inclusion (le_inf le_rfl h))) u = MonoidHom.id _ u := fun _ ↦ rfl
  have hxL : equivOfLE R (inf_le_left : U ⊓ V ≤ U) (ofCompleted R (U ⊓ V) xW) =
      ofCompleted R U x := by
    rw [equivOfLE_apply, ofLE_ofCompleted]
    congr 1
    rw [completedGroupAlgebra.map_map,
      completedGroupAlgebra.map_congr R (hf₂ := continuous_id) hL_eq,
      completedGroupAlgebra.map_id, AlgHom.id_apply]
  have hR_eq : ∀ u : U.toSubgroup,
      ((Subgroup.inclusion (inf_le_right : U ⊓ V ≤ V)).comp
        (Subgroup.inclusion (le_inf le_rfl h))) u = Subgroup.inclusion h u := fun _ ↦ rfl
  rw [equiv, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).mpr hxL.symm, equivOfLE_apply,
    ofLE_ofCompleted]
  congr 1
  rw [completedGroupAlgebra.map_map]
  exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hR_eq) x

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
    refine algHom_ext (fun g ↦ by simp [hg]) (fun x ↦ by simp [hx])
  refine AlgHom.ext fun f ↦ ?_
  have h1 := AlgHom.congr_fun hcomp ((equivOfLE R (inf_le_left : U ⊓ V ≤ U)).symm f)
  simp only [AlgHom.comp_apply, ← equivOfLE_apply (R := R) (inf_le_left : U ⊓ V ≤ U),
    AlgEquiv.apply_symm_apply, AlgEquiv.coe_toAlgHom] at h1 ⊢
  exact h1

theorem equiv_eq_equivOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    equiv R V U = equivOfLE R h := by
  refine AlgEquiv.ext fun f ↦ ?_
  have hcomp : ∀ x : (V ⊓ U).toSubgroup,
      ((Subgroup.inclusion h).comp (Subgroup.inclusion (inf_le_left : V ⊓ U ≤ V))) x =
      Subgroup.inclusion (inf_le_right : V ⊓ U ≤ U) x := fun _ ↦ rfl
  have h1 := AlgHom.congr_fun (equiv_unique R (equivOfLE R h).toAlgHom (fun _ ↦ by simp)
    (fun x ↦ by
      simp only [equivOfLE_toAlgHom, ofLE_ofCompleted]
      congr 1
      rw [completedGroupAlgebra.map_map]
      exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hcomp) x)) f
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
  let e : (U ⊓ V).toSubgroup ≃ₜ* (V ⊓ U).toSubgroup :=
    { toFun u := ⟨u.val, u.property.2, u.property.1⟩
      invFun u := ⟨u.val, u.property.2, u.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  have hagree : (equiv R V U).toAlgHom.comp (ofLE R (inf_le_right : U ⊓ V ≤ V)) =
      ofLE R (inf_le_left : U ⊓ V ≤ U) := by
    refine algHom_ext (fun g ↦ by simp) (fun x ↦ ?_)
    have hLeq : ∀ u : (U ⊓ V).toSubgroup, Subgroup.inclusion (inf_le_right : U ⊓ V ≤ V) u =
        ((Subgroup.inclusion (inf_le_left : V ⊓ U ≤ V)).comp (e : _ →* _)) u := fun _ ↦ rfl
    have hReq : ∀ u : (U ⊓ V).toSubgroup, Subgroup.inclusion (inf_le_left : U ⊓ V ≤ U) u =
        ((Subgroup.inclusion (inf_le_right : V ⊓ U ≤ U)).comp (e : _ →* _)) u := fun _ ↦ rfl
    have hL : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_right : U ⊓ V ≤ V))
        (Subgroup.continuous_inclusion _) x =
        completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left : V ⊓ U ≤ V))
          (Subgroup.continuous_inclusion _) (completedGroupAlgebra.domCongr R e x) := by
      rw [completedGroupAlgebra.coe_domCongr, completedGroupAlgebra.map_map]
      exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hLeq) x
    have hR : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left : U ⊓ V ≤ U))
        (Subgroup.continuous_inclusion _) x =
        completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_right : V ⊓ U ≤ U))
          (Subgroup.continuous_inclusion _) (completedGroupAlgebra.domCongr R e x) := by
      rw [completedGroupAlgebra.coe_domCongr, completedGroupAlgebra.map_map]
      exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hReq) x
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ofLE_ofCompleted]
    rw [hL, equiv_ofCompleted_of_inf, ← hR]
  refine AlgEquiv.ext fun f ↦ (AlgEquiv.symm_apply_eq _).mpr ?_
  obtain ⟨w, rfl⟩ := (equivOfLE R (inf_le_right : U ⊓ V ≤ V)).surjective f
  have hw := AlgHom.congr_fun hagree w
  have hw' : (equiv R V U) ((equivOfLE R (inf_le_right : U ⊓ V ≤ V)) w) =
      equivOfLE R (inf_le_left : U ⊓ V ≤ U) w := hw
  rw [hw', equiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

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
  have hLeq : ∀ k : K.toSubgroup, Subgroup.inclusion (inf_le_left.trans inf_le_left) k =
      ((Subgroup.inclusion inf_le_left).comp (Subgroup.inclusion (inf_le_left : K ≤ U ⊓ V))) k :=
    fun _ ↦ rfl
  have hzL : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left.trans inf_le_left))
      (Subgroup.continuous_inclusion _) z =
      completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (Subgroup.continuous_inclusion _) zUV := by
    rw [completedGroupAlgebra.map_map]
    exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hLeq) z
  have hMeq : ∀ k : K.toSubgroup,
      ((Subgroup.inclusion inf_le_right).comp (Subgroup.inclusion (inf_le_left : K ≤ U ⊓ V))) k =
      ((Subgroup.inclusion inf_le_left).comp (Subgroup.inclusion (le_inf
        (inf_le_left.trans inf_le_right) inf_le_right : K ≤ V ⊓ W))) k := fun _ ↦ rfl
  have hzM : completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right)
      (Subgroup.continuous_inclusion _) zUV =
      completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (Subgroup.continuous_inclusion _) zVW := by
    rw [completedGroupAlgebra.map_map, completedGroupAlgebra.map_map]
    exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hMeq) z
  have hReq : ∀ k : K.toSubgroup,
      ((Subgroup.inclusion inf_le_right).comp (Subgroup.inclusion (le_inf
        (inf_le_left.trans inf_le_right) inf_le_right : K ≤ V ⊓ W))) k =
      Subgroup.inclusion (le_inf (inf_le_left.trans inf_le_right) inf_le_right |>.trans
        inf_le_right) k := fun _ ↦ rfl
  rw [hzL, AlgEquiv.trans_apply, equiv_ofCompleted_of_inf, hzM, equiv_ofCompleted_of_inf]
  congr 1
  rw [completedGroupAlgebra.map_map]
  exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hReq) z

/-- **Cocycle identity**: `(equiv R U V).trans (equiv R V W) = equiv R U W`. -/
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
        refine algHom_ext (fun g ↦ by simp) (fun z ↦ ?_)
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
  have hcomp : ∀ u : U.toSubgroup,
      ((⊤ : CompactOpenSubgroup G).toSubgroup.subtype.comp (Subgroup.inclusion (le_top : U ≤ ⊤))) u
        = U.toSubgroup.subtype u := fun _ ↦ rfl
  rw [equivCompletedOfCompact, AlgEquiv.trans_apply,
    equiv_ofCompleted_of_le R (le_top : U ≤ ⊤) x, equivCompletedOfEqTop_ofCompleted,
    completedGroupAlgebra.map_map]
  exact AlgHom.congr_fun (completedGroupAlgebra.map_congr R hcomp) x

end Comparison

end TauCeti.augmentedGroupAlgebra
