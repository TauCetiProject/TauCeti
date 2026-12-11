/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.AugmentedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.AugmentedGroupAlgebra.CosetBasis
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis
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

* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Lemma 3.3.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.1, p. 10.
-/

public section

namespace TauCeti.augmentedGroupAlgebra

universe u v

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [TopologicalSpace G]

section Inclusion

variable [SeparatelyContinuousMul G]

private def inclHom {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    V.toSubgroup →* U.toSubgroup :=
  Subgroup.inclusion h

omit [SeparatelyContinuousMul G] in
private theorem continuous_inclHom {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    Continuous (inclHom h) :=
  continuous_induced_rng.mpr continuous_subtypeVal

private noncomputable def inclMap {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    completedGroupAlgebra R V.toSubgroup →ₐ[R] completedGroupAlgebra R U.toSubgroup :=
  completedGroupAlgebra.map R (inclHom h) (continuous_inclHom h)

private noncomputable def ofLELinear {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    augmentedGroupAlgebra R V →ₗ[R] augmentedGroupAlgebra R U :=
  liftLinear R V
    (fun g ↦ (LinearMap.mulLeft R (ofGroup R U g)).comp
      ((ofCompleted R U).comp (inclMap R h)).toLinearMap)
    fun g v x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
        AlgHom.coe_comp, Function.comp_apply, map_mul, inclMap, completedGroupAlgebra.map_of]
      have hvg : (v : G) = ((inclHom h v : U.toSubgroup) : G) := rfl
      rw [hvg, ofGroup_coe, mul_assoc]

@[simp]
private theorem ofLELinear_tmul {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G)
    (x : completedGroupAlgebra R V.toSubgroup) :
    ofLELinear R h (tmul R V g x) = ofGroup R U g * ofCompleted R U (inclMap R h x) :=
  liftLinear_tmul R V _ _ g x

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

private def conjSubgroup (V : CompactOpenSubgroup G) (g : G) :
    OpenSubgroup V.toSubgroup where
  carrier := {v : V.toSubgroup | g⁻¹ * (v : G) * g ∈ V}
  mul_mem' {a b} ha hb := by
    have : g⁻¹ * ((a * b : V.toSubgroup) : G) * g =
        (g⁻¹ * (a : G) * g) * (g⁻¹ * (b : G) * g) := by
      simp [Subgroup.coe_mul, mul_assoc]
    rw [Set.mem_ofPred_eq, this]
    exact V.toSubgroup.mul_mem ha hb
  one_mem' := by simp
  inv_mem' {a} ha := by
    have : g⁻¹ * ((a⁻¹ : V.toSubgroup) : G) * g = (g⁻¹ * (a : G) * g)⁻¹ := by simp [mul_assoc]
    rw [Set.mem_ofPred_eq, this]
    exact V.toSubgroup.inv_mem ha
  isOpen' := V.isOpen.preimage
    (((continuous_mul_const g).comp (continuous_const_mul g⁻¹)).comp continuous_subtypeVal)

private def conjSubgroupHomV (V : CompactOpenSubgroup G) (g : G) :
    (conjSubgroup V g).toSubgroup →* V.toSubgroup where
  toFun v := ⟨g⁻¹ * (v : G) * g, v.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

private def conjSubgroupHomU {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G) :
    ((conjSubgroup V g).toSubgroup.map (inclHom h)) →* U.toSubgroup where
  toFun w := inclHom h ⟨g⁻¹ * (w : G) * g, by
    obtain ⟨v, hv, hvw⟩ := w.property
    have : (v : G) = (w : G) := congrArg Subtype.val hvw
    rw [← this]
    exact hv⟩
  map_one' := Subtype.ext (by simp [inclHom])
  map_mul' x₁ x₂ := Subtype.ext (by
    have hmul : (((x₁ * x₂ : _) : U.toSubgroup) : G) =
        ((x₁ : U.toSubgroup) : G) * ((x₂ : U.toSubgroup) : G) := rfl
    change g⁻¹ * (((x₁ * x₂ : _) : U.toSubgroup) : G) * g =
      (g⁻¹ * ((x₁ : U.toSubgroup) : G) * g) * (g⁻¹ * ((x₂ : U.toSubgroup) : G) * g)
    rw [hmul]; group)

private def conjSubgroupMapEquiv {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G) :
    (conjSubgroup V g).toSubgroup ≃*
      ((conjSubgroup V g).toSubgroup.map (inclHom h) : Subgroup U.toSubgroup) where
  toFun v := ⟨inclHom h v, v, v.property, rfl⟩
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
    (g : G) (r : completedGroupAlgebra R (conjSubgroup V g).toSubgroup) :
    ofLELinear R h (ofCompleted R V (completedGroupAlgebra.map R
        (conjSubgroup V g).toSubgroup.subtype (conjSubgroup V g).toSubgroup.continuous_subtype r) *
        ofGroup R V g) =
      ofCompleted R U ((completedGroupAlgebra.map R (inclHom h) (continuous_inclHom h))
        (completedGroupAlgebra.map R (conjSubgroup V g).toSubgroup.subtype
          (conjSubgroup V g).toSubgroup.continuous_subtype r)) * ofGroup R U g := by
  have hconjV_cont : Continuous (conjSubgroupHomV V g) :=
    (((continuous_mul_const g).comp (continuous_const_mul g⁻¹)).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  rw [ofCompleted_map_mul_ofGroup g (conjSubgroupHomV V g) hconjV_cont (fun _ ↦ rfl) r]
  rw [ofLELinear_ofGroup_mul,
    show ofLELinear R h (ofCompleted R V (completedGroupAlgebra.map R (conjSubgroupHomV V g)
      hconjV_cont r)) = ofCompleted R U (inclMap R h (completedGroupAlgebra.map R
        (conjSubgroupHomV V g) hconjV_cont r)) by
      rw [ofCompleted_eq_tmul, ofLELinear_tmul, map_one, one_mul]]
  let Wsub : Subgroup U.toSubgroup := (conjSubgroup V g).toSubgroup.map (inclHom h)
  let heVW := conjSubgroupMapEquiv h g
  have heVW_cont : Continuous heVW.toMonoidHom :=
    ((continuous_inclHom h).comp' continuous_subtypeVal).subtype_mk _
  have hconjU_cont : Continuous (conjSubgroupHomU h g) :=
    continuous_induced_rng.mpr ((continuous_mul_const g).comp' ((continuous_const_mul g⁻¹).comp'
      (continuous_subtypeVal.comp' continuous_subtypeVal)))
  have hmapL : (completedGroupAlgebra.map R (inclHom h) (continuous_inclHom h))
      (completedGroupAlgebra.map R (conjSubgroup V g).toSubgroup.subtype
        (conjSubgroup V g).toSubgroup.continuous_subtype r) =
      completedGroupAlgebra.map R Wsub.subtype Wsub.continuous_subtype
        (completedGroupAlgebra.map R heVW.toMonoidHom heVW_cont r) := by
    change ((completedGroupAlgebra.map R (inclHom h) _).comp _) r =
      ((completedGroupAlgebra.map R Wsub.subtype _).comp _) r
    rw [← completedGroupAlgebra.map_comp, ← completedGroupAlgebra.map_comp]; congr 2
  have hmapR : inclMap R h (completedGroupAlgebra.map R (conjSubgroupHomV V g) hconjV_cont r) =
      completedGroupAlgebra.map R (conjSubgroupHomU h g) hconjU_cont
        (completedGroupAlgebra.map R heVW.toMonoidHom heVW_cont r) := by
    change ((completedGroupAlgebra.map R (inclHom h) _).comp _) r =
      ((completedGroupAlgebra.map R (conjSubgroupHomU h g) _).comp _) r
    rw [← completedGroupAlgebra.map_comp, ← completedGroupAlgebra.map_comp]; congr 2
  rw [hmapL, hmapR, ofCompleted_map_mul_ofGroup g (conjSubgroupHomU h g) hconjU_cont
    (fun _ ↦ rfl)]

private theorem ofLELinear_ofCompleted_mul_ofGroup {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (x : completedGroupAlgebra R V.toSubgroup) (g : G) :
    ofLELinear R h (ofCompleted R V x * ofGroup R V g) =
      ofCompleted R U (inclMap R h x) * ofGroup R U g := by
  have := V.compactSpace_toSubgroup
  obtain ⟨S, hS, -⟩ := (conjSubgroup V g).toSubgroup.exists_isComplement_left 1
  have := hS.finite_left.fintype
  conv_lhs =>
    rw [← completedGroupAlgebra.sum_of_mul_map_restrict R (conjSubgroup V g).isOpen hS x]
  conv_rhs =>
    rw [← completedGroupAlgebra.sum_of_mul_map_restrict R (conjSubgroup V g).isOpen hS x]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul (ofCompleted R V), ← ofGroup_coe (s : V.toSubgroup), mul_assoc,
    ofLELinear_ofGroup_mul, map_mul (inclMap R h), map_mul (ofCompleted R U),
    inclMap, completedGroupAlgebra.map_of, ← ofGroup_coe (inclHom h s), mul_assoc]
  exact congrArg (ofGroup R U (s : G) * ·) (ofLELinear_ofCompleted_mul_ofGroup_conj R h g _)

/-- For compact open subgroups `V ≤ U`, the canonical `R`-algebra homomorphism
`R⟨G, V⟩ →ₐ[R] R⟨G, U⟩` induced by the inclusion `V ↪ U`. -/
noncomputable def ofLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    augmentedGroupAlgebra R V →ₐ[R] augmentedGroupAlgebra R U where
  toFun := ofLELinear R h
  map_zero' := map_zero (ofLELinear R h)
  map_add' := map_add (ofLELinear R h)
  map_one' := by
    have : (1 : augmentedGroupAlgebra R V) = tmul R V 1 1 := rfl
    rw [this, ofLELinear_tmul, map_one, map_one, one_mul, map_one]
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
    rw [algebraMap_apply, ofLELinear_tmul, map_one, one_mul, inclMap, AlgHom.commutes]
    simp [algebraMap_apply]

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
        (continuous_induced_rng.mpr continuous_subtypeVal) x) := by
  rw [ofLE_apply, ofCompleted_eq_tmul, ofLELinear_tmul, map_one, one_mul]
  rfl

theorem ofLE_tmul {V U : CompactOpenSubgroup G} (h : V ≤ U) (g : G)
    (x : completedGroupAlgebra R V.toSubgroup) :
    ofLE R h (tmul R V g x) = ofGroup R U g *
      ofCompleted R U (completedGroupAlgebra.map R (Subgroup.inclusion h)
        (continuous_induced_rng.mpr continuous_subtypeVal) x) := by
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
      have hmem : a⁻¹ * b ∈ W := QuotientGroup.eq.mp (Quotient.sound hrel)
      let v : W.toSubgroup := ⟨a⁻¹ * b, hmem⟩
      have hb : b = a * v := by simp [v]
      have hbv : completedGroupAlgebra.of R U.toSubgroup b⁻¹ * x =
          completedGroupAlgebra.map R W.toSubgroup.subtype W.toSubgroup.continuous_subtype
            (completedGroupAlgebra.of R W.toSubgroup v⁻¹) *
            (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x) := by
        rw [completedGroupAlgebra.map_of, hb, mul_inv_rev, map_mul, mul_assoc]; rfl
      have hdom : completedGroupAlgebra.domCongr R eWV
          (completedGroupAlgebra.of R W.toSubgroup v⁻¹) =
          completedGroupAlgebra.of R V.toSubgroup (eWV v)⁻¹ := by
        rw [completedGroupAlgebra.coe_domCongr, completedGroupAlgebra.map_of, map_inv]; rfl
      have hev : ((eWV v : V.toSubgroup) : G) = ((v : U.toSubgroup) : G) := rfl
      rw [hbv, completedGroupAlgebra.restrict_map_mul,
        map_mul (completedGroupAlgebra.domCongr R eWV), hdom, hb, Subgroup.coe_mul,
        ← mul_assoc g a _, ← hev, tmul_mul_mem, ← mul_assoc, ← map_mul, mul_inv_cancel,
        map_one, one_mul]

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
      simp only [e, MulAction.toPerm_apply]
      rw [invOfLECoset, invOfLECoset]
      change Quotient.liftOn' ((a : U.toSubgroup) : U.toSubgroup ⧸ W.toSubgroup) _ _ =
        Quotient.liftOn' ((u⁻¹ * a : U.toSubgroup) : U.toSubgroup ⧸ W.toSubgroup) _ _
      simp only [Quotient.liftOn'_mk'', Subgroup.coe_mul, Subgroup.coe_inv,
        mul_inv_rev, inv_inv, map_mul, mul_assoc]
      rw [mul_inv_cancel_left]

private theorem invOfLE_ofLE {V U : CompactOpenSubgroup G} (h : V ≤ U)
    (f : augmentedGroupAlgebra R V) : invOfLE R h (ofLE R h f) = f := by
  let W := openSubgroupOfLE V U
  let eWV := topEquivSubgroupOfLE h
  have := U.compactSpace_toSubgroup
  have := W.finiteIndex_toSubgroup
  have hid : (invOfLE R h).comp (ofLE R h).toLinearMap = LinearMap.id :=
    linearMap_ext R V fun g x ↦ by
      change invOfLE R h (ofLE R h (tmul R V g x)) = tmul R V g x
      rw [ofLE_tmul, ofGroup_mul_ofCompleted]
      simp only [invOfLE, liftLinear_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsub : completedGroupAlgebra.map R (Subgroup.inclusion h)
          (continuous_induced_rng.mpr continuous_subtypeVal) x =
          completedGroupAlgebra.map R W.toSubgroup.subtype W.toSubgroup.continuous_subtype
            (completedGroupAlgebra.domCongr R eWV.symm x) := by
        rw [completedGroupAlgebra.coe_domCongr]
        change _ = ((completedGroupAlgebra.map R W.toSubgroup.subtype _).comp _) x
        rw [← completedGroupAlgebra.map_comp]
        congr 2
      rw [finsum_eq_single _ ((1 : U.toSubgroup) : U.toSubgroup ⧸ W.toSubgroup)]
      · simp only [invOfLECoset, Quotient.liftOn'_mk'', OneMemClass.coe_one, mul_one, inv_one,
          map_one, one_mul]
        rw [hsub, completedGroupAlgebra.restrict_map, completedGroupAlgebra.coe_domCongr,
          completedGroupAlgebra.coe_domCongr, ← AlgHom.comp_apply, ← completedGroupAlgebra.map_comp]
        conv_rhs =>
          rw [← AlgHom.id_apply (R := R) x, ← completedGroupAlgebra.map_id R]
        congr 2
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
      change ofLE R h (invOfLE R h (tmul R U g x)) = tmul R U g x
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
      congr 2
      rw [completedGroupAlgebra.coe_domCongr]
      change ofCompleted R U
        (((completedGroupAlgebra.map R (Subgroup.inclusion h) _).comp _) _) = _
      rw [← completedGroupAlgebra.map_comp]
      congr 3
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
theorem equivOfLE_toAlgHom {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    (equivOfLE R h : augmentedGroupAlgebra R V →ₐ[R] augmentedGroupAlgebra R U) = ofLE R h :=
  AlgHom.ext fun _ ↦ rfl

theorem ofLE_refl (U : CompactOpenSubgroup G) : ofLE R (le_refl U) = AlgHom.id R _ := by
  refine algHom_ext (fun _ ↦ by simp) (fun x ↦ ?_)
  have hid : completedGroupAlgebra.map R (Subgroup.inclusion (le_refl U))
      (continuous_induced_rng.mpr continuous_subtypeVal) = AlgHom.id R _ := by
    change completedGroupAlgebra.map R (MonoidHom.id _) continuous_id = _
    exact completedGroupAlgebra.map_id R
  simp [hid]

theorem ofLE_comp {W V U : CompactOpenSubgroup G} (hWV : W ≤ V) (hVU : V ≤ U) :
    (ofLE R hVU).comp (ofLE R hWV) = ofLE R (hWV.trans hVU) := by
  refine algHom_ext (fun _ ↦ by simp) (fun x ↦ ?_)
  simp only [AlgHom.comp_apply, ofLE_ofCompleted]
  congr 1
  change ((completedGroupAlgebra.map R (Subgroup.inclusion hVU) _).comp _) x =
    (completedGroupAlgebra.map R (Subgroup.inclusion (hWV.trans hVU)) _) x
  rw [← completedGroupAlgebra.map_comp]
  congr 2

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
    rw [AlgEquiv.symm_apply_eq]
    exact (ofLE_ofGroup R _ g).symm
  rw [equiv, AlgEquiv.trans_apply, h1]
  exact ofLE_ofGroup R _ g

theorem equiv_ofCompleted_of_le {U V : CompactOpenSubgroup G} (h : U ≤ V)
    (x : completedGroupAlgebra R U.toSubgroup) :
    equiv R U V (ofCompleted R U x) =
      ofCompleted R V (completedGroupAlgebra.map R (Subgroup.inclusion h)
        (continuous_induced_rng.mpr continuous_subtypeVal) x) := by
  let xW : completedGroupAlgebra R (U ⊓ V).toSubgroup :=
    completedGroupAlgebra.map R (Subgroup.inclusion (le_inf le_rfl h))
      (continuous_induced_rng.mpr continuous_subtypeVal) x
  have hxL : equivOfLE R (inf_le_left : U ⊓ V ≤ U) (ofCompleted R (U ⊓ V) xW) =
      ofCompleted R U x := by
    change ofLE R _ _ = _
    rw [ofLE_ofCompleted]
    congr 1
    change ((completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left) _).comp _) x = _
    rw [← completedGroupAlgebra.map_comp]
    have hmap : completedGroupAlgebra.map R
        ((Subgroup.inclusion inf_le_left).comp (Subgroup.inclusion (le_inf le_rfl h)))
        ((continuous_induced_rng.mpr continuous_subtypeVal).comp
          (continuous_induced_rng.mpr continuous_subtypeVal)) = AlgHom.id R _ := by
      rw [← completedGroupAlgebra.map_id (R := R) (Γ := U.toSubgroup)]
      congr 2
    exact AlgHom.congr_fun hmap x
  rw [equiv, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).mpr hxL.symm]
  change ofLE R _ _ = _
  rw [ofLE_ofCompleted]
  congr 1
  change ((completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right) _).comp _) x = _
  rw [← completedGroupAlgebra.map_comp]
  congr 2

theorem equiv_ofCompleted_of_inf (U V : CompactOpenSubgroup G)
    (x : completedGroupAlgebra R (U ⊓ V).toSubgroup) :
    equiv R U V (ofCompleted R U (completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (continuous_induced_rng.mpr continuous_subtypeVal) x)) =
      ofCompleted R V (completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right)
        (continuous_induced_rng.mpr continuous_subtypeVal) x) := by
  rw [equiv, AlgEquiv.trans_apply, ← ofLE_ofCompleted (R := R) (inf_le_left : U ⊓ V ≤ U)]
  change (equivOfLE R (inf_le_right : U ⊓ V ≤ V))
    ((equivOfLE R (inf_le_left : U ⊓ V ≤ U)).symm
      ((equivOfLE R (inf_le_left : U ⊓ V ≤ U)) (ofCompleted R (U ⊓ V) x))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact ofLE_ofCompleted R _ x

/-- Uniqueness of the comparison isomorphism: any `R`-algebra homomorphism `R⟨G, U⟩ →ₐ[R] R⟨G, V⟩`
that intertwines `ofGroup` and agrees with `ofCompleted` on the intersection `U ⊓ V` coincides
with `equiv R U V`. -/
theorem equiv_unique {U V : CompactOpenSubgroup G}
    (φ : augmentedGroupAlgebra R U →ₐ[R] augmentedGroupAlgebra R V)
    (hg : ∀ g : G, φ (ofGroup R U g) = ofGroup R V g)
    (hx : ∀ x : completedGroupAlgebra R (U ⊓ V).toSubgroup,
      φ (ofCompleted R U (completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (continuous_induced_rng.mpr continuous_subtypeVal) x)) =
        ofCompleted R V (completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right)
          (continuous_induced_rng.mpr continuous_subtypeVal) x)) :
    φ = (equiv R U V).toAlgHom := by
  have hcomp : φ.comp (ofLE R (inf_le_left : U ⊓ V ≤ U)) =
      ofLE R (inf_le_right : U ⊓ V ≤ V) := by
    refine algHom_ext (fun g ↦ by simp [hg]) (fun x ↦ by simp [hx])
  refine AlgHom.ext fun f ↦ ?_
  have h1 := AlgHom.congr_fun hcomp ((equivOfLE R (inf_le_left : U ⊓ V ≤ U)).symm f)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1 ⊢
  change φ ((equivOfLE R (inf_le_left : U ⊓ V ≤ U))
    ((equivOfLE R (inf_le_left : U ⊓ V ≤ U)).symm f)) = _ at h1
  rw [AlgEquiv.apply_symm_apply] at h1
  exact h1

theorem equiv_eq_equivOfLE {V U : CompactOpenSubgroup G} (h : V ≤ U) :
    equiv R V U = equivOfLE R h := by
  refine AlgEquiv.ext fun f ↦ ?_
  have h1 := AlgHom.congr_fun (equiv_unique R (equivOfLE R h).toAlgHom (fun _ ↦ by simp)
    (fun x ↦ by
      simp only [equivOfLE_toAlgHom, ofLE_ofCompleted]
      congr 1
      change ((completedGroupAlgebra.map R (Subgroup.inclusion h) _).comp _) x = _
      rw [← completedGroupAlgebra.map_comp]
      congr 2)) f
  exact h1.symm

@[simp]
theorem equiv_refl (U : CompactOpenSubgroup G) : equiv R U U = AlgEquiv.refl := by
  refine AlgEquiv.ext fun f ↦ ?_
  have h1 := AlgEquiv.ext_iff.mp (equiv_eq_equivOfLE R (le_refl U)) f
  have h2 : (equivOfLE R (le_refl U)) f = f := by
    change (ofLE R (le_refl U)) f = f
    rw [ofLE_refl, AlgHom.id_apply]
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
    have hL : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_right : U ⊓ V ≤ V))
        (continuous_induced_rng.mpr continuous_subtypeVal) x =
        completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left : V ⊓ U ≤ V))
          (continuous_induced_rng.mpr continuous_subtypeVal)
          (completedGroupAlgebra.domCongr R e x) := by
      rw [completedGroupAlgebra.coe_domCongr]
      change _ = ((completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left) _).comp _) x
      rw [← completedGroupAlgebra.map_comp]; congr 2
    have hR : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left : U ⊓ V ≤ U))
        (continuous_induced_rng.mpr continuous_subtypeVal) x =
        completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_right : V ⊓ U ≤ U))
          (continuous_induced_rng.mpr continuous_subtypeVal)
          (completedGroupAlgebra.domCongr R e x) := by
      rw [completedGroupAlgebra.coe_domCongr]
      change _ = ((completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right) _).comp _) x
      rw [← completedGroupAlgebra.map_comp]; congr 2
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
          (continuous_induced_rng.mpr continuous_subtypeVal) z)) =
      ofCompleted R W (completedGroupAlgebra.map R
        (Subgroup.inclusion (le_inf (inf_le_left.trans inf_le_right) inf_le_right |>.trans
          inf_le_right))
        (continuous_induced_rng.mpr continuous_subtypeVal) z) := by
  let K := U ⊓ V ⊓ W
  let zUV : completedGroupAlgebra R (U ⊓ V).toSubgroup :=
    completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left : K ≤ U ⊓ V))
      (continuous_induced_rng.mpr continuous_subtypeVal) z
  let zVW : completedGroupAlgebra R (V ⊓ W).toSubgroup :=
    completedGroupAlgebra.map R (Subgroup.inclusion (le_inf (inf_le_left.trans inf_le_right)
      inf_le_right : K ≤ V ⊓ W)) (continuous_induced_rng.mpr continuous_subtypeVal) z
  have hzL : completedGroupAlgebra.map R (Subgroup.inclusion (inf_le_left.trans inf_le_left))
      (continuous_induced_rng.mpr continuous_subtypeVal) z =
      completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (continuous_induced_rng.mpr continuous_subtypeVal) zUV := by
    change _ = ((completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left) _).comp _) z
    rw [← completedGroupAlgebra.map_comp]; congr 2
  have hzM : completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right)
      (continuous_induced_rng.mpr continuous_subtypeVal) zUV =
      completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left)
        (continuous_induced_rng.mpr continuous_subtypeVal) zVW := by
    change ((completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right) _).comp _) z =
      ((completedGroupAlgebra.map R (Subgroup.inclusion inf_le_left) _).comp _) z
    rw [← completedGroupAlgebra.map_comp, ← completedGroupAlgebra.map_comp]; congr 2
  rw [hzL, AlgEquiv.trans_apply, equiv_ofCompleted_of_inf, hzM, equiv_ofCompleted_of_inf]
  change (ofCompleted R W)
    (((completedGroupAlgebra.map R (Subgroup.inclusion inf_le_right) _).comp _) z) = _
  rw [← completedGroupAlgebra.map_comp]; congr 2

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
  rw [equivCompletedOfCompact, AlgEquiv.trans_apply,
    equiv_ofCompleted_of_le R (le_top : U ≤ ⊤) x, equivCompletedOfEqTop_ofCompleted]
  change ((completedGroupAlgebra.map R (⊤ : CompactOpenSubgroup G).toSubgroup.subtype _).comp
    (completedGroupAlgebra.map R (Subgroup.inclusion (le_top : U ≤ ⊤)) _)) x = _
  rw [← completedGroupAlgebra.map_comp]
  congr 2

end Comparison

end TauCeti.augmentedGroupAlgebra
