/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.AugmentedGroupAlgebra.Defs
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
public import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.CosetBasis
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Restrict

/-!
# Associative algebra structure on the augmented group algebra

Let `G` be a topological group with separately continuous multiplication, `U ≤ G` a compact open
subgroup, and `R` a commutative ring. This file equips `TauCeti.augmentedGroupAlgebra R U`
(defined as an `R`-module in `TauCeti.Topology.Algebra.Group.AugmentedGroupAlgebra.Defs`) with its
associative unital `R`-algebra structure and canonical homomorphisms from `G`, `R[G]`, and
`R[[U]]`.

For `g : G`, the subgroup `U_g = U ∩ g U g⁻¹` is open of finite index in `U`, and conjugation
`u ↦ g⁻¹ u g` maps `U_g` continuously into `U`, inducing an algebra map `R[[U_g]] →ₐ[R] R[[U]]`.
Decomposing `x ∈ R[[U]]` along left coset representatives `a` of `U / U_g` defines the left
action of `x` on `g ⊗ y` and hence the associative multiplication on `R⟨G, U⟩`.

## Main definitions

* `TauCeti.augmentedGroupAlgebra.ofGroup`: the group homomorphism `G →* R⟨G, U⟩ˣ` (as a monoid
  homomorphism into `R⟨G, U⟩`) sending `g` to `g ⊗ 1`.
* `TauCeti.augmentedGroupAlgebra.ofMonoidAlgebra`: the canonical `R`-algebra homomorphism
  `R[G] →ₐ[R] R⟨G, U⟩`.
* `TauCeti.augmentedGroupAlgebra.ofCompleted`: the canonical `R`-algebra homomorphism
  `R[[U]] →ₐ[R] R⟨G, U⟩` sending `x` to `1 ⊗ x`.

## Main results

* `TauCeti.augmentedGroupAlgebra.ofGroup_mul_ofCompleted`: `ofGroup g * ofCompleted x = g ⊗ x`.
* `TauCeti.augmentedGroupAlgebra.ofGroup_coe`: `ofGroup` and `ofCompleted` agree on `U`.
* `TauCeti.augmentedGroupAlgebra.algHom_ext`: an `R`-algebra homomorphism out of `R⟨G, U⟩` is
  determined by its values on `ofGroup` and `ofCompleted`.
* `TauCeti.augmentedGroupAlgebra.ofCompleted_map_mul_ofGroup`: moving a subgroup element of
  `R[[U]]` past `ofGroup g` conjugates it by `g⁻¹`.

## References

* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Proposition 3.2.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.1, p. 10.
-/

public section

namespace TauCeti.augmentedGroupAlgebra

open Function
open scoped Pointwise

universe u v

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [TopologicalSpace G]
  (U : CompactOpenSubgroup G)

/-! ### Left translation and conjugation action of `R[[U]]` -/

section MulConstruction

variable {R U}

private noncomputable def smulAux (r : R) (f : augmentedGroupAlgebra R U) :
    augmentedGroupAlgebra R U :=
  mk (fun g ↦ r • coeff f g)
    (fun g u ↦ by rw [coeff_mul_mem, mul_smul_comm])
    (f.finite_cosetSupport.subset fun q ⟨g, hq, hg⟩ ↦ by
      rw [← hq, mk_mem_cosetSupport_iff]
      exact fun h ↦ hg (by simp [h]))

private theorem coeff_smulAux (r : R) (f : augmentedGroupAlgebra R U) (g : G) :
    coeff (smulAux r f) g = r • coeff f g := by
  simp [smulAux]

/-- Private `R`-module structure used before `Algebra R` is installed; `Algebra.toModule` is
the unique public `Module R` instance. -/
@[instance_reducible]
private noncomputable def instModulePrivate : Module R (augmentedGroupAlgebra R U) where
  smul := smulAux
  one_smul _ := ext fun _ ↦ by
    dsimp [HSMul.hSMul, SMul.smul]; rw [coeff_smulAux, one_smul]
  mul_smul _ _ _ := ext fun _ ↦ by
    dsimp [HSMul.hSMul, SMul.smul]; simp only [coeff_smulAux, mul_smul]
  smul_zero _ := ext fun _ ↦ by
    dsimp [HSMul.hSMul, SMul.smul]; rw [coeff_smulAux, coeff_zero, smul_zero]
  smul_add _ _ _ := ext fun _ ↦ by
    dsimp [HSMul.hSMul, SMul.smul]; simp only [coeff_smulAux, coeff_add, smul_add]
  add_smul _ _ _ := ext fun _ ↦ by
    dsimp [HSMul.hSMul, SMul.smul]; simp only [coeff_smulAux, coeff_add, add_smul]
  zero_smul _ := ext fun _ ↦ by
    dsimp [HSMul.hSMul, SMul.smul]; rw [coeff_smulAux, coeff_zero, zero_smul]

attribute [local instance] instModulePrivate

private theorem coeff_smul_priv (r : R) (f : augmentedGroupAlgebra R U) (g : G) :
    coeff (r • f) g = r • coeff f g := by
  dsimp [HSMul.hSMul, SMul.smul]
  exact coeff_smulAux r f g

private theorem tmul_smulAux (r : R) (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    tmul R U g (r • x) = smulAux r (tmul R U g x) := by
  classical
  ext h
  simp only [coeff_tmul, coeff_smulAux]
  split_ifs <;> simp

private theorem tmul_smul_priv (r : R) (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    tmul R U g (r • x) = r • tmul R U g x :=
  tmul_smulAux r g x

private theorem liftAddMonoidHom_smulAux {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : G → completedGroupAlgebra R U.toSubgroup →ₗ[R] M)
    (hφ : ∀ (g : G) (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup),
      φ (g * u) x = φ g (completedGroupAlgebra.of R U.toSubgroup u * x))
    (r : R) (f : augmentedGroupAlgebra R U) :
    liftAddMonoidHom φ hφ (r • f) = r • liftAddMonoidHom φ hφ f := by
  induction f using induction_on with
  | hzero => simp
  | htmul g x => rw [← tmul_smul_priv, liftAddMonoidHom_tmul, liftAddMonoidHom_tmul, map_smul]
  | hadd a b ha hb => simp [smul_add, ha, hb]

private noncomputable def liftLinearAux {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : G → completedGroupAlgebra R U.toSubgroup →ₗ[R] M)
    (hφ : ∀ (g : G) (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup),
      φ (g * u) x = φ g (completedGroupAlgebra.of R U.toSubgroup u * x)) :
    augmentedGroupAlgebra R U →ₗ[R] M where
  toFun := liftAddMonoidHom φ hφ
  map_add' := (liftAddMonoidHom φ hφ).map_add
  map_smul' := liftAddMonoidHom_smulAux φ hφ

@[simp] private theorem liftLinearAux_tmul {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : G → completedGroupAlgebra R U.toSubgroup →ₗ[R] M)
    (hφ : ∀ (g : G) (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup),
      φ (g * u) x = φ g (completedGroupAlgebra.of R U.toSubgroup u * x))
    (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    liftLinearAux φ hφ (tmul R U g x) = φ g x := liftAddMonoidHom_tmul φ hφ g x

private theorem linearMap_ext_aux {M : Type*} [AddCommMonoid M] [Module R M]
    {F₁ F₂ : augmentedGroupAlgebra R U →ₗ[R] M}
    (h : ∀ g x, F₁ (tmul R U g x) = F₂ (tmul R U g x)) : F₁ = F₂ :=
  LinearMap.toAddMonoidHom_injective (addMonoidHom_ext h)

/-- Left translation of `f : R⟨G, U⟩` by `h : G`. -/
private noncomputable def leftTranslate (h : G) :
    augmentedGroupAlgebra R U →ₗ[R] augmentedGroupAlgebra R U where
  toFun f := mk (fun k ↦ coeff f (h⁻¹ * k)) (fun k u ↦ by rw [← mul_assoc, coeff_mul_mem])
    ((f.finite_cosetSupport.image (h • ·)).subset fun q ⟨k, hq, hk⟩ ↦
      ⟨((h⁻¹ * k : G) : G ⧸ U.toSubgroup), (mk_mem_cosetSupport_iff f _).mpr hk, by
        dsimp only; rw [← hq, MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left]⟩)
  map_add' _ _ := ext fun _ ↦ by simp
  map_smul' _ _ := ext fun _ ↦ by simp [coeff_smul_priv]

@[simp] private theorem coeff_leftTranslate (h : G) (f : augmentedGroupAlgebra R U) (k : G) :
    coeff (leftTranslate h f) k = coeff f (h⁻¹ * k) := by simp [leftTranslate]

@[simp] private theorem leftTranslate_tmul (h g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    leftTranslate h (tmul R U g x) = tmul R U (h * g) x := by
  classical
  refine ext fun k ↦ ?_
  have hmem : (h⁻¹ * k)⁻¹ * g ∈ U ↔ k⁻¹ * (h * g) ∈ U := by
    have : (h⁻¹ * k)⁻¹ * g = k⁻¹ * (h * g) := by group
    rw [this]
  simp only [coeff_leftTranslate, coeff_tmul]
  split_ifs with h1 h2 h2
  · have hEq : (⟨(h⁻¹ * k)⁻¹ * g, h1⟩ : U.toSubgroup) = ⟨k⁻¹ * (h * g), h2⟩ :=
      Subtype.ext (by group)
    rw [hEq]
  · exact (h2 (hmem.mp h1)).elim
  · exact (h1 (hmem.mpr h2)).elim
  · rfl

@[simp] private theorem leftTranslate_one (f : augmentedGroupAlgebra R U) :
    leftTranslate (1 : G) f = f := by ext k; simp
private theorem leftTranslate_mul (h₁ h₂ : G) (f : augmentedGroupAlgebra R U) :
    leftTranslate (h₁ * h₂) f = leftTranslate h₁ (leftTranslate h₂ f) := by ext k; simp [mul_assoc]

variable [SeparatelyContinuousMul G]

/-- The open subgroup `U_g = U ∩ g U g⁻¹` of `U` for `g : G`. -/
private def conjInter (U : CompactOpenSubgroup G) (g : G) : OpenSubgroup U.toSubgroup where
  carrier := {u : U.toSubgroup | g⁻¹ * (u : G) * g ∈ U}
  mul_mem' {a b} ha hb := by
    have : g⁻¹ * ((a * b : U.toSubgroup) : G) * g =
        (g⁻¹ * (a : G) * g) * (g⁻¹ * (b : G) * g) := by
      simp [Subgroup.coe_mul, mul_assoc]
    rw [Set.mem_ofPred_eq, this]
    exact U.toSubgroup.mul_mem ha hb
  one_mem' := by simp
  inv_mem' {a} ha := by
    have : g⁻¹ * ((a⁻¹ : U.toSubgroup) : G) * g = (g⁻¹ * (a : G) * g)⁻¹ := by
      simp [mul_assoc]
    rw [Set.mem_ofPred_eq, this]
    exact U.toSubgroup.inv_mem ha
  isOpen' := U.isOpen.preimage
    (((continuous_mul_const g).comp (continuous_const_mul g⁻¹)).comp continuous_subtypeVal)

private theorem mem_conjInter {U : CompactOpenSubgroup G} {g : G} {u : U.toSubgroup} :
    u ∈ conjInter U g ↔ g⁻¹ * (u : G) * g ∈ U :=
  Iff.rfl

private theorem conjInter_mul_mem (U : CompactOpenSubgroup G) (g : G) (u : U.toSubgroup) :
    conjInter U (g * u) = conjInter U g := by
  ext v
  simp only [mem_conjInter, mul_inv_rev]
  have h : (u : G)⁻¹ * g⁻¹ * (v : G) * (g * u) =
      (u : G)⁻¹ * (g⁻¹ * (v : G) * g) * u := by group
  rw [h]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hv' : (u : G) * ((u : G)⁻¹ * (g⁻¹ * (v : G) * g) * (u : G)) * (u : G)⁻¹ ∈ U :=
      U.toSubgroup.mul_mem (U.toSubgroup.mul_mem u.property hv) (U.toSubgroup.inv_mem u.property)
    simpa [mul_assoc] using hv'
  · exact U.toSubgroup.mul_mem (U.toSubgroup.mul_mem (U.toSubgroup.inv_mem u.property) hv)
      u.property

/-- Conjugation by `g⁻¹` as a continuous homomorphism `U_g →* U`. -/
private def conjHom (U : CompactOpenSubgroup G) (g : G) :
    (conjInter U g).toSubgroup →* U.toSubgroup where
  toFun u := ⟨g⁻¹ * (u : G) * g, u.property⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

private theorem continuous_conjHom (U : CompactOpenSubgroup G) (g : G) :
    Continuous (conjHom U g) :=
  (((continuous_mul_const g).comp (continuous_const_mul g⁻¹)).comp
    continuous_subtypeVal.subtypeVal).subtype_mk _

/-- The `R`-algebra homomorphism `R[[U_g]] →ₐ[R] R[[U]]` induced by `u ↦ g⁻¹ u g`. -/
private noncomputable def conjMap (R : Type u) [CommRing R] (U : CompactOpenSubgroup G) (g : G) :
    completedGroupAlgebra R (conjInter U g).toSubgroup →ₐ[R]
      completedGroupAlgebra R U.toSubgroup :=
  completedGroupAlgebra.map R (conjHom U g) (continuous_conjHom U g)

private theorem conjMap_mul_mem (g : G) (u : U.toSubgroup)
    (r : completedGroupAlgebra R (conjInter U (g * u)).toSubgroup) :
    conjMap R U (g * u) r =
      completedGroupAlgebra.of R U.toSubgroup u⁻¹ *
        conjMap R U g
          (completedGroupAlgebra.map R (Subgroup.inclusion (conjInter_mul_mem U g u).le)
            (continuous_induced_rng.mpr continuous_subtypeVal) r) *
        completedGroupAlgebra.of R U.toSubgroup u := by
  have hcomp : conjHom U (g * u) =
      (MulAut.conj u⁻¹ : U.toSubgroup →* U.toSubgroup).comp
        ((conjHom U g).comp (Subgroup.inclusion (conjInter_mul_mem U g u).le)) := by
    ext v
    simp [conjHom, mul_assoc]
  have hconj_cont : Continuous (MulAut.conj u⁻¹ : U.toSubgroup →* U.toSubgroup) :=
    (continuous_const_mul u⁻¹).mul_const (u⁻¹)⁻¹
  have h1 : conjMap R U (g * u) =
      (completedGroupAlgebra.map R (MulAut.conj u⁻¹ : U.toSubgroup →* U.toSubgroup) hconj_cont).comp
        ((conjMap R U g).comp (completedGroupAlgebra.map R
          (Subgroup.inclusion (conjInter_mul_mem U g u).le)
          (continuous_induced_rng.mpr continuous_subtypeVal))) := by
    rw [conjMap, conjMap, ← completedGroupAlgebra.map_comp, ← completedGroupAlgebra.map_comp]
    congr 2
  rw [AlgHom.congr_fun h1 r, AlgHom.comp_apply, AlgHom.comp_apply,
    completedGroupAlgebra.map_conj, inv_inv]

private theorem actLeftTmul_wd (x : completedGroupAlgebra R U.toSubgroup) (g : G)
    (y : completedGroupAlgebra R U.toSubgroup) (a b : U.toSubgroup)
    (hrel : QuotientGroup.leftRel (conjInter U g).toSubgroup a b) :
    tmul R U (a * g) (conjMap R U g (completedGroupAlgebra.restrict R (conjInter U g).isOpen
        (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x)) * y) =
      tmul R U (b * g) (conjMap R U g (completedGroupAlgebra.restrict R (conjInter U g).isOpen
        (completedGroupAlgebra.of R U.toSubgroup b⁻¹ * x)) * y) := by
  have hmem : a⁻¹ * b ∈ conjInter U g := QuotientGroup.eq.mp (Quotient.sound hrel)
  let v : (conjInter U g).toSubgroup := ⟨a⁻¹ * b, hmem⟩
  have hb : b = a * v := by simp [v]
  let gv : U.toSubgroup := ⟨g⁻¹ * (v : G) * g, mem_conjInter.mp v.property⟩
  have hab_g : ((b : U.toSubgroup) : G) * g = (a : G) * g * gv := by
    have hv : (b : G) = (a : G) * (v : G) := by simp [hb]
    rw [hv]; simp [gv, mul_assoc]
  have hbinv : completedGroupAlgebra.of R U.toSubgroup b⁻¹ * x =
      completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype
        (conjInter U g).toSubgroup.continuous_subtype
        (completedGroupAlgebra.of R (conjInter U g).toSubgroup v⁻¹) *
      (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x) := by
    rw [completedGroupAlgebra.map_of, hb, mul_inv_rev, map_mul, mul_assoc]; rfl
  have hconj : conjMap R U g (completedGroupAlgebra.of R (conjInter U g).toSubgroup v⁻¹) =
      completedGroupAlgebra.of R U.toSubgroup gv⁻¹ := by
    rw [conjMap, completedGroupAlgebra.map_of, map_inv, ← map_inv]
    congr 1; ext; simp [gv, conjHom, mul_assoc]
  rw [hab_g, tmul_mul_mem, hbinv, completedGroupAlgebra.restrict_map_mul,
    map_mul (conjMap R U g), hconj]
  simp only [mul_assoc]
  rw [← mul_assoc (completedGroupAlgebra.of R U.toSubgroup gv), ← map_mul, mul_inv_cancel,
    map_one, one_mul]

/-- The action of `x ∈ R[[U]]` on an elementary tensor `g ⊗ y`. -/
private noncomputable def actLeftTmul (x : completedGroupAlgebra R U.toSubgroup) (g : G) :
    completedGroupAlgebra R U.toSubgroup →ₗ[R] augmentedGroupAlgebra R U where
  toFun y := ∑ᶠ q : U.toSubgroup ⧸ (conjInter U g).toSubgroup,
    Quotient.liftOn' q
      (fun a ↦ tmul R U (a * g)
        (conjMap R U g (completedGroupAlgebra.restrict R (conjInter U g).isOpen
          (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x)) * y))
      (actLeftTmul_wd x g y)
  map_add' y₁ y₂ := by
    have : Finite (U.toSubgroup ⧸ (conjInter U g).toSubgroup) := inferInstance
    rw [← finsum_add_distrib (Set.finite_univ.subset (Set.subset_univ _))
      (Set.finite_univ.subset (Set.subset_univ _))]
    refine finsum_congr fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | H a =>
    simp [mul_add, tmul_add]
  map_smul' r y := by
    have : Finite (U.toSubgroup ⧸ (conjInter U g).toSubgroup) := inferInstance
    rw [RingHom.id_apply, smul_finsum' r (Set.finite_univ.subset (Set.subset_univ _))]
    refine finsum_congr fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | H a =>
    simp [tmul_smul_priv]

private theorem actLeftTmul_apply (x : completedGroupAlgebra R U.toSubgroup) (g : G)
    (y : completedGroupAlgebra R U.toSubgroup) :
    actLeftTmul x g y = ∑ᶠ q : U.toSubgroup ⧸ (conjInter U g).toSubgroup,
      Quotient.liftOn' q
        (fun a ↦ tmul R U (a * g)
          (conjMap R U g (completedGroupAlgebra.restrict R (conjInter U g).isOpen
            (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x)) * y))
        (actLeftTmul_wd x g y) :=
  rfl

private theorem actLeftTmul_mul_mem (x : completedGroupAlgebra R U.toSubgroup)
    (g : G) (u : U.toSubgroup) (y : completedGroupAlgebra R U.toSubgroup) :
    actLeftTmul x (g * u) y =
      actLeftTmul x g (completedGroupAlgebra.of R U.toSubgroup u * y) := by
  let hEq : (conjInter U (g * u)).toSubgroup = (conjInter U g).toSubgroup :=
    congrArg OpenSubgroup.toSubgroup (conjInter_mul_mem U g u)
  let e : U.toSubgroup ⧸ (conjInter U (g * u)).toSubgroup ≃
      U.toSubgroup ⧸ (conjInter U g).toSubgroup :=
    { toFun := Quotient.map' id fun a b hab ↦ by simpa [QuotientGroup.leftRel_apply, hEq] using hab
      invFun := Quotient.map' id fun a b hab ↦ by simpa [QuotientGroup.leftRel_apply, hEq] using hab
      left_inv := fun q ↦ by induction q using QuotientGroup.induction_on with | H _ => rfl
      right_inv := fun q ↦ by induction q using QuotientGroup.induction_on with | H _ => rfl }
  refine finsum_eq_of_bijective e e.bijective fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H a =>
  have hres : completedGroupAlgebra.restrict R (conjInter U g).isOpen
      (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x) =
      completedGroupAlgebra.map R (Subgroup.inclusion (conjInter_mul_mem U g u).le)
        (continuous_induced_rng.mpr continuous_subtypeVal)
        (completedGroupAlgebra.restrict R (conjInter U (g * u)).isOpen
          (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x)) := by
    have h1 := completedGroupAlgebra.restrict_map_eq_map_restrict R (conjInter U (g * u)).isOpen
      (conjInter U g).isOpen (MonoidHom.id U.toSubgroup) continuous_id
      (Subgroup.inclusion (conjInter_mul_mem U g u).le)
      (continuous_induced_rng.mpr continuous_subtypeVal)
      (fun _ ↦ rfl) (fun v ↦ by simp [hEq])
      (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x)
    simpa [completedGroupAlgebra.map_id] using h1
  -- Unfold `actLeftTmul` on both sides to rewrite the `u`-translated coset `(a * (g * u))`.
  change tmul R U ((a : G) * (g * u))
      (conjMap R U (g * u) (completedGroupAlgebra.restrict R (conjInter U (g * u)).isOpen
        (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x)) * y) =
    tmul R U ((a : G) * g)
      (conjMap R U g (completedGroupAlgebra.restrict R (conjInter U g).isOpen
        (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x)) *
        (completedGroupAlgebra.of R U.toSubgroup u * y))
  rw [← mul_assoc (a : G) g u, tmul_mul_mem, conjMap_mul_mem, hres]
  simp only [mul_assoc]
  rw [← mul_assoc (completedGroupAlgebra.of R U.toSubgroup u), ← map_mul, mul_inv_cancel, map_one,
    one_mul]

/-- Left action of `completedGroupAlgebra R U.toSubgroup` on `augmentedGroupAlgebra R U`. -/
private noncomputable def actLeft (x : completedGroupAlgebra R U.toSubgroup) :
    augmentedGroupAlgebra R U →ₗ[R] augmentedGroupAlgebra R U :=
  liftLinearAux (actLeftTmul x) (actLeftTmul_mul_mem x)

@[simp]
private theorem actLeft_tmul (x : completedGroupAlgebra R U.toSubgroup)
    (g : G) (y : completedGroupAlgebra R U.toSubgroup) :
    actLeft x (tmul R U g y) = actLeftTmul x g y :=
  liftLinearAux_tmul (actLeftTmul x) (actLeftTmul_mul_mem x) g y

private theorem actLeft_add (x₁ x₂ : completedGroupAlgebra R U.toSubgroup)
    (f : augmentedGroupAlgebra R U) :
    actLeft (x₁ + x₂) f = actLeft x₁ f + actLeft x₂ f := by
  suffices actLeft (x₁ + x₂) = actLeft x₁ + actLeft x₂ from LinearMap.congr_fun this f
  refine linearMap_ext_aux fun g y ↦ ?_
  simp only [LinearMap.add_apply, actLeft_tmul, actLeftTmul, LinearMap.coe_mk, AddHom.coe_mk]
  have : Finite (U.toSubgroup ⧸ (conjInter U g).toSubgroup) := inferInstance
  rw [← finsum_add_distrib (Set.finite_univ.subset (Set.subset_univ _))
    (Set.finite_univ.subset (Set.subset_univ _))]
  refine finsum_congr fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H a =>
  simp [mul_add, map_add, add_mul, tmul_add]

private theorem actLeft_smul (r : R) (x : completedGroupAlgebra R U.toSubgroup)
    (f : augmentedGroupAlgebra R U) :
    actLeft (r • x) f = r • actLeft x f := by
  suffices actLeft (r • x) = r • actLeft x from LinearMap.congr_fun this f
  refine linearMap_ext_aux fun g y ↦ ?_
  simp only [LinearMap.smul_apply, actLeft_tmul, actLeftTmul, LinearMap.coe_mk, AddHom.coe_mk]
  have : Finite (U.toSubgroup ⧸ (conjInter U g).toSubgroup) := inferInstance
  rw [smul_finsum' r (Set.finite_univ.subset (Set.subset_univ _))]
  refine finsum_congr fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H a =>
  simp [map_smul, tmul_smul_priv]

private theorem actLeft_zero (f : augmentedGroupAlgebra R U) :
    actLeft (0 : completedGroupAlgebra R U.toSubgroup) f = 0 := by
  induction f using induction_on with
  | hzero => simp
  | htmul g y =>
    rw [actLeft_tmul, actLeftTmul, LinearMap.coe_mk, AddHom.coe_mk]
    refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | H a => simp
  | hadd a b ha hb => simp [ha, hb]

private theorem actLeft_sum {ι : Type*} (s : Finset ι)
    (x : ι → completedGroupAlgebra R U.toSubgroup) (f : augmentedGroupAlgebra R U) :
    actLeft (∑ i ∈ s, x i) f = ∑ i ∈ s, actLeft (x i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [actLeft_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, actLeft_add, ih]

private theorem actLeft_of_tmul (u : U.toSubgroup) (g : G)
    (y : completedGroupAlgebra R U.toSubgroup) :
    actLeft (completedGroupAlgebra.of R U.toSubgroup u) (tmul R U g y) = tmul R U (u * g) y := by
  rw [actLeft_tmul, actLeftTmul, LinearMap.coe_mk, AddHom.coe_mk,
    finsum_eq_single _ (u : U.toSubgroup ⧸ (conjInter U g).toSubgroup)]
  · simp [← map_mul]
  · intro q hq
    induction q using QuotientGroup.induction_on with | H a =>
    have hnot : a⁻¹ * u ∉ conjInter U g := fun hm ↦ hq (QuotientGroup.eq.mpr hm)
    rw [Quotient.liftOn'_mk'', ← map_mul,
      completedGroupAlgebra.restrict_of_notMem R (conjInter U g).isOpen hnot, map_zero,
      zero_mul, tmul_zero]

private theorem actLeft_one (f : augmentedGroupAlgebra R U) :
    actLeft (1 : completedGroupAlgebra R U.toSubgroup) f = f := by
  suffices actLeft (1 : completedGroupAlgebra R U.toSubgroup) = LinearMap.id from
    LinearMap.congr_fun this f
  refine linearMap_ext_aux fun g y ↦ ?_
  rw [LinearMap.id_apply, ← map_one (completedGroupAlgebra.of R U.toSubgroup), actLeft_of_tmul]
  simp

private theorem actLeft_map_conjInter_tmul (g : G)
    (z : completedGroupAlgebra R (conjInter U g).toSubgroup)
    (y : completedGroupAlgebra R U.toSubgroup) :
    actLeft (completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype
      (conjInter U g).toSubgroup.continuous_subtype z) (tmul R U g y) =
      tmul R U g (conjMap R U g z * y) := by
  rw [actLeft_tmul, actLeftTmul, LinearMap.coe_mk, AddHom.coe_mk,
    finsum_eq_single _ ((1 : U.toSubgroup) : U.toSubgroup ⧸ (conjInter U g).toSubgroup)]
  · simp only [Quotient.liftOn'_mk'', OneMemClass.coe_one, inv_one, map_one,
      one_mul, completedGroupAlgebra.restrict_map]
  · intro q hq
    induction q using QuotientGroup.induction_on with | H a =>
    have ha : a⁻¹ ∉ conjInter U g := fun hm ↦
      hq (QuotientGroup.eq.mpr (by simpa using (conjInter U g).toSubgroup.inv_mem hm))
    rw [Quotient.liftOn'_mk'', completedGroupAlgebra.restrict_mul_map,
      completedGroupAlgebra.restrict_of_notMem R (conjInter U g).isOpen ha, zero_mul,
      map_zero, zero_mul, tmul_zero]

private theorem actLeft_tmul_one (x y : completedGroupAlgebra R U.toSubgroup) :
    actLeft x (tmul R U 1 y) = tmul R U 1 (x * y) := by
  let e : U.toSubgroup →* (conjInter U 1).toSubgroup :=
    { toFun := fun u ↦ ⟨u, by simp [mem_conjInter]⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have he : Continuous e := continuous_id.subtype_mk _
  have h1 : x = completedGroupAlgebra.map R (conjInter U 1).toSubgroup.subtype
      (conjInter U 1).toSubgroup.continuous_subtype (completedGroupAlgebra.map R e he x) := by
    change x = ((completedGroupAlgebra.map R (conjInter U 1).toSubgroup.subtype _).comp _) x
    rw [← completedGroupAlgebra.map_comp]
    rw [show completedGroupAlgebra.map R ((conjInter U 1).toSubgroup.subtype.comp e) _ =
      completedGroupAlgebra.map R (MonoidHom.id U.toSubgroup) continuous_id from by congr 1]
    simp
  have h2 : conjMap R U 1 (completedGroupAlgebra.map R e he x) = x := by
    change ((conjMap R U 1).comp _) x = x
    rw [conjMap, ← completedGroupAlgebra.map_comp]
    have hcomp : (conjHom U 1).comp e = MonoidHom.id U.toSubgroup := by ext; simp [conjHom, e]
    rw [show completedGroupAlgebra.map R ((conjHom U 1).comp e) _ =
      completedGroupAlgebra.map R (MonoidHom.id U.toSubgroup) continuous_id from by congr 1]
    simp
  conv_lhs => rw [h1]
  rw [actLeft_map_conjInter_tmul, h2]

private theorem actLeft_of_mul (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup)
    (f : augmentedGroupAlgebra R U) :
    actLeft (completedGroupAlgebra.of R U.toSubgroup u * x) f =
      leftTranslate (u : G) (actLeft x f) := by
  suffices actLeft (completedGroupAlgebra.of R U.toSubgroup u * x) =
      (leftTranslate (u : G)).comp (actLeft x) from
    LinearMap.congr_fun this f
  refine linearMap_ext_aux fun g y ↦ ?_
  rw [LinearMap.comp_apply, actLeft_tmul, actLeft_tmul, actLeftTmul_apply, actLeftTmul_apply]
  have : Finite (U.toSubgroup ⧸ (conjInter U g).toSubgroup) := inferInstance
  rw [map_finsum (leftTranslate (u : G)) (Set.finite_univ.subset (Set.subset_univ _))]
  let e : Equiv.Perm (U.toSubgroup ⧸ (conjInter U g).toSubgroup) := MulAction.toPerm u
  refine (finsum_eq_of_bijective e e.bijective fun q ↦ ?_).symm
  induction q using QuotientGroup.induction_on with | H a =>
  dsimp only [e, MulAction.toPerm_apply]
  change leftTranslate (u : G) (tmul R U ((a : G) * g) _) =
    tmul R U (((u * a : U.toSubgroup) : G) * g) _
  rw [leftTranslate_tmul, Subgroup.coe_mul, mul_assoc (u : G) (a : G) g]
  simp only [smul_eq_mul]
  rw [mul_inv_rev, map_mul (completedGroupAlgebra.of R U.toSubgroup), mul_assoc,
    ← mul_assoc (completedGroupAlgebra.of R U.toSubgroup u⁻¹),
    ← map_mul (completedGroupAlgebra.of R U.toSubgroup), inv_mul_cancel, map_one, one_mul]

private def conjInterMulLeftEquiv (U : CompactOpenSubgroup G) (b : U.toSubgroup) (g : G) :
    U.toSubgroup ⧸ (conjInter U (b * g)).toSubgroup ≃
      U.toSubgroup ⧸ (conjInter U g).toSubgroup where
  toFun := Quotient.map' (fun a ↦ a * b) fun a₁ a₂ hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa [mem_conjInter, mul_assoc] using hab
  invFun := Quotient.map' (fun a ↦ a * b⁻¹) fun a₁ a₂ hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have h : (b * g)⁻¹ * (((a₁ * b⁻¹)⁻¹ * (a₂ * b⁻¹) : U.toSubgroup) : G) * (b * g) =
        g⁻¹ * ((a₁⁻¹ * a₂ : U.toSubgroup) : G) * g := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [OpenSubgroup.mem_toSubgroup, mem_conjInter, h]
    exact mem_conjInter.mp hab
  left_inv q := by
    induction q using QuotientGroup.induction_on with | H _ =>
    change Quotient.mk'' (_ * b * b⁻¹) = _; simp
  right_inv q := by
    induction q using QuotientGroup.induction_on with | H _ =>
    change Quotient.mk'' (_ * b⁻¹ * b) = _; simp

private def conjInterMulLeftHom (U : CompactOpenSubgroup G) (b : U.toSubgroup) (g : G) :
    (conjInter U (b * g)).toSubgroup →* (conjInter U g).toSubgroup where
  toFun v := ⟨b⁻¹ * v * b, by
    rw [OpenSubgroup.mem_toSubgroup, mem_conjInter]
    have hv : (b * g)⁻¹ * (v : G) * (b * g) ∈ U := v.property
    simpa [mul_assoc] using hv⟩
  map_one' := by ext; simp
  map_mul' v₁ v₂ := by ext; simp [mul_assoc]

private theorem actLeft_tmul_mul_left_U (x : completedGroupAlgebra R U.toSubgroup)
    (b : U.toSubgroup) (g : G) (y : completedGroupAlgebra R U.toSubgroup) :
    actLeft x (tmul R U (b * g) y) =
      actLeft (x * completedGroupAlgebra.of R U.toSubgroup b) (tmul R U g y) := by
  rw [actLeft_tmul, actLeft_tmul, actLeftTmul_apply, actLeftTmul_apply]
  refine finsum_eq_of_bijective (conjInterMulLeftEquiv U b g)
    (conjInterMulLeftEquiv U b g).bijective fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H a =>
  change tmul R U ((a : G) * (b * g)) _ = tmul R U (((a * b : U.toSubgroup) : G) * g) _
  rw [Subgroup.coe_mul, mul_assoc (a : G) (b : G) g]
  congr 2
  have hconj_cont : Continuous (MulAut.conj b⁻¹ : U.toSubgroup →* U.toSubgroup) :=
    Continuous.congr ((continuous_const_mul b⁻¹).mul_const (b⁻¹)⁻¹)
      fun x ↦ (MulAut.conj_apply b⁻¹ x).symm
  have hconj_ab : completedGroupAlgebra.of R U.toSubgroup (a * b)⁻¹ *
      (x * completedGroupAlgebra.of R U.toSubgroup b) =
      completedGroupAlgebra.map R (MulAut.conj b⁻¹ : U.toSubgroup →* U.toSubgroup) hconj_cont
        (completedGroupAlgebra.of R U.toSubgroup a⁻¹ * x) := by
    rw [completedGroupAlgebra.map_conj, inv_inv, mul_inv_rev, map_mul]
    simp only [mul_assoc]
  rw [hconj_ab]
  have heH : Continuous (conjInterMulLeftHom U b g) :=
    (((continuous_mul_const b).comp (continuous_const_mul b⁻¹)).comp
      continuous_subtypeVal).subtype_mk _
  rw [completedGroupAlgebra.restrict_map_eq_map_restrict R (conjInter U (b * g)).isOpen
    (conjInter U g).isOpen (MulAut.conj b⁻¹ : U.toSubgroup →* U.toSubgroup) hconj_cont
    (conjInterMulLeftHom U b g) heH (fun k ↦ by simp [conjInterMulLeftHom])
    (fun γ ↦ by
      simp only [OpenSubgroup.mem_toSubgroup, mem_conjInter]
      have hEq : (b * g : G)⁻¹ * (γ : G) * (b * g) = g⁻¹ * ((b⁻¹ : G) * γ * b) * g := by group
      rw [hEq]; simp)]
  rw [conjMap, conjMap]
  change ((completedGroupAlgebra.map R (conjHom U (b * g)) _)) _ =
    ((completedGroupAlgebra.map R (conjHom U g) _).comp _) _
  rw [← completedGroupAlgebra.map_comp]
  congr 2; ext v; simp [conjHom, conjInterMulLeftHom, mul_assoc]

private theorem actLeft_mul_map_conjInter (x : completedGroupAlgebra R U.toSubgroup) (g : G)
    (z : completedGroupAlgebra R (conjInter U g).toSubgroup)
    (y : completedGroupAlgebra R U.toSubgroup) :
    actLeft (x * completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype
      (conjInter U g).toSubgroup.continuous_subtype z) (tmul R U g y) =
      actLeft x (tmul R U g (conjMap R U g z * y)) := by
  rw [actLeft_tmul, actLeft_tmul, actLeftTmul_apply, actLeftTmul_apply]
  refine finsum_congr fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H a =>
  rw [Quotient.liftOn'_mk'', Quotient.liftOn'_mk'', ← mul_assoc _ x _,
    completedGroupAlgebra.restrict_mul_map, map_mul (conjMap R U g), mul_assoc]

private theorem actLeft_mul (x₁ x₂ : completedGroupAlgebra R U.toSubgroup)
    (f : augmentedGroupAlgebra R U) :
    actLeft (x₁ * x₂) f = actLeft x₁ (actLeft x₂ f) := by
  suffices actLeft (x₁ * x₂) = (actLeft x₁).comp (actLeft x₂) from LinearMap.congr_fun this f
  refine linearMap_ext_aux fun g y ↦ ?_
  rw [LinearMap.comp_apply]
  obtain ⟨S, hS, -⟩ := (conjInter U g).toSubgroup.exists_isComplement_left 1
  have := hS.finite_left.fintype
  conv_lhs => rw [← completedGroupAlgebra.sum_of_mul_map_restrict R (conjInter U g).isOpen hS x₂]
  conv_rhs =>
    rw [← completedGroupAlgebra.sum_of_mul_map_restrict R (conjInter U g).isOpen hS x₂]
  simp only [Finset.mul_sum, actLeft_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc x₁, actLeft_mul_map_conjInter, ← actLeft_tmul_mul_left_U,
    actLeft_of_mul, actLeft_map_conjInter_tmul, leftTranslate_tmul]

private def conjInterDouble (U : CompactOpenSubgroup G) (g h : G) :
    OpenSubgroup (conjInter U g).toSubgroup :=
  (conjInter U (g * h)).comap (conjInter U g).toSubgroup.subtype
    (conjInter U g).toSubgroup.continuous_subtype

private def conjInterDoubleLeftHom (U : CompactOpenSubgroup G) (g h : G) :
    (conjInterDouble U g h).toSubgroup →* (conjInter U (g * h)).toSubgroup where
  toFun v := ⟨v.val, v.property⟩; map_one' := rfl; map_mul' _ _ := rfl

private def conjInterDoubleRightHom (U : CompactOpenSubgroup G) (g h : G) :
    (conjInterDouble U g h).toSubgroup →* (conjInter U h).toSubgroup where
  toFun v := ⟨⟨g⁻¹ * (v : G) * g, v.val.property⟩, by
    rw [OpenSubgroup.mem_toSubgroup, mem_conjInter]
    have hv : (g * h)⁻¹ * (v : G) * (g * h) ∈ U := v.property
    simpa [mul_assoc] using hv⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

private theorem map_conjInter_leftTranslate_h1 (g h : G) (s : (conjInter U g).toSubgroup)
    (r : completedGroupAlgebra R (conjInterDouble U g h).toSubgroup)
    (hL_cont : Continuous (conjInterDoubleLeftHom U g h)) :
    completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype
        (conjInter U g).toSubgroup.continuous_subtype
        (completedGroupAlgebra.of R (conjInter U g).toSubgroup s *
          completedGroupAlgebra.map R (conjInterDouble U g h).toSubgroup.subtype
            (conjInterDouble U g h).toSubgroup.continuous_subtype r) =
      completedGroupAlgebra.of R U.toSubgroup (s : U.toSubgroup) *
        completedGroupAlgebra.map R (conjInter U (g * h)).toSubgroup.subtype
          (conjInter U (g * h)).toSubgroup.continuous_subtype
          (completedGroupAlgebra.map R (conjInterDoubleLeftHom U g h) hL_cont r) := by
  rw [map_mul, completedGroupAlgebra.map_of]; congr 1
  change ((completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype _).comp _) r =
    ((completedGroupAlgebra.map R (conjInter U (g * h)).toSubgroup.subtype _).comp _) r
  rw [← completedGroupAlgebra.map_comp, ← completedGroupAlgebra.map_comp]; congr 2

private theorem map_conjInter_leftTranslate_h2 (g h : G) (s : (conjInter U g).toSubgroup)
    (r : completedGroupAlgebra R (conjInterDouble U g h).toSubgroup)
    (hR_cont : Continuous (conjInterDoubleRightHom U g h)) :
    conjMap R U g (completedGroupAlgebra.of R (conjInter U g).toSubgroup s *
        completedGroupAlgebra.map R (conjInterDouble U g h).toSubgroup.subtype
          (conjInterDouble U g h).toSubgroup.continuous_subtype r) =
      completedGroupAlgebra.of R U.toSubgroup (conjHom U g s) *
        completedGroupAlgebra.map R (conjInter U h).toSubgroup.subtype
          (conjInter U h).toSubgroup.continuous_subtype
          (completedGroupAlgebra.map R (conjInterDoubleRightHom U g h) hR_cont r) := by
  rw [map_mul, conjMap, completedGroupAlgebra.map_of]; congr 1
  change ((completedGroupAlgebra.map R (conjHom U g) _).comp _) r =
    ((completedGroupAlgebra.map R (conjInter U h).toSubgroup.subtype _).comp _) r
  rw [← completedGroupAlgebra.map_comp, ← completedGroupAlgebra.map_comp]; congr 2

private theorem map_conjInter_leftTranslate_h3 (g h : G)
    (r : completedGroupAlgebra R (conjInterDouble U g h).toSubgroup)
    (hL_cont : Continuous (conjInterDoubleLeftHom U g h))
    (hR_cont : Continuous (conjInterDoubleRightHom U g h)) :
    conjMap R U (g * h) (completedGroupAlgebra.map R (conjInterDoubleLeftHom U g h) hL_cont r) =
      conjMap R U h (completedGroupAlgebra.map R (conjInterDoubleRightHom U g h) hR_cont r) := by
  change ((conjMap R U (g * h)).comp _) r = ((conjMap R U h).comp _) r
  rw [conjMap, conjMap, ← completedGroupAlgebra.map_comp, ← completedGroupAlgebra.map_comp]
  have hcomp : (conjHom U (g * h)).comp (conjInterDoubleLeftHom U g h) =
      (conjHom U h).comp (conjInterDoubleRightHom U g h) := by
    ext v; simp [conjHom, conjInterDoubleLeftHom, conjInterDoubleRightHom, mul_assoc]
  congr 2

private theorem actLeft_map_conjInter_leftTranslate (g : G)
    (z : completedGroupAlgebra R (conjInter U g).toSubgroup) (f : augmentedGroupAlgebra R U) :
    actLeft (completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype
      (conjInter U g).toSubgroup.continuous_subtype z) (leftTranslate g f) =
      leftTranslate g (actLeft (conjMap R U g z) f) := by
  suffices
      (actLeft (completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype
        (conjInter U g).toSubgroup.continuous_subtype z)).comp (leftTranslate g) =
        (leftTranslate g).comp (actLeft (conjMap R U g z)) from
    LinearMap.congr_fun this f
  refine linearMap_ext_aux fun h y ↦ ?_
  simp only [LinearMap.comp_apply, leftTranslate_tmul]
  obtain ⟨S, hS, -⟩ := (conjInterDouble U g h).toSubgroup.exists_isComplement_left 1
  have := hS.finite_left.fintype
  conv_lhs => rw [← completedGroupAlgebra.sum_of_mul_map_restrict R
    (conjInterDouble U g h).isOpen hS z]
  conv_rhs => rw [← completedGroupAlgebra.sum_of_mul_map_restrict R
    (conjInterDouble U g h).isOpen hS z]
  simp only [map_sum, actLeft_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set r := completedGroupAlgebra.restrict R (conjInterDouble U g h).isOpen
    (completedGroupAlgebra.of R (conjInter U g).toSubgroup (s : (conjInter U g).toSubgroup)⁻¹ * z)
  have hL_cont : Continuous (conjInterDoubleLeftHom U g h) :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hR_cont : Continuous (conjInterDoubleRightHom U g h) :=
    ((((continuous_mul_const g).comp (continuous_const_mul g⁻¹)).comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))).subtype_mk
      _).subtype_mk _
  rw [map_conjInter_leftTranslate_h1 (U := U) g h s r hL_cont,
    map_conjInter_leftTranslate_h2 (U := U) g h s r hR_cont, actLeft_of_mul,
    actLeft_map_conjInter_tmul, leftTranslate_tmul, actLeft_of_mul, actLeft_map_conjInter_tmul,
    leftTranslate_tmul, leftTranslate_tmul,
    map_conjInter_leftTranslate_h3 (U := U) g h r hL_cont hR_cont]
  have hg : ((s : (conjInter U g).toSubgroup) : G) * (g * h) =
      g * ((conjHom U g (s : (conjInter U g).toSubgroup) : G) * h) := by simp [conjHom]; group
  rw [hg]

/-- Left multiplication by an element of `R⟨G, U⟩` as an `R`-linear endomorphism. -/
private noncomputable def mulLeft :
    augmentedGroupAlgebra R U →ₗ[R] Module.End R (augmentedGroupAlgebra R U) :=
  liftLinearAux (fun h ↦
    { toFun x := (leftTranslate h).comp (actLeft x)
      map_add' x₁ x₂ := by ext f; simp [actLeft_add]
      map_smul' r x := by ext f; simp [actLeft_smul] })
    (fun h u x ↦ by
      ext f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, actLeft_of_mul,
        leftTranslate_mul])

@[simp] private theorem mulLeft_tmul (h : G) (x : completedGroupAlgebra R U.toSubgroup) :
    mulLeft (tmul R U h x) = (leftTranslate h).comp (actLeft x) := liftLinearAux_tmul _ _ h x

private theorem mulLeft_leftTranslate (h : G) (b : augmentedGroupAlgebra R U) :
    mulLeft (leftTranslate h b) = (leftTranslate h).comp (mulLeft b) := by
  induction b using induction_on with
  | hzero => simp
  | htmul g x => ext f; simp [leftTranslate_mul]
  | hadd a b ha hb => simp [ha, hb, LinearMap.comp_add]

private theorem mulLeft_actLeft (x : completedGroupAlgebra R U.toSubgroup)
    (b : augmentedGroupAlgebra R U) :
    mulLeft (actLeft x b) = (actLeft x).comp (mulLeft b) := by
  induction b using induction_on with
  | hzero => simp
  | htmul g y =>
    obtain ⟨S, hS, -⟩ := (conjInter U g).toSubgroup.exists_isComplement_left 1
    have := hS.finite_left.fintype
    conv_lhs => rw [← completedGroupAlgebra.sum_of_mul_map_restrict R (conjInter U g).isOpen hS x]
    conv_rhs => rw [← completedGroupAlgebra.sum_of_mul_map_restrict R (conjInter U g).isOpen hS x]
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.comp_apply, actLeft_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [actLeft_of_mul, actLeft_map_conjInter_tmul, leftTranslate_tmul, mulLeft_tmul,
      mulLeft_tmul, LinearMap.comp_apply, LinearMap.comp_apply, actLeft_of_mul,
      actLeft_map_conjInter_leftTranslate, ← leftTranslate_mul, actLeft_mul]
  | hadd a b ha hb => rw [map_add, map_add mulLeft, ha, hb, map_add mulLeft, LinearMap.comp_add]

private theorem mulLeft_mul (a b : augmentedGroupAlgebra R U) :
    mulLeft (mulLeft a b) = (mulLeft a).comp (mulLeft b) := by
  induction a using induction_on with
  | hzero => simp
  | htmul h x =>
    simp only [mulLeft_tmul, LinearMap.comp_apply, mulLeft_leftTranslate, mulLeft_actLeft]; rfl
  | hadd a₁ a₂ ha₁ ha₂ => simp [ha₁, ha₂, LinearMap.add_comp]

private noncomputable def mulAux (a b : augmentedGroupAlgebra R U) : augmentedGroupAlgebra R U :=
  mulLeft a b

private theorem mulAux_assoc (a b c : augmentedGroupAlgebra R U) :
    mulAux (mulAux a b) c = mulAux a (mulAux b c) := by simp [mulAux, mulLeft_mul]
private theorem one_mulAux (a : augmentedGroupAlgebra R U) : mulAux (tmul R U 1 1) a = a := by
  rw [mulAux, mulLeft_tmul, LinearMap.comp_apply, actLeft_one, leftTranslate_one]
private theorem mulAux_one (a : augmentedGroupAlgebra R U) : mulAux a (tmul R U 1 1) = a := by
  induction a using induction_on with
  | hzero => simp [mulAux]
  | htmul g x =>
    rw [mulAux, mulLeft_tmul, LinearMap.comp_apply, actLeft_tmul_one, mul_one,
      leftTranslate_tmul, mul_one]
  | hadd a b ha hb => simp only [mulAux] at ha hb ⊢; rw [map_add, LinearMap.add_apply, ha, hb]
private theorem mulAux_add (a b c : augmentedGroupAlgebra R U) :
    mulAux a (b + c) = mulAux a b + mulAux a c := map_add (mulLeft a) b c
private theorem add_mulAux (a b c : augmentedGroupAlgebra R U) :
    mulAux (a + b) c = mulAux a c + mulAux b c := by simp [mulAux]
private theorem zero_mulAux (a : augmentedGroupAlgebra R U) : mulAux 0 a = 0 := by simp [mulAux]
private theorem mulAux_zero (a : augmentedGroupAlgebra R U) : mulAux a 0 = 0 := map_zero (mulLeft a)

private theorem algebraMapAux_mul (r s : R) :
    mulAux (tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) r))
      (tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) s)) =
      tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) (r * s)) := by
  rw [mulAux, mulLeft_tmul, LinearMap.comp_apply, actLeft_tmul_one, leftTranslate_tmul, mul_one,
    map_mul]

private theorem algebraMapAux_comm (r : R) (a : augmentedGroupAlgebra R U) :
    mulAux (tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) r)) a =
      mulAux a (tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) r)) := by
  induction a using induction_on with
  | hzero => simp [mulAux]
  | htmul g x =>
    rw [mulAux, mulAux, mulLeft_tmul, mulLeft_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
      Algebra.algebraMap_eq_smul_one, actLeft_smul, actLeft_one, leftTranslate_one,
      actLeft_tmul_one, leftTranslate_tmul, mul_smul_comm, mul_one, mul_one, tmul_smul_priv]
  | hadd a b ha hb => simp [mulAux_add, add_mulAux, ha, hb]

private theorem smulAux_eq_mulAux (r : R) (a : augmentedGroupAlgebra R U) :
    smulAux r a =
      mulAux (tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) r)) a := by
  change r • a = _
  rw [mulAux, mulLeft_tmul, LinearMap.comp_apply, Algebra.algebraMap_eq_smul_one, actLeft_smul,
    actLeft_one, leftTranslate_one]

private theorem mulAux_tmul_one_left (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    mulAux (tmul R U g 1) (tmul R U 1 x) = tmul R U g x := by
  rw [mulAux, mulLeft_tmul, LinearMap.comp_apply, actLeft_one, leftTranslate_tmul, mul_one]
private theorem mulAux_tmul_one_tmul_one (g h : G) :
    mulAux (tmul R U g 1) (tmul R U h 1) = tmul R U (g * h) 1 := by
  rw [mulAux, mulLeft_tmul, LinearMap.comp_apply, actLeft_one, leftTranslate_tmul]
private theorem mulAux_one_tmul (x y : completedGroupAlgebra R U.toSubgroup) :
    mulAux (tmul R U 1 x) (tmul R U 1 y) = tmul R U 1 (x * y) := by
  rw [mulAux, mulLeft_tmul, LinearMap.comp_apply, actLeft_tmul_one, leftTranslate_tmul, mul_one]
private theorem mulAux_map_conjInter (g : G)
    (z : completedGroupAlgebra R (conjInter U g).toSubgroup) :
    mulAux (tmul R U 1 (completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype
      (conjInter U g).toSubgroup.continuous_subtype z)) (tmul R U g 1) =
      tmul R U g (conjMap R U g z) := by
  rw [mulAux, mulLeft_tmul, LinearMap.comp_apply, actLeft_map_conjInter_tmul, mul_one,
    leftTranslate_tmul, one_mul]
end MulConstruction

/-! ### Ring and algebra structure -/

section RingAlgebra

variable [SeparatelyContinuousMul G]

@[no_expose] noncomputable instance : Mul (augmentedGroupAlgebra R U) where mul := mulAux

private theorem mul_def (a b : augmentedGroupAlgebra R U) : a * b = mulAux a b := rfl

noncomputable instance : Ring (augmentedGroupAlgebra R U) where
  toAddCommGroup := inferInstance
  one := tmul R U 1 1
  mul := (· * ·)
  mul_assoc a b c := by exact mulAux_assoc a b c
  one_mul a := by exact one_mulAux a
  mul_one a := by exact mulAux_one a
  left_distrib a b c := by exact mulAux_add a b c
  right_distrib a b c := by exact add_mulAux a b c
  zero_mul a := by exact zero_mulAux a
  mul_zero a := by exact mulAux_zero a
  natCast n := n • tmul R U 1 1
  natCast_zero := zero_nsmul _
  natCast_succ _ := succ_nsmul _ _
  intCast n := n • tmul R U 1 1
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc n := negSucc_zsmul _ n
  npow := @npowRec _ ⟨tmul R U 1 1⟩ ⟨(· * ·)⟩
  npow_zero _ := rfl
  npow_succ _ _ := rfl

noncomputable instance : Algebra R (augmentedGroupAlgebra R U) where
  algebraMap :=
    { toFun r := tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) r)
      map_one' := by rw [map_one]; rfl
      map_mul' r s := by rw [mul_def]; exact (algebraMapAux_mul r s).symm
      map_zero' := by rw [map_zero, tmul_zero]
      map_add' r s := by rw [map_add, tmul_add] }
  smul r a := tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) r) * a
  commutes' r a := by exact algebraMapAux_comm r a
  smul_def' _ _ := rfl

private theorem one_def_priv : (1 : augmentedGroupAlgebra R U) = tmul R U 1 1 := rfl
private theorem algebraMap_def (r : R) :
    algebraMap R (augmentedGroupAlgebra R U) r =
      tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) r) := rfl
private theorem smul_def_priv (r : R) (f : augmentedGroupAlgebra R U) :
    r • f = smulAux r f :=
  (smulAux_eq_mulAux r f).symm

@[simp] theorem one_def : (1 : augmentedGroupAlgebra R U) = tmul R U 1 1 := one_def_priv R U
@[simp] theorem algebraMap_apply (r : R) :
    algebraMap R (augmentedGroupAlgebra R U) r =
      tmul R U 1 (algebraMap R (completedGroupAlgebra R U.toSubgroup) r) := algebraMap_def R U r
@[simp] theorem coeff_smul (r : R) (f : augmentedGroupAlgebra R U) (g : G) :
    coeff (r • f) g = r • coeff f g := by rw [smul_def_priv]; exact coeff_smulAux r f g
theorem tmul_smul (r : R) (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    tmul R U g (r • x) = r • tmul R U g x := by rw [smul_def_priv]; exact tmul_smulAux r g x

/-! ### Universal `R`-linear lift and linear extensionality -/

/-- The universal property of `R⟨G, U⟩ = R[G] ⊗_{R[U]} R[[U]]` as an `R`-module: any
`U`-balanced family of `R`-linear maps `φ g : R[[U]] →ₗ[R] M` lifts to an `R`-linear map out of
`R⟨G, U⟩` sending `tmul R U g x` to `φ g x` (`liftLinear_tmul`). -/
noncomputable def liftLinear {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : G → completedGroupAlgebra R U.toSubgroup →ₗ[R] M)
    (hφ : ∀ (g : G) (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup),
      φ (g * u) x = φ g (completedGroupAlgebra.of R U.toSubgroup u * x)) :
    augmentedGroupAlgebra R U →ₗ[R] M where
  toFun := liftAddMonoidHom φ hφ; map_add' := (liftAddMonoidHom φ hφ).map_add
  map_smul' r f := by
    induction f using induction_on with
    | hzero => simp
    | htmul g x => rw [← tmul_smul, liftAddMonoidHom_tmul, liftAddMonoidHom_tmul, map_smul]; rfl
    | hadd a b ha hb => simp [smul_add, ha, hb]

/-- Evaluating `liftLinear` on an elementary tensor `tmul R U g x`. -/
@[simp] theorem liftLinear_tmul {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : G → completedGroupAlgebra R U.toSubgroup →ₗ[R] M)
    (hφ : ∀ (g : G) (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup),
      φ (g * u) x = φ g (completedGroupAlgebra.of R U.toSubgroup u * x))
    (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    liftLinear R U φ hφ (tmul R U g x) = φ g x := liftAddMonoidHom_tmul φ hφ g x

/-- Two `R`-linear maps out of `R⟨G, U⟩` agree if they agree on all elementary tensors. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {F₁ F₂ : augmentedGroupAlgebra R U →ₗ[R] M}
    (h : ∀ g x, F₁ (tmul R U g x) = F₂ (tmul R U g x)) : F₁ = F₂ :=
  LinearMap.toAddMonoidHom_injective (addMonoidHom_ext h)

/-! ### Canonical homomorphisms -/

/-- The canonical group homomorphism `G →* R⟨G, U⟩` sending `g` to `g ⊗ 1`. -/
noncomputable def ofGroup : G →* augmentedGroupAlgebra R U where
  toFun g := tmul R U g 1; map_one' := rfl
  map_mul' g h := by rw [mul_def]; exact (mulAux_tmul_one_tmul_one g h).symm

/-- The canonical `R`-algebra homomorphism `R[G] →ₐ[R] R⟨G, U⟩`. -/
noncomputable def ofMonoidAlgebra : MonoidAlgebra R G →ₐ[R] augmentedGroupAlgebra R U :=
  MonoidAlgebra.lift R (augmentedGroupAlgebra R U) G (ofGroup R U)

/-- The canonical `R`-algebra homomorphism `R[[U]] →ₐ[R] R⟨G, U⟩` sending `x` to `1 ⊗ x`. -/
noncomputable def ofCompleted :
    completedGroupAlgebra R U.toSubgroup →ₐ[R] augmentedGroupAlgebra R U where
  toFun x := tmul R U 1 x; map_one' := rfl
  map_mul' x y := by rw [mul_def]; exact (mulAux_one_tmul x y).symm
  map_zero' := tmul_zero 1; map_add' := tmul_add 1; commutes' r := (algebraMap_def R U r).symm

private theorem ofGroup_apply (g : G) : ofGroup R U g = tmul R U g 1 := rfl
private theorem ofCompleted_apply (x : completedGroupAlgebra R U.toSubgroup) :
    ofCompleted R U x = tmul R U 1 x := rfl

variable {R U}

theorem ofGroup_eq_tmul (g : G) : ofGroup R U g = tmul R U g 1 := ofGroup_apply R U g
theorem ofCompleted_eq_tmul (x : completedGroupAlgebra R U.toSubgroup) :
    ofCompleted R U x = tmul R U 1 x := ofCompleted_apply R U x

@[simp] theorem ofGroup_mul_ofCompleted (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    ofGroup R U g * ofCompleted R U x = tmul R U g x := by
  rw [mul_def, ofGroup_apply, ofCompleted_apply]; exact mulAux_tmul_one_left g x
@[simp] theorem ofGroup_coe (u : U.toSubgroup) :
    ofGroup R U (u : G) = ofCompleted R U (completedGroupAlgebra.of R U.toSubgroup u) := by
  rw [ofGroup_apply, ofCompleted_apply]
  have h := tmul_mul_mem (R := R) (U := U) 1 u 1
  rw [one_mul, mul_one] at h; exact h
@[simp] theorem ofMonoidAlgebra_single (g : G) (r : R) :
    ofMonoidAlgebra R U (MonoidAlgebra.single g r) = r • ofGroup R U g := by simp [ofMonoidAlgebra]
@[simp] theorem tmul_mul_ofCompleted (g : G) (x y : completedGroupAlgebra R U.toSubgroup) :
    tmul R U g x * ofCompleted R U y = tmul R U g (x * y) := by
  rw [← ofGroup_mul_ofCompleted, mul_assoc, ← map_mul, ofGroup_mul_ofCompleted]
@[simp] theorem ofGroup_mul_tmul (h g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    ofGroup R U h * tmul R U g x = tmul R U (h * g) x := by
  rw [← ofGroup_mul_ofCompleted, ← mul_assoc, ← map_mul, ofGroup_mul_ofCompleted]

/-- **Algebra extensionality.** Two `R`-algebra homomorphisms out of `R⟨G, U⟩` agree once they
agree on `ofGroup` and `ofCompleted`. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {φ₁ φ₂ : augmentedGroupAlgebra R U →ₐ[R] A}
    (hg : ∀ g : G, φ₁ (ofGroup R U g) = φ₂ (ofGroup R U g))
    (hx : ∀ x : completedGroupAlgebra R U.toSubgroup,
      φ₁ (ofCompleted R U x) = φ₂ (ofCompleted R U x)) :
    φ₁ = φ₂ := by
  refine AlgHom.toLinearMap_injective (linearMap_ext R U (M := A) fun g x ↦ ?_)
  simp [← ofGroup_mul_ofCompleted, map_mul, hg, hx]

/-- Moving an element of `R[[V]]` (for `V ≤ U` with `g⁻¹ V g ≤ U`) past `ofGroup R U g`
conjugates it by `g⁻¹`. -/
theorem ofCompleted_map_mul_ofGroup {V : Subgroup U.toSubgroup}
    (g : G) (f : V →* U.toSubgroup) (hf : Continuous f)
    (hfg : ∀ v : V, (f v : G) = g⁻¹ * (v : G) * g) (z : completedGroupAlgebra R V) :
    ofCompleted R U (completedGroupAlgebra.map R V.subtype V.continuous_subtype z) *
        ofGroup R U g =
      ofGroup R U g * ofCompleted R U (completedGroupAlgebra.map R f hf z) := by
  have hle : V ≤ (conjInter U g).toSubgroup := fun v hv ↦ by
    rw [OpenSubgroup.mem_toSubgroup, mem_conjInter, ← hfg ⟨v, hv⟩]; exact (f ⟨v, hv⟩).property
  have hf_incl : f = (conjHom U g).comp (Subgroup.inclusion hle) := by ext v; exact hfg v
  have hincl_cont : Continuous (Subgroup.inclusion hle) :=
    continuous_induced_rng.mpr continuous_subtypeVal
  have hz₁ : completedGroupAlgebra.map R V.subtype V.continuous_subtype z =
      completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype
        (conjInter U g).toSubgroup.continuous_subtype
        (completedGroupAlgebra.map R (Subgroup.inclusion hle) hincl_cont z) := by
    change _ = ((completedGroupAlgebra.map R (conjInter U g).toSubgroup.subtype _).comp _) z
    rw [← completedGroupAlgebra.map_comp]; congr 2
  have hz₂ : completedGroupAlgebra.map R f hf z =
      conjMap R U g (completedGroupAlgebra.map R (Subgroup.inclusion hle) hincl_cont z) := by
    change _ = ((conjMap R U g).comp _) z
    rw [conjMap, ← completedGroupAlgebra.map_comp]; congr 2
  conv_lhs => rw [mul_def, ofCompleted_apply, ofGroup_apply, hz₁, mulAux_map_conjInter]
  rw [ofGroup_mul_ofCompleted, hz₂]

end RingAlgebra

end TauCeti.augmentedGroupAlgebra
