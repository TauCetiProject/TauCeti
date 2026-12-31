/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
public import TauCeti.Topology.Algebra.GroupAction.TypeTags

import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation

/-!
# Abelian coefficients in continuous nonabelian cohomology

For an additive commutative topological group `M`, reading a continuous nonabelian cocycle
with coefficients in `Multiplicative M` additively identifies it with the existing continuous
cocycle group `ContCohomology.Z1 G M`. Gauge equivalence becomes equality modulo additive
coboundaries, giving `NonabelianH1.additiveEquiv` with target `ContCohomology.H1 G M`.
The neutral class corresponds to zero. In degree zero, the same change of notation identifies
the fixed subgroups.

The convention in `Cocycle.twist` is `a⁻¹ * c(g) * g • a`. Its additive form is
`c(g) + (g • a - a)`, so this twist adds the differential `ContCohomology.d0`.
These comparisons allow abelian cohomology to be used in nonabelian lifting problems.

The degree-zero identification `NonabelianH1.fixedPointsAdditiveEquiv` is also a homeomorphism,
`NonabelianH1.fixedPointsAdditiveContinuousMulEquiv`.

For a commutative topological coefficient group, cocycles form a commutative group under pointwise
multiplication and `H¹` is a quotient group of it (`NonabelianH1.instCommGroup`), with projection
`NonabelianH1.mkHom`. The maps induced by compatible pairs are homomorphisms
(`NonabelianH1.Cocycle.mapHom`, `NonabelianH1.mapHom`), and the comparison with the additive `H¹` is
an isomorphism of groups (`NonabelianH1.additiveMulEquiv`). The order of a finite `G` kills `H¹`
(`NonabelianH1.pow_natCard_eq_one`), so for compact `G` and discrete coefficients `H¹` is a torsion
group (`NonabelianH1.isOfFinOrder`).

The comparison is natural: `NonabelianH1.additiveEquiv_map` intertwines the map induced by a
compatible pair on nonabelian `H¹` with the explicit pullback `ContCohomology.explicitMap1`. For a
general commutative coefficient group `A`, the ordered cocycle identity is Mathlib's commutative
`groupCohomology.IsMulCocycle₁` (`Cocycle.isMulCocycle₁`, `Cocycle.ofIsMulCocycle₁`), the order of
the two factors being immaterial.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.1–I.5.2.
-/

public section

namespace TauCeti.NonabelianH1

open Multiplicative

section CommGroup

variable {G A : Type*} [Group G] [TopologicalSpace G] [CommGroup A] [TopologicalSpace A]
  [MulDistribMulAction G A]

/-- For commutative coefficients a cocycle satisfies Mathlib's `groupCohomology.IsMulCocycle₁`,
`f (g * h) = g • f h * f g`: the ordered cocycle identity with its two factors exchanged. -/
theorem Cocycle.isMulCocycle₁ (f : Cocycle G A) : groupCohomology.IsMulCocycle₁ f :=
  fun g h ↦ by rw [f.apply_mul, mul_comm]

/-- For commutative coefficients, the cocycle given by a continuous map satisfying Mathlib's
`groupCohomology.IsMulCocycle₁`. -/
def Cocycle.ofIsMulCocycle₁ (f : G → A) (hf : Continuous f)
    (hcocycle : groupCohomology.IsMulCocycle₁ f) : Cocycle G A where
  toFun := f
  continuous_toFun := hf
  map_mul' g h := by rw [hcocycle, mul_comm]

@[simp]
theorem Cocycle.coe_ofIsMulCocycle₁ (f : G → A) (hf : Continuous f)
    (hcocycle : groupCohomology.IsMulCocycle₁ f) : ⇑(Cocycle.ofIsMulCocycle₁ f hf hcocycle) = f :=
  (rfl)

section Group

variable [IsTopologicalGroup A]

namespace Cocycle

/-- The pointwise product of cocycles with commutative coefficients. -/
instance instMul : Mul (Cocycle G A) where
  mul f f' := ⟨fun g ↦ f g * f' g, by fun_prop, fun g h ↦ by
    rw [f.apply_mul, f'.apply_mul, smul_mul', mul_mul_mul_comm]⟩

@[simp]
theorem mul_apply (f f' : Cocycle G A) (g : G) : (f * f') g = f g * f' g :=
  (rfl)

/-- The pointwise inverse of a cocycle with commutative coefficients. -/
instance instInv : Inv (Cocycle G A) where
  inv f := ⟨fun g ↦ (f g)⁻¹, by fun_prop, fun g h ↦ by rw [f.apply_mul, mul_inv, smul_inv']⟩

@[simp]
theorem inv_apply (f : Cocycle G A) (g : G) : f⁻¹ g = (f g)⁻¹ :=
  (rfl)

/-- Cocycles with commutative coefficients form a commutative group under pointwise
multiplication. -/
instance instCommGroup : CommGroup (Cocycle G A) where
  mul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  one_mul _ := ext fun _ ↦ by simp
  mul_one _ := ext fun _ ↦ by simp
  inv_mul_cancel _ := ext fun _ ↦ by simp
  mul_comm _ _ := ext fun _ ↦ by simp [mul_comm]

variable (G A) in
/-- The underlying function of a cocycle with commutative coefficients, as a homomorphism. -/
def coeHom : Cocycle G A →* (G → A) where
  toFun f := f
  map_one' := funext one_apply
  map_mul' f f' := funext (mul_apply f f')

@[simp]
theorem coeHom_apply (f : Cocycle G A) : coeHom G A f = f :=
  (rfl)

@[simp]
theorem div_apply (f f' : Cocycle G A) (g : G) : (f / f') g = f g / f' g :=
  congrFun (map_div (coeHom G A) f f') g

@[simp]
theorem pow_apply (f : Cocycle G A) (n : ℕ) (g : G) : (f ^ n) g = f g ^ n :=
  congrFun (map_pow (coeHom G A) f n) g

@[simp]
theorem zpow_apply (f : Cocycle G A) (n : ℤ) (g : G) : (f ^ n) g = f g ^ n :=
  congrFun (map_zpow (coeHom G A) f n) g

end Cocycle

/-- The product of cocycles with commutative coefficients is compatible with the cohomology
relation. -/
private theorem mk_mul_eq_mk_mul {f f' h h' : Cocycle G A} (hf : f ≈ f') (hh : h ≈ h') :
    mk (f * h) = mk (f' * h') := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hh
  refine mk_eq_mk_iff.mpr ⟨a * b, fun g ↦ ?_⟩
  rw [Cocycle.mul_apply, Cocycle.mul_apply, ha, hb, smul_mul', mul_inv]
  ac_rfl

/-- The product of classes with commutative coefficients, induced by the pointwise product of
cocycles. -/
@[no_expose] instance instMul : Mul (NonabelianH1 G A) where
  mul x y := lift (fun f ↦ lift (fun h ↦ mk (f * h))
    (fun _ _ hh ↦ mk_mul_eq_mk_mul (Setoid.refl f) hh) y) (fun f f' hf ↦ by
      induction y using induction_on with | mk h =>
      simpa only [lift_mk] using mk_mul_eq_mk_mul hf (Setoid.refl h)) x

/-- The class of the pointwise product is the product of the classes. -/
@[simp]
theorem mk_mul (f h : Cocycle G A) : mk (f * h) = mk f * mk h :=
  ((lift_mk _ _ f).trans (lift_mk _ _ h)).symm

/-- The inverse of a class with commutative coefficients, induced by the pointwise inverse of
cocycles. -/
@[no_expose] instance instInv : Inv (NonabelianH1 G A) where
  inv := lift (fun f ↦ mk f⁻¹) fun f f' ⟨a, ha⟩ ↦
    mk_eq_mk_iff.mpr ⟨a⁻¹, fun g ↦ by simp [ha, smul_inv', mul_comm, mul_left_comm]⟩

/-- The class of the pointwise inverse is the inverse of the class. -/
@[simp]
theorem mk_inv (f : Cocycle G A) : mk f⁻¹ = (mk f)⁻¹ :=
  (lift_mk (fun f ↦ mk f⁻¹) _ f).symm

/-- With commutative coefficients, `H¹(G, A)` is a commutative group, with neutral element the
base point. -/
instance instCommGroup : CommGroup (NonabelianH1 G A) where
  mul_assoc x y z := by
    induction x using induction_on; induction y using induction_on; induction z using induction_on
    simp only [← mk_mul, mul_assoc]
  one_mul x := by
    induction x using induction_on
    rw [← mk_one, ← mk_mul, one_mul]
  mul_one x := by
    induction x using induction_on
    rw [← mk_one, ← mk_mul, mul_one]
  inv_mul_cancel x := by
    induction x using induction_on
    rw [← mk_inv, ← mk_mul, inv_mul_cancel, mk_one]
  mul_comm x y := by
    induction x using induction_on; induction y using induction_on
    rw [← mk_mul, ← mk_mul, mul_comm]

variable (G A) in
/-- The projection from cocycles with commutative coefficients to their classes, as a
homomorphism. -/
def mkHom : Cocycle G A →* NonabelianH1 G A where
  toFun := mk
  map_one' := mk_one
  map_mul' := mk_mul

@[simp]
theorem mkHom_apply (f : Cocycle G A) : mkHom G A f = mk f :=
  (rfl)

section Map

variable {G' A' : Type*} [Group G'] [TopologicalSpace G'] [CommGroup A'] [TopologicalSpace A']
  [IsTopologicalGroup A'] [MulDistribMulAction G' A']

/-- A compatible pair with commutative coefficients maps products of cocycles to products. -/
@[simp]
protected theorem Cocycle.map_mul (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (f f' : Cocycle G A) :
    (f * f').map ψ φ h = f.map ψ φ h * f'.map ψ φ h :=
  ext fun g ↦ by simp

/-- The map of cocycles induced by a compatible pair with commutative coefficients, as a
homomorphism. -/
def Cocycle.mapHom (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) : Cocycle G A →* Cocycle G' A' where
  toFun := Cocycle.map ψ φ h
  map_one' := Cocycle.map_one ψ φ h
  map_mul' := Cocycle.map_mul ψ φ h

@[simp]
theorem Cocycle.mapHom_apply (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (f : Cocycle G A) :
    Cocycle.mapHom ψ φ h f = f.map ψ φ h :=
  (rfl)

/-- A compatible pair with commutative coefficients maps products of classes to products. -/
@[simp]
protected theorem map_mul (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (x y : NonabelianH1 G A) :
    map ψ φ h (x * y) = map ψ φ h x * map ψ φ h y := by
  induction x using induction_on with | mk f =>
  induction y using induction_on with | mk f' =>
  rw [← mk_mul, map_mk, map_mk, map_mk, Cocycle.map_mul, mk_mul]

/-- The map `H¹(G, A) → H¹(G', A')` induced by a compatible pair with commutative coefficients, as a
homomorphism. -/
def mapHom (ψ : G' →ₜ* G) (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) :
    NonabelianH1 G A →* NonabelianH1 G' A' where
  toFun := map ψ φ h
  map_one' := map_one ψ φ h
  map_mul' := NonabelianH1.map_mul ψ φ h

@[simp]
theorem mapHom_apply (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (x : NonabelianH1 G A) :
    mapHom ψ φ h x = map ψ φ h x :=
  (rfl)

end Map

/-- **`H¹(G, A)` is killed by `Nat.card G`** for commutative coefficients. When `G` is infinite,
`Nat.card G = 0`. The additive form is `ContCohomology.natCard_nsmul_H1_eq_zero`; here the action
need not be continuous. -/
theorem pow_natCard_eq_one (x : NonabelianH1 G A) : x ^ Nat.card G = 1 := by
  cases finite_or_infinite G with
  | inl _ =>
    cases nonempty_fintype G
    induction x using induction_on with | mk f =>
    rw [← mkHom_apply, ← map_pow, mkHom_apply, mk_eq_one_iff]
    -- The product of the cocycle identity over `G` shows that `f ^ Nat.card G` is a coboundary.
    refine ⟨(∏ h, f h)⁻¹, fun g ↦ ?_⟩
    have h : ∏ h, f h = f g ^ Nat.card G * g • ∏ h, f h := by
      refine (Equiv.prod_comp (Equiv.mulLeft g) f).symm.trans ?_
      simp [f.apply_mul, Finset.prod_mul_distrib, Finset.smul_prod', Nat.card_eq_fintype_card]
    rw [Cocycle.pow_apply, inv_inv, smul_inv', eq_mul_inv_iff_mul_eq]
    exact h.symm
  | inr _ => rw [Nat.card_eq_zero_of_infinite, pow_zero]

/-- For compact `G` and discrete commutative coefficients, `H¹(G, A)` is a torsion group. -/
theorem isOfFinOrder [IsTopologicalGroup G] [CompactSpace G] [DiscreteTopology A]
    (x : NonabelianH1 G A) : IsOfFinOrder x := by
  obtain ⟨U, y, rfl⟩ := exists_mem_range_infl x
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  have hy : IsOfFinOrder y :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, pow_natCard_eq_one y⟩
  have hinfl : infl U.toSubgroup y = mapHom (QuotientTopGroup.mk U.toSubgroup)
      (ContinuousMonoidHom.subgroupSubtype _) (subgroupSubtype_quotientMk_smul U.toSubgroup) y := by
    induction y using induction_on with | mk f => rw [infl_mk, mapHom_apply, map_mk]
  rw [hinfl]
  exact MonoidHom.isOfFinOrder _ hy

end Group

end CommGroup

section Cocycles

variable (G M : Type*) [Group G] [TopologicalSpace G] [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]

/-- Read a continuous multiplicative cocycle with abelian coefficients additively. -/
def Cocycle.additiveEquiv : Cocycle G (Multiplicative M) ≃ ContCohomology.Z1 G M where
  toFun c := ⟨fun g ↦ (c g).toAdd, ContCohomology.mem_Z1_iff.mpr
    ⟨continuous_toAdd.comp c.continuous, fun g h ↦ by
      simpa only [toAdd_mul, toAdd_smul, add_comm] using congrArg toAdd (c.apply_mul g h)⟩⟩
  invFun c :=
    { toFun := fun g ↦ ofAdd (c.val g)
      continuous_toFun := continuous_ofAdd.comp (ContCohomology.mem_Z1_iff.mp c.property).1
      map_mul' g h := by
        apply toAdd.injective
        simpa only [toAdd_ofAdd, toAdd_mul, toAdd_smul, add_comm] using
          (ContCohomology.mem_Z1_iff.mp c.property).2 g h }
  left_inv c := Cocycle.ext fun _ ↦ ofAdd_toAdd _
  right_inv c := Subtype.ext (funext fun _ ↦ toAdd_ofAdd _)

variable {G M}

@[simp]
theorem Cocycle.additiveEquiv_apply (c : Cocycle G (Multiplicative M)) (g : G) :
    (additiveEquiv G M c : G → M) g = (c g).toAdd :=
  (rfl)

@[simp]
theorem Cocycle.additiveEquiv_symm_apply (c : ContCohomology.Z1 G M) (g : G) :
    (additiveEquiv G M).symm c g = ofAdd (c.val g) :=
  (rfl)

@[simp]
theorem Cocycle.additiveEquiv_one :
    additiveEquiv G M (1 : Cocycle G (Multiplicative M)) = 0 :=
  Subtype.ext (funext fun _ ↦ toAdd_one)

/-- Gauge translation in multiplicative notation adds an additive coboundary. -/
theorem Cocycle.additiveEquiv_twist [ContinuousSMul G M]
    (c : Cocycle G (Multiplicative M)) (a : Multiplicative M) :
    (additiveEquiv G M (c.twist a) : G → M) =
      (additiveEquiv G M c : G → M) + ContCohomology.d0 G M a.toAdd := by
  ext g
  simp [ContCohomology.d0_apply, add_comm, add_left_comm, sub_eq_add_neg]

/-- The gauge relation is precisely equality of the additive cohomology classes. -/
theorem Cocycle.equiv_iff_H1pi_additiveEquiv_eq [ContinuousSMul G M]
    (c d : Cocycle G (Multiplicative M)) :
    c ≈ d ↔
      ContCohomology.H1pi G M (additiveEquiv G M c) =
        ContCohomology.H1pi G M (additiveEquiv G M d) := by
  simp only [ContCohomology.H1pi, QuotientAddGroup.mk'_apply]
  rw [equiv_iff_exists_twist_eq, ContCohomology.H1pi_eq_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [additiveEquiv_twist, sub_add_cancel_left, ← map_neg]
    exact ContCohomology.d0_mem_B1 _
  · intro h
    obtain ⟨m, hm⟩ := ContCohomology.mem_B1_iff.mp h
    replace hm : ContCohomology.d0 G M m = _ :=
      funext fun g ↦ (ContCohomology.d0_apply m g).trans (hm g)
    refine ⟨ofAdd (-m), (additiveEquiv G M).injective (Subtype.ext ?_)⟩
    rw [additiveEquiv_twist, toAdd_ofAdd, map_neg, hm, neg_sub, add_sub_cancel]

variable (G M)

/-- Continuous nonabelian `H¹` with abelian coefficients is the existing additive continuous
`H¹`, as a pointed set with neutral element corresponding to zero. -/
def additiveEquiv [ContinuousSMul G M] :
    NonabelianH1 G (Multiplicative M) ≃ ContCohomology.H1 G M where
  toFun := lift (fun c ↦ ContCohomology.H1pi G M (Cocycle.additiveEquiv G M c))
    (fun c d h ↦ (c.equiv_iff_H1pi_additiveEquiv_eq d).mp h)
  invFun := Quotient.lift (fun c ↦ mk ((Cocycle.additiveEquiv G M).symm c)) fun c d h ↦ by
    apply mk_eq_mk_iff.mpr
    apply (Cocycle.equiv_iff_H1pi_additiveEquiv_eq _ _).mpr
    simp only [Equiv.apply_symm_apply]
    exact Quotient.sound h
  left_inv c := by
    induction c using induction_on with | mk c =>
    simp only [lift_mk, ContCohomology.H1pi, QuotientAddGroup.mk'_apply,
      Quotient.lift_mk, Equiv.symm_apply_apply]
  right_inv c := by
    induction c using QuotientAddGroup.induction_on with | H c =>
    simp only [ContCohomology.H1pi, QuotientAddGroup.mk'_apply,
      Quotient.lift_mk, lift_mk, Equiv.apply_symm_apply]

variable {G M}

@[simp]
theorem additiveEquiv_mk [ContinuousSMul G M] (c : Cocycle G (Multiplicative M)) :
    additiveEquiv G M (mk c) = ContCohomology.H1pi G M (Cocycle.additiveEquiv G M c) :=
  lift_mk _ _ c

@[simp]
theorem additiveEquiv_symm_coe [ContinuousSMul G M] (c : ContCohomology.Z1 G M) :
    (additiveEquiv G M).symm (c : ContCohomology.H1 G M) =
      mk ((Cocycle.additiveEquiv G M).symm c) :=
  (rfl)

@[simp]
theorem additiveEquiv_one [ContinuousSMul G M] :
    additiveEquiv G M (1 : NonabelianH1 G (Multiplicative M)) = 0 := by
  rw [one_def, additiveEquiv_mk, Cocycle.additiveEquiv_one, map_zero]

@[simp]
theorem additiveEquiv_symm_zero [ContinuousSMul G M] :
    (additiveEquiv G M).symm 0 = 1 :=
  (additiveEquiv G M).symm_apply_eq.mpr additiveEquiv_one.symm

/-- The comparison with the additive `H¹` turns products into sums. -/
@[simp]
theorem additiveEquiv_mul [ContinuousSMul G M] (c d : NonabelianH1 G (Multiplicative M)) :
    additiveEquiv G M (c * d) = additiveEquiv G M c + additiveEquiv G M d := by
  induction c using induction_on with | mk f =>
  induction d using induction_on with | mk f' =>
  rw [← mk_mul, additiveEquiv_mk, additiveEquiv_mk, additiveEquiv_mk, ← map_add]
  exact congrArg _ (Subtype.ext (funext fun g ↦ by simp))

variable (G M) in
/-- `TauCeti.NonabelianH1.additiveEquiv` as an isomorphism of groups. -/
def additiveMulEquiv [ContinuousSMul G M] :
    NonabelianH1 G (Multiplicative M) ≃* Multiplicative (ContCohomology.H1 G M) where
  toEquiv := (additiveEquiv G M).trans ofAdd
  map_mul' c d := congrArg ofAdd (additiveEquiv_mul c d)

@[simp]
theorem additiveMulEquiv_apply [ContinuousSMul G M] (c : NonabelianH1 G (Multiplicative M)) :
    additiveMulEquiv G M c = ofAdd (additiveEquiv G M c) :=
  (rfl)

@[simp]
theorem additiveMulEquiv_symm_apply [ContinuousSMul G M]
    (x : Multiplicative (ContCohomology.H1 G M)) :
    (additiveMulEquiv G M).symm x = (additiveEquiv G M).symm x.toAdd :=
  (rfl)

/-- A class is the base point exactly when its image in the additive `H¹` is `0`. -/
@[simp]
theorem additiveEquiv_eq_zero_iff [ContinuousSMul G M] {c : NonabelianH1 G (Multiplicative M)} :
    additiveEquiv G M c = 0 ↔ c = 1 := by
  rw [← additiveEquiv_one, (additiveEquiv G M).apply_eq_iff_eq]

section Map

variable {G' N : Type*} [Group G'] [TopologicalSpace G'] [AddCommGroup N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [DistribMulAction G' N] [ContinuousSMul G' N]

/-- **Naturality of the comparison**: it intertwines the map induced by a compatible pair on
nonabelian `H¹` with the explicit pullback `ContCohomology.explicitMap1` on additive `H¹`. -/
theorem additiveEquiv_map [ContinuousSMul G M] (ψ : G' →ₜ* G) (φ : M →ₜ+ N)
    (h : ∀ (g : G') (m : M), φ (ψ g • m) = g • φ m) (c : NonabelianH1 G (Multiplicative M)) :
    additiveEquiv G' N (map ψ φ.toMultiplicative (φ.toMultiplicative_map_smul ψ h) c) =
      ContCohomology.explicitMap1 G M G' N ψ φ φ.continuous h (additiveEquiv G M c) := by
  induction c using induction_on with | mk f =>
  simp only [map_mk, additiveEquiv_mk, ContCohomology.H1pi, QuotientAddGroup.mk'_apply,
    ContCohomology.explicitMap1_mk]
  congr 1
  ext g
  simp [ContCohomology.cocyclesMap1_apply]

end Map

end Cocycles

variable (G M : Type*) [Monoid G] [AddCommGroup M] [DistribMulAction G M]

/-- The multiplicative and additive invariant subgroups agree under the change of notation. -/
def fixedPointsAdditiveEquiv :
    FixedPoints.subgroup G (Multiplicative M) ≃* Multiplicative (ContCohomology.H0 G M) where
  toFun a := ofAdd ⟨a.val.toAdd, fun g ↦ congrArg toAdd (a.property g)⟩
  invFun a := ⟨ofAdd a.toAdd.val, fun g ↦ congrArg ofAdd (a.toAdd.property g)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem fixedPointsAdditiveEquiv_apply (a : FixedPoints.subgroup G (Multiplicative M)) :
    (fixedPointsAdditiveEquiv G M a).toAdd.val = a.val.toAdd :=
  (rfl)

@[simp]
theorem fixedPointsAdditiveEquiv_symm_apply (a : Multiplicative (ContCohomology.H0 G M)) :
    ((fixedPointsAdditiveEquiv G M).symm a).val = ofAdd a.toAdd.val :=
  (rfl)

/-- `TauCeti.NonabelianH1.fixedPointsAdditiveEquiv` is a homeomorphism for the subspace
topologies, so it identifies the two fixed subgroups as topological groups. -/
def fixedPointsAdditiveContinuousMulEquiv [TopologicalSpace M] :
    FixedPoints.subgroup G (Multiplicative M) ≃ₜ* Multiplicative (ContCohomology.H0 G M) where
  __ := fixedPointsAdditiveEquiv G M
  continuous_toFun := continuous_ofAdd.comp
    ((continuous_toAdd.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun :=
    (continuous_ofAdd.comp (continuous_subtypeVal.comp continuous_toAdd)).subtype_mk _

@[simp]
theorem fixedPointsAdditiveContinuousMulEquiv_apply [TopologicalSpace M]
    (a : FixedPoints.subgroup G (Multiplicative M)) :
    fixedPointsAdditiveContinuousMulEquiv G M a = fixedPointsAdditiveEquiv G M a :=
  (rfl)

@[simp]
theorem fixedPointsAdditiveContinuousMulEquiv_symm_apply [TopologicalSpace M]
    (a : Multiplicative (ContCohomology.H0 G M)) :
    (fixedPointsAdditiveContinuousMulEquiv G M).symm a = (fixedPointsAdditiveEquiv G M).symm a :=
  (rfl)

end TauCeti.NonabelianH1
