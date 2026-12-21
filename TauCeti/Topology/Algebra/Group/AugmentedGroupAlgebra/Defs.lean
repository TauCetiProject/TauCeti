/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Definitions for the augmented group algebra

Let `G` be a topological group, `U ≤ G` a compact open subgroup, and `R` a commutative ring.
This file defines the underlying additive group of the **augmented group algebra**
`TauCeti.augmentedGroupAlgebra R U`, realized as functions `f : G → R[[U]]` transforming by
`f (g * u) = u⁻¹ * f g` under right multiplication by `u ∈ U` and supported on finitely many
left cosets `g U` in `G ⧸ U`. It develops the elementary tensors `tmul R U g x` (`g ⊗ x`),
the `AddCommGroup` structure, the finite coset decomposition `eq_finsum_tmul`, the additive
extensionality and induction principles `addMonoidHom_ext` and `induction_on`, and the universal
additive lift `liftAddMonoidHom`. The associative `R`-algebra structure and `R`-linear lift
`liftLinear` are constructed in `TauCeti.Topology.Algebra.Group.AugmentedGroupAlgebra.Basic`.

## Main definitions

* `TauCeti.augmentedGroupAlgebra R U`: the carrier of `R⟨G, U⟩ = R[G] ⊗_{R[U]} R[[U]]`.
* `TauCeti.augmentedGroupAlgebra.coeff`: the `R[[U]]`-valued coefficient function of an element.
* `TauCeti.augmentedGroupAlgebra.coeffAddMonoidHom`: coefficient evaluation at a fixed `k : G` as
  an additive homomorphism.
* `TauCeti.augmentedGroupAlgebra.cosetSupport`: the finite set of left cosets `g U` where an
  element is nonzero.
* `TauCeti.augmentedGroupAlgebra.tmul`: the elementary tensor `g ⊗ x` supported on `g U`.
* `TauCeti.augmentedGroupAlgebra.liftAddMonoidHom`: the universal property for additive maps out
  of `R⟨G, U⟩`.

## Main results

* `TauCeti.augmentedGroupAlgebra.ext`: two elements with the same coefficients are equal.
* `TauCeti.augmentedGroupAlgebra.tmul_mul_mem`: the balancing relation `(g * u) ⊗ x = g ⊗ (u * x)`.
* `TauCeti.augmentedGroupAlgebra.eq_finsum_tmul`,
  `TauCeti.augmentedGroupAlgebra.addMonoidHom_ext`: every element is a finite sum of elementary
  tensors, so additive homomorphisms are determined on elementary tensors.

## References

* J. Kohlhaase, *Smooth duality in natural characteristic*, Adv. Math. 317 (2017), 1–49.
* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, §3 (Proposition 3.2, due to Kohlhaase).
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.1, p. 10.
-/

public section

namespace TauCeti

open Function
open scoped Pointwise

universe u v

namespace augmentedGroupAlgebra

/-- The carrier of the augmented group algebra `R⟨G, U⟩`: functions `G → R[[U]]` transforming
by `f (g * u) = u⁻¹ * f g` under right multiplication by `u ∈ U` and supported on finitely many
left cosets in `G ⧸ U`. Private; consumers use `augmentedGroupAlgebra`, `coeff`, `mk`, and `ext`. -/
private structure Carrier (R : Type u) [CommRing R] {G : Type v} [Group G]
    [TopologicalSpace G] (U : CompactOpenSubgroup G) : Type (max u v) where
  toFun : G → completedGroupAlgebra R U.toSubgroup
  map_mul_mem' : ∀ (g : G) (u : U.toSubgroup),
    toFun (g * u) = completedGroupAlgebra.of R U.toSubgroup u⁻¹ * toFun g
  finite_cosetSupport' :
    ({q : G ⧸ U.toSubgroup | ∃ g : G, (g : G ⧸ U.toSubgroup) = q ∧ toFun g ≠ 0}).Finite

end augmentedGroupAlgebra

/-- The **augmented group algebra** `R⟨G, U⟩ = R[G] ⊗_{R[U]} R[[U]]` of a topological group `G`
relative to a compact open subgroup `U` over a commutative ring `R`. -/
def augmentedGroupAlgebra (R : Type u) [CommRing R] {G : Type v} [Group G] [TopologicalSpace G]
    (U : CompactOpenSubgroup G) : Type (max u v) :=
  augmentedGroupAlgebra.Carrier R U

namespace augmentedGroupAlgebra

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [TopologicalSpace G]
  (U : CompactOpenSubgroup G)

section Basic

variable {R U}

/-- The `R[[U]]`-valued coefficient of `f : R⟨G, U⟩` at `g : G`. -/
noncomputable def coeff (f : augmentedGroupAlgebra R U) (g : G) :
    completedGroupAlgebra R U.toSubgroup :=
  f.toFun g

/-- Right multiplication of the argument by `u ∈ U` multiplies the coefficient on the left by
`u⁻¹`. -/
theorem coeff_mul_mem (f : augmentedGroupAlgebra R U) (g : G) (u : U.toSubgroup) :
    coeff f (g * u) = completedGroupAlgebra.of R U.toSubgroup u⁻¹ * coeff f g :=
  f.map_mul_mem' g u

/-- The set of left cosets `g U` in `G ⧸ U` on which `f` is nonzero. -/
noncomputable def cosetSupport (f : augmentedGroupAlgebra R U) : Set (G ⧸ U.toSubgroup) :=
  {q | ∃ g : G, (g : G ⧸ U.toSubgroup) = q ∧ coeff f g ≠ 0}

/-- Every element of `R⟨G, U⟩` has finite coset support. -/
theorem finite_cosetSupport (f : augmentedGroupAlgebra R U) : (cosetSupport f).Finite :=
  f.finite_cosetSupport'

/-- A coset `g U` lies in the support of `f` if and only if `coeff f g ≠ 0`. -/
theorem mk_mem_cosetSupport_iff (f : augmentedGroupAlgebra R U) (g : G) :
    (g : G ⧸ U.toSubgroup) ∈ cosetSupport f ↔ coeff f g ≠ 0 := by
  refine ⟨?_, fun hg ↦ ⟨g, rfl, hg⟩⟩
  rintro ⟨g', hq, hg'⟩
  obtain ⟨u, hu⟩ : ∃ u : U.toSubgroup, g = g' * u := by
    have hmem : g'⁻¹ * g ∈ U.toSubgroup := QuotientGroup.eq.mp hq
    exact ⟨⟨g'⁻¹ * g, hmem⟩, by simp⟩
  rw [hu, coeff_mul_mem]
  intro hz
  apply hg'
  have h1 := congrArg (completedGroupAlgebra.of R U.toSubgroup u * ·) hz
  simpa [← mul_assoc, ← map_mul] using h1

/-- Two elements of `R⟨G, U⟩` with the same coefficients at all `g : G` are equal. -/
@[ext]
theorem ext {f₁ f₂ : augmentedGroupAlgebra R U} (h : ∀ g : G, coeff f₁ g = coeff f₂ g) :
    f₁ = f₂ := by
  cases f₁
  cases f₂
  congr 1
  exact funext h

/-- Construct an element of `R⟨G, U⟩` from a `U`-equivariant function `G → R[[U]]` with finite
coset support. -/
noncomputable def mk (f : G → completedGroupAlgebra R U.toSubgroup)
    (hmul : ∀ (g : G) (u : U.toSubgroup),
      f (g * u) = completedGroupAlgebra.of R U.toSubgroup u⁻¹ * f g)
    (hfin : ({q : G ⧸ U.toSubgroup | ∃ g : G, (g : G ⧸ U.toSubgroup) = q ∧ f g ≠ 0}).Finite) :
    augmentedGroupAlgebra R U :=
  ⟨f, hmul, hfin⟩

/-- The coefficient of `mk f hmul hfin` at `g` is `f g`. -/
@[simp]
theorem coeff_mk (f : G → completedGroupAlgebra R U.toSubgroup)
    (hmul : ∀ (g : G) (u : U.toSubgroup),
      f (g * u) = completedGroupAlgebra.of R U.toSubgroup u⁻¹ * f g)
    (hfin : ({q : G ⧸ U.toSubgroup | ∃ g : G, (g : G ⧸ U.toSubgroup) = q ∧ f g ≠ 0}).Finite)
    (g : G) : coeff (mk f hmul hfin) g = f g :=
  (rfl)

/-! ### Additive and scalar module structure -/

private noncomputable def zeroAux : augmentedGroupAlgebra R U :=
  mk (fun _ ↦ 0) (fun _ _ ↦ by simp) (by simp)

private theorem finite_cosetSupport_binop
    (op : completedGroupAlgebra R U.toSubgroup → completedGroupAlgebra R U.toSubgroup →
      completedGroupAlgebra R U.toSubgroup) (hop : op 0 0 = 0)
    (f₁ f₂ : augmentedGroupAlgebra R U) :
    ({q : G ⧸ U.toSubgroup |
      ∃ g : G, (g : G ⧸ U.toSubgroup) = q ∧ op (coeff f₁ g) (coeff f₂ g) ≠ 0}).Finite :=
  (f₁.finite_cosetSupport.union f₂.finite_cosetSupport).subset fun q ⟨g, hq, hg⟩ ↦ by
    by_cases h1 : coeff f₁ g = 0
    · right
      exact ⟨g, hq, fun h2 ↦ hg (by rw [h1, h2, hop])⟩
    · left
      exact ⟨g, hq, h1⟩

private noncomputable def addAux (f₁ f₂ : augmentedGroupAlgebra R U) : augmentedGroupAlgebra R U :=
  mk (fun g ↦ coeff f₁ g + coeff f₂ g)
    (fun g u ↦ by simp [coeff_mul_mem, mul_add])
    (finite_cosetSupport_binop (· + ·) (add_zero 0) f₁ f₂)

private noncomputable def negAux (f : augmentedGroupAlgebra R U) : augmentedGroupAlgebra R U :=
  mk (fun g ↦ -coeff f g)
    (fun g u ↦ by simp [coeff_mul_mem])
    (f.finite_cosetSupport.subset fun q ⟨g, hq, hg⟩ ↦ ⟨g, hq, by simpa using hg⟩)

private noncomputable def subAux (f₁ f₂ : augmentedGroupAlgebra R U) : augmentedGroupAlgebra R U :=
  mk (fun g ↦ coeff f₁ g - coeff f₂ g)
    (fun g u ↦ by simp [coeff_mul_mem, mul_sub])
    (finite_cosetSupport_binop (· - ·) (sub_zero 0) f₁ f₂)

private noncomputable def nsmulAux (n : ℕ) (f : augmentedGroupAlgebra R U) :
    augmentedGroupAlgebra R U :=
  @nsmulRec _ ⟨zeroAux⟩ ⟨addAux⟩ n f

private noncomputable def zsmulAux (n : ℤ) (f : augmentedGroupAlgebra R U) :
    augmentedGroupAlgebra R U :=
  @zsmulRec _ ⟨zeroAux⟩ ⟨addAux⟩ ⟨negAux⟩ (@nsmulRec _ ⟨zeroAux⟩ ⟨addAux⟩) n f

@[no_expose] noncomputable instance : AddCommGroup (augmentedGroupAlgebra R U) where
  zero := zeroAux
  add := addAux
  neg := negAux
  sub := subAux
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulAux
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulAux
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

@[simp] theorem coeff_zero (g : G) : coeff (0 : augmentedGroupAlgebra R U) g = 0 := (rfl)

@[simp]
theorem coeff_add (f₁ f₂ : augmentedGroupAlgebra R U) (g : G) :
    coeff (f₁ + f₂) g = coeff f₁ g + coeff f₂ g :=
  (rfl)

@[simp]
theorem coeff_neg (f : augmentedGroupAlgebra R U) (g : G) : coeff (-f) g = -coeff f g :=
  (rfl)

@[simp]
theorem coeff_sub (f₁ f₂ : augmentedGroupAlgebra R U) (g : G) :
    coeff (f₁ - f₂) g = coeff f₁ g - coeff f₂ g :=
  (rfl)

/-- Evaluation of the coefficient at `k : G` as an additive homomorphism `R⟨G, U⟩ →+ R[[U]]`. -/
noncomputable def coeffAddMonoidHom (k : G) :
    augmentedGroupAlgebra R U →+ completedGroupAlgebra R U.toSubgroup where
  toFun f := coeff f k
  map_zero' := coeff_zero k
  map_add' f₁ f₂ := coeff_add f₁ f₂ k

/-- `coeffAddMonoidHom k` evaluates the coefficient at `k`. -/
@[simp]
theorem coeffAddMonoidHom_apply (k : G) (f : augmentedGroupAlgebra R U) :
    coeffAddMonoidHom k f = coeff f k :=
  (rfl)

/-! ### Elementary tensors -/

variable (R U)

/-- The elementary tensor `g ⊗ x` in `R⟨G, U⟩`, supported on the single left coset `g U` with
value `x` at `g`. -/
noncomputable def tmul (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    augmentedGroupAlgebra R U :=
  letI := Classical.propDecidable
  mk (fun h ↦ if hh : h⁻¹ * g ∈ U then completedGroupAlgebra.of R U.toSubgroup ⟨h⁻¹ * g, hh⟩ * x
      else 0)
    (fun h u ↦ by
      have hmem : (h * u)⁻¹ * g ∈ U ↔ h⁻¹ * g ∈ U := by
        have : (h * u)⁻¹ * g = (u : G)⁻¹ * (h⁻¹ * g) := by group
        rw [this]
        exact U.toSubgroup.mul_mem_cancel_left (U.toSubgroup.inv_mem u.property)
      by_cases hh : h⁻¹ * g ∈ U
      · have hh' : (h * u)⁻¹ * g ∈ U := hmem.mpr hh
        rw [dite_eq_left hh', dite_eq_left hh, ← mul_assoc, ← map_mul]
        congr 2
        ext
        simp [mul_assoc]
      · have hh' : (h * u)⁻¹ * g ∉ U := mt hmem.mp hh
        rw [dite_eq_right hh', dite_eq_right hh, mul_zero])
    ((Set.finite_singleton (g : G ⧸ U.toSubgroup)).subset fun q ⟨h, hq, hh⟩ ↦ by
      by_cases hmem : h⁻¹ * g ∈ U
      · exact Set.mem_singleton_iff.mpr (((QuotientGroup.eq.mpr hmem).symm.trans hq).symm)
      · exact (hh (dite_eq_right hmem)).elim)

variable {R U}

/-- Coefficient of an elementary tensor `tmul R U g x` at `h : G`. -/
theorem coeff_tmul (g h : G) (x : completedGroupAlgebra R U.toSubgroup) [Decidable (h⁻¹ * g ∈ U)] :
    coeff (tmul R U g x) h =
      if hh : h⁻¹ * g ∈ U then completedGroupAlgebra.of R U.toSubgroup ⟨h⁻¹ * g, hh⟩ * x
      else 0 := by
  classical
  simp only [tmul, coeff_mk]
  split_ifs <;> rfl

/-- The coefficient of `tmul R U g x` at `g` itself is `x`. -/
@[simp]
theorem coeff_tmul_self (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    coeff (tmul R U g x) g = x := by
  classical
  rw [coeff_tmul, dite_eq_left (by simp)]
  have hone : (⟨g⁻¹ * g, by simp⟩ : U.toSubgroup) = 1 := Subtype.ext (inv_mul_cancel g)
  rw [hone, map_one, one_mul]

/-- The coefficient of `tmul R U g x` vanishes off the coset `g U`. -/
theorem coeff_tmul_of_notMem {g h : G} (hh : h⁻¹ * g ∉ U)
    (x : completedGroupAlgebra R U.toSubgroup) :
    coeff (tmul R U g x) h = 0 := by
  classical
  simp [coeff_tmul, hh]

/-- Shifting the group element in `tmul` on the left by `h` shifts the evaluation point by
`h⁻¹`. -/
theorem coeff_tmul_mul_left (h g k : G) (x : completedGroupAlgebra R U.toSubgroup) :
    coeff (tmul R U (h * g) x) k = coeff (tmul R U g x) (h⁻¹ * k) := by
  classical
  simp only [coeff_tmul]
  have hmem : k⁻¹ * (h * g) ∈ U ↔ (h⁻¹ * k)⁻¹ * g ∈ U := by
    have : k⁻¹ * (h * g) = (h⁻¹ * k)⁻¹ * g := by group
    rw [this]
  split_ifs with h1 h2 h2
  · congr 2
    exact Subtype.ext (by group)
  · exact (h2 (hmem.mp h1)).elim
  · exact (h1 (hmem.mpr h2)).elim
  · rfl

@[simp]
theorem tmul_zero (g : G) : tmul R U g (0 : completedGroupAlgebra R U.toSubgroup) = 0 := by
  classical
  ext h
  simp [coeff_tmul]

theorem tmul_add (g : G) (x y : completedGroupAlgebra R U.toSubgroup) :
    tmul R U g (x + y) = tmul R U g x + tmul R U g y := by
  classical
  ext h
  simp only [coeff_tmul, coeff_add]
  split_ifs <;> simp [mul_add]

/-- Negating the `R[[U]]` factor negates the elementary tensor. -/
@[simp]
theorem tmul_neg (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    tmul R U g (-x) = -tmul R U g x := by
  classical
  ext h
  simp only [coeff_tmul, coeff_neg]
  split_ifs <;> simp

/-- Elementary tensors preserve subtraction in the `R[[U]]` factor. -/
theorem tmul_sub (g : G) (x y : completedGroupAlgebra R U.toSubgroup) :
    tmul R U g (x - y) = tmul R U g x - tmul R U g y := by
  rw [sub_eq_add_neg, tmul_add, tmul_neg, ← sub_eq_add_neg]

/-- Balancing relation for `tmul`: `(g * u) ⊗ x = g ⊗ (u * x)` for `u ∈ U`. -/
theorem tmul_mul_mem (g : G) (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup) :
    tmul R U (g * u) x = tmul R U g (completedGroupAlgebra.of R U.toSubgroup u * x) := by
  classical
  refine ext fun h ↦ ?_
  have hmem : h⁻¹ * (g * u) ∈ U ↔ h⁻¹ * g ∈ U := by
    rw [← mul_assoc]
    exact U.toSubgroup.mul_mem_cancel_right u.property
  simp only [coeff_tmul]
  split_ifs with h1 h2 h2
  · have hEq : (⟨h⁻¹ * (g * u), h1⟩ : U.toSubgroup) = ⟨h⁻¹ * g, h2⟩ * u :=
      Subtype.ext (mul_assoc _ _ _).symm
    rw [hEq, map_mul, mul_assoc]
  · exact (h2 (hmem.mp h1)).elim
  · exact (h1 (hmem.mpr h2)).elim
  · rfl

/-! ### Additive lift and finite coset decomposition -/

/-- Additive universal property of `R⟨G, U⟩`: any `U`-balanced family of additive homomorphisms
`φ g : R[[U]] →+ M` lifts to an additive homomorphism `R⟨G, U⟩ →+ M` sending `tmul R U g x`
to `φ g x` (`liftAddMonoidHom_tmul`). -/
noncomputable def liftAddMonoidHom {M : Type*} [AddCommMonoid M]
    (φ : G → completedGroupAlgebra R U.toSubgroup →+ M)
    (hφ : ∀ (g : G) (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup),
      φ (g * u) x = φ g (completedGroupAlgebra.of R U.toSubgroup u * x)) :
    augmentedGroupAlgebra R U →+ M :=
  let liftAt (f : augmentedGroupAlgebra R U) (q : G ⧸ U.toSubgroup) : M :=
    Quotient.liftOn' q (fun g ↦ φ g (coeff f g)) fun g₁ g₂ hrel ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ U.toSubgroup := QuotientGroup.eq.mp (Quotient.sound hrel)
      let u : U.toSubgroup := ⟨g₁⁻¹ * g₂, hmem⟩
      have hg₂ : g₂ = g₁ * u := by simp [u]
      rw [hg₂, coeff_mul_mem, hφ g₁ u]
      congr 1
      simp [← mul_assoc, ← map_mul]
  have hfin (f : augmentedGroupAlgebra R U) :
      HasFiniteSupport (liftAt f) :=
    f.finite_cosetSupport.subset fun q hq ↦ by
      induction q using QuotientGroup.induction_on with | H g =>
      by_contra hnot
      have h0 : coeff f g = 0 := not_not.mp ((mk_mem_cosetSupport_iff f g).not.mp hnot)
      exact hq (by simp [liftAt, h0])
  { toFun f := ∑ᶠ q : G ⧸ U.toSubgroup, liftAt f q
    map_zero' := by
      have h0 : liftAt 0 = 0 := by
        ext q
        induction q using QuotientGroup.induction_on with | H g =>
        simp [liftAt]
      simp [h0]
    map_add' f₁ f₂ := by
      rw [← finsum_add_distrib (hfin f₁) (hfin f₂)]
      refine finsum_congr fun q ↦ ?_
      induction q using QuotientGroup.induction_on with | H g =>
      simp [liftAt] }

/-- Evaluating `liftAddMonoidHom` on an elementary tensor `tmul R U g x`. -/
@[simp]
theorem liftAddMonoidHom_tmul {M : Type*} [AddCommMonoid M]
    (φ : G → completedGroupAlgebra R U.toSubgroup →+ M)
    (hφ : ∀ (g : G) (u : U.toSubgroup) (x : completedGroupAlgebra R U.toSubgroup),
      φ (g * u) x = φ g (completedGroupAlgebra.of R U.toSubgroup u * x))
    (g : G) (x : completedGroupAlgebra R U.toSubgroup) :
    liftAddMonoidHom φ hφ (tmul R U g x) = φ g x := by
  rw [liftAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    finsum_eq_single _ (g : G ⧸ U.toSubgroup)]
  · simp
  · intro q hq
    induction q using QuotientGroup.induction_on with | H h =>
    have hnot : h⁻¹ * g ∉ U := fun hm ↦ hq (QuotientGroup.eq.mpr hm)
    simp [coeff_tmul_of_notMem hnot]

private theorem hasFiniteSupport_tmul_out (f : augmentedGroupAlgebra R U) :
    HasFiniteSupport fun q : G ⧸ U.toSubgroup ↦ tmul R U q.out (coeff f q.out) :=
  f.finite_cosetSupport.subset fun q hq ↦ by
    by_contra hnot
    have hq' : (q.out : G ⧸ U.toSubgroup) ∉ cosetSupport f := by
      simpa [QuotientGroup.out_eq'] using hnot
    have h0 : coeff f q.out = 0 := not_not.mp ((mk_mem_cosetSupport_iff f q.out).not.mp hq')
    exact hq (by simp [h0])

/-- Every element of `R⟨G, U⟩` is the finite sum over `G ⧸ U` of elementary tensors at coset
representatives. -/
theorem eq_finsum_tmul (f : augmentedGroupAlgebra R U) :
    f = ∑ᶠ q : G ⧸ U.toSubgroup, tmul R U q.out (coeff f q.out) := by
  have hfin := hasFiniteSupport_tmul_out f
  refine ext fun k ↦ ?_
  -- Use additive evaluation at `k` to commute `coeff · k` with `finsum`.
  rw [← coeffAddMonoidHom_apply k f,
    ← coeffAddMonoidHom_apply k (∑ᶠ q : G ⧸ U.toSubgroup, tmul R U q.out (coeff f q.out)),
    map_finsum (coeffAddMonoidHom k) hfin, finsum_eq_single _ (k : G ⧸ U.toSubgroup)]
  · rw [coeffAddMonoidHom_apply, coeffAddMonoidHom_apply]
    have hmem : k⁻¹ * (k : G ⧸ U.toSubgroup).out ∈ U.toSubgroup :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (k : G ⧸ U.toSubgroup)).symm
    let u : U.toSubgroup := ⟨k⁻¹ * (k : G ⧸ U.toSubgroup).out, hmem⟩
    have hout : (k : G ⧸ U.toSubgroup).out = k * u := by simp [u]
    rw [hout, tmul_mul_mem, coeff_tmul_self, coeff_mul_mem]
    simp [← mul_assoc, ← map_mul]
  · intro q hq
    have hnot : k⁻¹ * q.out ∉ U := fun hm ↦ hq <| by
      rw [← QuotientGroup.out_eq' q]
      exact (QuotientGroup.eq.mpr hm).symm
    rw [coeffAddMonoidHom_apply, coeff_tmul_of_notMem hnot]

/-- Two additive maps out of `R⟨G, U⟩` are equal if they agree on all elementary tensors
`tmul R U g x`. -/
@[ext high]
theorem addMonoidHom_ext {M : Type*} [AddCommMonoid M]
    {F₁ F₂ : augmentedGroupAlgebra R U →+ M}
    (h : ∀ g x, F₁ (tmul R U g x) = F₂ (tmul R U g x)) : F₁ = F₂ := by
  ext f
  have hfin := hasFiniteSupport_tmul_out f
  conv_lhs => rw [eq_finsum_tmul f]
  conv_rhs => rw [eq_finsum_tmul f]
  rw [map_finsum F₁ hfin, map_finsum F₂ hfin]
  exact finsum_congr fun q ↦ h q.out (coeff f q.out)

/-- Induction principle for `R⟨G, U⟩`: to prove a property closed under `0`, elementary tensors
`tmul R U g x`, and addition, it suffices to check those generators. -/
@[elab_as_elim]
theorem induction_on {motive : augmentedGroupAlgebra R U → Prop} (f : augmentedGroupAlgebra R U)
    (zero : motive 0) (tmul : ∀ g x, motive (tmul R U g x))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive f := by
  classical
  rw [eq_finsum_tmul f, finsum_eq_sum _ (hasFiniteSupport_tmul_out f)]
  exact Finset.sum_induction _ _ add zero fun q _ ↦ tmul q.out (coeff f q.out)

end Basic

end augmentedGroupAlgebra

end TauCeti
