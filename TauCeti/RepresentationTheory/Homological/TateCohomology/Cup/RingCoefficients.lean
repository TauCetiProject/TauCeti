/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedComm
public import TauCeti.RepresentationTheory.Rep.Trivial.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Functoriality

/-!
# The Tate cohomology ring of an algebra with trivial action

Let `G` be a finite group, `k` a commutative ring and `R` a `k`-algebra, on which `G` acts
trivially. Multiplication `R ⊗ R → R` is a morphism of representations (`Rep.trivialMul`, in
`TauCeti/RepresentationTheory/Rep/Trivial/Basic.lean`), and the Tate cup product followed by it
is the product

`Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥ^(p+q)(G, R)` (`TauCeti.TateCohomology.cupMul`)

in all integer bidegrees. It has the class of `1` in degree zero
(`TauCeti.TateCohomology.trivialOne`) as a two-sided unit
(`TauCeti.TateCohomology.cupMul_trivialOne`, `TauCeti.TateCohomology.trivialOne_cupMul`) and it
is associative (`TauCeti.TateCohomology.cupMul_assoc`), because the cup product is associative
and multiplication of `R` is unital and associative. For commutative `R` it is graded commutative
(`TauCeti.TateCohomology.cupMul_comm`); in particular, when moreover `2` is a unit of `R`, a class
of odd degree has square zero (`TauCeti.TateCohomology.cupMul_self_eq_zero`).

An isomorphism `e : G ≃* H` of finite groups, paired with the identity of `R`, induces maps
`Ĥʳ(G, R) → Ĥʳ(H, R)` which preserve the unit and the products
(`TauCeti.TateCohomology.map_trivialOne`, `TauCeti.TateCohomology.map_cupMul`).

## Main definitions

* `TauCeti.TateCohomology.cupMul`: the product `Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥ^(p+q)(G, R)`.

## Main results

* `TauCeti.TateCohomology.cupMul_trivialOne`, `TauCeti.TateCohomology.trivialOne_cupMul`: the
  class of `1` is a two-sided unit.
* `TauCeti.TateCohomology.cupMul_assoc`: the product is associative.
* `TauCeti.TateCohomology.cupMul_comm`: for commutative `R` the product is graded commutative,
  `x y = (-1)^(p q) y x`.
* `TauCeti.TateCohomology.cupMul_self_eq_zero`: if `2` is a unit of `R`, then `x x = 0` for `x`
  of odd degree.
* `TauCeti.TateCohomology.map_cupMul`: the product is natural along isomorphisms of groups.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §5.
* E. Artin and J. Tate, *Class Field Theory*, Preliminaries §2.
-/

public noncomputable section

universe u

open CategoryTheory

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (R : Type u) [Ring R] [Algebra k R]

/-- **The product of Tate cohomology with coefficients in a `k`-algebra** `R` with the trivial
action, `Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥʳ(G, R)` for `p + q = r`: the cup product
`Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥʳ(G, R ⊗ R)` followed by multiplication `R ⊗ R → R`. -/
def cupMul (p q r : ℤ) (h : p + q = r) :
    tateCohomology (Rep.trivial k G R) p →ₗ[k] tateCohomology (Rep.trivial k G R) q →ₗ[k]
      tateCohomology (Rep.trivial k G R) r :=
  (cup _ _ p q r h).compr₂ ((tateCohomologyFunctor r).map (Rep.trivialMul k G R)).hom

variable {R}

/-- `cupMul` is the cup product followed by multiplication of the coefficients. -/
theorem cupMul_apply {p q r : ℤ} (h : p + q = r) (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    cupMul R p q r h x y =
      (tateCohomologyFunctor r).map (Rep.trivialMul k G R) (cup _ _ p q r h x y) :=
  (rfl)

/-- `cupMul` is additive in the first factor, in particular for integer multiples. -/
theorem cupMul_zsmul_left {p q r : ℤ} (h : p + q = r) (m : ℤ)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    cupMul R p q r h (m • x) y = m • cupMul R p q r h x y :=
  map_zsmul ((cupMul R p q r h).flip y) m x

/-- `cupMul` is additive in the second factor, in particular for integer multiples. -/
theorem cupMul_zsmul_right {p q r : ℤ} (h : p + q = r) (m : ℤ)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    cupMul R p q r h x (m • y) = m • cupMul R p q r h x y :=
  map_zsmul (cupMul R p q r h x) m y

/-- The class of `1` is a right unit of `cupMul`. -/
@[simp]
theorem cupMul_trivialOne {p : ℤ} (h : p + 0 = p) (x : tateCohomology (Rep.trivial k G R) p) :
    cupMul R p 0 p h x (trivialOne R) = x := by
  rw [cupMul_apply, cup_zero_right, trivialOne_def, cupH0_H0π, ← ModuleCat.comp_apply,
    ← Functor.map_comp, Rep.tensorInvariant_one_trivialMul, CategoryTheory.Functor.map_id,
    ModuleCat.id_apply]

/-- The class of `1` is a left unit of `cupMul`. -/
@[simp]
theorem trivialOne_cupMul {q : ℤ} (h : 0 + q = q) (x : tateCohomology (Rep.trivial k G R) q) :
    cupMul R 0 q q h (trivialOne R) x = x := by
  rw [cupMul_apply, cup_zero_left, trivialOne_def, cup0H_H0π, ← ModuleCat.comp_apply,
    ← Functor.map_comp, Category.assoc, Rep.tensorInvariant_one_braiding_trivialMul,
    CategoryTheory.Functor.map_id, ModuleCat.id_apply]

/-- **Associativity of `cupMul`**: `(x y) z = x (y z)` for classes `x`, `y`, `z` of any integer
degrees. -/
theorem cupMul_assoc {p q s r₁ r₂ r : ℤ} (h₁ : p + q = r₁) (h₂ : q + s = r₂) (h : r₁ + s = r)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q)
    (z : tateCohomology (Rep.trivial k G R) s) :
    cupMul R r₁ s r h (cupMul R p q r₁ h₁ x y) z =
      cupMul R p r₂ r (by omega) x (cupMul R q s r₂ h₂ y z) := by
  rw [cupMul_apply, cupMul_apply, cup_map_left, ← ModuleCat.comp_apply, ← Functor.map_comp,
    Rep.whiskerRight_trivialMul_trivialMul, Functor.map_comp, ModuleCat.comp_apply, cup_assoc,
    Functor.map_comp, ModuleCat.comp_apply, ← cup_map_right, cupMul_apply, cupMul_apply]

section ChangeOfGroup

variable {H : Type u} [Group H] [Fintype H]

/-- An isomorphism of finite groups, paired with the identity of `R`, preserves the unit
`1 ∈ Ĥ⁰`. -/
@[simp]
theorem map_trivialOne (e : G ≃* H) :
    TateCohomology.map e (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes 0
      (trivialOne R) = trivialOne R := by
  rw [trivialOne_def, trivialOne_def, H0π_comp_map_apply]
  refine congrArg (H0π _) (Subtype.ext ((mapInvariants_apply_coe _ _ _).trans ?_))
  exact LinearMap.congr_fun (Representation.IsIntertwiningMap.toRes_hom_toLinearMap
    (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H))) (1 : R)

/-- **`cupMul` is natural along isomorphisms of finite groups**: an isomorphism `e : G ≃* H`,
paired with the identity of `R`, carries `x y` to the product of the images of `x` and `y`. -/
@[simp]
theorem map_cupMul (e : G ≃* H) {p q r : ℤ} (h : p + q = r)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    TateCohomology.map e (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes r
        (cupMul R p q r h x y) =
      cupMul R p q r h
        (TateCohomology.map e (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes p x)
        (TateCohomology.map e
          (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes q y) := by
  have hR := Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)
  rw [cupMul_apply, cupMul_apply, ← map_cup_toRes hR hR, ← ModuleCat.comp_apply,
    ← ModuleCat.comp_apply, tateCohomologyFunctor_map_comp_map_toRes (hR.tensor hR) hR
      (Rep.trivialMul k G R) (Rep.trivialMul k H R) (TensorProduct.ext' fun a b ↦ by simp)]

end ChangeOfGroup

section CommRing

variable {R : Type u} [CommRing R] [Algebra k R]

/-- **Graded commutativity of `cupMul`** for a commutative algebra `R`: for `x` of degree `p` and
`y` of degree `q`, `x y = (-1)^(p q) y x`. -/
theorem cupMul_comm {p q r : ℤ} (h : p + q = r) (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    cupMul R p q r h x y = (p * q).negOnePow • cupMul R q p r (by omega) y x := by
  rw [cupMul_apply, ← Rep.braiding_hom_trivialMul, Functor.map_comp, ModuleCat.comp_apply,
    cup_gradedComm, Units.smul_def, map_zsmul, cupMul_apply, Units.smul_def]

/-- **Odd classes square to zero** when `2` is a unit of the coefficients: `x x = 0` for every
class `x` of odd degree. -/
theorem cupMul_self_eq_zero (h2 : IsUnit (2 : R)) {p r : ℤ} (hp : Odd p) (h : p + p = r)
    (x : tateCohomology (Rep.trivial k G R) p) : cupMul R p p r h x x = 0 := by
  -- Graded commutativity gives `x x = -x x`, so `2 • x x = 0`; `2` acts bijectively on `R`,
  -- hence on its Tate cohomology.
  have hneg : cupMul R p p r h x x = -cupMul R p p r h x x := by
    conv_lhs => rw [cupMul_comm]
    rw [Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul]
  refine (smul_bijective (2 : k) (Rep.trivial k G R) ?_ r).1 ?_
  · simpa only [two_smul, smul_eq_mul, two_mul] using h2.smul_bijective (β := R)
  · beta_reduce
    rw [smul_zero, two_smul]
    nth_rewrite 2 [hneg]
    exact add_neg_cancel _

end CommRing

end TauCeti.TateCohomology
