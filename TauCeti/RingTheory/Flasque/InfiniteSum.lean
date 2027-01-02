/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.RingTheory.Flasque.Basic
import TauCeti.LinearAlgebra.FreeModule.RegularRightModule

/-!
# Infinite sum rings

An *infinite sum ring* is a ring `R` with elements `a₀, a₁, b₀, b₁` such that `a₀ b₀ = a₁ b₁ = 1`
and `b₀ a₀ + b₁ a₁ = 1`, and with a ring endomorphism `r ↦ r^∞` such that
`b₀ r a₀ + b₁ r^∞ a₁ = r^∞`. So `r ⊕ s = b₀ r a₀ + b₁ s a₁` is a direct sum operation inside `R`,
and `r^∞` is an infinite sum `r ⊕ r ⊕ ⋯`. Such a ring is flasque
(`TauCeti.InfiniteSumData.isFlasqueRing`): the bimodule is `R` as a right module, on which `r` acts
from the left as multiplication by `r^∞`, and the isomorphism `R × R ≃ R` is
`(x, m) ↦ b₀ x + b₁ m`.

The basic example is the endomorphism ring of a module that is isomorphic to a countable direct sum
of copies of itself. Infinite sum data passes to subrings that contain the four elements and are
stable under `r ↦ r^∞`, and to algebras of additive monoids, in particular to polynomial and Laurent
polynomial rings.

## Main definitions

* `TauCeti.InfiniteSumData R`: the data above on a ring `R`.
* `TauCeti.InfiniteSumData.restrict` and `TauCeti.InfiniteSumData.addMonoidAlgebra`: infinite sum
  data on subrings and on the algebras `R[M]` of additive monoids.
* `TauCeti.InfiniteSumData.flasqueData`: infinite sum rings are flasque.
* `TauCeti.InfiniteSumData.ofFinsuppEquiv`: infinite sum data on `End(V)` from `V^(ℕ) ≃ V`.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter II, Example 2.1.3, p. 69.
* J. B. Wagoner, *Delooping classifying spaces in algebraic K-theory*, Topology 11 (1972),
  349--370, for infinite sum rings.
-/

public section

universe u

open MulOpposite

namespace TauCeti

/-- **Infinite sum data** on a ring `R`. The elements `a₀, a₁, b₀, b₁` with `a₀ b₀ = a₁ b₁ = 1` and
`b₀ a₀ + b₁ a₁ = 1` (`TauCeti.InfiniteSumData.b₀_mul_a₀_add_b₁_mul_a₁`) make `R` into a sum ring,
with sum `r ⊕ s = b₀ r a₀ + b₁ s a₁`, and the ring endomorphism `infty : r ↦ r^∞` satisfies
`r ⊕ r^∞ = r^∞`. -/
structure InfiniteSumData (R : Type*) [Ring R] where
  /-- The projection onto the first summand. -/
  a₀ : R
  /-- The projection onto the second summand. -/
  a₁ : R
  /-- The inclusion of the first summand. -/
  b₀ : R
  /-- The inclusion of the second summand. -/
  b₁ : R
  /-- The infinite sum `r ↦ r ⊕ r ⊕ ⋯`. -/
  infty : R →+* R
  /-- The first inclusion is split by the first projection. -/
  a₀_mul_b₀ : a₀ * b₀ = 1
  /-- The second inclusion is split by the second projection. -/
  a₁_mul_b₁ : a₁ * b₁ = 1
  /-- `r ⊕ r^∞ = r^∞`. -/
  add_infty (r : R) : b₀ * r * a₀ + b₁ * infty r * a₁ = infty r

namespace InfiniteSumData

attribute [simp] a₀_mul_b₀ a₁_mul_b₁

section Ring

variable {R : Type*} [Ring R] (D : InfiniteSumData R)

/-- The two summands exhaust `R`: this is `1 ⊕ 1^∞ = 1^∞`. -/
theorem b₀_mul_a₀_add_b₁_mul_a₁ : D.b₀ * D.a₀ + D.b₁ * D.a₁ = 1 := by
  simpa using D.add_infty 1

@[simp]
theorem a₀_mul_b₁ : D.a₀ * D.b₁ = 0 := by
  have h : D.a₀ * (D.b₀ * D.a₀ + D.b₁ * D.a₁) * D.b₁ = D.a₀ * D.b₁ := by
    rw [b₀_mul_a₀_add_b₁_mul_a₁, mul_one]
  rw [mul_add, add_mul, ← mul_assoc, a₀_mul_b₀, one_mul, ← mul_assoc, mul_assoc _ D.a₁, a₁_mul_b₁,
    mul_one] at h
  simpa using h

@[simp]
theorem a₁_mul_b₀ : D.a₁ * D.b₀ = 0 := by
  have h : D.a₁ * (D.b₀ * D.a₀ + D.b₁ * D.a₁) * D.b₀ = D.a₁ * D.b₀ := by
    rw [b₀_mul_a₀_add_b₁_mul_a₁, mul_one]
  rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, a₁_mul_b₁, one_mul, mul_assoc _ D.a₀, a₀_mul_b₀,
    mul_one] at h
  simpa using h

/-- `r^∞` restricts to `r` on the first summand. -/
theorem infty_mul_b₀ (r : R) : D.infty r * D.b₀ = D.b₀ * r := by
  rw [← D.add_infty r]
  simp [add_mul, mul_assoc]

/-- `r^∞` restricts to `r^∞` on the second summand. -/
theorem infty_mul_b₁ (r : R) : D.infty r * D.b₁ = D.b₁ * D.infty r := by
  conv_lhs => rw [← D.add_infty r]
  simp [add_mul, mul_assoc]

/-- The first component of `r^∞` is `r`. -/
theorem a₀_mul_infty (r : R) : D.a₀ * D.infty r = r * D.a₀ := by
  rw [← D.add_infty r]
  simp [mul_add, ← mul_assoc]

/-- The second component of `r^∞` is `r^∞`. -/
theorem a₁_mul_infty (r : R) : D.a₁ * D.infty r = D.infty r * D.a₁ := by
  conv_lhs => rw [← D.add_infty r]
  simp [mul_add, ← mul_assoc]

/-- Infinite sum data restricts to a subring containing the four elements and stable under
`r ↦ r^∞`. -/
@[expose, simps]
def restrict (S : Subring R) (ha₀ : D.a₀ ∈ S) (ha₁ : D.a₁ ∈ S) (hb₀ : D.b₀ ∈ S) (hb₁ : D.b₁ ∈ S)
    (h : ∀ r ∈ S, D.infty r ∈ S) : InfiniteSumData S where
  a₀ := ⟨D.a₀, ha₀⟩
  a₁ := ⟨D.a₁, ha₁⟩
  b₀ := ⟨D.b₀, hb₀⟩
  b₁ := ⟨D.b₁, hb₁⟩
  infty := D.infty.restrict S S h
  a₀_mul_b₀ := Subtype.ext D.a₀_mul_b₀
  a₁_mul_b₁ := Subtype.ext D.a₁_mul_b₁
  add_infty r := Subtype.ext (D.add_infty r)

/-- **Algebras of additive monoids over infinite sum rings are infinite sum rings**, coefficient by
coefficient. The additive monoids `ℕ` and `ℤ` give the polynomial and Laurent polynomial rings. -/
@[expose, simps]
noncomputable def addMonoidAlgebra (M : Type*) [AddMonoid M] :
    InfiniteSumData (AddMonoidAlgebra R M) where
  a₀ := .single 0 D.a₀
  a₁ := .single 0 D.a₁
  b₀ := .single 0 D.b₀
  b₁ := .single 0 D.b₁
  infty := AddMonoidAlgebra.mapRingHom M D.infty
  a₀_mul_b₀ := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  a₁_mul_b₁ := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  add_infty p := by
    ext m
    simp [AddMonoidAlgebra.coeff_mul_single_zero, AddMonoidAlgebra.coeff_single_zero_mul,
      D.add_infty]

end Ring

section Flasque

variable {R : Type u} [Ring R] (D : InfiniteSumData R)

/-- The `(R, R)`-bimodule of an infinite sum ring `R`: it is `R` as a right module, and
`r : R` acts on the left as multiplication by `r^∞`. -/
-- Exposed because the compiler needs its representation to be that of `R` in other modules.
@[expose]
def Bimodule (_ : InfiniteSumData R) : Type u := R

namespace Bimodule

instance : AddCommGroup D.Bimodule := inferInstanceAs (AddCommGroup R)
instance : Module Rᵐᵒᵖ D.Bimodule := inferInstanceAs (Module Rᵐᵒᵖ R)
instance : Module R D.Bimodule := Module.compHom R D.infty
instance : SMulCommClass R Rᵐᵒᵖ D.Bimodule :=
  ⟨fun r s (m : R) ↦ (mul_assoc (D.infty r) m s.unop).symm⟩
instance : Module.Finite Rᵐᵒᵖ D.Bimodule := inferInstanceAs (Module.Finite Rᵐᵒᵖ R)
instance : Module.Projective Rᵐᵒᵖ D.Bimodule := inferInstanceAs (Module.Projective Rᵐᵒᵖ R)

/-- The identification of the bimodule with `R` as a right module. -/
def of : R ≃ₗ[Rᵐᵒᵖ] D.Bimodule := .refl Rᵐᵒᵖ R

@[simp]
theorem smul_of (r m : R) : r • of D m = of D (D.infty r * m) := (rfl)

@[simp]
theorem op_smul_of (r m : R) : op r • of D m = of D (m * r) := (rfl)

end Bimodule

/-- **Infinite sum rings are flasque.** The bimodule is `R` as a right module, with left action
`r • m = r^∞ m`, and the isomorphism `R × R ≃ R` is `(x, m) ↦ b₀ x + b₁ m`. -/
def flasqueData : FlasqueData R where
  carrier := D.Bimodule
  equiv :=
    { toFun x := Bimodule.of D (D.b₀ * x.1 + D.b₁ * (Bimodule.of D).symm x.2)
      invFun m := (D.a₀ * (Bimodule.of D).symm m, Bimodule.of D (D.a₁ * (Bimodule.of D).symm m))
      map_add' x y := by
        rw [← map_add, Prod.fst_add, Prod.snd_add, map_add (Bimodule.of D).symm, mul_add, mul_add,
          add_add_add_comm]
      map_smul' r x := by
        obtain ⟨x, m⟩ := x
        obtain ⟨m, rfl⟩ := (Bimodule.of D).surjective m
        simp [← mul_assoc, D.infty_mul_b₀, D.infty_mul_b₁]
      left_inv x := by simp [mul_add, ← mul_assoc]
      right_inv m := by
        simp [← mul_assoc, ← add_mul, D.b₀_mul_a₀_add_b₁_mul_a₁] }
  equiv_op_smul r x := by
    obtain ⟨x, m⟩ := x
    obtain ⟨m, rfl⟩ := (Bimodule.of D).surjective m
    simp [mul_assoc]

theorem isFlasqueRing (D : InfiniteSumData R) : IsFlasqueRing R := D.flasqueData.isFlasqueRing

end Flasque

section End

open Finsupp

variable {S V : Type*} [Ring S] [AddCommGroup V] [Module S V]

private theorem mapDomain_add_one_zero (w : ℕ →₀ V) : mapDomain (fun n ↦ n + 1) w 0 = 0 :=
  mapDomain_of_notMem_range _ _ (by simp)

private theorem mapDomain_add_one_succ (w : ℕ →₀ V) (n : ℕ) :
    mapDomain (fun n ↦ n + 1) w (n + 1) = w n :=
  mapDomain_apply_of_injective (add_left_injective 1) w n

/-- **Endomorphism rings are infinite sum rings** for a module `V` isomorphic to a countable direct
sum of copies of itself. -/
noncomputable def ofFinsuppEquiv (E : (ℕ →₀ V) ≃ₗ[S] V) : InfiniteSumData (Module.End S V) where
  a₀ := FunLike.evalLinearMap S (ℕ →₀ V) 0 ∘ₗ E.symm.toLinearMap
  a₁ := E.toLinearMap ∘ₗ lcomapDomain Nat.succ Nat.succ_injective ∘ₗ E.symm.toLinearMap
  b₀ := E.toLinearMap ∘ₗ lsingle 0
  b₁ := E.toLinearMap ∘ₗ lmapDomain V S Nat.succ ∘ₗ E.symm.toLinearMap
  infty :=
    { toFun f := E.toLinearMap ∘ₗ mapRange.linearMap f ∘ₗ E.symm.toLinearMap
      map_one' := by ext; simp
      map_mul' f g := by ext; simp
      map_zero' := by
        ext v
        refine E.symm.injective (Finsupp.ext fun n ↦ ?_)
        simp
      map_add' f g := by
        ext v
        refine E.symm.injective (Finsupp.ext fun n ↦ ?_)
        simp }
  a₀_mul_b₀ := by ext; simp
  a₁_mul_b₁ := by
    ext v
    refine E.symm.injective (Finsupp.ext fun n ↦ ?_)
    simp [mapDomain_add_one_succ]
  add_infty f := by
    ext v
    refine E.symm.injective (Finsupp.ext fun n ↦ ?_)
    cases n <;> simp [mapDomain_add_one_zero, mapDomain_add_one_succ]

variable (E : (ℕ →₀ V) ≃ₗ[S] V) (f : Module.End S V) (v : V) (n : ℕ)

@[simp]
theorem ofFinsuppEquiv_a₀_apply : (ofFinsuppEquiv E).a₀ v = E.symm v 0 := (rfl)

@[simp]
theorem symm_ofFinsuppEquiv_a₁_apply : E.symm ((ofFinsuppEquiv E).a₁ v) n = E.symm v (n + 1) := by
  simp [ofFinsuppEquiv]

@[simp]
theorem ofFinsuppEquiv_b₀_apply : (ofFinsuppEquiv E).b₀ v = E (single 0 v) := (rfl)

@[simp]
theorem symm_ofFinsuppEquiv_b₁_apply_zero :
    E.symm ((ofFinsuppEquiv E).b₁ v) 0 = 0 := by
  simp [ofFinsuppEquiv, mapDomain_add_one_zero]

@[simp]
theorem symm_ofFinsuppEquiv_b₁_apply_succ :
    E.symm ((ofFinsuppEquiv E).b₁ v) (n + 1) = E.symm v n := by
  simp [ofFinsuppEquiv, mapDomain_add_one_succ]

@[simp]
theorem symm_ofFinsuppEquiv_infty_apply :
    E.symm ((ofFinsuppEquiv E).infty f v) n = f (E.symm v n) := by
  simp [ofFinsuppEquiv]

end End

end InfiniteSumData

end TauCeti
