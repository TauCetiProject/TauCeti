/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Degree
public import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.RingTheory.Algebraic.LinearIndependent

/-!
# The rank of the elements of bounded degree over the invariants

Let `φ` be an exponential map on a domain `A`, with ring of invariants `A^φ`. The elements of
degree at most `n` form an `A^φ`-submodule of `A`. The component `Dₙ` maps it to `A^φ` with kernel
the elements of degree less than `n`, so its rank is at most `n + 1`. The products `aⁱ bʲ` with
`i, j ≤ N` have degree at most a constant multiple of `N`, and there are `(N + 1)²` of them, so
any two elements of `A` are algebraically dependent over `A^φ`. Hence `A` is algebraic over
`A^φ[b]` for every `b` that is not invariant, and the ring of invariants of one nontrivial
exponential map cannot be properly contained in that of another.

## Main definitions

* `TauCeti.ExponentialMap.degreeLE`: the `A^φ`-submodule of the elements of degree at most `n`.

## Main results

* `TauCeti.ExponentialMap.rank_degreeLE_le`: `φ.degreeLE n` has rank at most `n + 1` over `A^φ`.
* `TauCeti.ExponentialMap.isAlgebraic_adjoin_singleton`: `A` is algebraic over `A^φ[b]` if `b` is
  not invariant.
* `TauCeti.ExponentialMap.invariants_eq_of_le`: if `A^φ ⊆ A^ψ` and `ψ` is not trivial, then
  `A^φ = A^ψ`.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, §2.
-/

public section

namespace TauCeti

namespace ExponentialMap

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (φ : ExponentialMap R A)

/-- The elements of degree at most `n` with respect to `φ`, as a module over the invariants. -/
def degreeLE (n : ℕ) : Submodule φ.invariants A where
  carrier := {a | φ.natDegree a ≤ n}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, natDegree_def, map_add] at ha hb ⊢
    exact Polynomial.natDegree_add_le_of_degree_le ha hb
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, natDegree_def, Subalgebra.smul_def, smul_eq_mul, map_mul,
      mem_invariants_iff.1 c.property] at ha ⊢
    exact (Polynomial.natDegree_C_mul_le _ _).trans ha

@[simp]
theorem mem_degreeLE {n : ℕ} {a : A} : a ∈ φ.degreeLE n ↔ φ.natDegree a ≤ n := Iff.rfl

/-- The elements of degree at most `0` are the invariants. -/
theorem mem_degreeLE_zero {a : A} : a ∈ φ.degreeLE 0 ↔ a ∈ φ.invariants := by
  rw [mem_degreeLE, Nat.le_zero, natDegree_eq_zero_iff]

theorem degreeLE_mono : Monotone φ.degreeLE := fun _ _ h _ ha ↦ le_trans ha h

/-- The component `Dₙ` sends the elements of degree at most `n` to invariants. -/
theorem coeff_mem_invariants_of_mem_degreeLE {n : ℕ} {a : A} (ha : a ∈ φ.degreeLE n) :
    φ.coeff n a ∈ φ.invariants := by
  rw [← natDegree_eq_zero_iff, ← Nat.le_zero, ← Nat.sub_eq_zero_of_le (φ.mem_degreeLE.1 ha)]
  exact φ.natDegree_coeff_le n a

/-- The component `Dₙ`, as an `A^φ`-linear map from the elements of degree at most `n` to the
invariants. -/
private noncomputable def coeffDegreeLE (n : ℕ) : φ.degreeLE n →ₗ[φ.invariants] φ.invariants where
  toFun a := ⟨φ.coeff n a, φ.coeff_mem_invariants_of_mem_degreeLE a.property⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by
    simp [Subalgebra.smul_def, coeff_mul_of_mem_invariants c.property])

variable [IsDomain A]

/-- The elements of degree at most `n` have rank at most `n + 1` over the invariants. -/
theorem rank_degreeLE_le (n : ℕ) : Module.rank φ.invariants (φ.degreeLE n) ≤ n + 1 := by
  induction n with
  | zero =>
    -- Here `D₀` is the inclusion of the invariants.
    have h : Function.Injective (φ.coeffDegreeLE 0) := fun a b hab ↦ by
      simpa [coeffDegreeLE] using hab
    simpa using LinearMap.rank_le_of_injective _ h
  | succ n ih =>
    have hker : LinearMap.ker (φ.coeffDegreeLE (n + 1)) ≤
        (φ.degreeLE n).comap (φ.degreeLE (n + 1)).subtype := fun a ha ↦ by
      have ha' : (φ a).coeff (n + 1) = 0 := by
        rw [← coeff_apply]
        exact congrArg Subtype.val (LinearMap.mem_ker.1 ha)
      have hle := φ.mem_degreeLE.1 a.property
      rw [natDegree_def] at hle
      rw [Submodule.mem_comap, Submodule.subtype_apply, mem_degreeLE, natDegree_def]
      by_contra! hlt
      have h0 : φ a = 0 := Polynomial.leadingCoeff_eq_zero.1 <| by
        rwa [Polynomial.leadingCoeff, show (φ a).natDegree = n + 1 by omega]
      rw [h0, Polynomial.natDegree_zero] at hlt
      omega
    have h₁ : Module.rank φ.invariants (LinearMap.ker (φ.coeffDegreeLE (n + 1))) ≤ n + 1 := by
      refine (Submodule.rank_mono hker).trans (le_trans ?_ ih)
      exact LinearMap.rank_le_of_injective
        ((φ.degreeLE (n + 1)).subtype.restrict (p := (φ.degreeLE n).comap _) fun _ h ↦ h)
        fun a b hab ↦ Subtype.ext (Subtype.ext congr(($hab : A)))
    have h₂ : Module.rank φ.invariants (LinearMap.range (φ.coeffDegreeLE (n + 1))) ≤ 1 := by
      simpa using Submodule.rank_le (LinearMap.range (φ.coeffDegreeLE (n + 1)))
    rw [← LinearMap.rank_range_add_rank_ker (φ.coeffDegreeLE (n + 1)), Nat.cast_add, Nat.cast_one,
      add_comm]
    exact add_le_add h₁ h₂

/-- **If `b` is not invariant, then every element of `A` is algebraic over `A^φ[b]`.** -/
theorem isAlgebraic_adjoin_singleton {b : A} (hb : b ∉ φ.invariants) (a : A) :
    IsAlgebraic (Algebra.adjoin φ.invariants {b}) a := by
  by_contra ha
  -- If `a` were transcendental, the products `bⁱ aʲ` would be linearly independent over `A^φ`.
  let b' : Algebra.adjoin φ.invariants {b} := ⟨b, Algebra.self_mem_adjoin_singleton _ b⟩
  have hb' : Transcendental φ.invariants b' := fun h ↦
    hb (φ.mem_invariants_of_isAlgebraic (h.algHom (Algebra.adjoin φ.invariants {b}).val))
  have hli := linearIndependent_smul hb'.linearIndependent_pow
    (Transcendental.linearIndependent_pow ha)
  -- But the `(N + 1)²` ones with `i, j ≤ N` have degree at most `N²`, for `N = deg b + deg a`.
  let N := φ.natDegree b + φ.natDegree a
  have hmem (p : Fin (N + 1) × Fin (N + 1)) :
      b' ^ (p.1 : ℕ) • a ^ (p.2 : ℕ) ∈ φ.degreeLE (N * N) := by
    rw [mem_degreeLE, Subalgebra.smul_def, smul_eq_mul, natDegree_def, map_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [← natDegree_def, ← natDegree_def, Subalgebra.coe_pow, natDegree_pow, natDegree_pow]
    calc (p.1 : ℕ) * φ.natDegree b + p.2 * φ.natDegree a
        ≤ N * φ.natDegree b + N * φ.natDegree a := by gcongr <;> omega
      _ = N * N := by ring
  have hli' : LinearIndependent φ.invariants
      fun p : Fin (N + 1) × Fin (N + 1) ↦ (⟨_, hmem p⟩ : φ.degreeLE (N * N)) :=
    .of_comp (φ.degreeLE (N * N)).subtype <|
      hli.comp (Prod.map Fin.val Fin.val) (Fin.val_injective.prodMap Fin.val_injective)
  have hcard := hli'.cardinal_lift_le_rank.trans
    (Cardinal.lift_le.2 (φ.rank_degreeLE_le (N * N)))
  have : (N + 1) * (N + 1) ≤ N * N + 1 := by
    simpa [← Nat.cast_add_one, ← Nat.cast_mul, -Nat.cast_add] using hcard
  have hN : N ≠ 0 := by
    have := φ.natDegree_eq_zero_iff.not.2 hb
    omega
  nlinarith [Nat.pos_of_ne_zero hN]

/-- **The ring of invariants of an exponential map is not properly contained in that of a
nontrivial exponential map.** -/
theorem invariants_eq_of_le {φ ψ : ExponentialMap R A} (h : φ.invariants ≤ ψ.invariants)
    (hψ : ψ ≠ trivial R A) : φ.invariants = ψ.invariants := by
  refine le_antisymm h fun b hb ↦ by_contra fun hbφ ↦ hψ ?_
  refine invariants_eq_top_iff.1 (Algebra.eq_top_iff.2 fun a ↦ ?_)
  -- Every `a` is algebraic over `A^φ[b]`, which lies in `A^ψ`.
  have hle (c : Algebra.adjoin φ.invariants {b}) : (c : A) ∈ ψ.invariants := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ ψ.invariants) ?_ (fun r ↦ h r.property)
      (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) c.property
    rintro x rfl
    exact hb
  let f : Algebra.adjoin φ.invariants {b} →+* ψ.invariants :=
    (Algebra.adjoin φ.invariants {b}).val.toRingHom.codRestrict ψ.invariants hle
  exact ψ.mem_invariants_of_isAlgebraic <| (φ.isAlgebraic_adjoin_singleton hbφ a).ringHom_of_comp_eq
    f (RingHom.id A) (fun x y hxy ↦ Subtype.ext congr(($hxy : A))) rfl

end ExponentialMap

end TauCeti
