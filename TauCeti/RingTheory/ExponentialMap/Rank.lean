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
* `TauCeti.ExponentialMap.coeffDegreeLE`: the component `Dₙ` as an `A^φ`-linear map from
  `φ.degreeLE n` to `A^φ`.

## Main results

* `TauCeti.ExponentialMap.ker_coeffDegreeLE_succ`: the kernel of `Dₙ₊₁` on `φ.degreeLE (n + 1)`
  consists of the elements of degree at most `n`.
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

section DegreeLE

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (φ : ExponentialMap R A)

/-- The scalars `A^φ` are invariant, so `φ` is an exponential map over `A^φ`. -/
private theorem algebraMap_mem_invariants_self (c : φ.invariants) :
    algebraMap φ.invariants A c ∈ φ.invariants :=
  c.property

/-- The elements of degree at most `n` with respect to `φ`, as a module over the invariants. -/
noncomputable def degreeLE (n : ℕ) : Submodule φ.invariants A :=
  ((Polynomial.degreeLE A n).restrictScalars φ.invariants).comap
    (φ.extendScalars φ.invariants φ.algebraMap_mem_invariants_self).toAlgHom.toLinearMap

@[simp]
theorem mem_degreeLE {n : ℕ} {a : A} : a ∈ φ.degreeLE n ↔ φ.natDegree a ≤ n := by
  simp [degreeLE, Polynomial.mem_degreeLE, Polynomial.natDegree_le_iff_degree_le, natDegree_def]

/-- The elements of degree at most `0` are the invariants. -/
theorem mem_degreeLE_zero {a : A} : a ∈ φ.degreeLE 0 ↔ a ∈ φ.invariants := by
  rw [mem_degreeLE, Nat.le_zero, natDegree_eq_zero_iff]

theorem degreeLE_mono : Monotone φ.degreeLE := fun _ _ h _ ha ↦
  φ.mem_degreeLE.2 ((φ.mem_degreeLE.1 ha).trans h)

/-- The component `Dₙ` sends the elements of degree at most `n` to invariants. -/
theorem coeff_mem_invariants_of_mem_degreeLE {n : ℕ} {a : A} (ha : a ∈ φ.degreeLE n) :
    φ.coeff n a ∈ φ.invariants :=
  φ.natDegree_eq_zero_iff.1 <| Nat.eq_zero_of_le_zero <|
    (φ.natDegree_coeff_le n a).trans_eq (Nat.sub_eq_zero_of_le (φ.mem_degreeLE.1 ha))

/-- The component `Dₙ`, as an `A^φ`-linear map from the elements of degree at most `n` to the
invariants. -/
noncomputable def coeffDegreeLE (n : ℕ) : φ.degreeLE n →ₗ[φ.invariants] φ.invariants where
  toFun a := ⟨φ.coeff n a, φ.coeff_mem_invariants_of_mem_degreeLE a.property⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by
    simp [Subalgebra.smul_def, coeff_mul_of_mem_invariants c.property])

@[simp]
theorem coe_coeffDegreeLE_apply (n : ℕ) (a : φ.degreeLE n) :
    (φ.coeffDegreeLE n a : A) = φ.coeff n a := (rfl)

/-- The kernel of `Dₙ₊₁` on the elements of degree at most `n + 1` consists of the elements of
degree at most `n`. -/
theorem ker_coeffDegreeLE_succ (n : ℕ) :
    LinearMap.ker (φ.coeffDegreeLE (n + 1)) =
      (φ.degreeLE n).comap (φ.degreeLE (n + 1)).subtype := by
  ext a
  have ha : (φ a).natDegree ≤ n + 1 := φ.natDegree_def a ▸ φ.mem_degreeLE.1 a.property
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_degreeLE,
    natDegree_def, ← ZeroMemClass.coe_eq_zero, coe_coeffDegreeLE_apply, coeff_apply]
  exact ⟨Polynomial.natDegree_le_pred ha,
    fun h ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h)⟩

end DegreeLE

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsDomain A]
  (φ : ExponentialMap R A)

/-- The elements of degree at most `n` have rank at most `n + 1` over the invariants. -/
theorem rank_degreeLE_le (n : ℕ) : Module.rank φ.invariants (φ.degreeLE n) ≤ n + 1 := by
  induction n with
  | zero =>
    -- Here `D₀` is the inclusion of the invariants.
    have h : Function.Injective (φ.coeffDegreeLE 0) := fun a b hab ↦ by
      exact Subtype.ext (by simpa using congrArg Subtype.val hab)
    simpa using LinearMap.rank_le_of_injective _ h
  | succ n ih =>
    have h₁ : Module.rank φ.invariants (LinearMap.ker (φ.coeffDegreeLE (n + 1))) ≤ n + 1 := by
      rw [ker_coeffDegreeLE_succ]
      exact (Submodule.comapSubtypeEquivOfLe (φ.degreeLE_mono n.le_succ)).rank_eq.trans_le ih
    have h₂ : Module.rank φ.invariants (LinearMap.range (φ.coeffDegreeLE (n + 1))) ≤ 1 := by
      simpa using Submodule.rank_le (LinearMap.range (φ.coeffDegreeLE (n + 1)))
    push_cast
    exact (LinearMap.rank_range_add_rank_ker (φ.coeffDegreeLE (n + 1))).symm.trans_le <|
      (add_le_add h₂ h₁).trans_eq (add_comm _ _)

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
    simp only [mem_degreeLE, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_pow, b']
    calc φ.natDegree (b ^ (p.1 : ℕ) * a ^ (p.2 : ℕ))
        ≤ p.1 * φ.natDegree b + p.2 * φ.natDegree a := by
          simpa only [natDegree_def, map_mul, map_pow, Polynomial.natDegree_pow] using
            Polynomial.natDegree_mul_le (p := φ b ^ (p.1 : ℕ)) (q := φ a ^ (p.2 : ℕ))
      _ ≤ N * φ.natDegree b + N * φ.natDegree a := by gcongr <;> omega
      _ = N * N := by ring
  have hli' : LinearIndependent φ.invariants
      fun p : Fin (N + 1) × Fin (N + 1) ↦ (⟨_, hmem p⟩ : φ.degreeLE (N * N)) :=
    .of_comp (φ.degreeLE (N * N)).subtype <|
      hli.comp (Prod.map Fin.val Fin.val) (Fin.val_injective.prodMap Fin.val_injective)
  have hcard := hli'.cardinal_lift_le_rank.trans
    (Cardinal.lift_le.2 (φ.rank_degreeLE_le (N * N)))
  have : (N + 1) * (N + 1) ≤ N * N + 1 := by
    simp only [Cardinal.mk_prod, Cardinal.mk_fin, Cardinal.lift_mul, Cardinal.lift_natCast,
      Cardinal.lift_add, Cardinal.lift_one] at hcard
    exact_mod_cast hcard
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
  let ψ' := ψ.extendScalars φ.invariants fun c ↦ h (φ.algebraMap_mem_invariants_self c)
  have hle : Algebra.adjoin φ.invariants {b} ≤ ψ'.invariants :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ((ψ.mem_invariants_extendScalars _ _).2 hb))
  exact (ψ.mem_invariants_extendScalars _ _).1 <| ψ'.mem_invariants_of_isAlgebraic <|
    (φ.isAlgebraic_adjoin_singleton hbφ a).tower_top_of_subalgebra_le hle

end ExponentialMap

end TauCeti
