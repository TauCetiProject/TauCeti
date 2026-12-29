/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Basic

/-!
# The ring of invariants of an exponential map

The *ring of invariants* `A^φ` of an exponential map `φ : A → A[t]` is the subalgebra of all `a`
with `φ a = C a`, equivalently of all `a` killed by every component `Dₙ` with `n ≠ 0`. For the
action of the additive group on `Spec A` given by `φ` it is the ring of invariant functions. The
components of `φ` are linear over it, so `φ` is an exponential map over every algebra of scalars
that acts on `A` through invariants.

## Main definitions

* `TauCeti.ExponentialMap.invariants`: the ring of invariants `A^φ`, a subalgebra of `A`.
* `TauCeti.ExponentialMap.extendScalars`: an exponential map over `R`, regarded as an exponential
  map over an algebra of scalars `S` whose image in `A` consists of invariants.

## Main results

* `TauCeti.ExponentialMap.mem_invariants_iff_coeff`: `a` is invariant exactly when `Dₙ a = 0` for
  all `n ≠ 0`.
* `TauCeti.ExponentialMap.invariants_eq_top_iff`: only the trivial exponential map leaves
  everything invariant.
* `TauCeti.ExponentialMap.coeff_mul_of_mem_invariants`: `Dₙ (a b) = a Dₙ b` for invariant `a`.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, §2.
* S. Kuroda, *A generalization of Nakai's theorem on locally finite iterative higher
  derivations*, Osaka J. Math. 54 (2017), 335–341, §1.
-/

public section

open Polynomial

namespace TauCeti

namespace ExponentialMap

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (φ : ExponentialMap R A)

/-- The **ring of invariants** `A^φ` of an exponential map `φ`: the subalgebra of all `a` with
`φ a = C a`. -/
noncomputable def invariants : Subalgebra R A :=
  AlgHom.equalizer φ.toAlgHom CAlgHom

variable {φ} in
theorem mem_invariants_iff {a : A} : a ∈ φ.invariants ↔ φ a = C a :=
  AlgHom.mem_equalizer _ _ _

variable {φ} in
/-- An element is invariant exactly when all components of positive index vanish at it. -/
theorem mem_invariants_iff_coeff {a : A} : a ∈ φ.invariants ↔ ∀ n ≠ 0, φ.coeff n a = 0 :=
  mem_invariants_iff.trans (φ.apply_eq_C_iff a)

variable {φ} in
/-- On an invariant element, `Dₙ` is the identity for `n = 0` and zero otherwise. -/
theorem coeff_of_mem_invariants {a : A} (ha : a ∈ φ.invariants) (n : ℕ) :
    φ.coeff n a = if n = 0 then a else 0 := by
  rw [coeff_apply, mem_invariants_iff.mp ha, Polynomial.coeff_C]

variable (R A) in
@[simp]
theorem invariants_trivial : (trivial R A).invariants = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ mem_invariants_iff.mpr (trivial_apply a)

variable {φ} in
/-- An exponential map leaves every element invariant exactly when it is trivial. -/
theorem invariants_eq_top_iff : φ.invariants = ⊤ ↔ φ = trivial R A := by
  refine ⟨fun h ↦ ext fun a ↦ ?_, fun h ↦ h ▸ invariants_trivial R A⟩
  rw [trivial_apply, ← mem_invariants_iff, h]
  exact Algebra.mem_top

variable {φ} in
/-- An exponential map that does not leave every element invariant is not trivial. -/
theorem ne_trivial_of_notMem_invariants {a : A} (ha : a ∉ φ.invariants) : φ ≠ trivial R A :=
  fun h ↦ ha (invariants_eq_top_iff.mpr h ▸ Algebra.mem_top)

variable {φ} in
/-- An inverse of an invariant element is invariant. -/
theorem mem_invariants_of_mul_eq_one {a b : A} (ha : a ∈ φ.invariants) (h : a * b = 1) :
    b ∈ φ.invariants := by
  -- Both `φ b` and `C b` are inverse to `φ a = C a`.
  have hφ : C a * φ b = 1 := by rw [← mem_invariants_iff.mp ha, ← map_mul, h, map_one]
  have hC : C a * C b = 1 := by rw [← C_mul, h, C_1]
  exact mem_invariants_iff.mpr <|
    ((IsUnit.of_mul_eq_one b h).map C).mul_left_cancel (hφ.trans hC.symm)

variable {φ} in
/-- **The components are linear over the invariants**: `Dₙ (a b) = a Dₙ b` for `a ∈ A^φ`. -/
theorem coeff_mul_of_mem_invariants {a : A} (ha : a ∈ φ.invariants) (n : ℕ) (b : A) :
    φ.coeff n (a * b) = a * φ.coeff n b := by
  rw [coeff_apply, map_mul, mem_invariants_iff.mp ha, Polynomial.coeff_C_mul, coeff_apply]

/-! ### Extension of scalars -/

section ExtendScalars

variable (S : Type*) [CommSemiring S] [Algebra S A] (h : ∀ s, algebraMap S A s ∈ φ.invariants)

/-- An exponential map on `A` over `R` is an exponential map over every algebra of scalars `S`
whose image in `A` consists of invariants. No compatibility between `R` and `S` is needed. -/
noncomputable def extendScalars : ExponentialMap S A where
  toAlgHom := { (φ.toAlgHom : A →+* A[X]) with
    commutes' s := mem_invariants_iff.mp (h s) }
  coeff_toAlgHom_zero' := φ.coeff_toAlgHom_zero'
  map_toAlgHom' := φ.map_toAlgHom'

@[simp]
theorem extendScalars_apply (a : A) : φ.extendScalars S h a = φ a := (rfl)

@[simp]
theorem coeff_extendScalars_apply (n : ℕ) (a : A) :
    (φ.extendScalars S h).coeff n a = φ.coeff n a := by
  simp only [coeff_apply, extendScalars_apply]

@[simp]
theorem mem_invariants_extendScalars {a : A} :
    a ∈ (φ.extendScalars S h).invariants ↔ a ∈ φ.invariants := by
  simp only [mem_invariants_iff, extendScalars_apply]

end ExtendScalars

end ExponentialMap

end TauCeti
