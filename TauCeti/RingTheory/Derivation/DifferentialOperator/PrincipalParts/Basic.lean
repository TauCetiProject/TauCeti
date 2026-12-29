/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Derivation.DifferentialOperator
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Modules of principal parts and universal factorization of differential operators

Let `A` be a commutative `R`-algebra and `M` an `A`-module. Grothendieck's `A`-module of principal
parts of order `m` of `M`, denoted `PrincipalParts R A M m`, represents differential operators of
order at most `m` out of `M`: there is a universal operator `PrincipalParts.jet R A M m` of order at
most `m`, and pre-composition with `jet` gives an `A`-linear isomorphism between `A`-linear maps
`PrincipalParts R A M m →ₗ[A] N` and `differentialOperators R A M N m`. No characteristic,
smoothness, or finiteness assumption is imposed.

We construct `PrincipalParts R A M m` as the quotient of `A ⊗[R] M` (carrying its left `A`-module
structure `a • (b ⊗ₜ x) = (a * b) ⊗ₜ x`) by the `A`-submodule `principalPartsRel R A M m` generated
recursively by the `A`-linear diagonal difference endomorphisms
`diagDiff R a : b ⊗ₜ x ↦ b ⊗ₜ (a • x) - (a * b) ⊗ₜ x`. Under the base-change adjunction
`LinearMap.liftBaseChangeEquiv A : (M →ₗ[R] N) ≃ₗ[A] (A ⊗[R] M →ₗ[A] N)`, pre-composing with
`diagDiff R a` corresponds identically to `smulCommutator R a`. For `M = A`, `diagDiff R a` is
multiplication by `1 ⊗ₜ a - a ⊗ₜ 1` (`diagDiff_self_apply`).

The construction needs only `[CommSemiring R]`. The comparison with the diagonal ideal needs
`[CommRing R]`, as `KaehlerDifferential.ideal R A` does: over a commutative ring `R`,
`principalPartsRel R A A m` is `(KaehlerDifferential.ideal R A) ^ (m + 1)`
(`principalPartsRel_self`) and `PrincipalParts R A A m` is `A`-linearly isomorphic to
`(A ⊗[R] A) ⧸ (KaehlerDifferential.ideal R A) ^ (m + 1)` (`PrincipalParts.selfEquiv`).
For an arbitrary coefficient module, the presentation as a tensor product with this quotient is
`PrincipalParts.diagonalTensorEquiv`, in the file `PrincipalParts/DiagonalTensor.lean`.

## Main definitions

* `TauCeti.diagDiff`: the `A`-linear diagonal difference endomorphism of `A ⊗[R] M` attached to
  `a : A`, sending `b ⊗ₜ x` to `b ⊗ₜ (a • x) - (a * b) ⊗ₜ x`.
* `TauCeti.principalPartsRel`: the decreasing sequence of `A`-submodules of `A ⊗[R] M` cutting out
  principal parts of each order `m`.
* `TauCeti.PrincipalParts`: the `A`-module of principal parts of order `m` of `M` over `A / R`.
* `TauCeti.PrincipalParts.jet`: the universal differential operator `M →ₗ[R] PrincipalParts R A M m`
  sending `x` to the class of `1 ⊗ₜ x`.
* `TauCeti.PrincipalParts.liftEquiv`: the universal `A`-linear equivalence
  `(PrincipalParts R A M m →ₗ[A] N) ≃ₗ[A] differentialOperators R A M N m`.
* `TauCeti.PrincipalParts.map`, `TauCeti.PrincipalParts.mapAlgebra`, and
  `TauCeti.PrincipalParts.transition`: functoriality in `M` and along algebra towers `R → A → B`,
  together with surjective order-transition maps for `n ≤ m`.
* `TauCeti.PrincipalParts.zeroEquiv` and `TauCeti.PrincipalParts.counit`: the order-zero
  identification `P^0(M) ≃ₗ[A] M` and the counit `P^m(M) →ₗ[A] M`.
* `TauCeti.PrincipalParts.selfEquiv` and `TauCeti.PrincipalParts.oneEquiv`: over a commutative ring
  `R`, the identification of `P^m(A)` with the quotient of `A ⊗[R] A` by a power of the diagonal
  ideal, and the first-order splitting `P^1(A) ≃ₗ[A] Ω[A⁄R] × A`.
* `TauCeti.PrincipalParts.comul`: Grothendieck's composition map
  `P^(m + n)(M) →ₗ[A] P^m(P^n(M))` carrying `jet (m + n) x` to `jet m (jet n x)`.

## Main results

* `TauCeti.principalPartsRel_eq_span`: `principalPartsRel R A M m` is spanned over `A` by the
  `(m + 1)`-fold diagonal differences applied to `1 ⊗ₜ x`.
* `TauCeti.principalPartsRel_self`: for `M = A` and `R` a commutative ring, the relation submodule
  is `(KaehlerDifferential.ideal R A) ^ (m + 1)`.
* `TauCeti.PrincipalParts.jet_mem_differentialOperators`: the universal `m`-jet has order at most
  `m`.
* `TauCeti.PrincipalParts.counit_comp_comul`, `TauCeti.PrincipalParts.map_counit_comp_comul`,
  `TauCeti.PrincipalParts.comul_coassoc`, `TauCeti.PrincipalParts.transition_comp_comul`,
  `TauCeti.PrincipalParts.mapAlgebra_comp_comul`, and `TauCeti.PrincipalParts.lift_comp`:
  counitality, coassociativity, transition compatibility, naturality along algebra towers, and
  compatibility of `comul` with composition of differential operators.

## Implementation notes

Adapted from Tau Ceti PR #43231 by mo271 and its retained revision e185939.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §§16.7–16.8,
  especially (16.7.2), Proposition (16.8.8), and Proposition (16.8.9).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

section DiagDiff

variable (R : Type*) {A M N : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- The `A`-linear diagonal difference endomorphism of `A ⊗[R] M` attached to `a : A`, sending
`b ⊗ₜ x` to `b ⊗ₜ (a • x) - (a * b) ⊗ₜ x`. -/
def diagDiff (a : A) : Module.End A (A ⊗[R] M) :=
  (Algebra.lsmul R R M a).baseChange A - LinearMap.lsmul A (A ⊗[R] M) a

variable {R}

@[simp]
theorem diagDiff_tmul (a b : A) (x : M) :
    diagDiff R a (b ⊗ₜ[R] x) = b ⊗ₜ[R] (a • x) - (a * b) ⊗ₜ[R] x := by
  simp [diagDiff, TensorProduct.smul_tmul']

@[simp]
theorem diagDiff_zero : diagDiff R (0 : A) = (0 : Module.End A (A ⊗[R] M)) := by
  ext x
  simp

theorem diagDiff_add (a₁ a₂ : A) :
    diagDiff R (a₁ + a₂) = (diagDiff R a₁ + diagDiff R a₂ : Module.End A (A ⊗[R] M)) := by
  simp only [diagDiff, map_add, LinearMap.baseChange_add,
    add_sub_add_comm (α := Module.End A (A ⊗[R] M))]

@[simp]
theorem diagDiff_algebraMap (r : R) :
    diagDiff R (algebraMap R A r) = (0 : Module.End A (A ⊗[R] M)) := by
  ext x
  simp [TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]

@[simp]
theorem diagDiff_one : diagDiff R (1 : A) = (0 : Module.End A (A ⊗[R] M)) := by
  simpa using diagDiff_algebraMap (A := A) (M := M) (1 : R)

/-- Diagonal difference endomorphisms for two elements of `A` commute. -/
theorem commute_diagDiff (a₁ a₂ : A) :
    Commute (diagDiff R a₁ : Module.End A (A ⊗[R] M)) (diagDiff R a₂) := by
  have h : Commute ((Algebra.lsmul R R M a₁).baseChange A)
      ((Algebra.lsmul R R M a₂).baseChange A) :=
    ((Commute.all a₁ a₂).map (Algebra.lsmul R R M)).map (Module.End.baseChangeHom R A M)
  -- The subtracted term `LinearMap.lsmul A _ a` is the central element `algebraMap A _ a`.
  unfold diagDiff
  exact Commute.sub_left (R := Module.End A (A ⊗[R] M))
    (Commute.sub_right (R := Module.End A (A ⊗[R] M)) h (Algebra.commute_algebraMap_right a₂ _))
    (Algebra.commute_algebraMap_left a₁ _)

/-- Pre-composing `D.liftBaseChange A` with `diagDiff R a` corresponds to taking the commutator
`smulCommutator R a D`. -/
theorem liftBaseChange_comp_diagDiff (a : A) (D : M →ₗ[R] N) :
    D.liftBaseChange A ∘ₗ diagDiff R a = (smulCommutator R a D).liftBaseChange A := by
  ext x
  simp

/-- Under the base-change adjunction, iterated diagonal differences correspond to iterated
commutators. -/
theorem liftBaseChange_comp_list_prod_diagDiff {m : ℕ} (a : Fin m → A) (D : M →ₗ[R] N) :
    D.liftBaseChange A ∘ₗ (List.ofFn fun i ↦ diagDiff R (a i)).prod =
      ((List.ofFn fun i ↦ smulCommutator R (a i)).prod D).liftBaseChange A := by
  induction m generalizing D with
  | zero => ext x; simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [(commute_smulCommutator_list_prod _ _).eq, mul_apply_eq_comp, ← ih,
      ← liftBaseChange_comp_diagDiff, LinearMap.comp_assoc, Module.End.mul_eq_comp]

end DiagDiff

/-! ### The diagonal relation submodule -/

section Rel

variable (R A M : Type*) [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The `A`-submodule of `A ⊗[R] M` cutting out principal parts of order `m`: at order `0` it is
generated by the images of `diagDiff R a`, and at order `m + 1` by the images of the order-`m`
relations under `diagDiff R a` for all `a : A`. -/
def principalPartsRel : ℕ → Submodule A (A ⊗[R] M)
  | 0 => ⨆ a : A, LinearMap.range (diagDiff R a)
  | m + 1 => ⨆ a : A, (principalPartsRel m).map (diagDiff R a)

theorem principalPartsRel_zero :
    principalPartsRel R A M 0 = ⨆ a : A, LinearMap.range (diagDiff R a) :=
  (rfl)

theorem principalPartsRel_succ (m : ℕ) :
    principalPartsRel R A M (m + 1) = ⨆ a : A, (principalPartsRel R A M m).map (diagDiff R a) :=
  (rfl)

variable {R A M}

theorem diagDiff_mem_principalPartsRel_zero (a : A) (z : A ⊗[R] M) :
    diagDiff R a z ∈ principalPartsRel R A M 0 :=
  Submodule.mem_iSup_of_mem a ⟨z, rfl⟩

theorem diagDiff_mem_principalPartsRel_succ {m : ℕ} (a : A) {z : A ⊗[R] M}
    (hz : z ∈ principalPartsRel R A M m) :
    diagDiff R a z ∈ principalPartsRel R A M (m + 1) :=
  Submodule.mem_iSup_of_mem a (Submodule.mem_map_of_mem hz)

theorem principalPartsRel_succ_le (m : ℕ) :
    principalPartsRel R A M (m + 1) ≤ principalPartsRel R A M m := by
  induction m with
  | zero =>
    rw [principalPartsRel_succ, principalPartsRel_zero]
    exact iSup_mono fun a ↦ LinearMap.map_le_range
  | succ m ih =>
    rw [principalPartsRel_succ, principalPartsRel_succ]
    exact iSup_mono fun a ↦ Submodule.map_mono ih

/-- Higher-order principal parts divide out smaller relation submodules. -/
theorem principalPartsRel_antitone : Antitone (principalPartsRel R A M) :=
  antitone_nat_of_succ_le principalPartsRel_succ_le

/-- An `R`-linear map `D : M →ₗ[R] N` has differential order at most `m` if and only if its
`A`-linear base-change lift `A ⊗[R] M →ₗ[A] N` vanishes on `principalPartsRel R A M m`. -/
theorem principalPartsRel_le_ker_liftBaseChange_iff {N : Type*} [AddCommGroup N]
    [Module R N] [Module A N] [IsScalarTower R A N] {D : M →ₗ[R] N} {m : ℕ} :
    principalPartsRel R A M m ≤ LinearMap.ker (D.liftBaseChange A) ↔
      D ∈ differentialOperators R A M N m := by
  induction m generalizing D with
  | zero =>
    rw [principalPartsRel_zero, iSup_le_iff, mem_differentialOperators_zero_iff_smulCommutator]
    refine forall_congr' fun a ↦ ?_
    rw [LinearMap.range_le_ker_iff, liftBaseChange_comp_diagDiff, LinearEquiv.map_eq_zero_iff]
  | succ m ih =>
    rw [principalPartsRel_succ, iSup_le_iff, mem_differentialOperators_succ_iff]
    refine forall_congr' fun a ↦ ?_
    rw [Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp, liftBaseChange_comp_diagDiff, ih]

/-- `principalPartsRel R A M m` is spanned as an `A`-module by the `(m + 1)`-fold diagonal
differences `(∏ i, diagDiff R (a i)) (1 ⊗ₜ x)`. -/
theorem principalPartsRel_eq_span (m : ℕ) :
    principalPartsRel R A M m =
      Submodule.span A { z | ∃ (a : Fin (m + 1) → A) (x : M),
        (List.ofFn fun i ↦ diagDiff R (a i)).prod ((1 : A) ⊗ₜ[R] x) = z } := by
  induction m with
  | zero =>
    apply le_antisymm
    · rw [principalPartsRel_zero, iSup_le_iff]
      intro a
      rw [LinearMap.range_eq_map, ← (TensorProduct.isBaseChange R M A).span_range_eq_top,
        Submodule.map_span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨fun _ ↦ a, x, by simp⟩
    · rw [Submodule.span_le]
      rintro _ ⟨a, x, rfl⟩
      simpa using diagDiff_mem_principalPartsRel_zero (a 0) ((1 : A) ⊗ₜ[R] x)
  | succ m ih =>
    apply le_antisymm
    · rw [principalPartsRel_succ, iSup_le_iff]
      intro c
      rw [ih, Submodule.map_span_le]
      rintro _ ⟨a, x, rfl⟩
      refine Submodule.subset_span ⟨Fin.cons c a, x, ?_⟩
      simp [List.ofFn_succ, mul_apply_eq_comp]
    · rw [Submodule.span_le]
      rintro _ ⟨a, x, rfl⟩
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
      refine diagDiff_mem_principalPartsRel_succ (a 0) ?_
      rw [ih]
      exact Submodule.subset_span ⟨fun i ↦ a i.succ, x, rfl⟩

/-- On `A ⊗[R] A`, `diagDiff R a` is multiplication by `1 ⊗ₜ a - a ⊗ₜ 1`. -/
theorem diagDiff_self_apply (a : A) (z : A ⊗[R] A) :
    diagDiff R a z = ((1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A)) * z := by
  induction z using TensorProduct.inductionOn with
  | tmul b c =>
    rw [sub_mul]
    simp [mul_comm]
  | add x y hx hy => rw [map_add, mul_add, hx, hy]

private theorem iSup_map_diagDiff_self {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (J : Ideal (A ⊗[R] A)) :
    (⨆ a : A, (J.restrictScalars A).map (diagDiff R a)) =
      (KaehlerDifferential.ideal R A * J).restrictScalars A := by
  rw [Submodule.restrictScalars_mul, ← KaehlerDifferential.submodule_span_range_eq_ideal,
    Submodule.span_range_eq_iSup, Submodule.iSup_mul]
  refine iSup_congr fun a ↦ ?_
  rw [Submodule.mul_eq_map₂, Submodule.map₂_span_singleton_eq_map]
  congr 1
  exact LinearMap.ext (diagDiff_self_apply a)

/-- Over a commutative ring `R` and for `M = A`, `principalPartsRel R A A m` is
`(KaehlerDifferential.ideal R A) ^ (m + 1)` viewed as a left `A`-submodule of `A ⊗[R] A`. -/
theorem principalPartsRel_self (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (m : ℕ) :
    principalPartsRel R A A m = ((KaehlerDifferential.ideal R A) ^ (m + 1)).restrictScalars A := by
  induction m with
  | zero =>
    rw [pow_one, ← Ideal.mul_top (KaehlerDifferential.ideal R A), ← iSup_map_diagDiff_self,
      principalPartsRel_zero]
    refine iSup_congr fun a ↦ ?_
    ext z
    simp
  | succ m ih =>
    rw [principalPartsRel_succ, ih, iSup_map_diagDiff_self, ← pow_succ']

end Rel

/-! ### The module of principal parts and its universal property -/

/-- Grothendieck's `A`-module of principal parts of order `m` of an `A`-module `M` relative to `R`,
constructed as the quotient of `A ⊗[R] M` by `principalPartsRel R A M m`. -/
abbrev PrincipalParts (R A M : Type*) [CommSemiring R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] (m : ℕ) : Type _ :=
  (A ⊗[R] M) ⧸ principalPartsRel R A M m

namespace PrincipalParts

-- A zero coefficient module has zero principal parts, in every order.
example (R A M : Type*) [CommSemiring R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Subsingleton M] (m : ℕ) : Subsingleton (PrincipalParts R A M m) :=
  inferInstance

section Basic

variable (R A M : Type*) [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The canonical `A`-linear quotient projection `A ⊗[R] M →ₗ[A] PrincipalParts R A M m`. -/
def mkQ (m : ℕ) : A ⊗[R] M →ₗ[A] PrincipalParts R A M m :=
  (principalPartsRel R A M m).mkQ

theorem mkQ_apply (m : ℕ) (z : A ⊗[R] M) :
    mkQ R A M m z = Submodule.Quotient.mk z :=
  (rfl)

theorem mkQ_surjective (m : ℕ) : Function.Surjective (mkQ R A M m) :=
  Submodule.mkQ_surjective (principalPartsRel R A M m)

@[simp]
theorem ker_mkQ (m : ℕ) : LinearMap.ker (mkQ R A M m) = principalPartsRel R A M m :=
  Submodule.ker_mkQ (principalPartsRel R A M m)

/-- The universal `m`-jet `M →ₗ[R] PrincipalParts R A M m`, sending `x` to the class of `1 ⊗ₜ x`. -/
def jet (m : ℕ) : M →ₗ[R] PrincipalParts R A M m :=
  (mkQ R A M m).restrictScalars R ∘ₗ TensorProduct.mk R A M 1

variable {R A M}

theorem jet_apply (m : ℕ) (x : M) :
    jet R A M m x = mkQ R A M m ((1 : A) ⊗ₜ[R] x) :=
  (rfl)

@[simp]
theorem mkQ_tmul (m : ℕ) (a : A) (x : M) :
    mkQ R A M m (a ⊗ₜ[R] x) = a • jet R A M m x := by
  rw [TensorProduct.tmul_eq_smul_one_tmul a x, map_smul, jet_apply]

@[simp]
theorem liftBaseChange_jet (m : ℕ) :
    (jet R A M m).liftBaseChange A = mkQ R A M m := by
  ext x
  simp

/-- The image of the universal `m`-jet spans `PrincipalParts R A M m` as an `A`-module. -/
theorem span_range_jet (m : ℕ) :
    Submodule.span A (Set.range (jet R A M m)) = ⊤ := by
  rw [← LinearMap.coe_range, ← LinearMap.range_liftBaseChange, liftBaseChange_jet,
    LinearMap.range_eq_top]
  exact mkQ_surjective R A M m

/-- To prove an additive statement about principal parts, it suffices to prove it for the multiples
`a • jet R A M m x` of jets. -/
@[elab_as_elim]
theorem induction_on {m : ℕ} {motive : PrincipalParts R A M m → Prop}
    (z : PrincipalParts R A M m) (smul_jet : ∀ (a : A) (x : M), motive (a • jet R A M m x))
    (add : ∀ y z, motive y → motive z → motive (y + z)) : motive z := by
  obtain ⟨z, rfl⟩ := mkQ_surjective R A M m z
  induction z using TensorProduct.inductionOn with
  | tmul a x => simpa using smul_jet a x
  | add y z hy hz => simpa using add _ _ hy hz

/-- Two `A`-linear maps out of `PrincipalParts R A M m` are equal as soon as they agree on
`jet R A M m x` for all `x : M`. -/
@[ext high + 1]
theorem hom_ext {N : Type*} [AddCommMonoid N] [Module A N] {m : ℕ}
    {f g : PrincipalParts R A M m →ₗ[A] N}
    (h : ∀ x : M, f (jet R A M m x) = g (jet R A M m x)) : f = g :=
  LinearMap.ext_on_range (span_range_jet m) h

/-- The universal `m`-jet is a differential operator of order at most `m`. -/
theorem jet_mem_differentialOperators (m : ℕ) :
    jet R A M m ∈ differentialOperators R A M (PrincipalParts R A M m) m := by
  rw [← principalPartsRel_le_ker_liftBaseChange_iff, liftBaseChange_jet, ker_mkQ]

section Universal

variable {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Descend a differential operator `D` of order at most `m` to an `A`-linear map out of
`PrincipalParts R A M m`. -/
def lift {m : ℕ} (D : differentialOperators R A M N m) :
    PrincipalParts R A M m →ₗ[A] N :=
  (principalPartsRel R A M m).liftQ (D.val.liftBaseChange A)
    (principalPartsRel_le_ker_liftBaseChange_iff.2 D.property)

@[simp]
theorem lift_mkQ {m : ℕ} (D : differentialOperators R A M N m) (z : A ⊗[R] M) :
    lift D (mkQ R A M m z) = D.val.liftBaseChange A z :=
  Submodule.liftQ_apply _ _ z

@[simp]
theorem lift_jet {m : ℕ} (D : differentialOperators R A M N m) (x : M) :
    lift D (jet R A M m x) = (D : M →ₗ[R] N) x := by
  rw [jet_apply, lift_mkQ, LinearMap.liftBaseChange_tmul, one_smul]

@[simp]
theorem lift_restrictScalars_comp_jet {m : ℕ} (D : differentialOperators R A M N m) :
    (lift D).restrictScalars R ∘ₗ jet R A M m = (D : M →ₗ[R] N) := by
  ext x
  exact lift_jet D x

variable (R A M N) in
/-- **Universal property of principal parts** (EGA IV₄, Proposition 16.8.8): pre-composing with
`jet R A M m` is an `A`-linear equivalence between `A`-linear maps `PrincipalParts R A M m →ₗ[A] N`
and differential operators `M → N` of order at most `m`. -/
def liftEquiv (m : ℕ) :
    (PrincipalParts R A M m →ₗ[A] N) ≃ₗ[A] differentialOperators R A M N m where
  toFun f := ⟨f.restrictScalars R ∘ₗ jet R A M m,
    by
      simpa using comp_mem_differentialOperators
        (f.restrictScalars_mem_differentialOperators_zero (R := R))
        (jet_mem_differentialOperators m)⟩
  invFun := lift
  map_add' f g := by ext x; rfl
  map_smul' a f := by ext x; rfl
  left_inv f := hom_ext fun x ↦ lift_jet _ x
  right_inv D := Subtype.ext <| lift_restrictScalars_comp_jet D

@[simp]
theorem coe_liftEquiv_apply {m : ℕ} (f : PrincipalParts R A M m →ₗ[A] N) :
    (liftEquiv R A M N m f : M →ₗ[R] N) = f.restrictScalars R ∘ₗ jet R A M m :=
  (rfl)

@[simp]
theorem liftEquiv_symm_apply {m : ℕ} (D : differentialOperators R A M N m) :
    (liftEquiv R A M N m).symm D = lift D :=
  (rfl)

@[simp]
theorem liftEquiv_lift {m : ℕ} (D : differentialOperators R A M N m) :
    liftEquiv R A M N m (lift D) = D :=
  (liftEquiv R A M N m).apply_symm_apply D

@[simp]
theorem lift_liftEquiv {m : ℕ} (f : PrincipalParts R A M m →ₗ[A] N) :
    lift (liftEquiv R A M N m f) = f :=
  (liftEquiv R A M N m).symm_apply_apply f

/-- Uniqueness of the `A`-linear factorization of a differential operator through `jet`. -/
theorem eq_lift_of_comp_jet {m : ℕ} {f : PrincipalParts R A M m →ₗ[A] N}
    (D : differentialOperators R A M N m)
    (hf : ∀ x : M, f (jet R A M m x) = (D : M →ₗ[R] N) x) : f = lift D :=
  hom_ext fun x ↦ (hf x).trans (lift_jet D x).symm

end Universal

end Basic

/-! ### Functoriality, order transitions, and low-order identifications -/

section Functoriality

variable (R : Type*) {A M M' M'' N N' : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommMonoid M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommGroup N'] [Module R N'] [Module A N'] [IsScalarTower R A N']

section MapAlgebra

variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {M_B : Type*} [AddCommMonoid M_B] [Module R M_B] [Module A M_B] [Module B M_B]
  [IsScalarTower A B M_B] [IsScalarTower R B M_B]

/-- Functoriality of `PrincipalParts` along a tower of commutative algebras `R → A → B` and an
`A`-linear map `fM : M →ₗ[A] M_B` into a `B`-module: `jet m x` maps to `jet m (fM x)`. -/
def mapAlgebra (fM : M →ₗ[A] M_B) (m : ℕ) :
    PrincipalParts R A M m →ₗ[A] PrincipalParts R B M_B m :=
  have := IsScalarTower.to₁₂₄ R A B (PrincipalParts R B M_B m)
  lift (differentialOperators.restrictOfAlgebra B fM m
    ⟨jet R B M_B m, jet_mem_differentialOperators m⟩)

variable {R B}

@[simp]
theorem mapAlgebra_jet (fM : M →ₗ[A] M_B) (m : ℕ) (x : M) :
    mapAlgebra R B fM m (jet R A M m x) = jet R B M_B m (fM x) := by
  simp [mapAlgebra]

/-- `mapAlgebra R B fM m` is induced by `a ⊗ₜ x ↦ algebraMap A B a ⊗ₜ fM x`. -/
@[simp]
theorem mapAlgebra_mkQ (fM : M →ₗ[A] M_B) (m : ℕ) (z : A ⊗[R] M) :
    haveI := IsScalarTower.to₁₂₄ R A B M_B
    mapAlgebra R B fM m (mkQ R A M m z) =
      mkQ R B M_B m (TensorProduct.AlgebraTensorModule.map (Algebra.linearMap A B)
        (fM.restrictScalars R) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add y z hy hz => simp only [map_add, hy, hz]

@[simp]
theorem mapAlgebra_zero (m : ℕ) : mapAlgebra R B (0 : M →ₗ[A] M_B) m = 0 := by
  ext x
  simp

theorem mapAlgebra_add (fM gM : M →ₗ[A] M_B) (m : ℕ) :
    mapAlgebra R B (fM + gM) m = mapAlgebra R B fM m + mapAlgebra R B gM m := by
  ext x
  simp

/-- `mapAlgebra` is `R`-linear in the module map. It is not `A`-linear: `jet m (a • x)` and
`a • jet m x` differ in general. -/
theorem mapAlgebra_smul (r : R) (fM : M →ₗ[A] M_B) (m : ℕ) :
    haveI := IsScalarTower.to₁₂₄ R A B M_B
    haveI := IsScalarTower.to₁₂₄ R A B (PrincipalParts R B M_B m)
    mapAlgebra R B (r • fM) m = r • mapAlgebra R B fM m := by
  ext x
  simp

/-- Functoriality of `mapAlgebra` along a composite `A → B → C` of algebra maps. -/
theorem mapAlgebra_comp {C M_C : Type*} [CommRing C] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R B C] [IsScalarTower A B C]
    [AddCommMonoid M_C] [Module R M_C] [Module A M_C] [Module B M_C] [Module C M_C]
    [IsScalarTower A C M_C] [IsScalarTower B C M_C] [IsScalarTower R C M_C]
    (gM : M_B →ₗ[B] M_C) (fM : M →ₗ[A] M_B) (m : ℕ) :
    haveI := IsScalarTower.to₁₂₄ R A B C
    haveI := IsScalarTower.to₁₂₄ A B C M_C
    mapAlgebra R C (gM.restrictScalars A ∘ₗ fM) m =
      (mapAlgebra R C gM m).restrictScalars A ∘ₗ mapAlgebra R B fM m := by
  ext x
  simp

end MapAlgebra

/-- Functoriality of `PrincipalParts` in the `A`-module `M`: an `A`-linear map `φ : M →ₗ[A] M'`
induces `PrincipalParts.map R φ m : PrincipalParts R A M m →ₗ[A] PrincipalParts R A M' m` carrying
`jet m x` to `jet m (φ x)`. -/
def map (φ : M →ₗ[A] M') (m : ℕ) : PrincipalParts R A M m →ₗ[A] PrincipalParts R A M' m :=
  mapAlgebra R A φ m

variable {R}

/-- For `B = A`, functoriality along the algebra map is functoriality in the module. -/
@[simp]
theorem mapAlgebra_eq_map (φ : M →ₗ[A] M') (m : ℕ) : mapAlgebra R A φ m = map R φ m :=
  (rfl)

@[simp]
theorem map_jet (φ : M →ₗ[A] M') (m : ℕ) (x : M) :
    map R φ m (jet R A M m x) = jet R A M' m (φ x) :=
  mapAlgebra_jet φ m x

/-- `map R φ m` is induced by the base change `a ⊗ₜ x ↦ a ⊗ₜ φ x` of `φ`. -/
@[simp]
theorem map_mkQ (φ : M →ₗ[A] M') (m : ℕ) (z : A ⊗[R] M) :
    map R φ m (mkQ R A M m z) = mkQ R A M' m ((φ.restrictScalars R).baseChange A z) :=
  -- The case `B = A`, where `Algebra.linearMap A A` is the identity by definition, and
  -- `LinearMap.baseChange` is by definition `AlgebraTensorModule.map` of the identity.
  mapAlgebra_mkQ (R := R) (B := A) φ m z

@[simp]
protected theorem map_zero (m : ℕ) : map R (0 : M →ₗ[A] M') m = 0 :=
  mapAlgebra_zero m

protected theorem map_add (φ ψ : M →ₗ[A] M') (m : ℕ) :
    map R (φ + ψ) m = map R φ m + map R ψ m :=
  mapAlgebra_add φ ψ m

/-- `map` is `R`-linear in the module map, but not `A`-linear in general. -/
protected theorem map_smul (r : R) (φ : M →ₗ[A] M') (m : ℕ) :
    map R (r • φ) m = r • map R φ m :=
  mapAlgebra_smul r φ m

@[simp]
theorem map_id (m : ℕ) : map R (LinearMap.id : M →ₗ[A] M) m = LinearMap.id := by
  ext x
  simp

theorem map_comp (m : ℕ) (ψ : M' →ₗ[A] M'') (φ : M →ₗ[A] M') :
    map R (ψ ∘ₗ φ) m = map R ψ m ∘ₗ map R φ m :=
  -- The case `B = A`, where `LinearMap.restrictScalars A` is the identity by definition.
  mapAlgebra_comp ψ φ m

/-- Naturality of `liftEquiv` in the source module `M`. -/
theorem coe_liftEquiv_comp_map (m : ℕ) (φ : M →ₗ[A] M') (f : PrincipalParts R A M' m →ₗ[A] N) :
    (liftEquiv R A M N m (f ∘ₗ map R φ m) : M →ₗ[R] N) =
      (liftEquiv R A M' N m f : M' →ₗ[R] N) ∘ₗ φ.restrictScalars R := by
  ext x
  simp

/-- Naturality of `liftEquiv` in the target module `N`. -/
theorem coe_liftEquiv_postcomp (m : ℕ) (ψ : N →ₗ[A] N') (f : PrincipalParts R A M m →ₗ[A] N) :
    (liftEquiv R A M N' m (ψ ∘ₗ f) : M →ₗ[R] N') =
      ψ.restrictScalars R ∘ₗ (liftEquiv R A M N m f : M →ₗ[R] N) := by
  ext x
  simp

variable (R) in
/-- The surjective `A`-linear transition map `P^m(M) →ₗ[A] P^n(M)` for `n ≤ m`, carrying `jet m x`
to `jet n x`. -/
def transition {n m : ℕ} (h : n ≤ m) :
    PrincipalParts R A M m →ₗ[A] PrincipalParts R A M n :=
  Submodule.factor (principalPartsRel_antitone h)

@[simp]
theorem transition_mkQ {n m : ℕ} (h : n ≤ m) (z : A ⊗[R] M) :
    transition R h (mkQ R A M m z) = mkQ R A M n z :=
  Submodule.factor_mk (principalPartsRel_antitone h) z

@[simp]
theorem transition_jet {n m : ℕ} (h : n ≤ m) (x : M) :
    transition R h (jet R A M m x) = jet R A M n x :=
  transition_mkQ h _

theorem transition_surjective {n m : ℕ} (h : n ≤ m) :
    Function.Surjective (transition R (A := A) (M := M) h) :=
  Submodule.factor_surjective (principalPartsRel_antitone h)

/-- The kernel of the transition map `P^m(M) → P^n(M)` consists of the classes of the relations of
order `n`. -/
theorem ker_transition {n m : ℕ} (h : n ≤ m) :
    LinearMap.ker (transition R (A := A) (M := M) h) =
      (principalPartsRel R A M n).map (mkQ R A M m) :=
  -- `transition` is by definition the map `Submodule.mapQ` induced by the identity.
  Submodule.ker_mapQ _ _ .id (principalPartsRel_antitone h)

@[simp]
theorem transition_rfl {m : ℕ} :
    transition R (A := A) (M := M) (le_refl m) = LinearMap.id :=
  Submodule.mapQ_id _

theorem transition_trans {k n m : ℕ} (h₁ : k ≤ n) (h₂ : n ≤ m) :
    transition R (A := A) (M := M) h₁ ∘ₗ transition R h₂ = transition R (h₁.trans h₂) :=
  Submodule.factor_comp (principalPartsRel_antitone h₂) (principalPartsRel_antitone h₁)

theorem transition_comp_mapAlgebra {B M_B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [AddCommMonoid M_B] [Module R M_B] [Module A M_B] [Module B M_B]
    [IsScalarTower A B M_B] [IsScalarTower R B M_B] {n m : ℕ} (h : n ≤ m) (fM : M →ₗ[A] M_B) :
    (transition R h).restrictScalars A ∘ₗ mapAlgebra R B fM m =
      mapAlgebra R B fM n ∘ₗ transition R h := by
  ext x
  simp

theorem transition_comp_map {n m : ℕ} (h : n ≤ m) (φ : M →ₗ[A] M') :
    transition R h ∘ₗ map R φ m = map R φ n ∘ₗ transition R h :=
  -- The case `B = A`, where `LinearMap.restrictScalars A` is the identity by definition.
  transition_comp_mapAlgebra h φ

/-- Pre-composing with `transition R h` corresponds under `liftEquiv` to the order-monotonicity
inclusion `differentialOperators_mono h`. -/
theorem liftEquiv_comp_transition {n m : ℕ} (h : n ≤ m) (f : PrincipalParts R A M n →ₗ[A] N) :
    liftEquiv R A M N m (f ∘ₗ transition R h) =
      Submodule.inclusion (differentialOperators_mono h) (liftEquiv R A M N n f) := by
  ext x
  simp

end Functoriality

section LowOrder

variable {R A M M' : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']

variable (R A M) in
/-- Principal parts of order `0` are canonically `A`-linearly isomorphic to `M`. -/
def zeroEquiv : PrincipalParts R A M 0 ≃ₗ[A] M :=
  -- `M` is an additive group, as a module over the ring `A`; `lift` needs this structure.
  letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup A
  LinearEquiv.ofLinearMap
    (lift ⟨(LinearMap.id : M →ₗ[A] M).restrictScalars R,
      LinearMap.restrictScalars_mem_differentialOperators_zero _⟩)
    (differentialOperatorsZeroEquiv R A M _ ⟨jet R A M 0, jet_mem_differentialOperators 0⟩)
    (by ext x; simp)
    (by ext x; simp)

@[simp]
theorem zeroEquiv_jet (x : M) : zeroEquiv R A M (jet R A M 0 x) = x := by
  simp [zeroEquiv]

@[simp]
theorem zeroEquiv_symm_apply (x : M) : (zeroEquiv R A M).symm x = jet R A M 0 x := by
  apply (zeroEquiv R A M).injective
  simp

variable (R A M) in
/-- The `A`-linear counit (augmentation) `PrincipalParts R A M m →ₗ[A] M`, sending `jet m x` to
`x`. -/
def counit (m : ℕ) : PrincipalParts R A M m →ₗ[A] M :=
  (zeroEquiv R A M).toLinearMap ∘ₗ transition R (Nat.zero_le m)

@[simp]
theorem counit_jet (m : ℕ) (x : M) : counit R A M m (jet R A M m x) = x := by
  simp [counit]

/-- The counit is surjective, since the jet is a section of it. -/
theorem counit_surjective (m : ℕ) : Function.Surjective (counit R A M m) :=
  Function.LeftInverse.surjective (counit_jet m)

@[simp]
theorem counit_zero : counit R A M 0 = (zeroEquiv R A M).toLinearMap := by
  simp [counit]

theorem counit_comp_transition {n m : ℕ} (h : n ≤ m) :
    counit R A M n ∘ₗ transition R h = counit R A M m := by
  ext x
  simp

theorem counit_comp_mapAlgebra {B M_B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [AddCommMonoid M_B] [Module R M_B] [Module A M_B] [Module B M_B]
    [IsScalarTower A B M_B] [IsScalarTower R B M_B] (m : ℕ) (fM : M →ₗ[A] M_B) :
    (counit R B M_B m).restrictScalars A ∘ₗ mapAlgebra R B fM m = fM ∘ₗ counit R A M m := by
  ext x
  simp

theorem counit_comp_map (m : ℕ) (φ : M →ₗ[A] M') :
    counit R A M' m ∘ₗ map R φ m = φ ∘ₗ counit R A M m :=
  -- The case `B = A`, where `LinearMap.restrictScalars A` is the identity by definition.
  counit_comp_mapAlgebra m φ

end LowOrder

/-! ### Self principal parts and order one -/

section JetDerivation

variable (R A : Type*) [CommSemiring R] [CommRing A] [Algebra R A]

/-- The derivation `A → PrincipalParts R A A 1` induced by the universal first-order jet,
sending `a` to `jet 1 a - a • jet 1 1`. -/
def jetDerivation : Derivation R A (PrincipalParts R A A 1) :=
  (jet R A A 1).derivationOfMemDifferentialOperatorsOne (jet_mem_differentialOperators 1)

@[simp]
theorem jetDerivation_apply (a : A) :
    jetDerivation R A a = jet R A A 1 a - a • jet R A A 1 1 := by
  simp [jetDerivation]

end JetDerivation

section AlgebraAndOrderOne

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Over a commutative ring `R`, `PrincipalParts R A A m` is `A`-linearly isomorphic to the
truncated diagonal quotient ring `(A ⊗[R] A) ⧸ (KaehlerDifferential.ideal R A) ^ (m + 1)` with its
left `A`-module structure. -/
def selfEquiv (m : ℕ) :
    PrincipalParts R A A m ≃ₗ[A] (A ⊗[R] A) ⧸ (KaehlerDifferential.ideal R A) ^ (m + 1) :=
  Submodule.quotEquivOfEq _ _ (principalPartsRel_self R A m) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv A ((KaehlerDifferential.ideal R A) ^ (m + 1))

@[simp]
theorem selfEquiv_mkQ (m : ℕ) (z : A ⊗[R] A) :
    selfEquiv R A m (mkQ R A A m z) = Ideal.Quotient.mk _ z := by
  rw [selfEquiv, mkQ_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    Submodule.Quotient.restrictScalarsEquiv_mk, Ideal.Quotient.mk_eq_mk]

@[simp]
theorem selfEquiv_jet (m : ℕ) (a : A) :
    selfEquiv R A m (jet R A A m a) = Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] a) := by
  rw [jet_apply, selfEquiv_mkQ]

@[simp]
theorem selfEquiv_symm_mk (m : ℕ) (z : A ⊗[R] A) :
    (selfEquiv R A m).symm (Ideal.Quotient.mk _ z) = mkQ R A A m z := by
  rw [LinearEquiv.symm_apply_eq, selfEquiv_mkQ]

@[simp]
theorem selfEquiv_symm_one (m : ℕ) : (selfEquiv R A m).symm 1 = jet R A A m 1 := by
  rw [LinearEquiv.symm_apply_eq, selfEquiv_jet, ← Algebra.TensorProduct.one_def, map_one]

/-- Over a commutative ring `R`, first-order principal parts of `A` split canonically as
`Ω[A⁄R] × A`, sending `jet 1 a` to `(KaehlerDifferential.D R A a, a)` and
`(KaehlerDifferential.D R A a, b)` to `(jet 1 a - a • jet 1 1) + b • jet 1 1`. -/
def oneEquiv : PrincipalParts R A A 1 ≃ₗ[A] Ω[A⁄R] × A :=
  LinearEquiv.ofLinearMap
    ((lift ⟨KaehlerDifferential.D R A,
        (KaehlerDifferential.D R A).mem_differentialOperators_one⟩).prod (counit R A A 1))
    ((jetDerivation R A).liftKaehlerDifferential.coprod
      (LinearMap.toSpanSingleton A (PrincipalParts R A A 1) (jet R A A 1 1)))
    (by ext <;> simp)
    (hom_ext fun a ↦ by simp)

@[simp]
theorem oneEquiv_jet (a : A) :
    oneEquiv R A (jet R A A 1 a) = (KaehlerDifferential.D R A a, a) := by
  simp [oneEquiv]

@[simp]
theorem oneEquiv_symm_apply (ω : Ω[A⁄R]) (b : A) :
    (oneEquiv R A).symm (ω, b) =
      (jetDerivation R A).liftKaehlerDifferential ω + b • jet R A A 1 1 := by
  simp [oneEquiv]

@[simp]
theorem oneEquiv_apply_fst (z : PrincipalParts R A A 1) :
    (oneEquiv R A z).1 =
      lift ⟨KaehlerDifferential.D R A,
        (KaehlerDifferential.D R A).mem_differentialOperators_one⟩ z := by
  simp [oneEquiv]

@[simp]
theorem oneEquiv_apply_snd (z : PrincipalParts R A A 1) :
    (oneEquiv R A z).2 = counit R A A 1 z := by
  simp [oneEquiv]

end AlgebraAndOrderOne

/-! ### Composition comultiplication (`P^(m + n)(M) → P^m(P^n(M))`) -/

section Comul

variable (R A M : Type*) [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Grothendieck's composition map (EGA IV₄, 16.8.9.2): the unique `A`-linear map
`PrincipalParts R A M (m + n) →ₗ[A] PrincipalParts R A (PrincipalParts R A M n) m` carrying the
universal `(m + n)`-jet to the iterated jet `x ↦ jet m (jet n x)`. -/
def comul (m n : ℕ) :
    PrincipalParts R A M (m + n) →ₗ[A] PrincipalParts R A (PrincipalParts R A M n) m :=
  lift ⟨jet R A (PrincipalParts R A M n) m ∘ₗ jet R A M n,
    comp_mem_differentialOperators (jet_mem_differentialOperators m)
      (jet_mem_differentialOperators n)⟩

variable {R A M}

@[simp]
theorem comul_jet (m n : ℕ) (x : M) :
    comul R A M m n (jet R A M (m + n) x) =
      jet R A (PrincipalParts R A M n) m (jet R A M n x) :=
  lift_jet _ x

/-- Left counit law for `comul`: applying `counit` to the outer principal parts of order `m`
recovers the canonical order transition from `m + n` to `n`. -/
theorem counit_comp_comul (m n : ℕ) :
    counit R A (PrincipalParts R A M n) m ∘ₗ comul R A M m n =
      transition R (Nat.le_add_left n m) := by
  ext x
  simp

/-- Right counit law for `comul`: applying `counit` to the inner principal parts of order `n`
recovers the canonical order transition from `m + n` to `m`. For `n = 0` this transition is the
identity, by `transition_rfl`. -/
theorem map_counit_comp_comul (m n : ℕ) :
    map R (counit R A M n) m ∘ₗ comul R A M m n = transition R (Nat.le_add_right m n) := by
  ext x
  simp

/-- Coassociativity of `comul`: the two ways of decomposing `k + (m + n)`-jets into iterated
`k`-, `m`-, and `n`-jets agree up to the associativity transition `k + m + n ≤ k + (m + n)`. -/
theorem comul_coassoc (k m n : ℕ) :
    map R (comul R A M m n) k ∘ₗ comul R A M k (m + n) =
      comul R A (PrincipalParts R A M n) k m ∘ₗ comul R A M (k + m) n ∘ₗ
        transition R (by omega : k + m + n ≤ k + (m + n)) := by
  ext x
  simp

/-- Compatibility of `comul` with order transitions in both indices. -/
theorem transition_comp_comul {m m' n n' : ℕ} (hm : m' ≤ m) (hn : n' ≤ n) :
    transition R hm ∘ₗ map R (transition R hn) m ∘ₗ comul R A M m n =
      comul R A M m' n' ∘ₗ transition R (Nat.add_le_add hm hn) := by
  ext x
  simp

/-- Naturality of `comul` along an algebra tower `R → A → B` and an `A`-linear map
`fM : M →ₗ[A] M_B` into a `B`-module; in particular, `comul` is compatible with localization. -/
theorem mapAlgebra_comp_comul {B M_B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [AddCommMonoid M_B] [Module R M_B] [Module A M_B] [Module B M_B]
    [IsScalarTower A B M_B] [IsScalarTower R B M_B] (m n : ℕ) (fM : M →ₗ[A] M_B) :
    mapAlgebra R B (mapAlgebra R B fM n) m ∘ₗ comul R A M m n =
      (comul R B M_B m n).restrictScalars A ∘ₗ mapAlgebra R B fM (m + n) := by
  ext x
  simp

/-- Naturality of `comul` with respect to an `A`-linear map `φ : M →ₗ[A] M'`. -/
theorem map_comp_comul {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module A M']
    [IsScalarTower R A M'] (m n : ℕ) (φ : M →ₗ[A] M') :
    map R (map R φ n) m ∘ₗ comul R A M m n = comul R A M' m n ∘ₗ map R φ (m + n) :=
  -- The case `B = A`, where `LinearMap.restrictScalars A` is the identity by definition.
  mapAlgebra_comp_comul m n φ

/-- Under the universal property `lift`, composition `P ∘ₗ Q` of differential operators of orders
at most `m` and `n` factors as `lift P ∘ₗ map R (lift Q) m ∘ₗ comul R A M m n`. -/
theorem lift_comp {N O : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    [AddCommGroup O] [Module R O] [Module A O] [IsScalarTower R A O]
    {m n : ℕ} (P : differentialOperators R A N O m) (Q : differentialOperators R A M N n) :
    lift ⟨(P : N →ₗ[R] O) ∘ₗ (Q : M →ₗ[R] N),
      comp_mem_differentialOperators P.property Q.property⟩ =
      lift P ∘ₗ map R (lift Q) m ∘ₗ comul R A M m n := by
  ext x
  simp

-- For `M = A`, `comul` sends the coordinate increment `t = jet a - a • jet 1` to `t₁ + t₂`, the sum
-- of the increments of the outer and of the inner jet.
example (m n : ℕ) (a : A) :
    comul R A A m n (jet R A A (m + n) a - a • jet R A A (m + n) 1) =
      (jet R A _ m (a • jet R A A n 1) - a • jet R A _ m (jet R A A n 1)) +
        jet R A _ m (jet R A A n a - a • jet R A A n 1) := by
  simp

end Comul

end PrincipalParts

end TauCeti
