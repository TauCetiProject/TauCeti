/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.DividedPower
public import TauCeti.RingTheory.Derivation.HasseSchmidt.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# Exponential maps

An *exponential map* on a commutative `R`-algebra `A` is an `R`-algebra homomorphism
`φ : A → A[t]` such that `φ a` has constant term `a` and `φ_s ∘ φ_t = φ_{s+t}`. In `A[X][Y]`,
with `s = X` the inner variable and `t = Y` the outer one, the second condition reads
`(φ a).map φ = aeval (C X + Y) (φ a)`. Exponential maps are the algebraic form of an
action of the additive group `𝔾ₐ` on `Spec A`, in every characteristic; over `ℚ` they are the
exponentials `exp (t D)` of the locally nilpotent derivations `D` of `A`.

Writing `φ a = ∑ₙ Dₙ a • tⁿ`, the components `Dₙ = φ.coeff n : A →ₗ[R] A` satisfy

* `D₀ = 1`, and each `a` is killed by all but finitely many `Dₙ`;
* the higher Leibniz rule `Dₙ (a b) = ∑_{i + j = n} Dᵢ a * Dⱼ b`, and `Dₙ` vanishes on the image
  of `R` for `n ≥ 1`;
* the iterative rule `Dᵢ ∘ Dⱼ = (i + j choose i) • D_{i+j}`, which is equivalent to the second
  axiom (`TauCeti.ExponentialMap.map_eq_aeval_iff`).

So the components of an exponential map form a Hasse–Schmidt derivation of infinite order which
is a locally finite divided-power family, and conversely every such Hasse–Schmidt derivation is
the family of components of exactly one exponential map
(`TauCeti.ExponentialMap.equivHasseSchmidtDerivation`). Consequences of the iterative rule are
that the `Dᵢ` commute, that `D₁` is a derivation with `D₁ ^ n = n! • Dₙ`, and that
`Dₙ ^ p = 0` for `n ≠ 0` when a natural number `p ≠ 0` is zero in `A`. When moreover `p` is
prime, `φ` is determined by the components `D_{pʲ}`.

## Main definitions

* `TauCeti.ExponentialMap R A`: exponential maps on `A` over `R`.
* `TauCeti.ExponentialMap.ofAlgHom`: the exponential map of an algebra homomorphism `A → A[t]`
  satisfying the axioms as identities of algebra homomorphisms.
* `TauCeti.ExponentialMap.trivial`: the trivial exponential map `a ↦ C a`.
* `TauCeti.ExponentialMap.coeff`: the components `Dₙ` of an exponential map.
* `TauCeti.ExponentialMap.toHasseSchmidtDerivation`,
  `TauCeti.ExponentialMap.ofHasseSchmidtDerivation`,
  `TauCeti.ExponentialMap.equivHasseSchmidtDerivation`: exponential maps are the Hasse–Schmidt
  derivations of `A` to itself which are locally finite divided-power families.
* `TauCeti.ExponentialMap.derivation`: the derivation `D₁`.

## Main results

* `TauCeti.ExponentialMap.coeff_mul`: the higher Leibniz rule.
* `TauCeti.ExponentialMap.map_eq_aeval_iff`: for an algebra map `f : A → A[t]` and `a : A`,
  the identity `φ_s (φ_t a) = φ_{s+t} a` is equivalent to the iterative rule at `a`.
* `TauCeti.ExponentialMap.apply_coeff`: `φ ∘ Dₙ = hasseDeriv n ∘ φ`.
* `TauCeti.ExponentialMap.coeff_coeff`, `TauCeti.ExponentialMap.isDividedPowerFamily_coeff`: the
  iterative rule.
* `TauCeti.ExponentialMap.commute_coeff`, `TauCeti.ExponentialMap.coeff_one_pow`,
  `TauCeti.ExponentialMap.coeff_pow_eq_zero`: the components commute, `D₁ ^ n = n! • Dₙ`, and
  `Dₙ ^ p = 0` for `n ≠ 0` if the natural number `p ≠ 0` is zero in `A`.
* `TauCeti.ExponentialMap.ext_coeff_prime_pow`: if the prime `p` is zero in `A`, an exponential
  map is determined by the components `D_{pʲ}`.
* `TauCeti.ExponentialMap.injective`, `TauCeti.ExponentialMap.apply_eq_C_iff`: an exponential
  map is injective, and `φ a = C a` exactly when `Dₙ a = 0` for all `n ≠ 0`.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, §2.
* S. Kuroda, *A generalization of Nakai's theorem on locally finite iterative higher
  derivations*, Osaka J. Math. 54 (2017), 335–341, §1, conditions (E1) and (E2).
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti

/-- An **exponential map** on the `R`-algebra `A`: an `R`-algebra homomorphism `φ : A → A[t]` such
that `φ a` has constant term `a`, and `φ_s (φ_t a) = φ_{s+t} a` for all `a`. In `A[X][Y]` the
inner variable `X` is `s` and the outer variable `Y` is `t`. -/
structure ExponentialMap (R A : Type*) [CommSemiring R] [CommRing A] [Algebra R A] where
  /-- The underlying algebra homomorphism `A → A[t]`. -/
  toAlgHom : A →ₐ[R] A[X]
  coeff_toAlgHom_zero' : ∀ a, (toAlgHom a).coeff 0 = a
  map_toAlgHom' : ∀ a, (toAlgHom a).map (toAlgHom : A →+* A[X]) =
    aeval (C X + Y : A[X][Y]) (toAlgHom a)

namespace ExponentialMap

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

instance : FunLike (ExponentialMap R A) A A[X] where
  coe φ := φ.toAlgHom
  coe_injective φ ψ h := by
    obtain ⟨φ, _, _⟩ := φ
    obtain ⟨ψ, _, _⟩ := ψ
    congr
    exact DFunLike.coe_injective h

instance : AlgHomClass (ExponentialMap R A) R A A[X] where
  map_mul φ := map_mul φ.toAlgHom
  map_one φ := map_one φ.toAlgHom
  map_add φ := map_add φ.toAlgHom
  map_zero φ := map_zero φ.toAlgHom
  commutes φ := φ.toAlgHom.commutes

variable (φ : ExponentialMap R A)

@[simp]
theorem coe_toAlgHom : ⇑φ.toAlgHom = φ := rfl

@[simp]
theorem coe_mk (f : A →ₐ[R] A[X]) (h₀ h₁) : ⇑(⟨f, h₀, h₁⟩ : ExponentialMap R A) = f := rfl

@[ext]
theorem ext {φ ψ : ExponentialMap R A} (h : ∀ a, φ a = ψ a) : φ = ψ :=
  DFunLike.ext _ _ h

/-- The second axiom of an exponential map: `φ_s (φ_t a) = φ_{s+t} a`. -/
theorem map_apply_eq_aeval (a : A) :
    (φ a).map (φ : A →+* A[X]) = aeval (C X + Y : A[X][Y]) (φ a) :=
  φ.map_toAlgHom' a

/-- The value of `φ a` at `t = 0` is `a`. -/
@[simp]
theorem eval_zero_apply (a : A) : (φ a).eval 0 = a := by
  rw [← coeff_zero_eq_eval_zero]
  exact φ.coeff_toAlgHom_zero' a

/-! ### The axioms as identities of algebra homomorphisms -/

/-- **An exponential map from identities of algebra homomorphisms.** The two axioms for
`f : A → A[t]` say that two pairs of algebra homomorphisms agree: `f` followed by evaluation at
`t = 0` is the identity, and `f_s ∘ f_t = f_{s+t}`. In this form they can be checked on
generators of `A`. -/
noncomputable def ofAlgHom (f : A →ₐ[R] A[X])
    (h₀ : ((aeval (0 : A)).restrictScalars R).comp f = AlgHom.id R A)
    (h₁ : (mapAlgHom f).comp f = ((aeval (C X + Y : A[X][Y])).restrictScalars R).comp f) :
    ExponentialMap R A where
  toAlgHom := f
  coeff_toAlgHom_zero' a := by
    rw [coeff_zero_eq_eval_zero]
    simpa using DFunLike.congr_fun h₀ a
  map_toAlgHom' a := DFunLike.congr_fun h₁ a

@[simp]
theorem ofAlgHom_apply (f : A →ₐ[R] A[X]) (h₀ h₁) (a : A) : ofAlgHom f h₀ h₁ a = f a := (rfl)

/-! ### The trivial exponential map -/

variable (R A) in
/-- The **trivial exponential map** `a ↦ C a`, corresponding to the trivial action of the
additive group. -/
noncomputable def trivial : ExponentialMap R A where
  toAlgHom := CAlgHom
  coeff_toAlgHom_zero' a := by simp
  map_toAlgHom' a := by simp

@[simp]
theorem trivial_apply (a : A) : trivial R A a = C a := (rfl)

/-! ### Components -/

/-- The **components** `Dₙ = φ.coeff n` of an exponential map: `Dₙ a` is the coefficient of
`tⁿ` in `φ a`. -/
noncomputable def coeff (n : ℕ) : A →ₗ[R] A :=
  (lcoeff A n).restrictScalars R ∘ₗ φ.toAlgHom.toLinearMap

theorem coeff_apply (n : ℕ) (a : A) : φ.coeff n a = (φ a).coeff n := (rfl)

/-- The first axiom of an exponential map: `φ a` has constant term `a`. -/
@[simp]
theorem coeff_apply_zero (a : A) : (φ a).coeff 0 = a :=
  φ.coeff_toAlgHom_zero' a

@[simp]
theorem coeff_zero_apply (a : A) : φ.coeff 0 a = a :=
  φ.coeff_apply_zero a

/-- The component `D₀` is the identity. -/
theorem coeff_zero : φ.coeff 0 = LinearMap.id :=
  LinearMap.ext φ.coeff_zero_apply

/-- The **higher Leibniz rule** `Dₙ (a b) = ∑_{i + j = n} Dᵢ a * Dⱼ b`. -/
theorem coeff_mul (n : ℕ) (a b : A) :
    φ.coeff n (a * b) = ∑ p ∈ Finset.antidiagonal n, φ.coeff p.1 a * φ.coeff p.2 b := by
  simp only [coeff_apply, map_mul, Polynomial.coeff_mul]

/-- The components vanish on the image of `R`, except for `D₀ = id`. -/
@[simp]
theorem coeff_algebraMap (n : ℕ) (r : R) :
    φ.coeff n (algebraMap R A r) = if n = 0 then algebraMap R A r else 0 := by
  rw [coeff_apply, AlgHomClass.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C]

@[simp]
theorem coeff_one (n : ℕ) : φ.coeff n 1 = if n = 0 then 1 else 0 := by
  simpa using φ.coeff_algebraMap n 1

@[simp]
theorem coeff_trivial (n : ℕ) (a : A) : (trivial R A).coeff n a = if n = 0 then a else 0 := by
  rw [coeff_apply, trivial_apply, Polynomial.coeff_C]

/-- An exponential map is determined by its components. -/
theorem ext_coeff {φ ψ : ExponentialMap R A} (h : ∀ n, φ.coeff n = ψ.coeff n) : φ = ψ :=
  ext fun a ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by rw [← coeff_apply, ← coeff_apply, h]

/-- An exponential map is injective: `a` is the constant term of `φ a`. -/
theorem injective : Function.Injective φ := fun a b h ↦ by
  rw [← φ.coeff_zero_apply a, ← φ.coeff_zero_apply b, coeff_apply, coeff_apply, h]

/-- `φ a = C a` exactly when all components of positive index vanish at `a`. -/
theorem apply_eq_C_iff (a : A) : φ a = C a ↔ ∀ n ≠ 0, φ.coeff n a = 0 := by
  refine (AddMonoidAlgebra.ext_iff.trans Finsupp.ext_iff).trans <| forall_congr' fun n ↦ ?_
  rw [← coeff_apply, Polynomial.coeff_C]
  split_ifs with hn <;> simp [hn]

/-! ### The iterative rule -/

/-- **The second axiom of an exponential map is the iterative rule.** For an algebra map
`f : A → A[t]` with components `Dₙ a = (f a).coeff n`, the identity `f_s (f_t a) = f_{s+t} a` holds
exactly when `Dᵢ (Dⱼ a) = (i + j choose i) • D_{i+j} a` for all `i`, `j`. -/
theorem map_eq_aeval_iff {f : A →ₐ[R] A[X]} {a : A} :
    (f a).map (f : A →+* A[X]) = aeval (C X + Y : A[X][Y]) (f a) ↔
      ∀ i j, (f ((f a).coeff j)).coeff i = (i + j).choose i • (f a).coeff (i + j) := by
  rw [forall_comm, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Polynomial.coeff_map, coeff_aeval_C_X_add_Y, AddMonoidAlgebra.ext_iff,
    Finsupp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hasseDeriv_coeff, ← Nat.choose_symm_add, nsmul_eq_mul, RingHom.coe_coe]

/-- **An exponential map intertwines its components with the Hasse derivatives**:
`φ (Dₙ a) = hasseDeriv n (φ a)`. -/
theorem apply_coeff (n : ℕ) (a : A) : φ (φ.coeff n a) = hasseDeriv n (φ a) := by
  have h := congrArg (fun p : A[X][Y] ↦ p.coeff n) (φ.map_apply_eq_aeval a)
  rw [coeff_apply]
  simpa only [Polynomial.coeff_map, coeff_aeval_C_X_add_Y, RingHom.coe_coe] using h

/-- **The iterative rule** `Dᵢ (Dⱼ a) = (i + j choose i) • D_{i+j} a`. -/
theorem coeff_coeff (i j : ℕ) (a : A) :
    φ.coeff i (φ.coeff j a) = (i + j).choose i • φ.coeff (i + j) a :=
  map_eq_aeval_iff.1 (φ.map_apply_eq_aeval a) i j

/-- **The components of an exponential map form a locally finite divided-power family**:
`D₀ = 1`, `Dᵢ Dⱼ = (i + j choose i) D_{i+j}`, and each `a` is killed by all but finitely many
`Dₙ`. -/
theorem isDividedPowerFamily_coeff : AdditiveGroup.IsDividedPowerFamily φ.coeff where
  zero := φ.coeff_zero
  mul i j := LinearMap.ext fun a ↦ by
    rw [mul_apply_eq_comp, coeff_coeff, LinearMap.smul_apply]
  finite_support a := (φ a).support.finite_toSet.subset fun n hn ↦ by
    rwa [Finset.mem_coe, Polynomial.mem_support_iff]

/-- The components of an exponential map commute. -/
theorem commute_coeff (i j : ℕ) : Commute (φ.coeff i) (φ.coeff j) :=
  φ.isDividedPowerFamily_coeff.commute i j

/-- `D₁ ^ n = n! • Dₙ`: over a `ℚ`-algebra, `Dₙ = D₁ ^ n / n!`. -/
theorem coeff_one_pow (n : ℕ) : φ.coeff 1 ^ n = n.factorial • φ.coeff n :=
  φ.isDividedPowerFamily_coeff.apply_one_pow n

/-- If a natural number `p ≠ 0` is zero in `A`, then `Dₙ ^ p = 0` for every `n ≠ 0`; in
particular `D₁ ^ p = 0`. -/
theorem coeff_pow_eq_zero {p n : ℕ} (hp : p ≠ 0) (hpA : (p : A) = 0) (hn : n ≠ 0) :
    φ.coeff n ^ p = 0 :=
  φ.isDividedPowerFamily_coeff.apply_pow_eq_zero hp hn fun a ↦ by
    rw [nsmul_eq_mul, hpA, zero_mul]

/-- **In characteristic `p`, an exponential map is determined by the components `D_{pʲ}`.** If a
prime `p` is zero in `A` and `φ.coeff (p ^ j) = ψ.coeff (p ^ j)` for all `j`, then `φ = ψ`. -/
theorem ext_coeff_prime_pow {p : ℕ} (hp : p.Prime) (hpA : (p : A) = 0) {φ ψ : ExponentialMap R A}
    (h : ∀ j, φ.coeff (p ^ j) = ψ.coeff (p ^ j)) : φ = ψ :=
  ext_coeff <| congrFun <| φ.isDividedPowerFamily_coeff.eq_of_apply_prime_pow_eq
    ψ.isDividedPowerFamily_coeff hp (fun a ↦ by rw [nsmul_eq_mul, hpA, zero_mul]) h

/-! ### Hasse–Schmidt derivations -/

/-- The components of an exponential map, as a Hasse–Schmidt derivation of infinite order from
`A` to itself. -/
noncomputable def toHasseSchmidtDerivation : HasseSchmidtDerivation R A A ⊤ where
  toFun := φ.coeff
  zeroth_map_one' := by simp
  leibniz' k _ a b := φ.coeff_mul k a b
  eq_zero_of_lt' _ hk := absurd hk not_top_lt

@[simp]
theorem coe_toHasseSchmidtDerivation : ⇑φ.toHasseSchmidtDerivation = φ.coeff :=
  (rfl)

theorem toHasseSchmidtDerivation_apply (n : ℕ) : φ.toHasseSchmidtDerivation n = φ.coeff n :=
  (rfl)

/-- The Hasse–Schmidt derivation of an exponential map is a locally finite divided-power
family: `TauCeti.ExponentialMap.isDividedPowerFamily_coeff` through
`TauCeti.ExponentialMap.coe_toHasseSchmidtDerivation`. -/
theorem isDividedPowerFamily_toHasseSchmidtDerivation :
    AdditiveGroup.IsDividedPowerFamily ⇑φ.toHasseSchmidtDerivation :=
  φ.coe_toHasseSchmidtDerivation ▸ φ.isDividedPowerFamily_coeff

/-- **The exponential map of a locally finite iterative Hasse–Schmidt derivation.** A
Hasse–Schmidt derivation `D` of infinite order from `A` to itself whose components form a locally
finite divided-power family (`D₀ = 1`, `Dᵢ Dⱼ = (i + j choose i) D_{i+j}`, and each `a` is killed
by all but finitely many `Dₙ`) is the family of components of the exponential map
`a ↦ ∑ₙ Dₙ a • tⁿ` (`TauCeti.HasseSchmidtDerivation.toAlgHomPolynomial`). -/
noncomputable def ofHasseSchmidtDerivation (D : HasseSchmidtDerivation R A A ⊤)
    (hD : AdditiveGroup.IsDividedPowerFamily ⇑D) : ExponentialMap R A where
  toAlgHom := D.toAlgHomPolynomial hD.finite_support
  coeff_toAlgHom_zero' a := by
    rw [HasseSchmidtDerivation.coeff_toAlgHomPolynomial_apply, hD.zero, one_apply_eq_self]
  map_toAlgHom' a := map_eq_aeval_iff.2 fun i j ↦ by
    simp only [HasseSchmidtDerivation.coeff_toAlgHomPolynomial_apply, hD.apply_apply]

@[simp]
theorem coeff_ofHasseSchmidtDerivation (D : HasseSchmidtDerivation R A A ⊤)
    (hD : AdditiveGroup.IsDividedPowerFamily ⇑D) (n : ℕ) :
    (ofHasseSchmidtDerivation D hD).coeff n = D n :=
  LinearMap.ext fun a ↦ by
    rw [coeff_apply, ofHasseSchmidtDerivation, coe_mk,
      HasseSchmidtDerivation.coeff_toAlgHomPolynomial_apply]

@[simp]
theorem ofHasseSchmidtDerivation_toHasseSchmidtDerivation :
    ofHasseSchmidtDerivation φ.toHasseSchmidtDerivation
      φ.isDividedPowerFamily_toHasseSchmidtDerivation = φ :=
  ext_coeff fun n ↦ by simp

@[simp]
theorem toHasseSchmidtDerivation_ofHasseSchmidtDerivation (D : HasseSchmidtDerivation R A A ⊤)
    (hD : AdditiveGroup.IsDividedPowerFamily ⇑D) :
    (ofHasseSchmidtDerivation D hD).toHasseSchmidtDerivation = D :=
  HasseSchmidtDerivation.ext fun n a ↦ by simp

variable (R A) in
/-- **Exponential maps are locally finite iterative higher derivations.** The exponential maps on
`A` over `R` correspond to the Hasse–Schmidt derivations `D` of infinite order from `A` to itself
whose components form a locally finite divided-power family, through `φ ↦ (φ.coeff n)ₙ` and
`D ↦ (a ↦ ∑ₙ Dₙ a • tⁿ)`. -/
noncomputable def equivHasseSchmidtDerivation :
    ExponentialMap R A ≃
      {D : HasseSchmidtDerivation R A A ⊤ // AdditiveGroup.IsDividedPowerFamily ⇑D} where
  toFun φ := ⟨φ.toHasseSchmidtDerivation, φ.isDividedPowerFamily_toHasseSchmidtDerivation⟩
  invFun D := ofHasseSchmidtDerivation D.val D.property
  left_inv φ := φ.ofHasseSchmidtDerivation_toHasseSchmidtDerivation
  right_inv D :=
    Subtype.ext (toHasseSchmidtDerivation_ofHasseSchmidtDerivation D.val D.property)

@[simp]
theorem coe_equivHasseSchmidtDerivation_apply :
    (equivHasseSchmidtDerivation R A φ : HasseSchmidtDerivation R A A ⊤) =
      φ.toHasseSchmidtDerivation :=
  (rfl)

@[simp]
theorem equivHasseSchmidtDerivation_symm_apply
    (D : {D : HasseSchmidtDerivation R A A ⊤ // AdditiveGroup.IsDividedPowerFamily ⇑D}) :
    (equivHasseSchmidtDerivation R A).symm D = ofHasseSchmidtDerivation D.val D.property :=
  (rfl)

/-! ### The derivation `D₁` -/

/-- The component `D₁` of an exponential map, as an `R`-derivation of `A`. -/
noncomputable def derivation : Derivation R A A :=
  φ.toHasseSchmidtDerivation.toDerivation fun a ↦ by simp

@[simp]
theorem derivation_apply (a : A) : φ.derivation a = φ.coeff 1 a := by
  rw [derivation, HasseSchmidtDerivation.toDerivation_apply, toHasseSchmidtDerivation_apply]

@[simp]
theorem derivation_trivial : (trivial R A).derivation = 0 :=
  Derivation.ext fun a ↦ by simp

/-- Iterating the derivation gives the factorial multiple of the corresponding component. -/
theorem iterate_derivation_apply (n : ℕ) (a : A) :
    φ.derivation^[n] a = n.factorial • φ.coeff n a := by
  have h : ⇑φ.derivation = ⇑(φ.coeff 1) := funext φ.derivation_apply
  rw [h, ← pow_apply_eq_iterate, coeff_one_pow, LinearMap.smul_apply]

/-- Iterates beyond the degree of the image vanish in every characteristic. -/
theorem iterate_derivation_eq_zero_of_natDegree_lt {a : A} {n : ℕ}
    (h : (φ a).natDegree < n) : φ.derivation^[n] a = 0 := by
  rw [iterate_derivation_apply, coeff_apply, coeff_eq_zero_of_natDegree_lt h, smul_zero]

/-- The derivation of an exponential map is locally nilpotent in every characteristic. -/
theorem exists_iterate_derivation_eq_zero (a : A) : ∃ n, φ.derivation^[n] a = 0 :=
  ⟨_, φ.iterate_derivation_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)⟩

end ExponentialMap

end TauCeti
