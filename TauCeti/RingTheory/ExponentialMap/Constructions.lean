/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Invariants
public import Mathlib.Algebra.MvPolynomial.Supported
import TauCeti.Algebra.MvPolynomial.Supported

/-!
# Transport, polynomial extension and shifts of exponential maps

An exponential map `φ` on `A` can be transported along an isomorphism `e : A ≃ₐ[R] B`, and it
extends to a polynomial ring `A[xᵢ : i ∈ σ]` by fixing the variables. The invariants are
`e (A^φ)` and the polynomials with coefficients in `A^φ`. On the polynomial ring `R[xᵢ : i ∈ σ]`
over any commutative ring `R` there is, for every `j`, the *shift* `xⱼ ↦ xⱼ + t` which fixes the
other variables; its invariants are the polynomials in the variables other than `xⱼ`.

## Main definitions

* `TauCeti.ExponentialMap.congr`: transport along an isomorphism of algebras.
* `TauCeti.ExponentialMap.mvPolynomial`: the extension of `φ` to `MvPolynomial σ A` that fixes the
  variables.
* `TauCeti.ExponentialMap.shift`: the exponential map `xⱼ ↦ xⱼ + t` on `MvPolynomial σ R`.

## Main results

* `TauCeti.ExponentialMap.invariants_congr`: `(φ.congr e).invariants = e (A^φ)`.
* `TauCeti.ExponentialMap.coeff_coeff_mvPolynomial`: the extension of `φ` acts coefficientwise.
* `TauCeti.ExponentialMap.mem_invariants_mvPolynomial`: the invariants of the extension are the
  polynomials whose coefficients are invariants of `φ`.
* `TauCeti.ExponentialMap.invariants_shift`: the invariants of the shift of `xⱼ` are the
  polynomials in the other variables.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, §2.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti

namespace ExponentialMap

/-! ### Transport along an isomorphism -/

section Congr

variable {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (φ : ExponentialMap R A) (e : A ≃ₐ[R] B)

/-- The **transport** of an exponential map on `A` along an isomorphism `e : A ≃ₐ[R] B`: the
exponential map `b ↦ e (φ (e⁻¹ b))` on `B`, with `e` applied to the coefficients. -/
noncomputable def congr : ExponentialMap R B where
  toAlgHom := (mapAlgHom (e : A →ₐ[R] B)).comp (φ.toAlgHom.comp (e.symm : B →ₐ[R] A))
  coeff_toAlgHom_zero' b := by simp
  map_toAlgHom' b := map_eq_aeval_iff.2 fun i j ↦ by
    have h := congrArg e (φ.coeff_coeff i j (e.symm b))
    simpa [coeff_apply] using h

theorem congr_apply (b : B) : φ.congr e b = (φ (e.symm b)).map (e : A →+* B) := (rfl)

@[simp]
theorem congr_apply_apply (a : A) : φ.congr e (e a) = (φ a).map (e : A →+* B) := by
  rw [congr_apply, e.symm_apply_apply]

@[simp]
theorem coeff_congr_apply (n : ℕ) (b : B) :
    (φ.congr e).coeff n b = e (φ.coeff n (e.symm b)) := by
  simp [coeff_apply, congr_apply]

@[simp]
theorem congr_symm_congr : (φ.congr e).congr e.symm = φ :=
  ext_coeff fun n ↦ LinearMap.ext fun a ↦ by simp

@[simp]
theorem congr_refl : φ.congr AlgEquiv.refl = φ :=
  ext_coeff fun n ↦ LinearMap.ext fun a ↦ by simp

/-- Transport along a composite isomorphism is the composite of the transports. -/
theorem congr_trans {C : Type*} [CommRing C] [Algebra R C] (e' : B ≃ₐ[R] C) :
    φ.congr (e.trans e') = (φ.congr e).congr e' :=
  ext_coeff fun n ↦ LinearMap.ext fun c ↦ by simp

@[simp]
theorem congr_trivial : (trivial R A).congr e = trivial R B :=
  ext_coeff fun n ↦ LinearMap.ext fun b ↦ by
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

@[simp]
theorem congr_eq_trivial_iff : φ.congr e = trivial R B ↔ φ = trivial R A :=
  ⟨fun h ↦ by rw [← φ.congr_symm_congr e, h, congr_trivial], fun h ↦ by rw [h, congr_trivial]⟩

@[simp]
theorem mem_invariants_congr {b : B} : b ∈ (φ.congr e).invariants ↔ e.symm b ∈ φ.invariants := by
  simp [mem_invariants_iff_coeff]

/-- The invariants of the transport of `φ` along `e` are the images under `e` of the invariants
of `φ`. -/
theorem invariants_congr : (φ.congr e).invariants = φ.invariants.map (e : A →ₐ[R] B) := by
  ext b
  rw [mem_invariants_congr, Subalgebra.mem_map]
  exact ⟨fun h ↦ ⟨_, h, e.apply_symm_apply b⟩, by rintro ⟨a, ha, rfl⟩; simpa using ha⟩

end Congr

/-! ### Extension to a polynomial ring -/

section MvPolynomial

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (φ : ExponentialMap R A)
  (σ : Type*)

/-- The algebra homomorphism `A[xᵢ] → A[xᵢ][t]` that is `φ` on `A` and fixes the variables. -/
private noncomputable def mvPolynomialAlgHom :
    MvPolynomial σ A →ₐ[R] (MvPolynomial σ A)[X] :=
  MvPolynomial.aevalTower
    ((mapAlgHom (IsScalarTower.toAlgHom R A (MvPolynomial σ A))).comp φ.toAlgHom)
    fun i ↦ C (MvPolynomial.X i)

private theorem coeff_mvPolynomialAlgHom (n : ℕ) (p : MvPolynomial σ A) (m : σ →₀ ℕ) :
    ((φ.mvPolynomialAlgHom σ p).coeff n).coeff m = φ.coeff n (p.coeff m) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    classical
    have h : φ.mvPolynomialAlgHom σ (MvPolynomial.monomial d a) =
        (φ a).map (MvPolynomial.C : A →+* MvPolynomial σ A) * C (MvPolynomial.monomial d 1) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_one, one_mul, map_mul,
        mvPolynomialAlgHom, MvPolynomial.aevalTower_C, Finsupp.prod, map_prod, map_prod]
      simp [MvPolynomial.algebraMap_eq]
    rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_map, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, coeff_apply]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]

/-- The **extension of an exponential map to a polynomial ring**: the exponential map on
`A[xᵢ : i ∈ σ]` that is `φ` on `A` and fixes the variables. -/
noncomputable def mvPolynomial : ExponentialMap R (MvPolynomial σ A) where
  toAlgHom := φ.mvPolynomialAlgHom σ
  coeff_toAlgHom_zero' p := MvPolynomial.ext _ _ fun m ↦ by simp [coeff_mvPolynomialAlgHom]
  map_toAlgHom' p := map_eq_aeval_iff.2 fun i j ↦ MvPolynomial.ext _ _ fun m ↦ by
    simp only [coeff_mvPolynomialAlgHom, AddMonoidAlgebra.coeff_smul, smul_apply,
      coeff_coeff]

private theorem mvPolynomial_apply (p : MvPolynomial σ A) :
    φ.mvPolynomial σ p = φ.mvPolynomialAlgHom σ p := (rfl)

/-- The extension of `φ` to a polynomial ring acts coefficientwise. -/
@[simp]
theorem coeff_coeff_mvPolynomial (n : ℕ) (p : MvPolynomial σ A) (m : σ →₀ ℕ) :
    ((φ.mvPolynomial σ).coeff n p).coeff m = φ.coeff n (p.coeff m) := by
  rw [coeff_apply, mvPolynomial_apply, coeff_mvPolynomialAlgHom]

@[simp]
theorem mvPolynomial_C (a : A) : φ.mvPolynomial σ (MvPolynomial.C a) =
    (φ a).map (MvPolynomial.C : A →+* MvPolynomial σ A) := by
  simp [mvPolynomial_apply, mvPolynomialAlgHom, MvPolynomial.algebraMap_eq]

@[simp]
theorem mvPolynomial_X (i : σ) :
    φ.mvPolynomial σ (MvPolynomial.X i) = C (MvPolynomial.X i) := by
  simp [mvPolynomial_apply, mvPolynomialAlgHom]

/-- The invariants of the extension of `φ` to a polynomial ring are the polynomials whose
coefficients are invariants of `φ`. -/
theorem mem_invariants_mvPolynomial {p : MvPolynomial σ A} :
    p ∈ (φ.mvPolynomial σ).invariants ↔ ∀ m, p.coeff m ∈ φ.invariants := by
  simp only [mem_invariants_iff_coeff, MvPolynomial.ext_iff, coeff_coeff_mvPolynomial,
    AddMonoidAlgebra.coeff_zero, zero_apply]
  exact ⟨fun h m n hn ↦ h n hn m, fun h n hn m ↦ h m n hn⟩

@[simp]
theorem C_mem_invariants_mvPolynomial {a : A} :
    MvPolynomial.C a ∈ (φ.mvPolynomial σ).invariants ↔ a ∈ φ.invariants := by
  rw [mem_invariants_iff, mvPolynomial_C, mem_invariants_iff, ← Polynomial.map_C,
    (Polynomial.map_injective _ (MvPolynomial.C_injective σ A)).eq_iff]

@[simp]
theorem mvPolynomial_trivial :
    (trivial R A).mvPolynomial σ = trivial R (MvPolynomial σ A) :=
  invariants_eq_top_iff.1 <| Algebra.eq_top_iff.2 fun _ ↦
    (mem_invariants_mvPolynomial _ σ).2 fun _ ↦ by simp

/-- The extension of `φ` to a polynomial ring is trivial exactly when `φ` is. -/
@[simp]
theorem mvPolynomial_eq_trivial_iff :
    φ.mvPolynomial σ = trivial R (MvPolynomial σ A) ↔ φ = trivial R A := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mvPolynomial_trivial]⟩
  refine invariants_eq_top_iff.1 (Algebra.eq_top_iff.2 fun a ↦ ?_)
  rw [← φ.C_mem_invariants_mvPolynomial σ, h, invariants_trivial]
  exact Algebra.mem_top

end MvPolynomial

/-! ### Shifts of the variables -/

section Shift

variable {R σ : Type*} [CommRing R]

/-- The **shift** of the variable `xⱼ`: the exponential map on `R[xᵢ : i ∈ σ]` over `R` that sends
`xⱼ` to `xⱼ + t` and fixes the other variables. -/
noncomputable def shift (j : σ) : ExponentialMap R (MvPolynomial σ R) :=
  letI := Classical.decEq σ
  ofAlgHom
    (MvPolynomial.aeval fun i ↦
      C (MvPolynomial.X i) + (Pi.single j X : σ → (MvPolynomial σ R)[X]) i)
    (by
      ext1 i
      rcases eq_or_ne i j with rfl | hi <;> simp [*])
    (by
      ext1 i
      rcases eq_or_ne i j with rfl | hi <;> simp [*, add_assoc])

@[simp]
theorem shift_X_self (j : σ) :
    shift (R := R) j (MvPolynomial.X j) = C (MvPolynomial.X j) + X := by
  simp [shift]

@[simp]
theorem shift_X_of_ne {i j : σ} (h : i ≠ j) :
    shift (R := R) j (MvPolynomial.X i) = C (MvPolynomial.X i) := by
  simp [shift, h]

/-- The invariants of the shift of `xⱼ` are the polynomials in the variables other than `xⱼ`. -/
@[simp]
theorem invariants_shift (j : σ) :
    (shift (R := R) j).invariants = MvPolynomial.supported R {j}ᶜ := by
  refine le_antisymm (fun p hp ↦ ?_) (Algebra.adjoin_le ?_)
  · -- Setting `xⱼ = 0` in the coefficients and then `t = xⱼ` recovers `p` from `φ p`.
    let f := MvPolynomial.restrictVars R ({j}ᶜ : Set σ)
    have h : (eval₂AlgHom f (MvPolynomial.X j : MvPolynomial σ R) fun _ ↦ Commute.all _ _).comp
        (shift (R := R) j).toAlgHom = AlgHom.id R _ := by
      ext1 i
      rcases eq_or_ne i j with rfl | hi <;> simp [f, *]
    have hp' := DFunLike.congr_fun h p
    rw [AlgHom.comp_apply, coe_toAlgHom, mem_invariants_iff.1 hp] at hp'
    exact MvPolynomial.restrictVars_eq_self_iff.1 (by simpa using hp')
  · rintro _ ⟨i, hi, rfl⟩
    exact mem_invariants_iff.2 (shift_X_of_ne hi)

/-- The shift of a variable is not trivial. -/
theorem shift_ne_trivial [Nontrivial R] (j : σ) :
    shift (R := R) j ≠ trivial R (MvPolynomial σ R) := by
  rw [Ne, ← invariants_eq_top_iff, invariants_shift]
  intro h
  exact MvPolynomial.X_mem_supported.1 (h ▸ Algebra.mem_top :
    MvPolynomial.X j ∈ MvPolynomial.supported R {j}ᶜ) (Set.mem_singleton j)

end Shift

end ExponentialMap

end TauCeti
