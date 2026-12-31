/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.DifferentialPolynomial.Taylor
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Ring.Invertible
import TauCeti.RingTheory.Derivation.Adjoin
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Classical screening derivations of differential polynomials

Let `y : ι → B` be a family of functions with a derivation `D`, such as the coordinates `αⱼ(𝐲)` of
the Cartan part of a connection `D + f - 𝐲` in the simple roots, and let `A` be a matrix, such as
the matrix of the pairings `A j i = ⟨αⱼ, αᵢ^∨⟩`. If `t` is an infinitesimal solution of
`D t = yᵢ t`, then the infinitesimal gauge transformation by `-t` times the simple root vector `i`
moves the family to `yⱼ + A j i • t`. The *screening derivation* `Sᵢ` is the resulting vector field
on differential polynomials. Its values involve the solution `t`, the exponential `e^φ` with
`φ' = yᵢ`, so they lie in the module `k[y] e^φ`. We identify this *exponential-charge module* with
the differential polynomials themselves, on which translation then acts as `∇ᵢ = ∂ + yᵢ`.

So `Sᵢ` is the derivation with `Sᵢ yⱼ = A j i` and `Sᵢ ∂ = ∇ᵢ Sᵢ`. Its kernel consists of the
differential polynomials that are invariant under the infinitesimal gauge transformations in the
direction `i`. If `A i i = 2`, `2` is invertible in `k` and `k` has no additive torsion, then the
kernel is again an algebra of differential polynomials: it is freely generated, as a differential
algebra, by `q = (yᵢ / 2)² - (yᵢ / 2)'` and by `yⱼ - (A j i / 2) yᵢ` for `j ≠ i`. For the proof,
`p = yᵢ / 2` is a slice of `Sᵢ`, that is, `Sᵢ p = 1`. Since `p' = p² - q`, the slice and these
elements generate all differential polynomials.

## Main definitions

* `TauCeti.DifferentialPolynomial.chargeDeriv`: the translation `∇ᵢ = ∂ + yᵢ` of the
  exponential-charge module.
* `TauCeti.DifferentialPolynomial.screening`: the screening derivation `Sᵢ`.
* `TauCeti.DifferentialPolynomial.screeningKerGen`: the generators of the kernel of `Sᵢ`.
* `TauCeti.DifferentialPolynomial.kerScreeningEquiv`: the kernel of `Sᵢ` is an algebra of
  differential polynomials.

## Main results

* `TauCeti.DifferentialPolynomial.screening_deriv`: the screening derivation commutes with
  translation, `Sᵢ ∂ = ∇ᵢ Sᵢ`. By `TauCeti.DifferentialPolynomial.eq_screening` this and the values
  `Sᵢ yⱼ = A j i` characterise it.
* `TauCeti.DifferentialPolynomial.lift_add_smul`: the screening derivation is the first-order change
  of a differential polynomial under `yⱼ ↦ yⱼ + A j i • t`.
* `TauCeti.DifferentialPolynomial.mapCoeffsPowerSeries_screening_formalTaylor`: the screening
  derivations on Taylor expansions.
* `TauCeti.DifferentialPolynomial.kerSubalgebra_screening`: the kernel of the screening derivation.
* `TauCeti.DifferentialPolynomial.lift_screeningKerGen_injective`: the generators of the kernel and
  their derivatives are algebraically independent.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced Mathematics
  103, Cambridge University Press (2007), §8.2.3, equations (8.2-7)–(8.2-10).
* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Encyclopaedia of
  Mathematical Sciences 136, Springer (2006), Chapter 1, for the slice argument.
-/

public section

noncomputable section

namespace TauCeti.DifferentialPolynomial

open MvPolynomial

universe u v

variable {k : Type u} {ι : Type v} [CommSemiring k]

/-! ### The exponential-charge module -/

section Charge

variable (k) in
/-- The translation `∇ᵢ = ∂ + yᵢ` of the exponential-charge module: the operator which `∂` induces
on the coefficients `P` of the elements `P e^φ`, where `φ' = yᵢ`. -/
def chargeDeriv (i : ι) : Module.End k (DifferentialPolynomial k ι) :=
  (deriv k ι).toLinearMap + LinearMap.mulLeft k (X (i, 0))

theorem chargeDeriv_apply (i : ι) (P : DifferentialPolynomial k ι) :
    chargeDeriv k i P = deriv k ι P + X (i, 0) * P := (rfl)

/-- The translation of the exponential-charge module is a connection over the translation of
differential polynomials. -/
theorem chargeDeriv_mul (i : ι) (P Q : DifferentialPolynomial k ι) :
    chargeDeriv k i (P * Q) = deriv k ι P * Q + P * chargeDeriv k i Q := by
  simp only [chargeDeriv_apply, Derivation.leibniz, smul_eq_mul]
  ring

variable {B : Type*} [CommSemiring B] [Algebra k B] {D : Derivation k B B} {y : ι → B} {i : ι}
  {t : B}

/-- A solution `t` of `D t = yᵢ t` realises the exponential-charge module in a differential algebra:
the map `P ↦ t P(y)` carries `∇ᵢ` to `D`. -/
theorem apply_mul_lift (ht : D t = y i * t) (P : DifferentialPolynomial k ι) :
    D (t * lift D y P) = t * lift D y (chargeDeriv k i P) := by
  rw [D.leibniz, chargeDeriv_apply, ht, map_add, map_mul, lift_deriv, lift_X]
  simp only [smul_eq_mul, Function.iterate_zero, id_eq]
  ring

/-- For a solution `t` of `D t = yᵢ t`, the map `P ↦ t P(y)` carries the iterates of `∇ᵢ` to those
of `D`. -/
theorem iterate_apply_mul_lift (ht : D t = y i * t) (n : ℕ) (P : DifferentialPolynomial k ι) :
    D^[n] (t * lift D y P) = t * lift D y ((chargeDeriv k i)^[n] P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, apply_mul_lift ht, ih, Function.iterate_succ_apply]

end Charge

/-! ### The screening derivation -/

section Screening

variable (A : Matrix ι ι k) (i : ι)

/-- The classical screening derivation `Sᵢ` attached to a matrix `A`: the derivation of the
differential polynomials with `Sᵢ yⱼ⁽ⁿ⁾ = A j i • ∇ᵢⁿ 1`, where `∇ᵢ = ∂ + yᵢ` is the translation of
the exponential-charge module. -/
def screening : Derivation k (DifferentialPolynomial k ι) (DifferentialPolynomial k ι) :=
  mkDerivation k fun p ↦ A p.1 i • (chargeDeriv k i)^[p.2] 1

theorem screening_X (p : ι × ℕ) :
    screening A i (X p) = A p.1 i • (chargeDeriv k i)^[p.2] 1 :=
  mkDerivation_X _ _ _

@[simp]
theorem screening_X_zero (j : ι) : screening A i (X (j, 0)) = C (A j i) := by
  simp [screening_X, smul_eq_C_mul]

/-- Rescaling the matrix rescales the screening derivation. -/
@[simp]
theorem screening_smul (c : k) : screening (c • A) i = c • screening A i :=
  MvPolynomial.derivation_ext fun p ↦ by simp [screening_X, mul_smul]

/-- **Screening commutes with translation**, as a map from the differential polynomials to the
exponential-charge module. -/
theorem screening_deriv (P : DifferentialPolynomial k ι) :
    screening A i (deriv k ι P) = chargeDeriv k i (screening A i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [derivation_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P p hP =>
    have hp : screening A i (X (p.1, p.2 + 1)) = chargeDeriv k i (screening A i (X p)) := by
      rw [screening_X, screening_X, Function.iterate_succ_apply', map_smul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, chargeDeriv_mul, hP, hp, deriv_X]
    simp only [chargeDeriv_apply]
    ring

variable {A i} in
/-- The kernel of the screening derivation is stable under translation. -/
theorem deriv_mem_kerSubalgebra_screening {P : DifferentialPolynomial k ι}
    (hP : P ∈ (screening A i).kerSubalgebra) :
    deriv k ι P ∈ (screening A i).kerSubalgebra := by
  rw [Derivation.mem_kerSubalgebra] at hP ⊢
  rw [screening_deriv, hP, map_zero]

variable {A i} in
/-- The screening derivation is the only derivation which commutes with translation and has the
values `A j i` on the indeterminates. -/
theorem eq_screening {S : Derivation k (DifferentialPolynomial k ι) (DifferentialPolynomial k ι)}
    (hX : ∀ j, S (X (j, 0)) = C (A j i))
    (hS : ∀ P, S (deriv k ι P) = chargeDeriv k i (S P)) : S = screening A i :=
  derivation_ext_of_deriv (chargeDeriv k i) hS (screening_deriv A i) fun j ↦ by
    rw [hX, screening_X_zero]

variable {A i} in
/-- **Screening is the infinitesimal change under a simple gauge transformation.** If `D t = yᵢ t`
and `t² = 0`, then replacing `yⱼ` by `yⱼ + A j i • t` changes the value of a differential polynomial
`P` by `t` times the value of `Sᵢ P`. -/
theorem lift_add_smul {B : Type*} [CommSemiring B] [Algebra k B] {D : Derivation k B B} {y : ι → B}
    {t : B} (ht : D t = y i * t) (ht2 : t * t = 0) (P : DifferentialPolynomial k ι) :
    lift D (fun j ↦ y j + A j i • t) P = lift D y P + t * lift D y (screening A i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add, hP, hQ, map_add, map_add, map_add]; ring
  | mul_X P p hP =>
    have hp : D^[p.2] (y p.1 + A p.1 i • t) =
        D^[p.2] (y p.1) + t * lift D y (screening A i (X p)) := by
      have h := iterate_apply_mul_lift ht p.2 (1 : DifferentialPolynomial k ι)
      rw [map_one, mul_one] at h
      rw [screening_X, map_smul, mul_smul_comm, ← h]
      simp only [← _root_.pow_apply_eq_iterate, ← Derivation.coeFn_coe, map_add, map_smul]
    simp only [map_mul, map_add, lift_X, Derivation.leibniz, smul_eq_mul, hP, hp]
    calc
      _ = lift D y P * D^[p.2] (y p.1) + t * (lift D y P * lift D y (screening A i (X p)) +
            D^[p.2] (y p.1) * lift D y (screening A i P)) +
          t * t * (lift D y (screening A i P) * lift D y (screening A i (X p))) := by ring
      _ = _ := by simp [ht2]

variable (k) in
/-- The derivation `P + Q ε ↦ ∂ P + (∇ᵢ Q) ε` of the square-zero extension of the differential
polynomials by the exponential-charge module. The element `ε` is the universal infinitesimal
solution of `D t = yᵢ t`. -/
private def chargeExtDeriv : Derivation k
    (TrivSqZeroExt (DifferentialPolynomial k ι) (DifferentialPolynomial k ι))
    (TrivSqZeroExt (DifferentialPolynomial k ι) (DifferentialPolynomial k ι)) where
  toLinearMap := (TrivSqZeroExt.inlAlgHom k _ _).toLinearMap ∘ₗ (deriv k ι).toLinearMap ∘ₗ
      (TrivSqZeroExt.fstHom k _ _).toLinearMap +
    (TrivSqZeroExt.inrHom _ _).restrictScalars k ∘ₗ chargeDeriv k i ∘ₗ
      (TrivSqZeroExt.sndHom _ _).restrictScalars k
  map_one_eq_zero' := by simp
  leibniz' a b := by
    ext : 1
    · simp
    · simp [chargeDeriv_apply]
      ring

@[simp]
private theorem fst_chargeExtDeriv
    (x : TrivSqZeroExt (DifferentialPolynomial k ι) (DifferentialPolynomial k ι)) :
    (chargeExtDeriv k i x).fst = deriv k ι x.fst := by
  simp [chargeExtDeriv, ← Derivation.coeFn_coe]

@[simp]
private theorem snd_chargeExtDeriv
    (x : TrivSqZeroExt (DifferentialPolynomial k ι) (DifferentialPolynomial k ι)) :
    (chargeExtDeriv k i x).snd = chargeDeriv k i x.snd := by
  simp [chargeExtDeriv, ← Derivation.coeFn_coe]

variable {A i} in
/-- The kernel of the screening derivation consists of the differential polynomials which are
invariant under the infinitesimal changes `yⱼ ↦ yⱼ + A j i • t`, where `D t = yᵢ t` and `t² = 0`. -/
theorem screening_eq_zero_iff {P : DifferentialPolynomial k ι} :
    screening A i P = 0 ↔ ∀ (B : Type (max u v)) [CommSemiring B] [Algebra k B]
      (D : Derivation k B B) (y : ι → B) (t : B), D t = y i * t → t * t = 0 →
        lift D (fun j ↦ y j + A j i • t) P = lift D y P := by
  refine ⟨fun h B _ _ D y t ht ht2 ↦ by simp [lift_add_smul ht ht2, h], fun h ↦ ?_⟩
  let φ := TrivSqZeroExt.inlAlgHom k (DifferentialPolynomial k ι) (DifferentialPolynomial k ι)
  have hφ (Q) : φ Q = lift (chargeExtDeriv k i) (fun j ↦ φ (X (j, 0))) Q := by
    simpa using map_lift (fun j ↦ X (j, 0)) φ (D := deriv k ι) (E := chargeExtDeriv k i)
      (fun b ↦ by ext : 1 <;> simp [φ]) Q
  have ht : chargeExtDeriv k i (.inr 1) = φ (X (i, 0)) * .inr 1 := by
    ext : 1 <;> simp [φ, chargeDeriv_apply]
  have ht2 : (.inr 1 * .inr 1 :
      TrivSqZeroExt (DifferentialPolynomial k ι) (DifferentialPolynomial k ι)) = 0 :=
    TrivSqZeroExt.inr_mul_inr _ _ _
  -- The second component of the invariance of `P` under the change by `ε` is `Sᵢ P = 0`.
  have h' := h _ (chargeExtDeriv k i) (fun j ↦ φ (X (j, 0))) (.inr 1) ht ht2
  rw [lift_add_smul (A := A) (y := fun j ↦ φ (X (j, 0))) ht ht2, ← hφ, ← hφ] at h'
  simpa [φ] using congrArg TrivSqZeroExt.snd h'

end Screening

section Ring

variable {k : Type u} [CommRing k] (A : Matrix ι ι k) (i : ι)

/-- The commutator of the screening derivation with translation is `yᵢ • Sᵢ`. -/
theorem lie_screening_deriv :
    ⁅screening A i, deriv k ι⁆ = (X (i, 0) : DifferentialPolynomial k ι) • screening A i :=
  Derivation.ext fun P ↦ by
    rw [Derivation.commutator_apply, screening_deriv, chargeDeriv_apply, add_sub_cancel_left,
      _root_.smul_apply, smul_eq_mul]

open scoped PowerSeries in
variable {i} in
/-- **Screening derivations on Taylor expansions.** Let `s` be the power series over the
differential polynomials with `s' = yᵢ s` and `s(0) = 1`, where `yᵢ` stands for its Taylor
expansion. The coefficientwise extension of the screening derivation `Sᵢ` carries the Taylor
expansion of `P` to `s` times the Taylor expansion of `Sᵢ P`. -/
theorem mapCoeffsPowerSeries_screening_formalTaylor [Algebra ℚ k]
    {s : (DifferentialPolynomial k ι)⟦X⟧}
    (hs : PowerSeries.derivative s = (deriv k ι).formalTaylor (X (i, 0)) * s)
    (hs0 : PowerSeries.constantCoeff s = 1) (P : DifferentialPolynomial k ι) :
    (screening A i).mapCoeffsPowerSeries ((deriv k ι).formalTaylor P) =
      s * (deriv k ι).formalTaylor (screening A i P) := by
  have hS (n : ℕ) : screening A i ((deriv k ι)^[n] P) =
      (chargeDeriv k i)^[n] (screening A i P) :=
    Function.Semiconj.iterate_right (screening_deriv A i) n P
  ext1 n
  have h := congrArg PowerSeries.constantCoeff (iterate_apply_mul_lift
    (D := (PowerSeries.derivative.restrictScalars k :
      Derivation k (DifferentialPolynomial k ι)⟦X⟧ (DifferentialPolynomial k ι)⟦X⟧))
    (y := fun j ↦ (deriv k ι).formalTaylor (X (j, 0))) hs n (screening A i P))
  rw [lift_formalTaylor, lift_formalTaylor, map_mul, hs0, one_mul,
    Derivation.constantCoeff_formalTaylor] at h
  rw [Derivation.coeff_mapCoeffsPowerSeries, Derivation.coeff_formalTaylor, map_rat_smul, hS, ← h,
    PowerSeries.coeff_eq_smul_constantCoeff_of_derivative_eq (G := fun f ↦ f) (fun _ ↦ rfl),
    Derivation.coe_restrictScalars]

end Ring

/-! ### The kernel of the screening derivation -/

section Kernel

variable {k : Type u} [CommRing k] (A : Matrix ι ι k) (i : ι)

variable [Invertible (2 : k)]

open Classical in
/-- The generators of the kernel of the screening derivation `Sᵢ` as a differential algebra:
`(yᵢ / 2)² - (yᵢ / 2)'` for the index `i`, and `yⱼ - (A j i / 2) yᵢ` for `j ≠ i`. -/
def screeningKerGen (j : ι) : DifferentialPolynomial k ι :=
  if j = i then (C ⅟2 * X (i, 0)) ^ 2 - C ⅟2 * X (i, 1)
  else X (j, 0) - C (⅟2 * A j i) * X (i, 0)

@[simp]
theorem screeningKerGen_self :
    screeningKerGen A i i = (C ⅟2 * X (i, 0)) ^ 2 - C ⅟2 * X (i, 1) :=
  ite_eq_left rfl

variable {i} in
@[simp]
theorem screeningKerGen_of_ne {j : ι} (hj : j ≠ i) :
    screeningKerGen A i j = X (j, 0) - C (⅟2 * A j i) * X (i, 0) :=
  ite_eq_right hj

section Lift

variable {B : Type*} [CommRing B] [Algebra k B] (D : Derivation k B B) {y : ι → B} {i : ι} {u : B}

/-- The value of the generator `(yᵢ / 2)² - (yᵢ / 2)'` at a family with `yᵢ = 2 u`. -/
theorem lift_screeningKerGen_self (hy : y i = 2 * u) :
    lift D y (screeningKerGen A i i) = u ^ 2 - D u := by
  have h2 : 2 * algebraMap k B ⅟2 = 1 := two_mul_map_invOf_two _
  simp only [screeningKerGen_self, map_sub, map_pow, map_mul, algHom_C, lift_X, hy,
    Function.iterate_zero, id_eq, Function.iterate_one, Derivation.leibniz, Derivation.map_ofNat,
    smul_eq_mul]
  linear_combination (u ^ 2 * (2 * algebraMap k B ⅟2 + 1) - D u) * h2

/-- The value of the generator `yⱼ - (A j i / 2) yᵢ`, `j ≠ i`, at a family with `yᵢ = 2 u`. -/
theorem lift_screeningKerGen_of_ne (hy : y i = 2 * u) {j : ι} (hj : j ≠ i) :
    lift D y (screeningKerGen A i j) = y j - A j i • u := by
  have h2 : 2 * algebraMap k B ⅟2 = 1 := two_mul_map_invOf_two _
  simp only [screeningKerGen_of_ne A hj, map_sub, map_mul, algHom_C, lift_X, hy,
    Function.iterate_zero, id_eq, Algebra.smul_def]
  linear_combination -(algebraMap k B (A j i) * u) * h2

end Lift

/-- The elements `screeningKerGen A i j` and their derivatives are algebraically independent. -/
theorem lift_screeningKerGen_injective :
    Function.Injective (lift (deriv k ι) (screeningKerGen A i)) := by
  classical
  -- Adjoin a solution `T` of the Riccati equation `δ T = T² - yᵢ` to the differential polynomials.
  let E := MvPolynomial (Option (ι × ℕ)) k
  let δ : Derivation k E E := mkDerivation k fun o ↦
    o.elim (X none ^ 2 - X (some (i, 0))) fun p ↦ X (some (p.1, p.2 + 1))
  have hδ : δ (X none) = X none ^ 2 - X (some (i, 0)) := mkDerivation_X _ _ _
  -- The substitution has a left inverse with values in this extension.
  let y : ι → E := fun j ↦ if j = i then 2 * X none else X (some (j, 0)) + A j i • X none
  have hy : y i = 2 * X none := ite_eq_left rfl
  refine lift_injective_of_forall_eq_X (Option.some_injective _) (fun p ↦ mkDerivation_X _ _ _)
    (lift δ y) (lift_deriv δ y) fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [lift_screeningKerGen_self A δ hy, hδ, sub_sub_cancel]
  · rw [lift_screeningKerGen_of_ne A δ hy hj, sub_eq_iff_eq_add]
    exact ite_eq_right hj

variable {A i}

/-- If `A i i = 2`, then the screening derivation `Sᵢ` kills the differential algebra generated by
the elements `screeningKerGen A i j`. -/
theorem range_lift_screeningKerGen_le (hA : A i i = 2) :
    (lift (deriv k ι) (screeningKerGen A i)).range ≤ (screening A i).kerSubalgebra := by
  rw [range_lift, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨j, n⟩, rfl⟩
  have hstable : Set.MapsTo (deriv k ι) (screening A i).kerSubalgebra
      (screening A i).kerSubalgebra := fun _ ↦ deriv_mem_kerSubalgebra_screening
  refine hstable.iterate n ?_
  have h2 : 2 * (C ⅟2 : DifferentialPolynomial k ι) = 1 := two_mul_map_invOf_two C
  have hX : screening A i (X (i, 0)) = 2 := by rw [screening_X_zero, hA, map_ofNat]
  rw [SetLike.mem_coe, Derivation.mem_kerSubalgebra]
  rcases eq_or_ne j i with rfl | hj
  · have hX1 : screening A j (X (j, 1)) = X (j, 0) * 2 := by
      rw [← deriv_X (j, 0), screening_deriv, hX, chargeDeriv_apply]
      simp
    simp only [screeningKerGen_self, map_sub, sq, Derivation.leibniz, derivation_C, hX, hX1,
      smul_eq_mul]
    linear_combination (2 * C ⅟2 * X (j, 0) : DifferentialPolynomial k ι) * h2
  · simp only [screeningKerGen_of_ne A hj, map_sub, Derivation.leibniz, derivation_C, hX,
      screening_X_zero, C_mul, smul_eq_mul]
    linear_combination (-C (A j i) : DifferentialPolynomial k ι) * h2

/-- **The kernel of a screening derivation.** If `A i i = 2` and `k` has no additive torsion, then
the kernel of `Sᵢ` is the differential algebra generated by the elements `screeningKerGen A i j`. By
`TauCeti.DifferentialPolynomial.screening_smul` this also describes the kernel if `A i i` is a unit,
after rescaling `A`. -/
theorem kerSubalgebra_screening [HasUniqueDiv k] (hA : A i i = 2) :
    (screening A i).kerSubalgebra = (lift (deriv k ι) (screeningKerGen A i)).range := by
  have h2 : 2 * (C ⅟2 : DifferentialPolynomial k ι) = 1 := two_mul_map_invOf_two C
  set S := (lift (deriv k ι) (screeningKerGen A i)).range
  set s : DifferentialPolynomial k ι := C ⅟2 * X (i, 0)
  have hgen (j : ι) : screeningKerGen A i j ∈ S := ⟨X (j, 0), by simp⟩
  have hs : s ∈ Algebra.adjoin k (insert s (S : Set _)) := Algebra.subset_adjoin (.inl rfl)
  have hS {P} (hP : P ∈ S) : P ∈ Algebra.adjoin k (insert s (S : Set _)) :=
    Algebra.subset_adjoin (.inr hP)
  refine (screening A i).kerSubalgebra_eq_of_adjoin_insert_eq_top (s := s) ?_
    (range_lift_screeningKerGen_le hA) ?_
  · simp [s, hA, derivation_C, ← C_mul]
  -- The subalgebra generated by `s` and the range is stable under translation.
  have hstable : Set.MapsTo (deriv k ι) (Algebra.adjoin k (insert s (S : Set _)))
      (Algebra.adjoin k (insert s (S : Set _))) := by
    refine (Derivation.mapsTo_adjoin_iff _ _).2 ?_
    rintro _ (rfl | ⟨P, rfl⟩)
    · have : deriv k ι s = s ^ 2 - screeningKerGen A i i := by
        simp [s, derivation_C]
      rw [this]
      exact sub_mem (pow_mem hs 2) (hS (hgen i))
    · exact hS ⟨deriv k ι P, lift_deriv _ _ P⟩
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨j, n⟩, rfl⟩
  have : (X (j, n) : DifferentialPolynomial k ι) = (deriv k ι)^[n] (X (j, 0)) := by simp
  rw [this]
  refine hstable.iterate n ?_
  rcases eq_or_ne j i with rfl | hj
  · have : (X (j, 0) : DifferentialPolynomial k ι) = 2 * s := by
      linear_combination -(X (j, 0) : DifferentialPolynomial k ι) * h2
    rw [this]
    exact mul_mem (ofNat_mem _ 2) hs
  · have : (X (j, 0) : DifferentialPolynomial k ι) = screeningKerGen A i j + A j i • s := by
      rw [screeningKerGen_of_ne A hj, smul_eq_C_mul, C_mul]
      ring
    rw [this]
    exact add_mem (hS (hgen j)) (Subalgebra.smul_mem _ hs _)

/-- If `A i i = 2` and `k` has no additive torsion, then the kernel of the screening derivation `Sᵢ`
is isomorphic to the algebra of differential polynomials, by `yⱼ ↦ screeningKerGen A i j`. -/
def kerScreeningEquiv [HasUniqueDiv k] (hA : A i i = 2) :
    DifferentialPolynomial k ι ≃ₐ[k] (screening A i).kerSubalgebra :=
  (AlgEquiv.ofInjective _ (lift_screeningKerGen_injective A i)).trans
    (Subalgebra.equivOfEq _ _ (kerSubalgebra_screening hA).symm)

@[simp]
theorem coe_kerScreeningEquiv_apply [HasUniqueDiv k] (hA : A i i = 2)
    (P : DifferentialPolynomial k ι) :
    (kerScreeningEquiv hA P : DifferentialPolynomial k ι) =
      lift (deriv k ι) (screeningKerGen A i) P := by
  simp [kerScreeningEquiv]

/-- Substituting a family `y` in the element of the kernel which corresponds to `P` amounts to
substituting the values of the generators at `y` in `P`. -/
theorem lift_kerScreeningEquiv [HasUniqueDiv k] (hA : A i i = 2) {B : Type*} [CommSemiring B]
    [Algebra k B] (D : Derivation k B B) (y : ι → B) (P : DifferentialPolynomial k ι) :
    lift D y (kerScreeningEquiv hA P : DifferentialPolynomial k ι) =
      lift D (fun j ↦ lift D y (screeningKerGen A i j)) P := by
  rw [coe_kerScreeningEquiv_apply, map_lift _ _ (lift_deriv D y)]

/-- If there is only one indeterminate `y`, then the value at `y = 2 u` of the element of the kernel
which corresponds to `P` is the value of `P` at `u² - u'`. -/
theorem lift_kerScreeningEquiv_of_subsingleton [HasUniqueDiv k] [Subsingleton ι] (hA : A i i = 2)
    {B : Type*} [CommRing B] [Algebra k B] (D : Derivation k B B) (u : B)
    (P : DifferentialPolynomial k ι) :
    lift D (fun _ ↦ 2 * u) (kerScreeningEquiv hA P : DifferentialPolynomial k ι) =
      lift D (fun _ ↦ u ^ 2 - D u) P := by
  have h (j : ι) : lift D (fun _ ↦ 2 * u) (screeningKerGen A i j) = u ^ 2 - D u := by
    rw [Subsingleton.elim j i, lift_screeningKerGen_self A D rfl]
  simp only [lift_kerScreeningEquiv, h]

end Kernel

end TauCeti.DifferentialPolynomial
