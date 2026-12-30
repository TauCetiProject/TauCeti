/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
import TauCeti.RingTheory.DeltaRing.TrivSqZeroExt

/-!
# The divided Frobenius on the de Rham complex of a `δ`-ring

Let `A` be a `δ`-ring for the prime `p`, with Frobenius lift `φ a = a ^ p + p δ a`. On differential
forms `φ` is divisible by `p`: informally `φ (db) = d (φ b) = p (b ^ (p - 1) db + d (δ b))`. The
*divided Frobenius* is the ring endomorphism `Φ` of `⋀_A Ω[A⁄ℤ]` with

`Φ a = φ a`, `Φ (db) = b ^ (p - 1) db + d (δ b)`.

On `n`-forms it is `φ / p ^ n`, but the formula above makes sense even if `Ω[A⁄ℤ]` has `p`-torsion.
It satisfies `d (Φ ω) = p Φ (dω)`. If `B` is a ring of characteristic `p` and `f : A → B` is a ring
homomorphism, then `f (Φ ω)` is closed, and its class in the de Rham cohomology of `B` is the image
of `f ω` under the inverse Cartier operator: `Φ` lifts `C⁻¹`. Within characteristic `p`,
`TauCeti.KaehlerDeRham.cartierLift` is a lift of `C⁻¹` that depends on a choice of coordinates.

## Main definitions

* `TauCeti.KaehlerDeRham.dividedFrobenius p A`: the divided Frobenius.

## Main results

* `TauCeti.KaehlerDeRham.extDeriv_dividedFrobenius`: `d (Φ ω) = p Φ (dω)`.
* `TauCeti.KaehlerDeRham.inverseCartier_map`: the divided Frobenius lifts the inverse Cartier
  operator.

## References

* B. Bhatt, J. Lurie and A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque **424**
  (2021), Proposition 3.2.1.
* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §1.
-/

public section

open KaehlerDifferential CliffordAlgebra

namespace TauCeti.KaehlerDeRham

variable (p : ℕ) [hp : Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A]

/-! ### Construction -/

/-- The ring `⋀_A Ω[A⁄ℤ]`, on which `A` acts through its Frobenius lift. -/
private def FrobeniusTwist (_ : ℕ) (A : Type*) [CommRing A] : Type _ := ExteriorAlgebra A Ω[A⁄ℤ]

private noncomputable instance : Ring (FrobeniusTwist p A) :=
  inferInstanceAs (Ring (ExteriorAlgebra A Ω[A⁄ℤ]))

/-- The identity map from `⋀_A Ω[A⁄ℤ]` to its Frobenius twist. -/
private noncomputable def toTwist : ExteriorAlgebra A Ω[A⁄ℤ] ≃+* FrobeniusTwist p A :=
  RingEquiv.refl _

private noncomputable instance : Algebra A (FrobeniusTwist p A) :=
  ((toTwist p A).toRingHom.comp
    ((algebraMap A (ExteriorAlgebra A Ω[A⁄ℤ])).comp (DeltaRing.frobenius p A))).toAlgebra'
    fun a x ↦ by
      obtain ⟨x, rfl⟩ := (toTwist p A).surjective x
      refine (map_mul (toTwist p A) (algebraMap A _ (DeltaRing.frobenius p A a)) x).symm.trans ?_
      rw [Algebra.commutes, map_mul]
      rfl

private theorem algebraMap_twist (a : A) : algebraMap A (FrobeniusTwist p A) a =
    toTwist p A (algebraMap A (ExteriorAlgebra A Ω[A⁄ℤ]) (DeltaRing.frobenius p A a)) :=
  rfl

private theorem smul_toTwist (a : A) (x : ExteriorAlgebra A Ω[A⁄ℤ]) :
    a • toTwist p A x = toTwist p A (DeltaRing.frobenius p A a • x) := by
  rw [Algebra.smul_def, algebraMap_twist, ← map_mul, ← Algebra.smul_def]

/-- The additive map `b ↦ b ^ (p - 1) db + d (δ b)`. -/
private noncomputable def twistedAdd : A →+ FrobeniusTwist p A :=
  .mk' (fun b ↦ toTwist p A (ExteriorAlgebra.ι A
      (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b)))) fun x y ↦ by
    rw [← map_add, ← map_add, DeltaRing.delta_add, map_add (D ℤ A) (_ + _)
      (DeltaRing.addCorrection ..), Derivation.map_addCorrection,
      map_add (D ℤ A) (DeltaRing.delta p x)]
    congr 2
    abel

private theorem twistedAdd_apply (b : A) : twistedAdd p A b = toTwist p A (ExteriorAlgebra.ι A
    (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b))) :=
  rfl

/-- The derivation `b ↦ b ^ (p - 1) db + d (δ b)`, for the action of `A` through `φ`. -/
private noncomputable def twistedD : Derivation ℤ A (FrobeniusTwist p A) :=
  .mk' (twistedAdd p A).toIntLinearMap fun x y ↦ by
    simp only [AddMonoidHom.coe_toIntLinearMap, twistedAdd_apply]
    rw [smul_toTwist, smul_toTwist, ← map_add, ← LinearMap.map_smul, ← LinearMap.map_smul,
      ← map_add, DeltaRing.delta_mul, DeltaRing.frobenius_apply, DeltaRing.frobenius_apply]
    congr 2
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast,
      ← Nat.cast_smul_eq_nsmul A, smul_zero, add_zero]
    have hx (z : A) : z ^ p = z ^ (p - 1) * z := (pow_sub_one_mul hp.out.ne_zero z).symm
    rw [hx, hx, mul_pow]
    module

private theorem twistedD_apply (b : A) : twistedD p A b = toTwist p A (ExteriorAlgebra.ι A
    (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b))) :=
  rfl

private theorem exists_twistedD_lift_eq (ω : Ω[A⁄ℤ]) :
    ∃ η, (twistedD p A).liftKaehlerDifferential ω = toTwist p A (ExteriorAlgebra.ι A η) := by
  induction ω using KaehlerDifferential.inductionOn with
  | D b => exact ⟨_, (Derivation.liftKaehlerDifferential_comp_D _ _).trans (twistedD_apply p A b)⟩
  | smul s ω ih =>
    obtain ⟨η, hη⟩ := ih
    exact ⟨DeltaRing.frobenius p A s • η, by
      rw [LinearMap.map_smul, hη, smul_toTwist, LinearMap.map_smul]⟩
  | add ω₁ ω₂ ih₁ ih₂ =>
    obtain ⟨η₁, h₁⟩ := ih₁
    obtain ⟨η₂, h₂⟩ := ih₂
    exact ⟨η₁ + η₂, by rw [map_add, h₁, h₂, map_add, map_add]⟩

/-- The **divided Frobenius** of a `δ`-ring `A`: the ring endomorphism `Φ` of `⋀_A Ω[A⁄ℤ]` with
`Φ a = φ a` for `a ∈ A` and `Φ (db) = b ^ (p - 1) db + d (δ b)`. -/
noncomputable def dividedFrobenius : ExteriorAlgebra A Ω[A⁄ℤ] →+* ExteriorAlgebra A Ω[A⁄ℤ] :=
  (toTwist p A).symm.toRingHom.comp (ExteriorAlgebra.lift A
    ⟨(twistedD p A).liftKaehlerDifferential, fun ω ↦ by
      obtain ⟨η, hη⟩ := exists_twistedD_lift_eq p A ω
      rw [hη, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]⟩).toRingHom

/-! ### Characterization -/

variable {A}

/-- The divided Frobenius is the Frobenius lift `φ` on functions. -/
@[simp]
theorem dividedFrobenius_algebraMap (a : A) :
    dividedFrobenius p A (algebraMap A _ a) = algebraMap A _ (DeltaRing.frobenius p A a) := by
  refine (toTwist p A).injective ?_
  simp [dividedFrobenius, algebraMap_twist]

/-- The divided Frobenius sends `db` to `b ^ (p - 1) db + d (δ b)`. -/
@[simp]
theorem dividedFrobenius_ι_D (b : A) :
    dividedFrobenius p A (ExteriorAlgebra.ι A (D ℤ A b)) =
      ExteriorAlgebra.ι A (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b)) := by
  refine (toTwist p A).injective ?_
  simp [dividedFrobenius, twistedD_apply]

/-- The divided Frobenius is semilinear for the Frobenius lift `φ`. -/
theorem dividedFrobenius_smul (a : A) (ω : ExteriorAlgebra A Ω[A⁄ℤ]) :
    dividedFrobenius p A (a • ω) = DeltaRing.frobenius p A a • dividedFrobenius p A ω := by
  rw [Algebra.smul_def, map_mul, dividedFrobenius_algebraMap, ← Algebra.smul_def]

/-- The divided Frobenius is the only ring endomorphism of `⋀_A Ω[A⁄ℤ]` with `a ↦ φ a` and
`db ↦ b ^ (p - 1) db + d (δ b)`. -/
theorem eq_dividedFrobenius {f : ExteriorAlgebra A Ω[A⁄ℤ] →+* ExteriorAlgebra A Ω[A⁄ℤ]}
    (h_algebraMap : ∀ a : A, f (algebraMap A _ a) = algebraMap A _ (DeltaRing.frobenius p A a))
    (h_ι_D : ∀ b : A, f (ExteriorAlgebra.ι A (D ℤ A b)) =
      ExteriorAlgebra.ι A (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b))) :
    f = dividedFrobenius p A :=
  ringHom_ext (fun a ↦ by rw [h_algebraMap, dividedFrobenius_algebraMap])
    fun b ↦ by rw [h_ι_D, dividedFrobenius_ι_D]

/-! ### The exterior derivative -/

/-- The divided Frobenius commutes with the grading involution. -/
theorem dividedFrobenius_involute (ω : ExteriorAlgebra A Ω[A⁄ℤ]) :
    dividedFrobenius p A (involute (Q := (0 : QuadraticForm A Ω[A⁄ℤ])) ω) =
      involute (Q := (0 : QuadraticForm A Ω[A⁄ℤ])) (dividedFrobenius p A ω) := by
  induction ω using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a => simp
  | ι_D b => rw [involute_ι, map_neg, dividedFrobenius_ι_D, involute_ι]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The exterior derivative of the divided Frobenius**: `d (Φ ω) = p Φ (dω)`. -/
theorem extDeriv_dividedFrobenius (ω : ExteriorAlgebra A Ω[A⁄ℤ]) :
    extDeriv ℤ A (dividedFrobenius p A ω) = p • dividedFrobenius p A (extDeriv ℤ A ω) := by
  induction ω using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a =>
    rw [dividedFrobenius_algebraMap, extDeriv_algebraMap, extDeriv_algebraMap,
      dividedFrobenius_ι_D, DeltaRing.frobenius_apply, map_add, Derivation.leibniz_pow,
      Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, Nat.cast_smul_eq_nsmul,
      ← smul_add, map_nsmul]
  | ι_D b =>
    rw [dividedFrobenius_ι_D, extDeriv_ι_D, map_zero, smul_zero, map_add, map_add, extDeriv_ι_D,
      add_zero, LinearMap.map_smul]
    exact (IsDGAlgebra.mem_cycles _).mp (pow_smul_ι_D_mem_cycles b (p - 1))
  | mul x y hx hy =>
    rw [map_mul, extDeriv_mul, extDeriv_mul, map_add, map_mul, map_mul, hx, hy,
      dividedFrobenius_involute, smul_add, smul_mul_assoc, mul_smul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-! ### Reduction to characteristic `p` -/

variable {B : Type*} [CommRing B] [CharP B p] (f : A →ₐ[ℤ] B)

/-- The image of `Φ ω` in the de Rham complex of a ring of characteristic `p` is closed. -/
theorem map_dividedFrobenius_mem_cycles (ω : ExteriorAlgebra A Ω[A⁄ℤ]) :
    map f (dividedFrobenius p A ω) ∈ (isDGAlgebra ℤ B).cycles := by
  rw [IsDGAlgebra.mem_cycles, (map f).map_d, extDeriv_dividedFrobenius, map_nsmul,
    ← Nat.cast_smul_eq_nsmul B, CharP.cast_eq_zero, zero_smul]

/-- **The divided Frobenius lifts the inverse Cartier operator.** For a ring homomorphism `f` from
the `δ`-ring `A` to a ring of characteristic `p`, the form `f (Φ ω)` represents the image of `f ω`
under the inverse Cartier operator. -/
theorem inverseCartier_map (ω : ExteriorAlgebra A Ω[A⁄ℤ]) :
    inverseCartier p ℤ B (map f ω) =
      Ideal.Quotient.mk _ ⟨_, map_dividedFrobenius_mem_cycles p f ω⟩ := by
  induction ω using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a =>
    rw [map_algebraMap, inverseCartier_algebraMap]
    refine congrArg _ (Subtype.ext ?_)
    dsimp only
    rw [dividedFrobenius_algebraMap, map_algebraMap, DeltaRing.frobenius_apply, map_add, map_mul,
      map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, map_pow, map_pow, map_pow]
  | ι_D b =>
    rw [map_ι, KaehlerDifferential.mapSemilinear_D, inverseCartier_ι_D,
      IsDGAlgebra.quotientMk_eq_quotientMk_iff]
    refine ⟨-algebraMap B _ (f (DeltaRing.delta p b)), ?_⟩
    dsimp only
    rw [dividedFrobenius_ι_D, map_ι, map_add, KaehlerDifferential.mapSemilinear_smul,
      KaehlerDifferential.mapSemilinear_D, KaehlerDifferential.mapSemilinear_D, map_add, map_pow,
      LinearMap.map_smul, map_neg, extDeriv_algebraMap, sub_add_cancel_left]
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, ← map_mul]
    exact congrArg _ (Subtype.ext (by simp))
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add]
    exact congrArg _ (Subtype.ext (by simp))

end TauCeti.KaehlerDeRham
