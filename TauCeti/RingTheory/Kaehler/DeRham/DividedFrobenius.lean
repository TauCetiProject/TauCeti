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
forms of positive degree `φ` is divisible by `p`: informally
`φ (db) = d (φ b) = p (b ^ (p - 1) db + d (δ b))`. The *divided Frobenius* is the ring endomorphism
`Φ` of `⋀_A Ω[A⁄ℤ]` with

`Φ a = φ a`, `Φ (db) = b ^ (p - 1) db + d (δ b)`.

On `n`-forms it is `φ / p ^ n`, but the formula above makes sense even if `Ω[A⁄ℤ]` has `p`-torsion.
It satisfies `d (Φ ω) = p Φ (dω)`. If `B` is a ring of characteristic `p` and `f : A → B` is a ring
homomorphism, then `f (Φ ω)` is closed, and its class in the de Rham cohomology of `B` is the image
of `f ω` under the inverse Cartier operator: `Φ` lifts `C⁻¹`. Within characteristic `p`,
`TauCeti.KaehlerDeRham.cartierLift` is a lift of `C⁻¹` that depends on a choice of coordinates.

## Main definitions

* `TauCeti.KaehlerDeRham.dividedFrobenius p A`: the divided Frobenius.
* `TauCeti.KaehlerDeRham.dividedFrobeniusOne p A`: its restriction to one-forms, an
  endomorphism of `Ω[A⁄ℤ]` semilinear for `φ`.

## Main results

* `TauCeti.KaehlerDeRham.dividedFrobenius_mem_exteriorPower`: `Φ` preserves the exterior degree.
* `TauCeti.KaehlerDeRham.nsmul_dividedFrobeniusOne`: `p Φ ω = φ ω` for a one-form `ω`.
* `TauCeti.KaehlerDeRham.pow_nsmul_dividedFrobenius`: `p ^ n Φ ω = φ ω` for an `n`-form `ω`.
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

/-- The group `Ω[A⁄ℤ]`, on which `A` acts through its Frobenius lift. -/
private def FrobeniusTwist (_ : ℕ) (A : Type*) [CommRing A] : Type _ := Ω[A⁄ℤ]

private noncomputable instance : AddCommGroup (FrobeniusTwist p A) :=
  inferInstanceAs (AddCommGroup Ω[A⁄ℤ])

/-- The identity map from `Ω[A⁄ℤ]` to its Frobenius twist. -/
private noncomputable def toTwist : Ω[A⁄ℤ] ≃+ FrobeniusTwist p A :=
  AddEquiv.refl _

private noncomputable instance : Module A (FrobeniusTwist p A) :=
  Module.compHom Ω[A⁄ℤ] (DeltaRing.frobenius p A)

private theorem smul_toTwist (a : A) (ω : Ω[A⁄ℤ]) :
    a • toTwist p A ω = toTwist p A (DeltaRing.frobenius p A a • ω) :=
  rfl

/-- The additive map `b ↦ b ^ (p - 1) db + d (δ b)`. -/
private noncomputable def twistedAdd : A →+ FrobeniusTwist p A :=
  .mk' (fun b ↦ toTwist p A (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b))) fun x y ↦ by
    rw [← map_add, DeltaRing.delta_add, map_add (D ℤ A) (_ + _) (DeltaRing.addCorrection ..),
      Derivation.map_addCorrection, map_add (D ℤ A) (DeltaRing.delta p x)]
    congr 1
    abel

private theorem twistedAdd_apply (b : A) :
    twistedAdd p A b = toTwist p A (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b)) :=
  rfl

/-- The derivation `b ↦ b ^ (p - 1) db + d (δ b)`, for the action of `A` through `φ`. -/
private noncomputable def twistedD : Derivation ℤ A (FrobeniusTwist p A) :=
  .mk' (twistedAdd p A).toIntLinearMap fun x y ↦ by
    simp only [AddMonoidHom.coe_toIntLinearMap, twistedAdd_apply, smul_toTwist, ← map_add]
    congr 1
    simp only [DeltaRing.delta_mul, DeltaRing.frobenius_apply, map_add, Derivation.leibniz,
      Derivation.leibniz_pow, Derivation.map_natCast, ← Nat.cast_smul_eq_nsmul A, smul_zero,
      add_zero]
    have hx (z : A) : z ^ p = z ^ (p - 1) * z := (pow_sub_one_mul hp.out.ne_zero z).symm
    rw [hx, hx, mul_pow]
    module

private theorem twistedD_apply (b : A) :
    twistedD p A b = toTwist p A (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b)) :=
  rfl

/-- The **divided Frobenius on one-forms**: the map `Ω[A⁄ℤ] → Ω[A⁄ℤ]`, semilinear for the Frobenius
lift `φ`, with `db ↦ b ^ (p - 1) db + d (δ b)`. -/
noncomputable def dividedFrobeniusOne : Ω[A⁄ℤ] →ₛₗ[DeltaRing.frobenius p A] Ω[A⁄ℤ] where
  toFun ω := (toTwist p A).symm ((twistedD p A).liftKaehlerDifferential ω)
  map_add' ω η := by rw [map_add, map_add]
  map_smul' a ω := by
    rw [LinearMap.map_smul, AddEquiv.symm_apply_eq, ← smul_toTwist, AddEquiv.apply_symm_apply]

/-- The divided Frobenius on one-forms sends `db` to `b ^ (p - 1) db + d (δ b)`. -/
@[simp]
theorem dividedFrobeniusOne_D (b : A) :
    dividedFrobeniusOne p A (D ℤ A b) =
      b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b) := by
  refine (toTwist p A).symm_apply_eq.mpr ?_
  rw [Derivation.liftKaehlerDifferential_comp_D, twistedD_apply]

/-- The **divided Frobenius** of a `δ`-ring `A`: the ring endomorphism `Φ` of `⋀_A Ω[A⁄ℤ]` with
`Φ a = φ a` for `a ∈ A` and `Φ (db) = b ^ (p - 1) db + d (δ b)`. -/
noncomputable def dividedFrobenius : ExteriorAlgebra A Ω[A⁄ℤ] →+* ExteriorAlgebra A Ω[A⁄ℤ] :=
  ExteriorAlgebra.semilinearMap (dividedFrobeniusOne p A)

/-! ### Characterization -/

variable {A}

/-- The divided Frobenius is the Frobenius lift `φ` on functions. -/
@[simp]
theorem dividedFrobenius_algebraMap (a : A) :
    dividedFrobenius p A (algebraMap A _ a) = algebraMap A _ (DeltaRing.frobenius p A a) :=
  ExteriorAlgebra.semilinearMap_algebraMap _ a

/-- The divided Frobenius is `dividedFrobeniusOne` on one-forms. -/
@[simp]
theorem dividedFrobenius_ι (ω : Ω[A⁄ℤ]) :
    dividedFrobenius p A (ExteriorAlgebra.ι A ω) =
      ExteriorAlgebra.ι A (dividedFrobeniusOne p A ω) :=
  ExteriorAlgebra.semilinearMap_ι _ ω

/-- The divided Frobenius sends `db` to `b ^ (p - 1) db + d (δ b)`. -/
theorem dividedFrobenius_ι_D (b : A) :
    dividedFrobenius p A (ExteriorAlgebra.ι A (D ℤ A b)) =
      ExteriorAlgebra.ι A (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b)) := by
  rw [dividedFrobenius_ι, dividedFrobeniusOne_D]

/-- The divided Frobenius is semilinear for the Frobenius lift `φ`. -/
@[simp]
theorem dividedFrobenius_smul (a : A) (ω : ExteriorAlgebra A Ω[A⁄ℤ]) :
    dividedFrobenius p A (a • ω) = DeltaRing.frobenius p A a • dividedFrobenius p A ω :=
  ExteriorAlgebra.semilinearMap_smul _ a ω

/-- The divided Frobenius commutes with the grading involution. -/
@[simp]
theorem dividedFrobenius_involute (ω : ExteriorAlgebra A Ω[A⁄ℤ]) :
    dividedFrobenius p A (involute (Q := (0 : QuadraticForm A Ω[A⁄ℤ])) ω) =
      involute (Q := (0 : QuadraticForm A Ω[A⁄ℤ])) (dividedFrobenius p A ω) :=
  ExteriorAlgebra.semilinearMap_involute _ ω

/-- The divided Frobenius is the only ring endomorphism of `⋀_A Ω[A⁄ℤ]` with `a ↦ φ a` and
`db ↦ b ^ (p - 1) db + d (δ b)`. -/
theorem eq_dividedFrobenius {f : ExteriorAlgebra A Ω[A⁄ℤ] →+* ExteriorAlgebra A Ω[A⁄ℤ]}
    (h_algebraMap : ∀ a : A, f (algebraMap A _ a) = algebraMap A _ (DeltaRing.frobenius p A a))
    (h_ι_D : ∀ b : A, f (ExteriorAlgebra.ι A (D ℤ A b)) =
      ExteriorAlgebra.ι A (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b))) :
    f = dividedFrobenius p A :=
  ringHom_ext (fun a ↦ by rw [h_algebraMap, dividedFrobenius_algebraMap])
    fun b ↦ by rw [h_ι_D, dividedFrobenius_ι_D]

/-! ### Exterior degree and the undivided Frobenius -/

/-- The divided Frobenius preserves the exterior degree. -/
theorem dividedFrobenius_mem_exteriorPower {n : ℕ} {ω : ExteriorAlgebra A Ω[A⁄ℤ]}
    (hω : ω ∈ ⋀[A]^n Ω[A⁄ℤ]) : dividedFrobenius p A ω ∈ ⋀[A]^n Ω[A⁄ℤ] :=
  ExteriorAlgebra.semilinearMap_mem_exteriorPower _ hω

private theorem D_frobenius (b : A) : D ℤ A (DeltaRing.frobenius p A b) =
    p • (b ^ (p - 1) • D ℤ A b + D ℤ A (DeltaRing.delta p b)) := by
  simp only [DeltaRing.frobenius_apply, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast, smul_zero, add_zero, Nat.cast_smul_eq_nsmul, smul_add]

/-- On one-forms, `p Φ ω = φ ω`, where `φ` acts by pullback. -/
theorem nsmul_dividedFrobeniusOne (ω : Ω[A⁄ℤ]) : p • dividedFrobeniusOne p A ω =
    KaehlerDifferential.mapSemilinear (DeltaRing.frobenius p A).toIntAlgHom ω := by
  induction ω using KaehlerDifferential.inductionOn with
  | D b =>
    rw [dividedFrobeniusOne_D, KaehlerDifferential.mapSemilinear_D, RingHom.toIntAlgHom_apply,
      D_frobenius]
  | smul a ω ih =>
    rw [LinearMap.map_smulₛₗ, KaehlerDifferential.mapSemilinear_smul, ← ih, smul_comm,
      RingHom.toIntAlgHom_apply]
  | add ω η hω hη => rw [map_add, map_add, smul_add, hω, hη]

/-- **The divided Frobenius is the Frobenius divided by `p ^ n` on `n`-forms**: `p ^ n Φ ω = φ ω`
for an `n`-form `ω`, where `φ` acts on forms by pullback. This determines `Φ ω` if multiplication by
`p` is injective on forms. -/
theorem pow_nsmul_dividedFrobenius {n : ℕ} {ω : ExteriorAlgebra A Ω[A⁄ℤ]}
    (hω : ω ∈ ⋀[A]^n Ω[A⁄ℤ]) :
    p ^ n • dividedFrobenius p A ω = map (DeltaRing.frobenius p A).toIntAlgHom ω := by
  induction hω using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    rw [pow_zero, one_smul, dividedFrobenius_algebraMap, map_algebraMap, RingHom.toIntAlgHom_apply]
  | add x y i _ _ hx hy => rw [map_add, map_add, smul_add, hx, hy]
  | mem_mul m hm i x _ hx =>
    obtain ⟨η, rfl⟩ := hm
    rw [map_mul, map_mul, ← hx, map_ι, ← nsmul_dividedFrobeniusOne, map_nsmul, pow_succ',
      smul_mul_smul_comm, dividedFrobenius_ι]

/-! ### The exterior derivative -/

/-- **The exterior derivative of the divided Frobenius**: `d (Φ ω) = p Φ (dω)`. -/
theorem extDeriv_dividedFrobenius (ω : ExteriorAlgebra A Ω[A⁄ℤ]) :
    extDeriv ℤ A (dividedFrobenius p A ω) = p • dividedFrobenius p A (extDeriv ℤ A ω) := by
  induction ω using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a =>
    simp only [dividedFrobenius_algebraMap, extDeriv_algebraMap, dividedFrobenius_ι_D, D_frobenius,
      map_nsmul]
  | ι_D b =>
    have h : extDeriv ℤ A (b ^ (p - 1) • ExteriorAlgebra.ι A (D ℤ A b)) = 0 :=
      (IsDGAlgebra.mem_cycles _).mp (pow_smul_ι_D_mem_cycles b (p - 1))
    simp only [dividedFrobenius_ι_D, extDeriv_ι_D, map_add, LinearMap.map_smul, h, map_zero,
      smul_zero, add_zero]
  | mul x y hx hy =>
    simp only [map_mul, extDeriv_mul, map_add, hx, hy, dividedFrobenius_involute, smul_add,
      smul_mul_assoc, mul_smul_comm]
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
    simp only [dividedFrobenius_algebraMap, map_algebraMap]
    simp [DeltaRing.frobenius_apply]
  | ι_D b =>
    rw [map_ι, KaehlerDifferential.mapSemilinear_D, inverseCartier_ι_D,
      IsDGAlgebra.quotientMk_eq_quotientMk_iff]
    refine ⟨-algebraMap B _ (f (DeltaRing.delta p b)), ?_⟩
    simp only [dividedFrobenius_ι_D, map_ι, map_add, map_smul,
      KaehlerDifferential.mapSemilinear_D, map_pow, LinearMap.map_smul, map_neg,
      extDeriv_algebraMap]
    abel
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, ← map_mul]
    exact congrArg _ (Subtype.ext (by simp))
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add]
    exact congrArg _ (Subtype.ext (by simp))

end TauCeti.KaehlerDeRham
