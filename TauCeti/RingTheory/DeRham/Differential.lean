/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.Presentation
public import TauCeti.RingTheory.Derivation.LogDeriv
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Alternating.ConsCons
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The de Rham differential

For an `A`-algebra `B`, this file constructs the de Rham differential
`d : Ωⁿ →ₗ[A] Ωⁿ⁺¹` on the differential forms `Ωⁿ = ⋀[B]^n Ω[B⁄A]`. It is characterised by
`d (c • dv₀ ∧ ⋯ ∧ dvₙ₋₁) = dc ∧ dv₀ ∧ ⋯ ∧ dvₙ₋₁`, the coefficient being differentiated into the
first slot. The differential is `A`-linear but in general not `B`-linear.

The construction differentiates the free differential symbols,
`[c; v] ↦ dc ∧ dv₀ ∧ ⋯ ∧ dvₙ₋₁`, checks that this kills the relations among symbols, and descends
along the differential-symbol presentation `Sₙ ⧸ Rₙ ≃ₗ[A] Ωⁿ`
(`TauCeti.DeRham.symbolQuotientEquiv`).

## Main definitions

* `TauCeti.DeRham.freeDifferential A B n`: the `A`-linear map `Sₙ → Ωⁿ⁺¹` on free symbols.
* `TauCeti.DeRham.d A B n`: the de Rham differential `Ωⁿ →ₗ[A] Ωⁿ⁺¹`.
* `TauCeti.DeRham.dlogForm A B u`: the closed ordinary `1`-form `u⁻¹ du` of a unit `u : Bˣ`.

## Main results

* `TauCeti.DeRham.freeDifferential_relations`: the free differential kills every relation.
* `TauCeti.DeRham.d_elementary`: the value of `d` on elementary forms.
* `TauCeti.DeRham.d_smul_of_D_eq_zero`: `d` commutes with multiplication by scalars
  with vanishing Kähler differential.
* `TauCeti.DeRham.d_unique`: the elementary-form rule determines `d`.
* `TauCeti.DeRham.d_comp_d`: `d ∘ d = 0`.
* `TauCeti.DeRham.oneEquiv_d_zeroEquiv_symm`: in degree zero, `d` is the universal derivation.
* `TauCeti.DeRham.coe_d`: inside `ExteriorAlgebra B Ω[B⁄A]`, `d` agrees with
  `TauCeti.KaehlerDeRham.extDeriv`.
* `TauCeti.DeRham.d_algebraMap`: `d` in degree zero annihilates base-ring constants.
* `TauCeti.DeRham.d_leibniz`: graded Leibniz rule in `ExteriorAlgebra B Ω[B⁄A]`.
* `TauCeti.DeRham.d_smul`: scalar Leibniz rule `d (b • ω) = Db ∧ ω + b • d ω`.
* `TauCeti.DeRham.dlogForm_mul`, `TauCeti.DeRham.dlogForm_inv`, `TauCeti.DeRham.dlogForm_div`,
  `TauCeti.DeRham.dlogForm_pow`, `TauCeti.DeRham.dlogForm_zpow`, `TauCeti.DeRham.dlogForm_prod`,
  `TauCeti.DeRham.unit_smul_dlogForm`, `TauCeti.DeRham.d_dlogForm`: group homomorphism laws,
  scaling, and closedness of `dlogForm`.

## References

* The Stacks Project, Section 10.132 (Tag 0FKF), the construction of the de Rham complex.
-/

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower Function

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ)

public section

/-- The free de Rham differential `[c; v] ↦ dc ∧ dv₀ ∧ ⋯ ∧ dvₙ₋₁` on differential symbols, an
`A`-linear map `Symbols A B n →ₗ[A] Forms A B (n + 1)`. -/
noncomputable def freeDifferential : Symbols A B n →ₗ[A] Forms A B (n + 1) :=
  Finsupp.linearCombination A fun p : B × (Fin n → B) =>
    ιMulti B (n + 1) (Fin.cons (D A B p.1) fun i => D A B (p.2 i))

variable {A B n}

/-- The free differential sends `[c; v]` to `dc ∧ dv₀ ∧ ⋯ ∧ dvₙ₋₁`. -/
@[simp]
theorem freeDifferential_sym (c : B) (v : Fin n → B) :
    freeDifferential A B n (sym A c v) =
      ιMulti B (n + 1) (Fin.cons (D A B c) fun i => D A B (v i)) := by
  rw [← single_eq_sym]
  simp [freeDifferential]

/-- The free differential kills every relation among differential symbols, so it depends only on
the represented form. -/
theorem freeDifferential_relations :
    symbolRelations A B n ≤ LinearMap.ker (freeDifferential A B n) := by
  -- `Fin.cons` forms of `AlternatingMap.map_vecCons_add` and `AlternatingMap.map_vecCons_smul`,
  -- and their analogues in the slot `i + 1`.
  have cons_add (p q : Ω[B⁄A]) (u : Fin n → Ω[B⁄A]) :
      ιMulti B (n + 1) (Fin.cons (p + q) u) =
        ιMulti B (n + 1) (Fin.cons p u) + ιMulti B (n + 1) (Fin.cons q u) :=
    (ιMulti B (n + 1)).map_vecCons_add u p q
  have cons_smul (b : B) (p : Ω[B⁄A]) (u : Fin n → Ω[B⁄A]) :
      ιMulti B (n + 1) (Fin.cons (b • p) u) = b • ιMulti B (n + 1) (Fin.cons p u) :=
    (ιMulti B (n + 1)).map_vecCons_smul u b p
  have slot_add (z p q : Ω[B⁄A]) (u : Fin n → Ω[B⁄A]) (i : Fin n) :
      ιMulti B (n + 1) (Fin.cons z (update u i (p + q))) =
        ιMulti B (n + 1) (Fin.cons z (update u i p)) +
          ιMulti B (n + 1) (Fin.cons z (update u i q)) := by
    simp only [Fin.cons_update, AlternatingMap.map_update_add]
  have slot_smul (z p : Ω[B⁄A]) (b : B) (u : Fin n → Ω[B⁄A]) (i : Fin n) :
      ιMulti B (n + 1) (Fin.cons z (update u i (b • p))) =
        b • ιMulti B (n + 1) (Fin.cons z (update u i p)) := by
    simp only [Fin.cons_update, AlternatingMap.map_update_smul]
  refine symbolRelations_le (fun c e v => ?_) (fun a c v => ?_) (fun c v i x y => ?_)
    (fun c v i x y => ?_) (fun c v i a => ?_) (fun c v i j hv hij => ?_) <;>
    simp only [LinearMap.mem_ker, map_sub, map_smul, freeDifferential_sym,
      apply_update (fun _ => D A B), map_add, Derivation.leibniz]
  · rw [cons_add, sub_sub, sub_self]
  · rw [Derivation.map_smul, ← algebraMap_smul B a (D A B c), cons_smul, algebraMap_smul,
      sub_self]
  · rw [slot_add, sub_sub, sub_self]
  · have h :=
      (ιMulti B (n + 1)).map_cons_update_add (fun k => D A B (v k)) i (D A B x) (D A B y)
    simp only [slot_add, slot_smul, cons_add, cons_smul]
    linear_combination (norm := module) (-c) • h
  · rw [Derivation.map_algebraMap, Fin.cons_update, AlternatingMap.map_update_zero]
  · exact AlternatingMap.map_eq_zero_of_eq _ _ (i := i.succ) (j := j.succ)
      (by simpa using congrArg (D A B) hv) ((Fin.succ_injective _).ne hij)

variable (A B n)

/-- **The de Rham differential** `d : Ωⁿ →ₗ[A] Ωⁿ⁺¹`, the descent of the free differential
along the differential-symbol presentation. It sends `c • dv₀ ∧ ⋯ ∧ dvₙ₋₁` to
`dc ∧ dv₀ ∧ ⋯ ∧ dvₙ₋₁` (`d_elementary`); it is `A`-linear, but not `B`-linear in general. -/
noncomputable def d : Forms A B n →ₗ[A] Forms A B (n + 1) :=
  liftSymbols (freeDifferential A B n) freeDifferential_relations

variable {A B n}

/-- `d` differentiates the coefficient of an elementary form into the first slot:
`d (c • dv₀ ∧ ⋯ ∧ dvₙ₋₁) = dc ∧ dv₀ ∧ ⋯ ∧ dvₙ₋₁`. -/
@[simp]
theorem d_elementary (c : B) (v : Fin n → B) :
    d A B n (elementary A c v) =
      ιMulti B (n + 1) (Fin.cons (D A B c) fun i => D A B (v i)) := by
  rw [d, liftSymbols_elementary, freeDifferential_sym]

/-- `d (c • dv₀ ∧ ⋯ ∧ dvₙ₋₁)` is the wedge of the differentials of the entries of
`Fin.cons c v`; this is `d_elementary` with `D` taken entrywise. -/
theorem d_elementary_cons (c : B) (v : Fin n → B) :
    d A B n (elementary A c v) =
      ιMulti B (n + 1) fun i => D A B ((Fin.cons c v : Fin (n + 1) → B) i) := by
  rw [d_elementary]
  exact congrArg (ιMulti B (n + 1)) (Fin.comp_cons (D A B) c v).symm

/-- `d` composed with the evaluation of symbols is the free differential. -/
theorem d_comp_symbolMap : d A B n ∘ₗ symbolMap A B n = freeDifferential A B n :=
  symbols_hom_ext fun c v => by simp

/-- **Uniqueness of the de Rham differential.** An `A`-linear map `Ωⁿ → Ωⁿ⁺¹` that sends every
elementary form `c • dv₀ ∧ ⋯ ∧ dvₙ₋₁` to `dc ∧ dv₀ ∧ ⋯ ∧ dvₙ₋₁` is `d`. -/
theorem d_unique (f : Forms A B n →ₗ[A] Forms A B (n + 1))
    (hf : ∀ (c : B) (v : Fin n → B),
      f (elementary A c v) =
        ιMulti B (n + 1) (Fin.cons (D A B c) fun i => D A B (v i))) :
    f = d A B n :=
  forms_hom_ext fun c v => by rw [hf, d_elementary]

/-- **The de Rham differential squares to zero.** -/
@[simp]
theorem d_comp_d : d A B (n + 1) ∘ₗ d A B n = 0 := by
  refine forms_hom_ext fun c v => ?_
  have h : (ιMulti B (n + 1) (Fin.cons (D A B c) fun i => D A B (v i)) :
      Forms A B (n + 1)) = elementary A 1 (Fin.cons c v) := by
    rw [elementary_one, Fin.comp_cons, Function.comp_def]
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d_elementary, h,
    Derivation.map_one_eq_zero]
  exact AlternatingMap.map_coord_zero _ 0 (Fin.cons_zero _ _)

/-- `d (d ω) = 0`. -/
@[simp]
theorem d_d (ω : Forms A B n) : d A B (n + 1) (d A B n ω) = 0 :=
  LinearMap.congr_fun d_comp_d ω

/-- In degree zero, `d` is the universal derivation: under `Ω⁰ ≃ B` and `Ω¹ ≃ Ω[B⁄A]`, it sends
`b` to `D A B b`. -/
theorem oneEquiv_d_zeroEquiv_symm (b : B) :
    exteriorPower.oneEquiv B Ω[B⁄A] (d A B 0 ((exteriorPower.zeroEquiv B Ω[B⁄A]).symm b)) =
      D A B b := by
  have h : (exteriorPower.zeroEquiv B Ω[B⁄A]).symm b = elementary A b ![] := by
    rw [LinearEquiv.symm_apply_eq, elementary_def, map_smul, exteriorPower.zeroEquiv_ιMulti,
      smul_eq_mul, mul_one]
  rw [h, d_elementary, exteriorPower.oneEquiv_ιMulti, Fin.cons_zero]

/-- Inside `ExteriorAlgebra B Ω[B⁄A]`, the de Rham differential `d` agrees with
`TauCeti.KaehlerDeRham.extDeriv A B`. -/
@[simp]
theorem coe_d (ω : Forms A B n) :
    (d A B n ω : ExteriorAlgebra B Ω[B⁄A]) = KaehlerDeRham.extDeriv A B ω := by
  have hext (m : ℕ) (w : Fin m → B) :
      KaehlerDeRham.extDeriv A B (ExteriorAlgebra.ιMulti B m fun i => D A B (w i)) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, KaehlerDeRham.extDeriv_mul,
        KaehlerDeRham.extDeriv_ι_D, zero_mul, zero_add]
      simp [Matrix.vecTail, Function.comp_def, ih]
  induction ω using induction_elementary with
  | add ω₁ ω₂ h₁ h₂ => simp [h₁, h₂]
  | elem c v =>
    rw [d_elementary, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      elementary_def, Submodule.coe_smul_of_tower, exteriorPower.ιMulti_apply_coe,
      KaehlerDeRham.extDeriv_smul, hext n v, smul_zero, add_zero]
    simp [Matrix.vecTail]

/-- The degree-`0` de Rham differential annihilates constants from the base ring `A`. -/
@[simp]
theorem d_algebraMap (a : A) :
    d A B 0 ((exteriorPower.zeroEquiv B Ω[B⁄A]).symm (algebraMap A B a)) = 0 := by
  apply Subtype.ext
  rw [coe_d, exteriorPower.coe_eq_algebraMap_zeroEquiv, LinearEquiv.apply_symm_apply,
    ← IsScalarTower.algebraMap_apply, KaehlerDeRham.extDeriv_algebraMap_base,
    ZeroMemClass.coe_zero]

/-- **Graded Leibniz rule**: inside `ExteriorAlgebra B Ω[B⁄A]`,
`d (α ∧ β) = d α ∧ β + (-1) ^ m • (α ∧ d β)` for `α : Forms A B m` and `β : Forms A B n`. -/
theorem d_leibniz {m n : ℕ} (α : Forms A B m) (β : Forms A B n) :
    (d A B (m + n) (exteriorPower.wedge B Ω[B⁄A] m n α β) :
      ExteriorAlgebra B Ω[B⁄A]) =
      (d A B m α : ExteriorAlgebra B Ω[B⁄A]) * β +
        (-1 : ℤ) ^ m • ((α : ExteriorAlgebra B Ω[B⁄A]) * d A B n β) := by
  rw [coe_d, coe_d, coe_d, exteriorPower.coe_wedge,
    KaehlerDeRham.extDeriv_mul_of_mem_exteriorPower α.property, ← Int.cast_smul_eq_zsmul B]
  simp

/-- The graded Leibniz rule in the homogeneous component of degree `m + n + 1`. -/
theorem d_wedge {m n : ℕ} (α : Forms A B m) (β : Forms A B n) :
    d A B (m + n) (exteriorPower.wedge B Ω[B⁄A] m n α β) =
      cast (congrArg (Forms A B) (Nat.succ_add m n))
        (exteriorPower.wedge B Ω[B⁄A] (m + 1) n (d A B m α) β) +
      (-1 : ℤ) ^ m • exteriorPower.wedge B Ω[B⁄A] m (n + 1) α (d A B n β) := by
  apply Subtype.ext
  -- The second wedge has degree `m + (n + 1)`, definitionally `(m + n) + 1`.
  let P (k : ℕ) : Set (ExteriorAlgebra B Ω[B⁄A]) := ⋀[B]^k Ω[B⁄A]
  erw [AddMemClass.coe_add,
    set_coe_cast (congrArg P (Nat.succ_add m n)) (congrArg (Forms A B) (Nat.succ_add m n)),
    Submodule.coe_smul_of_tower, exteriorPower.coe_wedge, exteriorPower.coe_wedge]
  exact d_leibniz α β

/-- **Scalar Leibniz rule**: for `b : B` and `ω : Forms A B n`,
`d (b • ω) = Db ∧ ω + b • d ω`. -/
theorem d_smul (b : B) (ω : Forms A B n) :
    d A B n (b • ω) =
      TauCeti.ExteriorAlgebra.wedgeLeft (D A B b) n ω + b • d A B n ω :=
  Subtype.ext (by simp [coe_d, KaehlerDeRham.extDeriv_smul])

/-- The de Rham differential commutes with multiplication by a scalar whose Kähler
differential vanishes. -/
theorem d_smul_of_D_eq_zero {b : B} (hb : D A B b = 0) (ω : Forms A B n) :
    d A B n (b • ω) = b • d A B n ω :=
  Subtype.ext (by simpa using KaehlerDeRham.extDeriv_smul_of_D_eq_zero hb ω)

section Dlog

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- The **logarithmic differential `du / u`** of a unit `u : Bˣ`, as a closed ordinary `1`-form
in `Forms A B 1`. -/
noncomputable def dlogForm (u : Bˣ) : Forms A B 1 :=
  (exteriorPower.oneEquiv B Ω[B⁄A]).symm ((D A B).logDeriv (.ofMul u))

variable {A B}

/-- Under `exteriorPower.oneEquiv`, `dlogForm A B u` is `(D A B).logDeriv (.ofMul u)`. -/
@[simp]
theorem oneEquiv_dlogForm (u : Bˣ) :
    exteriorPower.oneEquiv B Ω[B⁄A] (dlogForm A B u) = (D A B).logDeriv (.ofMul u) :=
  (exteriorPower.oneEquiv B Ω[B⁄A]).apply_symm_apply _

/-- The defining formula of `dlogForm`. -/
theorem dlogForm_def (u : Bˣ) :
    dlogForm A B u = ((u⁻¹ : Bˣ) : B) • exteriorPower.ιMulti B 1 ![D A B (u : B)] := by
  apply (exteriorPower.oneEquiv B Ω[B⁄A]).injective
  simp [dlogForm, Derivation.logDeriv_apply]

/-- In `ExteriorAlgebra B Ω[B⁄A]`, `dlogForm A B u` is `(u⁻¹ : B) • ι (D A B u)`. -/
@[simp]
theorem coe_dlogForm (u : Bˣ) :
    (dlogForm A B u : ExteriorAlgebra B Ω[B⁄A]) =
      ((u⁻¹ : Bˣ) : B) • ExteriorAlgebra.ι B (D A B (u : B)) := by
  simp [dlogForm_def, ExteriorAlgebra.ιMulti_apply]

/-- Multiplying `dlogForm A B u` by `(u : B)` yields `du`. -/
@[simp]
theorem unit_smul_dlogForm (u : Bˣ) :
    (u : B) • dlogForm A B u = exteriorPower.ιMulti B 1 ![D A B (u : B)] := by
  apply (exteriorPower.oneEquiv B Ω[B⁄A]).injective
  simp only [map_smul, oneEquiv_dlogForm, Derivation.val_smul_logDeriv,
    exteriorPower.oneEquiv_ιMulti, Matrix.cons_val_zero]

/-- The logarithmic differential of `1` is `0`. -/
@[simp]
theorem dlogForm_one : dlogForm A B 1 = 0 := by
  simp [dlogForm]

/-- The logarithmic differential turns multiplication of units into addition:
`d (u * v) / (u * v) = du / u + dv / v`. -/
@[simp]
theorem dlogForm_mul (u v : Bˣ) :
    dlogForm A B (u * v) = dlogForm A B u + dlogForm A B v := by
  simp [dlogForm, ofMul_mul]

/-- The logarithmic differential of `u⁻¹` is `-dlogForm A B u`. -/
@[simp]
theorem dlogForm_inv (u : Bˣ) : dlogForm A B u⁻¹ = -dlogForm A B u := by
  have h : dlogForm A B u + dlogForm A B u⁻¹ = 0 := by
    rw [← dlogForm_mul, mul_inv_cancel, dlogForm_one]
  exact eq_neg_of_add_eq_zero_right h

/-- The logarithmic differential of a quotient of units is the difference:
`d (u / v) / (u / v) = du / u - dv / v`. -/
@[simp]
theorem dlogForm_div (u v : Bˣ) :
    dlogForm A B (u / v) = dlogForm A B u - dlogForm A B v := by
  rw [div_eq_mul_inv, dlogForm_mul, dlogForm_inv, sub_eq_add_neg]

/-- The logarithmic differential of a natural power `u ^ n` is `n • dlogForm A B u`. -/
@[simp]
theorem dlogForm_pow (u : Bˣ) (n : ℕ) : dlogForm A B (u ^ n) = n • dlogForm A B u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, dlogForm_mul, ih, succ_nsmul]

/-- The logarithmic differential of an integer power `u ^ n` is `n • dlogForm A B u`. -/
@[simp]
theorem dlogForm_zpow (u : Bˣ) (n : ℤ) : dlogForm A B (u ^ n) = n • dlogForm A B u := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, negSucc_zsmul]

/-- The logarithmic differential of a finite product of units is the sum of their logarithmic
differentials. -/
theorem dlogForm_prod {ι : Type*} (s : Finset ι) (u : ι → Bˣ) :
    dlogForm A B (∏ i ∈ s, u i) = ∑ i ∈ s, dlogForm A B (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, dlogForm_mul, ih, Finset.sum_insert ha]

/-- Every `dlogForm A B u` is closed: `d (du / u) = 0`. -/
@[simp]
theorem d_dlogForm (u : Bˣ) : d A B 1 (dlogForm A B u) = 0 := Subtype.ext <| by
  rw [coe_d, coe_dlogForm, TauCeti.KaehlerDeRham.extDeriv_units_inv_smul_ι_D, ZeroMemClass.coe_zero]

end Dlog

end

end TauCeti.DeRham
