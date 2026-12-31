/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Data.ENat.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.Module.LinearMap.Descend
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Truncated.Basic
public import TauCeti.RingTheory.PowerSeries.Jet.Basic

/-!
# Hasse–Schmidt derivations

For `R`-algebras `A` and `B` and `n ∈ ℕ ∪ {∞}`, a *Hasse–Schmidt derivation of order `n`* from
`A` to `B` is a family of `R`-linear maps `D k : A → B`, `k ∈ ℕ`, vanishing for `k > n`, with
`D 0 1 = 1` and the higher Leibniz rule `D k (a * b) = ∑_{i + j = k} D i a * D j b` for `k ≤ n`.
They are the coefficients of the `R`-algebra maps from `A` to the truncated polynomial ring
`B[u]/(u^{m+1})` when `n = m` is finite, and to the power series ring `B⟦u⟧` when `n = ∞`:
`a ↦ ∑ D k a • uᵏ`. So a Hasse–Schmidt derivation of order `m` is a `B[u]/(u^{m+1})`-point of
`Spec A`, an `m`-jet, and one of infinite order is a `B⟦u⟧`-point, an arc. Over a `ℚ`-algebra
the divided powers `δᵏ / k!` of a derivation `δ` form one, but in general `D k` is not determined
by `D 1`: Hasse–Schmidt derivations are the characteristic-free replacement for the divided powers
of a derivation.

The component `D 0` is an `R`-algebra map. When `D 0 = algebraMap A B`, the component `D 1` is an
`R`-derivation `A → B`, and the Hasse–Schmidt derivations of order one with `D 0 = algebraMap A B`
are exactly the `R`-derivations (`equivDerivation`); a general `D 0` reduces to this case by giving
`B` the `A`-algebra structure through `D 0`. Order `n` restricts to any lower order, and
Hasse–Schmidt derivations can be composed with algebra maps on either side; on points these are
truncation of jets, and the functoriality of points in the source and in the target.

The target `B` is a commutative ring: the Leibniz rule then forces `D k 1 = 0` for `k > 0`,
which makes the components of index `k > 0` vanish on the image of `R`.

## Main definitions

* `TauCeti.HasseSchmidtDerivation R A B n`: the Hasse–Schmidt derivations of order `n : ℕ∞` from
  `A` to `B` over `R`.
* `TauCeti.HasseSchmidtDerivation.zerothAlgHom`: the component `D 0`, an `R`-algebra map.
* `AlgHom.toHasseSchmidtDerivation`: the constant Hasse–Schmidt derivation `(f, 0, 0, …)` of an
  `R`-algebra map `f`, the constant jet or arc at `f`.
* `TauCeti.HasseSchmidtDerivation.equivAlgHom`: Hasse–Schmidt derivations of order zero are the
  `R`-algebra maps `A → B`.
* `TauCeti.HasseSchmidtDerivation.equivAlgHomPowerSeries`: Hasse–Schmidt derivations of infinite
  order are the `R`-algebra maps `A → B⟦u⟧`.
* `TauCeti.HasseSchmidtDerivation.toAlgHomPolynomial`: a Hasse–Schmidt derivation of infinite
  order such that each `a` is killed by all but finitely many components gives an `R`-algebra map
  `A → B[u]`.
* `TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot`: Hasse–Schmidt derivations of order `m`
  are the `R`-algebra maps `A → B[u]/(u^{m+1})`.
* `TauCeti.HasseSchmidtDerivation.equivDerivation`: Hasse–Schmidt derivations of order one with
  `D 0 = algebraMap A B` are the `R`-derivations `A → B`.
* `TauCeti.HasseSchmidtDerivation.restrict`: restriction to a lower order.
* `TauCeti.HasseSchmidtDerivation.compAlgHom`, `AlgHom.compHasseSchmidtDerivation`: composition
  with algebra maps on the source and on the target.
* `TauCeti.HasseSchmidtDerivation.restrictScalars`,
  `TauCeti.HasseSchmidtDerivation.liftBaseChange`: restriction of scalars, and the extension of a
  Hasse–Schmidt derivation of `A` to the base change `S ⊗[R] A`.
* `TauCeti.HasseSchmidtDerivation.productMap`: the Hasse–Schmidt derivation of `A ⊗[R] A'` built
  from Hasse–Schmidt derivations of `A` and of `A'`.
* `TauCeti.HasseSchmidtDerivation.liftOfSurjective`: the Hasse–Schmidt derivation of a quotient
  `A'` of `A` induced by one of `A` whose components vanish on the kernel.
* `TauCeti.HasseSchmidtDerivation.hasseDeriv`: the Hasse derivatives of `R[X]`, a Hasse–Schmidt
  derivation of infinite order.

## Main results

* `TauCeti.HasseSchmidtDerivation.map_one_eq_zero_of_pos`,
  `TauCeti.HasseSchmidtDerivation.map_algebraMap_eq_zero_of_pos`: the components of positive index
  vanish on `1` and on the image of `R`.
* `TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot_restrict_apply`: restriction of the order
  corresponds to truncation `B[u]/(u^{m'+1}) → B[u]/(u^{m+1})`.
* `TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot_restrict_top_apply`: restriction from
  infinite order corresponds to the jet map `PowerSeries.jet : B⟦u⟧ → B[u]/(u^{m+1})`.
* `TauCeti.HasseSchmidtDerivation.liftBaseChangeEquiv`: Hasse–Schmidt derivations of `S ⊗[R] A`
  over `S` are Hasse–Schmidt derivations of `A` over `R`.
* `TauCeti.HasseSchmidtDerivation.tensorProductEquiv`: Hasse–Schmidt derivations of `A ⊗[R] A'`
  are pairs of Hasse–Schmidt derivations of `A` and of `A'`.

## References

* H. Hasse and F. K. Schmidt, *Noch eine Begründung der Theorie der höheren Differentialquotienten
  in einem algebraischen Funktionenkörper einer Unbestimmten*, J. Reine Angew. Math. 177 (1937),
  215–237.
* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Definition 1.1, Lemma 1.7, and Lemmas 5.5 and 5.7.
-/

public section

open Polynomial

namespace TauCeti

/-- A **Hasse–Schmidt derivation of order `n`** from `A` to `B` over `R`, for `n : ℕ∞`: a family of
`R`-linear maps `D k : A → B` indexed by `k : ℕ`, vanishing for `k > n`, with `D 0 1 = 1` and the
Leibniz rule `D k (a * b) = ∑_{i + j = k} D i a * D j b` for `k ≤ n`. For `n = ⊤` there is no
vanishing condition and the Leibniz rule holds in every degree.

They correspond to the `R`-algebra maps `A → B[u]/(u^{m+1})` for `n = m`
(`TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot`) and `A → B⟦u⟧` for `n = ⊤`
(`TauCeti.HasseSchmidtDerivation.equivAlgHomPowerSeries`), through `a ↦ ∑ D k a • uᵏ`. -/
structure HasseSchmidtDerivation (R A B : Type*) [CommSemiring R] [CommSemiring A] [CommRing B]
    [Algebra R A] [Algebra R B] (n : ℕ∞) where
  /-- The components `D k : A → B` of the Hasse–Schmidt derivation. -/
  toFun : ℕ → A →ₗ[R] B
  zeroth_map_one' : toFun 0 1 = 1
  leibniz' : ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ a b : A,
    toFun k (a * b) = ∑ p ∈ Finset.antidiagonal k, toFun p.1 a * toFun p.2 b
  eq_zero_of_lt' : ∀ k : ℕ, n < k → toFun k = 0

namespace HasseSchmidtDerivation

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommRing B] [Algebra R A]
  [Algebra R B] {n : ℕ∞}

instance : FunLike (HasseSchmidtDerivation R A B n) ℕ (A →ₗ[R] B) where
  coe := toFun
  coe_injective D D' h := by cases D; cases D'; congr

@[simp]
theorem toFun_eq_coe (D : HasseSchmidtDerivation R A B n) : D.toFun = ⇑D := rfl

@[simp]
theorem coe_mk (D : ℕ → A →ₗ[R] B) (h₁ h₂ h₃) :
    ⇑(⟨D, h₁, h₂, h₃⟩ : HasseSchmidtDerivation R A B n) = D := rfl

@[ext]
theorem ext {D D' : HasseSchmidtDerivation R A B n} (h : ∀ k a, D k a = D' k a) : D = D' :=
  DFunLike.ext _ _ fun k ↦ LinearMap.ext (h k)

section Basic

variable (D : HasseSchmidtDerivation R A B n)

theorem zeroth_map_one : D 0 1 = 1 :=
  D.zeroth_map_one'

/-- The **higher Leibniz rule** in degrees `k ≤ n`. -/
theorem leibniz {k : ℕ} (hk : (k : ℕ∞) ≤ n) (a b : A) :
    D k (a * b) = ∑ p ∈ Finset.antidiagonal k, D p.1 a * D p.2 b :=
  D.leibniz' k hk a b

/-- The components of index above the order vanish. -/
theorem apply_eq_zero_of_lt {k : ℕ} (hk : n < k) : D k = 0 :=
  D.eq_zero_of_lt' k hk

theorem apply_apply_eq_zero_of_lt {k : ℕ} (hk : n < k) (a : A) : D k a = 0 := by
  rw [D.apply_eq_zero_of_lt hk, LinearMap.zero_apply]

@[simp]
theorem zeroth_map_mul (a b : A) : D 0 (a * b) = D 0 a * D 0 b := by
  simp [D.leibniz (k := 0) (by simp)]

/-- The components of positive index vanish on `1`. -/
theorem map_one_eq_zero_of_pos {k : ℕ} (hk : 0 < k) : D k 1 = 0 := by
  -- In the Leibniz rule for `D k (1 * 1)`, the two end terms give `2 • D k 1` and the interior
  -- terms vanish by induction.
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_or_ge n k with hnk | hkn
    · exact D.apply_apply_eq_zero_of_lt hnk 1
    have h := D.leibniz hkn 1 1
    rw [mul_one, Finset.sum_eq_add (0, k) (k, 0) (by simp [hk.ne]) ?_ (by simp) (by simp)] at h
    · simpa [zeroth_map_one] using h
    rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ 0 := by rintro rfl; simp_all
    have hj : j ≠ 0 := by rintro rfl; simp_all
    rw [ih i (by omega) (by omega), zero_mul]

/-- The components of positive index vanish on the image of `R`. -/
theorem map_algebraMap_eq_zero_of_pos {k : ℕ} (hk : 0 < k) (r : R) :
    D k (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D.map_one_eq_zero_of_pos hk, smul_zero]

theorem zeroth_map_algebraMap (r : R) : D 0 (algebraMap R A r) = algebraMap R B r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, zeroth_map_one, Algebra.algebraMap_eq_smul_one]

/-- The value of a component on `1`: `D 0 1 = 1`, and `D k 1 = 0` for `k > 0`. -/
@[simp]
theorem map_one_eq_ite (k : ℕ) : D k 1 = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · rw [hk, zeroth_map_one]
  · exact D.map_one_eq_zero_of_pos (Nat.pos_of_ne_zero hk)

/-- The value of a component on the image of `R`: `D 0` agrees with `algebraMap R B` there, and
`D k` vanishes for `k > 0`. -/
@[simp]
theorem map_algebraMap (k : ℕ) (r : R) :
    D k (algebraMap R A r) = if k = 0 then algebraMap R B r else 0 := by
  split_ifs with hk
  · rw [hk, zeroth_map_algebraMap]
  · exact D.map_algebraMap_eq_zero_of_pos (Nat.pos_of_ne_zero hk) r

/-- The component `D 0` of a Hasse–Schmidt derivation, as an `R`-algebra map. On points, it is
the evaluation of a jet or arc at `u = 0`. -/
def zerothAlgHom : A →ₐ[R] B where
  toFun := D 0
  map_one' := D.zeroth_map_one
  map_mul' := D.zeroth_map_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' := D.zeroth_map_algebraMap

@[simp]
theorem zerothAlgHom_apply (a : A) : D.zerothAlgHom a = D 0 a := (rfl)

/-! ### Restriction of the order -/

/-- The **restriction** of a Hasse–Schmidt derivation of order `n` to an order `n' ≤ n`: the
components of index `k ≤ n'` are kept and the others are set to zero. On points, it is the
truncation of jets. -/
def restrict {n' : ℕ∞} (h : n' ≤ n) : HasseSchmidtDerivation R A B n' where
  toFun k := if (k : ℕ∞) ≤ n' then D k else 0
  zeroth_map_one' := by simp
  leibniz' k hk a b := by
    simp only [hk, ite_true, D.leibniz (hk.trans h)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp := Finset.mem_antidiagonal.1 hp
    have h₁ : (p.1 : ℕ∞) ≤ n' := (Nat.cast_le.2 (by omega)).trans hk
    have h₂ : (p.2 : ℕ∞) ≤ n' := (Nat.cast_le.2 (by omega)).trans hk
    simp only [h₁, h₂, ite_true]
  eq_zero_of_lt' k hk := by simp [not_le.2 hk]

@[simp]
theorem restrict_apply {n' : ℕ∞} (h : n' ≤ n) (k : ℕ) (a : A) :
    D.restrict h k a = if (k : ℕ∞) ≤ n' then D k a else 0 := by
  simp only [restrict, coe_mk]
  split_ifs <;> simp

theorem restrict_apply_of_le {n' : ℕ∞} (h : n' ≤ n) {k : ℕ} (hk : (k : ℕ∞) ≤ n') :
    D.restrict h k = D k := by
  simp [restrict, hk]

@[simp]
theorem restrict_self : D.restrict le_rfl = D := by
  ext k a
  rcases le_or_gt (k : ℕ∞) n with hk | hk
  · rw [D.restrict_apply_of_le le_rfl hk]
  · rw [(D.restrict le_rfl).apply_apply_eq_zero_of_lt hk, D.apply_apply_eq_zero_of_lt hk]

@[simp]
theorem restrict_restrict {n' n'' : ℕ∞} (h : n' ≤ n) (h' : n'' ≤ n') :
    (D.restrict h).restrict h' = D.restrict (h'.trans h) := by
  ext k a
  rcases le_or_gt (k : ℕ∞) n'' with hk | hk
  · rw [restrict_apply_of_le _ _ hk, restrict_apply_of_le _ _ (hk.trans h'),
      restrict_apply_of_le _ _ hk]
  · rw [apply_apply_eq_zero_of_lt _ hk, apply_apply_eq_zero_of_lt _ hk]

/-! ### Composition with algebra maps -/

/-- The composite `D ∘ f` of a Hasse–Schmidt derivation with an `R`-algebra map `f : A' → A`. On
points, it is the image of a jet or arc of `Spec A` in `Spec A'`. -/
def compAlgHom {A' : Type*} [CommSemiring A'] [Algebra R A'] (f : A' →ₐ[R] A) :
    HasseSchmidtDerivation R A' B n where
  toFun k := D k ∘ₗ f.toLinearMap
  zeroth_map_one' := by simp
  leibniz' k hk a b := by simp [D.leibniz hk]
  eq_zero_of_lt' k hk := by rw [D.apply_eq_zero_of_lt hk, LinearMap.zero_comp]

@[simp]
theorem compAlgHom_apply {A' : Type*} [CommSemiring A'] [Algebra R A'] (f : A' →ₐ[R] A) (k : ℕ)
    (a : A') : D.compAlgHom f k a = D k (f a) := (rfl)

/-- A Hasse–Schmidt derivation is determined by its composite with a surjective algebra map. -/
theorem compAlgHom_injective {A' : Type*} [CommSemiring A'] [Algebra R A'] {f : A' →ₐ[R] A}
    (hf : Function.Surjective f) :
    Function.Injective fun D : HasseSchmidtDerivation R A B n ↦ D.compAlgHom f := fun _ _ h ↦
  ext fun k ↦ hf.forall.2 fun a ↦ LinearMap.congr_fun (DFunLike.congr_fun h k) a

/-- The composite `g ∘ D` of an `R`-algebra map `g : B → B'` with a Hasse–Schmidt derivation. On
points, it is the image of a jet or arc under the change of test ring `B → B'`. -/
def _root_.AlgHom.compHasseSchmidtDerivation {B' : Type*} [CommRing B'] [Algebra R B']
    (g : B →ₐ[R] B') (D : HasseSchmidtDerivation R A B n) : HasseSchmidtDerivation R A B' n where
  toFun k := g.toLinearMap ∘ₗ D k
  zeroth_map_one' := by simp
  leibniz' k hk a b := by simp [D.leibniz hk]
  eq_zero_of_lt' k hk := by rw [D.apply_eq_zero_of_lt hk, LinearMap.comp_zero]

@[simp]
theorem _root_.AlgHom.compHasseSchmidtDerivation_apply {B' : Type*} [CommRing B'] [Algebra R B']
    (g : B →ₐ[R] B') (D : HasseSchmidtDerivation R A B n) (k : ℕ) (a : A) :
    g.compHasseSchmidtDerivation D k a = g (D k a) := (rfl)

end Basic

/-! ### Constant Hasse–Schmidt derivations -/

variable (n) in
/-- The **constant Hasse–Schmidt derivation** of order `n` of an `R`-algebra map `f : A → B`: its
component of index `0` is `f`, and all others vanish. On points, it is the constant jet or arc at
the point `f`, the composite of `f` with the inclusion of constants
(`TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot_toHasseSchmidtDerivation_apply`,
`TauCeti.HasseSchmidtDerivation.equivAlgHomPowerSeries_toHasseSchmidtDerivation_apply`). -/
def _root_.AlgHom.toHasseSchmidtDerivation (f : A →ₐ[R] B) : HasseSchmidtDerivation R A B n where
  toFun
    | 0 => f.toLinearMap
    | _ + 1 => 0
  zeroth_map_one' := by simp
  leibniz' k _ a b := by
    -- In degree `k + 1` every term of the Leibniz sum has a factor of positive index.
    cases k with
    | zero => simp
    | succ k => simp [Finset.Nat.antidiagonal_succ]
  eq_zero_of_lt' k hk := by
    cases k with
    | zero => exact absurd hk not_lt_zero
    | succ k => rfl

@[simp]
theorem _root_.AlgHom.toHasseSchmidtDerivation_apply (f : A →ₐ[R] B) (k : ℕ) (a : A) :
    f.toHasseSchmidtDerivation n k a = if k = 0 then f a else 0 := by
  cases k <;> rfl

@[simp]
theorem _root_.AlgHom.zerothAlgHom_toHasseSchmidtDerivation (f : A →ₐ[R] B) :
    (f.toHasseSchmidtDerivation n).zerothAlgHom = f :=
  AlgHom.ext fun _ ↦ rfl

/-- The restriction of a constant Hasse–Schmidt derivation is constant. -/
@[simp]
theorem _root_.AlgHom.toHasseSchmidtDerivation_restrict (f : A →ₐ[R] B) {n' : ℕ∞} (h : n' ≤ n) :
    (f.toHasseSchmidtDerivation n).restrict h = f.toHasseSchmidtDerivation n' := by
  ext (_ | k) a <;> simp

@[simp]
theorem _root_.AlgHom.toHasseSchmidtDerivation_compAlgHom {A' : Type*} [CommSemiring A']
    [Algebra R A'] (f : A →ₐ[R] B) (φ : A' →ₐ[R] A) :
    (f.toHasseSchmidtDerivation n).compAlgHom φ = (f.comp φ).toHasseSchmidtDerivation n := by
  ext; simp

@[simp]
theorem _root_.AlgHom.compHasseSchmidtDerivation_toHasseSchmidtDerivation {B' : Type*}
    [CommRing B'] [Algebra R B'] (g : B →ₐ[R] B') (f : A →ₐ[R] B) :
    g.compHasseSchmidtDerivation (f.toHasseSchmidtDerivation n) =
      (g.comp f).toHasseSchmidtDerivation n := by
  ext; simp [apply_ite g]

/-! ### Order zero: algebra maps -/

/-- **Hasse–Schmidt derivations of order zero are the `R`-algebra maps `A → B`**, through
`D ↦ D 0`; the algebra map `f` gives the constant derivation, with `D 0 = f` and `D k = 0` for
`k > 0`. -/
def equivAlgHom : HasseSchmidtDerivation R A B 0 ≃ (A →ₐ[R] B) where
  toFun := zerothAlgHom
  invFun f := f.toHasseSchmidtDerivation 0
  left_inv D := by
    ext (_ | k) a
    · simp
    · exact (D.apply_apply_eq_zero_of_lt (by exact_mod_cast k.succ_pos) a).symm
  right_inv f := AlgHom.ext fun a ↦ by simp

@[simp]
theorem equivAlgHom_apply (D : HasseSchmidtDerivation R A B 0) (a : A) :
    equivAlgHom D a = D 0 a := (rfl)

@[simp]
theorem equivAlgHom_symm_apply (f : A →ₐ[R] B) :
    equivAlgHom.symm f = f.toHasseSchmidtDerivation 0 := (rfl)

/-- The algebra map of the constant derivation of order zero at `f` is `f`. -/
@[simp]
theorem equivAlgHom_toHasseSchmidtDerivation (f : A →ₐ[R] B) :
    equivAlgHom (f.toHasseSchmidtDerivation 0) = f :=
  f.zerothAlgHom_toHasseSchmidtDerivation

/-! ### Infinite order: arcs -/

/-- **Hasse–Schmidt derivations of infinite order are the `R`-algebra maps `A → B⟦u⟧`**, the
derivation `D` giving `a ↦ ∑ D k a • uᵏ`. -/
noncomputable def equivAlgHomPowerSeries :
    HasseSchmidtDerivation R A B ⊤ ≃ (A →ₐ[R] PowerSeries B) where
  toFun D :=
    { toFun a := PowerSeries.mk fun k ↦ D k a
      map_one' := by ext k; simp
      map_mul' a b := by
        ext k
        simp [PowerSeries.coeff_mul, D.leibniz le_top]
      map_zero' := by ext; simp
      map_add' a b := by ext; simp
      commutes' r := by ext k; simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C] }
  invFun φ :=
    { toFun k := (PowerSeries.coeff k).restrictScalars R ∘ₗ φ.toLinearMap
      zeroth_map_one' := by simp
      leibniz' k _ a b := by simp [PowerSeries.coeff_mul]
      eq_zero_of_lt' k hk := absurd hk not_top_lt }
  left_inv D := HasseSchmidtDerivation.ext fun k a ↦ PowerSeries.coeff_mk k fun j ↦ D j a
  right_inv φ := AlgHom.ext fun a ↦ PowerSeries.ext fun k ↦
    PowerSeries.coeff_mk k fun j ↦ PowerSeries.coeff j (φ a)

@[simp]
theorem coeff_equivAlgHomPowerSeries_apply (D : HasseSchmidtDerivation R A B ⊤) (a : A) (k : ℕ) :
    PowerSeries.coeff k (equivAlgHomPowerSeries D a) = D k a :=
  PowerSeries.coeff_mk k fun j ↦ D j a

/-- The constant coefficient of the arc of a Hasse–Schmidt derivation is its component of index
zero. -/
@[simp]
theorem constantCoeff_equivAlgHomPowerSeries_apply (D : HasseSchmidtDerivation R A B ⊤) (a : A) :
    PowerSeries.constantCoeff (equivAlgHomPowerSeries D a) = D 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_equivAlgHomPowerSeries_apply]

@[simp]
theorem equivAlgHomPowerSeries_symm_apply (φ : A →ₐ[R] PowerSeries B) (k : ℕ) (a : A) :
    equivAlgHomPowerSeries.symm φ k a = PowerSeries.coeff k (φ a) := (rfl)

/-- The constant Hasse–Schmidt derivation of infinite order of `f` is the constant arc at `f`. -/
@[simp]
theorem equivAlgHomPowerSeries_toHasseSchmidtDerivation_apply (f : A →ₐ[R] B) (a : A) :
    equivAlgHomPowerSeries (f.toHasseSchmidtDerivation ⊤) a = PowerSeries.C (f a) := by
  ext k
  simp [PowerSeries.coeff_C]

/-- `TauCeti.HasseSchmidtDerivation.equivAlgHomPowerSeries` is natural in the source. -/
theorem equivAlgHomPowerSeries_compAlgHom {A' : Type*} [CommSemiring A'] [Algebra R A']
    (D : HasseSchmidtDerivation R A B ⊤) (f : A' →ₐ[R] A) :
    equivAlgHomPowerSeries (D.compAlgHom f) = (equivAlgHomPowerSeries D).comp f := by
  ext a k
  simp

/-- `TauCeti.HasseSchmidtDerivation.equivAlgHomPowerSeries` is natural in the target. -/
theorem equivAlgHomPowerSeries_compHasseSchmidtDerivation {B' : Type*} [CommRing B']
    [Algebra R B'] (g : B →ₐ[R] B') (D : HasseSchmidtDerivation R A B ⊤) :
    equivAlgHomPowerSeries (g.compHasseSchmidtDerivation D) =
      (PowerSeries.mapAlgHom g).comp (equivAlgHomPowerSeries D) := by
  ext a k
  simp [PowerSeries.mapAlgHom_apply]

/-- **A locally finite Hasse–Schmidt derivation of infinite order as an algebra map to
polynomials.** If each `a` is killed by all but finitely many components `D k`, then
`a ↦ ∑ D k a • uᵏ` is an `R`-algebra map `A → B[u]`, the polynomial form of
`TauCeti.HasseSchmidtDerivation.equivAlgHomPowerSeries`. -/
noncomputable def toAlgHomPolynomial (D : HasseSchmidtDerivation R A B ⊤)
    (hD : ∀ a, (Function.support fun k ↦ D k a).Finite) : A →ₐ[R] B[X] :=
  AlgHom.ofLinearMap
    { toFun a := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun k ↦ D k a) (hD a))
      map_add' a b := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
        simp [Finsupp.ofSupportFinite_coe]
      map_smul' r a := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
        simp [Finsupp.ofSupportFinite_coe] }
    (AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
      simp [Finsupp.ofSupportFinite_coe, Polynomial.coeff_one])
    (fun a b ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by
      simp [Finsupp.ofSupportFinite_coe, Polynomial.coeff_mul, D.leibniz le_top])

@[simp]
theorem coeff_toAlgHomPolynomial_apply (D : HasseSchmidtDerivation R A B ⊤)
    (hD : ∀ a, (Function.support fun k ↦ D k a).Finite) (a : A) (k : ℕ) :
    (D.toAlgHomPolynomial hD a).coeff k = D k a := by
  simp [toAlgHomPolynomial, Finsupp.ofSupportFinite_coe]

/-! ### Finite order: jets -/

section Jet

variable {m : ℕ}

/-- The polynomial `∑_{k ≤ m} D k a • uᵏ` of a Hasse–Schmidt derivation of order `m`. -/
private noncomputable def jetPolynomial (D : HasseSchmidtDerivation R A B m) (a : A) : B[X] :=
  ∑ k ∈ Finset.range (m + 1), monomial k (D k a)

private theorem coeff_jetPolynomial (D : HasseSchmidtDerivation R A B m) (a : A) (k : ℕ) :
    (jetPolynomial D a).coeff k = D k a := by
  rw [jetPolynomial, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (D.apply_apply_eq_zero_of_lt (by exact_mod_cast (not_lt.1 hk : m + 1 ≤ k)) a).symm

/-- The `R`-algebra map `A → B[u]/(u^{m+1})`, `a ↦ ∑_{k ≤ m} D k a • uᵏ`, of a Hasse–Schmidt
derivation of order `m`. -/
private noncomputable def toAlgHomAdjoinRoot (D : HasseSchmidtDerivation R A B m) :
    A →ₐ[R] AdjoinRoot (X ^ (m + 1) : B[X]) where
  toFun a := AdjoinRoot.mk _ (jetPolynomial D a)
  map_one' := by
    rw [← map_one (AdjoinRoot.mk (X ^ (m + 1) : B[X]))]
    congr 1
    ext k
    simp [coeff_jetPolynomial, coeff_one]
  map_mul' a b := by
    rw [← map_mul, AdjoinRoot.mk_X_pow_eq_mk_iff]
    intro k hk
    rw [coeff_mul, coeff_jetPolynomial, D.leibniz (by exact_mod_cast (by omega))]
    simp [coeff_jetPolynomial]
  map_zero' := by simp [jetPolynomial]
  map_add' a b := by simp [jetPolynomial, Finset.sum_add_distrib]
  commutes' r := by
    rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, ← AdjoinRoot.mk_C]
    congr 1
    ext k
    simp [coeff_jetPolynomial, coeff_C]

private theorem toAlgHomAdjoinRoot_apply (D : HasseSchmidtDerivation R A B m) (a : A) :
    toAlgHomAdjoinRoot D a = AdjoinRoot.mk _ (jetPolynomial D a) := rfl

/-- The `k`-th coefficient `A → B` of an `R`-algebra map `A → B[u]/(u^{m+1})`, read off the
reduced representative. -/
private noncomputable def coeffAlgHomAdjoinRoot (φ : A →ₐ[R] AdjoinRoot (X ^ (m + 1) : B[X]))
    (k : ℕ) : A →ₗ[R] B :=
  ((lcoeff B k ∘ₗ AdjoinRoot.modByMonicHom (monic_X_pow (m + 1))).restrictScalars R) ∘ₗ
    φ.toLinearMap

private theorem coeffAlgHomAdjoinRoot_apply_of_eq_mk
    {φ : A →ₐ[R] AdjoinRoot (X ^ (m + 1) : B[X])} {a : A} {p : B[X]}
    (h : φ a = AdjoinRoot.mk _ p) (k : ℕ) :
    coeffAlgHomAdjoinRoot φ k a = if k < m + 1 then p.coeff k else 0 := by
  rw [← AdjoinRoot.coeff_modByMonicHom_mk_X_pow, ← h]
  rfl

/-- The Hasse–Schmidt derivation of order `m` given by the coefficients of an `R`-algebra map
`A → B[u]/(u^{m+1})`. -/
private noncomputable def ofAlgHomAdjoinRoot (φ : A →ₐ[R] AdjoinRoot (X ^ (m + 1) : B[X])) :
    HasseSchmidtDerivation R A B m where
  toFun := coeffAlgHomAdjoinRoot φ
  zeroth_map_one' := by
    rw [coeffAlgHomAdjoinRoot_apply_of_eq_mk (p := 1) (by rw [map_one, map_one])]
    simp
  leibniz' k hk a b := by
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (φ a)
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (φ b)
    have hk' : k < m + 1 := Nat.lt_succ_of_le (Nat.cast_le.1 hk)
    rw [coeffAlgHomAdjoinRoot_apply_of_eq_mk (p := p * q) (by rw [map_mul, map_mul, hp, hq]),
      ite_eq_left hk', coeff_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_antidiagonal.1 hi
    rw [coeffAlgHomAdjoinRoot_apply_of_eq_mk hp.symm, coeffAlgHomAdjoinRoot_apply_of_eq_mk hq.symm,
      ite_eq_left (by omega), ite_eq_left (by omega)]
  eq_zero_of_lt' k hk := by
    ext a
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (φ a)
    rw [coeffAlgHomAdjoinRoot_apply_of_eq_mk hp.symm,
      ite_eq_right (not_lt.2 (by exact_mod_cast Order.add_one_le_of_lt hk)), LinearMap.zero_apply]

private theorem ofAlgHomAdjoinRoot_apply (φ : A →ₐ[R] AdjoinRoot (X ^ (m + 1) : B[X])) (k : ℕ)
    (a : A) : ofAlgHomAdjoinRoot φ k a =
      (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1)) (φ a)).coeff k := rfl

/-- **Hasse–Schmidt derivations of order `m` are the `R`-algebra maps `A → B[u]/(u^{m+1})`**, the
derivation `D` giving `a ↦ ∑_{k ≤ m} D k a • uᵏ`. -/
noncomputable def equivAlgHomAdjoinRoot :
    HasseSchmidtDerivation R A B m ≃ (A →ₐ[R] AdjoinRoot (X ^ (m + 1) : B[X])) where
  toFun := toAlgHomAdjoinRoot
  invFun := ofAlgHomAdjoinRoot
  left_inv D := by
    ext k a
    rw [ofAlgHomAdjoinRoot_apply, toAlgHomAdjoinRoot_apply,
      AdjoinRoot.coeff_modByMonicHom_mk_X_pow, coeff_jetPolynomial, ite_eq_left_iff]
    exact fun hk ↦ (D.apply_apply_eq_zero_of_lt (by exact_mod_cast not_lt.1 hk) a).symm
  right_inv φ := by
    ext a
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (φ a)
    rw [toAlgHomAdjoinRoot_apply, ← hp, AdjoinRoot.mk_X_pow_eq_mk_iff]
    intro k hk
    rw [coeff_jetPolynomial, ofAlgHomAdjoinRoot_apply, ← hp,
      AdjoinRoot.coeff_modByMonicHom_mk_X_pow, ite_eq_left hk]

private theorem equivAlgHomAdjoinRoot_apply_eq_mk (D : HasseSchmidtDerivation R A B m) (a : A) :
    equivAlgHomAdjoinRoot D a = AdjoinRoot.mk _ (jetPolynomial D a) := rfl

@[simp]
theorem equivAlgHomAdjoinRoot_apply (D : HasseSchmidtDerivation R A B m) (a : A) :
    equivAlgHomAdjoinRoot D a = ∑ k ∈ Finset.range (m + 1),
      algebraMap B (AdjoinRoot (X ^ (m + 1) : B[X])) (D k a) * AdjoinRoot.root _ ^ k := by
  simp [equivAlgHomAdjoinRoot_apply_eq_mk, jetPolynomial, ← C_mul_X_pow_eq_monomial,
    AdjoinRoot.algebraMap_eq]

@[simp]
theorem equivAlgHomAdjoinRoot_symm_apply (φ : A →ₐ[R] AdjoinRoot (X ^ (m + 1) : B[X])) (k : ℕ)
    (a : A) : equivAlgHomAdjoinRoot.symm φ k a =
      (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1)) (φ a)).coeff k := (rfl)

/-- The constant coefficient of the jet of a Hasse–Schmidt derivation is its component of index
zero. -/
@[simp↓]
theorem jetConstantCoeff_equivAlgHomAdjoinRoot_apply (D : HasseSchmidtDerivation R A B m) (a : A) :
    PowerSeries.jetConstantCoeff B m (equivAlgHomAdjoinRoot D a) = D 0 a := by
  rw [equivAlgHomAdjoinRoot_apply, map_sum,
    Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [AdjoinRoot.algebraMap_eq]

/-- **Restriction of the order is truncation of jets**: under
`TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot`, restricting a Hasse–Schmidt derivation
from order `m'` to order `m ≤ m'` corresponds to composing with the reduction
`B[u]/(u^{m'+1}) → B[u]/(u^{m+1})`. -/
theorem equivAlgHomAdjoinRoot_restrict_apply {m' : ℕ} (D : HasseSchmidtDerivation R A B m')
    (h : m ≤ m') (a : A) :
    equivAlgHomAdjoinRoot (D.restrict (Nat.cast_le.2 h)) a =
      AdjoinRoot.algHomOfDvd B (X ^ (m' + 1) : B[X]) (X ^ (m + 1)) (pow_dvd_pow X (by omega))
        (equivAlgHomAdjoinRoot D a) := by
  rw [equivAlgHomAdjoinRoot_apply_eq_mk, equivAlgHomAdjoinRoot_apply_eq_mk,
    AdjoinRoot.algHomOfDvd_mk, AdjoinRoot.mk_X_pow_eq_mk_iff]
  intro k hk
  rw [coeff_jetPolynomial, coeff_jetPolynomial,
    restrict_apply_of_le _ _ (by exact_mod_cast (by omega : k ≤ m))]

/-- **Restriction from infinite order is truncation of arcs**: restricting a Hasse–Schmidt
derivation of infinite order to order `m` corresponds, under
`TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot` and
`TauCeti.HasseSchmidtDerivation.equivAlgHomPowerSeries`, to taking the `(m + 1)`-jet
`PowerSeries.jet` of power series, that is, truncating them modulo `u^{m+1}`. -/
theorem equivAlgHomAdjoinRoot_restrict_top_apply (D : HasseSchmidtDerivation R A B ⊤) (a : A) :
    equivAlgHomAdjoinRoot (D.restrict (le_top : (m : ℕ∞) ≤ ⊤)) a =
      PowerSeries.jet B (m + 1) (equivAlgHomPowerSeries D a) := by
  rw [equivAlgHomAdjoinRoot_apply_eq_mk, PowerSeries.jet_apply]
  congr 1
  ext k
  simp [coeff_jetPolynomial, PowerSeries.coeff_trunc]

/-- The constant Hasse–Schmidt derivation of order `m` of `f` is the constant jet at `f`. -/
@[simp↓]
theorem equivAlgHomAdjoinRoot_toHasseSchmidtDerivation_apply (f : A →ₐ[R] B) (a : A) :
    equivAlgHomAdjoinRoot (f.toHasseSchmidtDerivation m) a =
      algebraMap B (AdjoinRoot (X ^ (m + 1) : B[X])) (f a) := by
  rw [equivAlgHomAdjoinRoot_apply, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp

/-- `TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot` is natural in the source. -/
theorem equivAlgHomAdjoinRoot_compAlgHom {A' : Type*} [CommSemiring A'] [Algebra R A']
    (D : HasseSchmidtDerivation R A B m) (f : A' →ₐ[R] A) :
    equivAlgHomAdjoinRoot (D.compAlgHom f) = (equivAlgHomAdjoinRoot D).comp f := by
  ext a
  simp

/-- `TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot` is natural in the target, as an
equality of ring maps `A → B'[u]/(u^{m+1})`. -/
theorem equivAlgHomAdjoinRoot_compHasseSchmidtDerivation {B' : Type*} [CommRing B'] [Algebra R B']
    (g : B →ₐ[R] B') (D : HasseSchmidtDerivation R A B m) :
    (equivAlgHomAdjoinRoot (g.compHasseSchmidtDerivation D) :
        A →+* AdjoinRoot (X ^ (m + 1) : B'[X])) =
      (AdjoinRoot.map (g : B →+* B') (X ^ (m + 1)) (X ^ (m + 1)) (by simp)).comp
        (equivAlgHomAdjoinRoot D : A →+* AdjoinRoot (X ^ (m + 1) : B[X])) := by
  ext a
  simp [AdjoinRoot.algebraMap_eq]

/-- `TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot` is natural in the target. -/
theorem equivAlgHomAdjoinRoot_compHasseSchmidtDerivation_apply {B' : Type*} [CommRing B']
    [Algebra R B'] (g : B →ₐ[R] B') (D : HasseSchmidtDerivation R A B m) (a : A) :
    equivAlgHomAdjoinRoot (g.compHasseSchmidtDerivation D) a =
      AdjoinRoot.map (g : B →+* B') (X ^ (m + 1)) (X ^ (m + 1)) (by simp)
        (equivAlgHomAdjoinRoot D a) :=
  DFunLike.congr_fun (equivAlgHomAdjoinRoot_compHasseSchmidtDerivation g D) a

end Jet

/-! ### Hasse derivatives -/

section HasseDeriv

variable (R : Type*) [CommRing R]

/-- The **Hasse derivatives** `Polynomial.hasseDeriv k` of `R[X]`, as a Hasse–Schmidt derivation of
infinite order from `R[X]` to itself. Its point `R[X] → R[X]⟦u⟧` sends `f` to
`∑ₖ hasseDeriv k f • uᵏ`, the Taylor expansion of `f (X + u)`. -/
noncomputable def hasseDeriv : HasseSchmidtDerivation R R[X] R[X] ⊤ where
  toFun k := Polynomial.hasseDeriv k
  zeroth_map_one' := by simp
  leibniz' k _ f g := Polynomial.hasseDeriv_mul k f g
  eq_zero_of_lt' _ hk := absurd hk not_top_lt

@[simp]
theorem coe_hasseDeriv : ⇑(hasseDeriv R) = Polynomial.hasseDeriv := (rfl)

variable {R}

theorem hasseDeriv_apply (k : ℕ) (f : R[X]) : hasseDeriv R k f = Polynomial.hasseDeriv k f := (rfl)

end HasseDeriv

/-! ### Order one: derivations -/

section Derivation

variable [Algebra A B]

/-- The component `D 1` of a Hasse–Schmidt derivation `D` with `D 0 = algebraMap A B` is an
`R`-derivation `A → B`. -/
def toDerivation (D : HasseSchmidtDerivation R A B n) (h₀ : ∀ a, D 0 a = algebraMap A B a) :
    Derivation R A B where
  toLinearMap := D 1
  map_one_eq_zero' := D.map_one_eq_zero_of_pos one_pos
  leibniz' a b := by
    rcases lt_or_ge n 1 with hn | hn
    · simp [D.apply_apply_eq_zero_of_lt (k := 1) (by exact_mod_cast hn)]
    · rw [D.leibniz (by exact_mod_cast hn), Finset.Nat.antidiagonal_succ]
      simp [h₀, Algebra.smul_def, mul_comm]

@[simp]
theorem toDerivation_apply (D : HasseSchmidtDerivation R A B n)
    (h₀ : ∀ a, D 0 a = algebraMap A B a) (a : A) : D.toDerivation h₀ a = D 1 a := (rfl)

variable [IsScalarTower R A B]

/-- The Hasse–Schmidt derivation `(algebraMap A B, d)` of order one of an `R`-derivation
`d : A → B`. -/
def _root_.Derivation.toHasseSchmidtDerivation (d : Derivation R A B) :
    HasseSchmidtDerivation R A B 1 where
  toFun
    | 0 => (IsScalarTower.toAlgHom R A B).toLinearMap
    | 1 => d.toLinearMap
    | _ + 2 => 0
  zeroth_map_one' := by simp
  leibniz' k hk a b := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by
      have : k ≤ 1 := by exact_mod_cast hk
      omega
    · simp
    · simp [Finset.Nat.antidiagonal_succ, Algebra.smul_def, mul_comm]
  eq_zero_of_lt' k hk := by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by
      have : 1 < k := by exact_mod_cast hk
      omega⟩
    rfl

@[simp]
theorem _root_.Derivation.toHasseSchmidtDerivation_apply_zero (d : Derivation R A B) (a : A) :
    d.toHasseSchmidtDerivation 0 a = algebraMap A B a := (rfl)

@[simp]
theorem _root_.Derivation.toHasseSchmidtDerivation_apply_one (d : Derivation R A B) (a : A) :
    d.toHasseSchmidtDerivation 1 a = d a := (rfl)

/-- **Hasse–Schmidt derivations of order one with `D 0 = algebraMap A B` are the `R`-derivations
`A → B`**, through `D ↦ D 1`. -/
def equivDerivation :
    {D : HasseSchmidtDerivation R A B 1 // ∀ a, D 0 a = algebraMap A B a} ≃ Derivation R A B where
  toFun D := D.val.toDerivation D.property
  invFun d := ⟨d.toHasseSchmidtDerivation, d.toHasseSchmidtDerivation_apply_zero⟩
  left_inv D := by
    obtain ⟨D, h₀⟩ := D
    ext (_ | _ | k) a
    · simp [h₀]
    · simp
    · have hk : ((1 : ℕ) : ℕ∞) < (k + 2 : ℕ) := by exact_mod_cast (by omega : 1 < k + 2)
      rw [D.apply_apply_eq_zero_of_lt hk]
      exact (D.toDerivation h₀).toHasseSchmidtDerivation.apply_apply_eq_zero_of_lt hk a
  right_inv d := by ext; simp

@[simp]
theorem equivDerivation_apply
    (D : {D : HasseSchmidtDerivation R A B 1 // ∀ a, D 0 a = algebraMap A B a}) (a : A) :
    equivDerivation D a = D.val 1 a := (rfl)

@[simp]
theorem equivDerivation_symm_apply (d : Derivation R A B) :
    (equivDerivation.symm d).val = d.toHasseSchmidtDerivation := (rfl)

end Derivation

/-! ### Change of base ring -/

section Scalars

variable {S : Type*} [CommSemiring S]

section RestrictScalars

variable [Algebra S A] [Algebra S B] [LinearMap.CompatibleSMul A B R S]

variable (R) in
/-- A Hasse–Schmidt derivation over `S` is a Hasse–Schmidt derivation over `R` with the same
components, when its components are also `R`-linear, for instance when `R` is a ring below
`S`. -/
def restrictScalars (D : HasseSchmidtDerivation S A B n) : HasseSchmidtDerivation R A B n where
  toFun k := (D k).restrictScalars R
  zeroth_map_one' := D.zeroth_map_one
  leibniz' _ hk := D.leibniz hk
  eq_zero_of_lt' k hk := by rw [D.apply_eq_zero_of_lt hk, LinearMap.restrictScalars_zero]

@[simp]
theorem restrictScalars_apply (D : HasseSchmidtDerivation S A B n) (k : ℕ) (a : A) :
    D.restrictScalars R k a = D k a := (rfl)

end RestrictScalars

section LiftBaseChange

open scoped TensorProduct

variable [Algebra R S] [Algebra S B] [IsScalarTower R S B]

variable (S) in
/-- The Hasse–Schmidt derivation over `S` of the base change `S ⊗[R] A` extending a Hasse–Schmidt
derivation `D` of `A` over `R` with values in an `S`-algebra: its components are
`s ⊗ a ↦ s • D k a`. On points, a jet or arc of `Spec A` with coordinates in an `S`-algebra is a
jet or arc of the base change `Spec (S ⊗[R] A)` over `Spec S`. -/
def liftBaseChange (D : HasseSchmidtDerivation R A B n) :
    HasseSchmidtDerivation S (S ⊗[R] A) B n where
  toFun k := (D k).liftBaseChange S
  zeroth_map_one' := by simp [Algebra.TensorProduct.one_def, D.zeroth_map_one]
  leibniz' k hk x y := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', ← Finset.sum_add_distrib]
    | tmul s a =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', ← Finset.sum_add_distrib]
      | tmul t b =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, D.leibniz hk, Finset.smul_sum, smul_smul,
          mul_comm t s]
  eq_zero_of_lt' k hk := by rw [D.apply_eq_zero_of_lt hk]; exact map_zero _

@[simp]
theorem liftBaseChange_tmul (D : HasseSchmidtDerivation R A B n) (k : ℕ) (s : S) (a : A) :
    D.liftBaseChange S k (s ⊗ₜ[R] a) = s • D k a := (rfl)

variable (S) in
/-- **Hasse–Schmidt derivations of a base change** (Vojta, Lemma 5.5): Hasse–Schmidt derivations
over `S` of `S ⊗[R] A` with values in an `S`-algebra `B` are the Hasse–Schmidt derivations over
`R` of `A` with values in `B`, through `TauCeti.HasseSchmidtDerivation.liftBaseChange` and
restriction along `a ↦ 1 ⊗ a`. This is the analogue of `AlgHom.liftEquiv` for jets and arcs. -/
def liftBaseChangeEquiv :
    HasseSchmidtDerivation R A B n ≃ HasseSchmidtDerivation S (S ⊗[R] A) B n where
  toFun D := D.liftBaseChange S
  invFun E := (E.restrictScalars R).compAlgHom Algebra.TensorProduct.includeRight
  left_inv D := by ext; simp
  right_inv E := by
    ext k x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s a =>
      rw [liftBaseChange_tmul, compAlgHom_apply, restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, ← map_smul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]

@[simp]
theorem liftBaseChangeEquiv_apply (D : HasseSchmidtDerivation R A B n) :
    liftBaseChangeEquiv S D = D.liftBaseChange S := (rfl)

@[simp]
theorem liftBaseChangeEquiv_symm_apply_apply (E : HasseSchmidtDerivation S (S ⊗[R] A) B n)
    (k : ℕ) (a : A) : (liftBaseChangeEquiv S).symm E k a = E k (1 ⊗ₜ a) := (rfl)

end LiftBaseChange

end Scalars

/-! ### Tensor products -/

section TensorProduct

open Finset
open scoped TensorProduct

variable {A' : Type*} [CommSemiring A'] [Algebra R A']

/-- The linear maps `a ⊗ a' ↦ ∑_{i + j = k} D i a * D' j a'`. -/
private def productMapAux (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) (k : ℕ) : A ⊗[R] A' →ₗ[R] B :=
  ∑ p ∈ antidiagonal k, LinearMap.mul' R B ∘ₗ TensorProduct.map (D p.1) (D' p.2)

private theorem productMapAux_tmul (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) (k : ℕ) (a : A) (a' : A') :
    productMapAux D D' k (a ⊗ₜ a') = ∑ p ∈ antidiagonal k, D p.1 a * D' p.2 a' := by
  simp [productMapAux]

/-- The Leibniz rule for `productMapAux` in degrees `k ≤ n`. -/
private theorem productMapAux_mul (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) {k : ℕ} (hk : (k : ℕ∞) ≤ n) (x y : A ⊗[R] A') :
    productMapAux D D' k (x * y) =
      ∑ p ∈ antidiagonal k, productMapAux D D' p.1 x * productMapAux D D' p.2 y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', ← Finset.sum_add_distrib]
  | tmul a a' =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', ← Finset.sum_add_distrib]
    | tmul b b' =>
      -- Both sides are the coefficient of `uᵏ` in a product of four power series, grouped
      -- as `(D a * D b) * (D' a' * D' b')` on the left and `(D a * D' a') * (D b * D' b')` on the
      -- right.
      have key := congrArg (PowerSeries.coeff k) (mul_mul_mul_comm
        (PowerSeries.mk fun i ↦ D i a) (PowerSeries.mk fun i ↦ D i b)
        (PowerSeries.mk fun i ↦ D' i a') (PowerSeries.mk fun i ↦ D' i b'))
      simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at key
      rw [Algebra.TensorProduct.tmul_mul_tmul, productMapAux_tmul]
      simp only [productMapAux_tmul]
      rw [← key]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp := Finset.mem_antidiagonal.1 hp
      rw [D.leibniz ((Nat.cast_le.2 (by omega)).trans hk),
        D'.leibniz ((Nat.cast_le.2 (by omega)).trans hk)]

/-- The **product** of Hasse–Schmidt derivations `D` of `A` and `D'` of `A'` with values in the
same ring: the Hasse–Schmidt derivation of `A ⊗[R] A'` with components
`a ⊗ a' ↦ ∑_{i + j = k} D i a * D' j a'` for `k ≤ n`. On points, it is the jet or arc of
`Spec A ×_{Spec R} Spec A'` with components the two given jets or arcs; it is the analogue of
`Algebra.TensorProduct.productMap` for jets and arcs. -/
def productMap (D : HasseSchmidtDerivation R A B n) (D' : HasseSchmidtDerivation R A' B n) :
    HasseSchmidtDerivation R (A ⊗[R] A') B n where
  toFun k := if (k : ℕ∞) ≤ n then productMapAux D D' k else 0
  zeroth_map_one' := by
    simp [Algebra.TensorProduct.one_def, productMapAux_tmul]
  leibniz' k hk x y := by
    simp only [hk, ite_true, productMapAux_mul D D' hk]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp := Finset.mem_antidiagonal.1 hp
    have h₁ : (p.1 : ℕ∞) ≤ n := (Nat.cast_le.2 (by omega)).trans hk
    have h₂ : (p.2 : ℕ∞) ≤ n := (Nat.cast_le.2 (by omega)).trans hk
    simp only [h₁, h₂, ite_true]
  eq_zero_of_lt' k hk := by simp [not_le.2 hk]

@[simp]
theorem productMap_apply_tmul (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) {k : ℕ} (hk : (k : ℕ∞) ≤ n) (a : A) (a' : A') :
    productMap D D' k (a ⊗ₜ a') = ∑ p ∈ antidiagonal k, D p.1 a * D' p.2 a' := by
  simp [productMap, hk, productMapAux_tmul]

@[simp high]
theorem productMap_apply_tmul_one (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) (k : ℕ) (a : A) :
    productMap D D' k (a ⊗ₜ 1) = D k a := by
  rcases le_or_gt (k : ℕ∞) n with hk | hk
  · rw [productMap_apply_tmul _ _ hk, Finset.sum_eq_single_of_mem (k, 0) (by simp)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      have hj : j ≠ 0 := by rintro rfl; simp_all
      simp [hj]
  · rw [apply_apply_eq_zero_of_lt _ hk, D.apply_apply_eq_zero_of_lt hk]

@[simp high]
theorem productMap_apply_one_tmul (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) (k : ℕ) (a' : A') :
    productMap D D' k (1 ⊗ₜ a') = D' k a' := by
  rcases le_or_gt (k : ℕ∞) n with hk | hk
  · rw [productMap_apply_tmul _ _ hk, Finset.sum_eq_single_of_mem (0, k) (by simp)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 0 := by rintro rfl; simp_all
      simp [hi]
  · rw [apply_apply_eq_zero_of_lt _ hk, D'.apply_apply_eq_zero_of_lt hk]

@[simp]
theorem productMap_compAlgHom_includeLeft (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) :
    (productMap D D').compAlgHom Algebra.TensorProduct.includeLeft = D := by
  ext; simp

@[simp]
theorem productMap_compAlgHom_includeRight (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) :
    (productMap D D').compAlgHom Algebra.TensorProduct.includeRight = D' := by
  ext; simp

/-- Two Hasse–Schmidt derivations of `A ⊗[R] A'` agree if they agree on `A` and on `A'`. -/
@[ext high]
theorem tensorProduct_ext ⦃E E' : HasseSchmidtDerivation R (A ⊗[R] A') B n⦄
    (h : E.compAlgHom Algebra.TensorProduct.includeLeft =
      E'.compAlgHom Algebra.TensorProduct.includeLeft)
    (h' : E.compAlgHom Algebra.TensorProduct.includeRight =
      E'.compAlgHom Algebra.TensorProduct.includeRight) : E = E' := by
  ext k x
  rcases lt_or_ge n k with hk | hk
  · rw [E.apply_apply_eq_zero_of_lt hk, E'.apply_apply_eq_zero_of_lt hk]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a a' =>
    -- `a ⊗ a' = (a ⊗ 1) * (1 ⊗ a')`, and the Leibniz rule reduces to the two factors.
    have ha (i : ℕ) : E i (a ⊗ₜ 1) = E' i (a ⊗ₜ 1) := by
      simpa using congrArg (fun D : HasseSchmidtDerivation R A B n ↦ D i a) h
    have ha' (i : ℕ) : E i (1 ⊗ₜ a') = E' i (1 ⊗ₜ a') := by
      simpa using congrArg (fun D : HasseSchmidtDerivation R A' B n ↦ D i a') h'
    rw [← mul_one a, ← one_mul a', ← Algebra.TensorProduct.tmul_mul_tmul, E.leibniz hk,
      E'.leibniz hk]
    simp only [ha, ha']

/-- **Hasse–Schmidt derivations of a tensor product** (Vojta, Lemma 5.7): Hasse–Schmidt derivations
of `A ⊗[R] A'` are pairs of Hasse–Schmidt derivations of `A` and of `A'`, through restriction along
`a ↦ a ⊗ 1` and `a' ↦ 1 ⊗ a'` and `TauCeti.HasseSchmidtDerivation.productMap`. On points, a jet or
arc of `Spec A ×_{Spec R} Spec A'` is a pair of jets or arcs. -/
def tensorProductEquiv :
    HasseSchmidtDerivation R (A ⊗[R] A') B n ≃
      HasseSchmidtDerivation R A B n × HasseSchmidtDerivation R A' B n where
  toFun E := (E.compAlgHom Algebra.TensorProduct.includeLeft,
    E.compAlgHom Algebra.TensorProduct.includeRight)
  invFun D := productMap D.1 D.2
  left_inv E := by ext : 1 <;> simp
  right_inv D := by simp

@[simp]
theorem tensorProductEquiv_apply (E : HasseSchmidtDerivation R (A ⊗[R] A') B n) :
    tensorProductEquiv E = (E.compAlgHom Algebra.TensorProduct.includeLeft,
      E.compAlgHom Algebra.TensorProduct.includeRight) := (rfl)

@[simp]
theorem tensorProductEquiv_symm_apply
    (D : HasseSchmidtDerivation R A B n × HasseSchmidtDerivation R A' B n) :
    (tensorProductEquiv).symm D = productMap D.1 D.2 := (rfl)

/-- Restricting the order of a product Hasse–Schmidt derivation restricts both factors. -/
@[simp]
theorem restrict_productMap (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) {n' : ℕ∞} (h : n' ≤ n) :
    (productMap D D').restrict h = productMap (D.restrict h) (D'.restrict h) := by
  ext : 1
  · ext k a
    simp
  · ext k a'
    simp

/-- The zeroth algebra homomorphism of a product Hasse–Schmidt derivation is the tensor product
lift of the zeroth algebra homomorphisms of the two factors. -/
@[simp]
theorem zerothAlgHom_productMap (D : HasseSchmidtDerivation R A B n)
    (D' : HasseSchmidtDerivation R A' B n) :
    (productMap D D').zerothAlgHom =
      Algebra.TensorProduct.lift D.zerothAlgHom D'.zerothAlgHom (fun _ _ ↦ Commute.all _ _) := by
  ext : 2 <;> simp

/-- The product of two constant Hasse–Schmidt derivations is the constant Hasse–Schmidt derivation
of their tensor product lift. -/
@[simp]
theorem _root_.AlgHom.productMap_toHasseSchmidtDerivation (f : A →ₐ[R] B) (g : A' →ₐ[R] B) :
    productMap (f.toHasseSchmidtDerivation n) (g.toHasseSchmidtDerivation n) =
      (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)).toHasseSchmidtDerivation n := by
  ext : 1
  · ext k a
    simp
  · ext k a'
    simp

end TensorProduct

/-! ### Quotients -/

section Quotient

/-- A Hasse–Schmidt derivation all of whose components vanish on a set vanishes on the ideal
generated by it. -/
theorem apply_eq_zero_of_mem_span (D : HasseSchmidtDerivation R A B n) {s : Set A}
    (h : ∀ a ∈ s, ∀ k, D k a = 0) {a : A} (ha : a ∈ Ideal.span s) (k : ℕ) : D k a = 0 := by
  induction ha using Submodule.span_induction generalizing k with
  | mem a ha => exact h a ha k
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha =>
    rcases le_or_gt (k : ℕ∞) n with hk | hk
    · rw [smul_eq_mul, D.leibniz hk]
      exact Finset.sum_eq_zero fun p _ ↦ by rw [ha, mul_zero]
    · exact D.apply_apply_eq_zero_of_lt hk _

variable {R A A' B : Type*} [CommSemiring R] [CommRing A] [CommSemiring A'] [CommRing B]
  [Algebra R A] [Algebra R A'] [Algebra R B]

/-- The components of `TauCeti.HasseSchmidtDerivation.liftOfSurjective`. -/
private noncomputable def liftOfSurjectiveAux (D : HasseSchmidtDerivation R A B n) {φ : A →ₐ[R] A'}
    (hφ : Function.Surjective φ) (h : ∀ a, φ a = 0 → ∀ k, D k a = 0) (k : ℕ) : A' →ₗ[R] B :=
  φ.toLinearMap.descend hφ (D k) fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub]
    exact h (a - b) (φ.toLinearMap.toAddMonoidHom.sub_mem_ker_iff.mpr hab) k

private theorem liftOfSurjectiveAux_apply (D : HasseSchmidtDerivation R A B n) {φ : A →ₐ[R] A'}
    (hφ : Function.Surjective φ) (h : ∀ a, φ a = 0 → ∀ k, D k a = 0) (k : ℕ) (a : A) :
    D.liftOfSurjectiveAux hφ h k (φ a) = D k a :=
  φ.toLinearMap.descend_apply hφ (D k) _ a

/-- **Descent along a surjection**: a Hasse–Schmidt derivation from `A` whose components vanish on
the kernel of a surjective algebra map `φ : A → A'` induces a Hasse–Schmidt derivation from `A'`. On
points, a jet or arc of `Spec A` at which the equations of the closed subscheme `Spec A'` vanish is
a jet or arc of `Spec A'`. -/
noncomputable def liftOfSurjective (D : HasseSchmidtDerivation R A B n) {φ : A →ₐ[R] A'}
    (hφ : Function.Surjective φ) (h : ∀ a, φ a = 0 → ∀ k, D k a = 0) :
    HasseSchmidtDerivation R A' B n where
  toFun := D.liftOfSurjectiveAux hφ h
  zeroth_map_one' := by rw [← map_one φ, liftOfSurjectiveAux_apply, D.zeroth_map_one]
  leibniz' k hk := hφ.forall₂.2 fun a b ↦ by
    simp only [← map_mul φ, liftOfSurjectiveAux_apply, D.leibniz hk]
  eq_zero_of_lt' k hk := LinearMap.ext <| hφ.forall.2 fun a ↦ by
    rw [liftOfSurjectiveAux_apply, D.apply_apply_eq_zero_of_lt hk, LinearMap.zero_apply]

@[simp]
theorem liftOfSurjective_apply (D : HasseSchmidtDerivation R A B n) {φ : A →ₐ[R] A'}
    (hφ : Function.Surjective φ) (h : ∀ a, φ a = 0 → ∀ k, D k a = 0) (k : ℕ) (a : A) :
    D.liftOfSurjective hφ h k (φ a) = D k a :=
  D.liftOfSurjectiveAux_apply hφ h k a

@[simp]
theorem liftOfSurjective_compAlgHom (D : HasseSchmidtDerivation R A B n) {φ : A →ₐ[R] A'}
    (hφ : Function.Surjective φ) (h : ∀ a, φ a = 0 → ∀ k, D k a = 0) :
    (D.liftOfSurjective hφ h).compAlgHom φ = D := by
  ext; simp

end Quotient

end HasseSchmidtDerivation

end TauCeti
