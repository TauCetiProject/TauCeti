/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis

import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.RingTheory.Norm.Basic
import TauCeti.RingTheory.NormTrace.Evaluation
import TauCeti.RingTheory.PowerBasis
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Coleman's norm on power series

Write `Y = 1 + X` and let `φ` substitute `Y ^ p - 1` for `X`. Through `φ` the power series ring
`R⟦X⟧` is an algebra over itself, `PowerSeries.frobeniusAlgebra`. Coleman's norm `N` is the
native determinant norm `Algebra.norm` of this algebra; its values lie in the base copy of
`R⟦X⟧`. For prime `p` over a `p`-adically complete ring with regular `p`, for instance over
`ℤ_[p]` or the integers of a finite unramified extension of `ℚ_[p]`, the algebra is free
with basis `1, Y, …, Y ^ (p - 1)`, and `N f` is the determinant of multiplication by `f` in
this basis (`Algebra.norm_eq_matrix_det` applied to `PowerSeries.frobeniusBasis`).

Since `N` is a monoid homomorphism, `N 1 = 1` and `N (f * g) = N f * N g`. Under the basis
hypotheses, `N (φ a) = a ^ p`, so `N (C c) = C (c ^ p)`. The generator `Y` has minimal
polynomial `Z ^ p - Y` over the Frobenius scalars, so the characteristic polynomial of
multiplication by `Y` gives `N (φ a - Y) = a ^ p - Y`. This yields `N Y = s * Y` and `N X = s * X`
with `s = (-1) ^ (p - 1)`: the sign is trivial for odd `p` and is `-1` at `p = 2`.

The units of `R⟦X⟧` fixed by `N` form the subgroup `PowerSeries.frobeniusNormFixedUnits`.
Over `ℤ_[p]` this is the codomain of Coleman's interpolation of norm-compatible systems of
local units. Under the basis hypotheses a constant unit `C c` is norm-fixed exactly when
`c ^ (p - 1) = 1`.

Under the same hypotheses, if the scalar maps agree and the first `p` powers of the image
of `Y` form a basis starting at exponent zero, the determinant
specializes to the arithmetic norm (Coleman, *Division Values in Local Fields*,
Corollary 12(ii), and Rodrigues Jacinto and Williams, *An introduction to p-adic
L-functions*, Lemma 10.9).

For any coefficient automorphism `σ`, `correctedNorm` applies the inverse coefficient
action after the norm on units. For arithmetic Frobenius its fixed subgroup
`correctedNormFixedUnits` gives the equation in Coleman, *Division Values in Local Fields*, §IV, and
Sharifi, *Iwasawa Theory*, §5.4. The norm commutes with every coefficient isomorphism, so these
operations can be iterated separately over any commutative ring. For a general coefficient
homomorphism the norm is compatible for prime `p` when both rings are `p`-adically complete with
regular `p`.

## Main definitions

* `PowerSeries.frobeniusNormFixedUnits R p`: the subgroup of units `u` of `R⟦X⟧` with `N u = u`.
* `PowerSeries.correctedNorm p σ` applies the inverse coefficient action of `σ` after `N` on units.
* `PowerSeries.correctedNormFixedUnits p σ` is the subgroup of units with `N u = map σ u`.

## Main results

* `PowerSeries.norm_frobeniusAlgebra_frobeniusSubst`: `N (φ a) = a ^ p`.
* `PowerSeries.norm_frobeniusAlgebra_C`: `N (C c) = C (c ^ p)`.
* `PowerSeries.norm_frobeniusAlgebra_frobeniusSubst_sub_one_add_X`: `N (φ a - Y) = a ^ p - Y`.
* `PowerSeries.norm_frobeniusAlgebra_one_add_X`: `N Y = (-1) ^ (p - 1) * Y`.
* `PowerSeries.norm_frobeniusAlgebra_X`: `N X = (-1) ^ (p - 1) * X`.
* `PowerSeries.units_map_C_mem_frobeniusNormFixedUnits_iff`: the constant unit `C c` is
  norm-fixed if and only if `c ^ (p - 1) = 1`.
* `PowerSeries.map_norm_frobeniusAlgebra_eq_norm` identifies the specialized norm when the
  scalar maps agree and the powers of the image of `Y` form a basis.
* `PowerSeries.map_norm_frobeniusAlgebra_eq_norm_of_powerBasis` uses a power basis of degree `p`.
* `PowerSeries.map_norm_frobeniusAlgebra` gives compatibility with change of coefficients.
* `PowerSeries.map_norm_frobeniusAlgebra_ringEquiv` gives it for a coefficient isomorphism, with
  no condition on `p` or the rings.
* `PowerSeries.correctedNorm_eq_iff` characterizes `correctedNorm p σ u = v` by `N u = map σ v`.
* `PowerSeries.mem_correctedNormFixedUnits` tests membership by the series equation `N u = map σ u`.
* `PowerSeries.correctedNormFixedUnits_refl` recovers the ordinary norm-fixed subgroup.
* `PowerSeries.coe_iterate_correctedNorm` separates the iterates of the norm and the inverse
  coefficient action.
* `PowerSeries.units_map_C_mem_correctedNormFixedUnits_iff` says that the corrected norm
  fixes a constant unit exactly when `c ^ p = σ c`.

## References

* R. F. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116, §2,
  Corollary 12(ii) and §IV.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Lemmas 10.8 and 10.9 and Proposition 10.10.
* J. Coates and R. Sujatha, *Cyclotomic Fields and Zeta Values*, Lemma 2.2.5.
* R. Sharifi, *Iwasawa theory* (lecture notes), §5.4.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ)

-- Keep the Frobenius algebra explicit throughout, since the ordinary self-algebra has rank one.
local notation "N" => @Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)

/-! ### Norm-fixed units -/

variable (R) in
/-- The units of `R⟦X⟧` fixed by Coleman's norm, the determinant norm of `R⟦X⟧` as an algebra
over itself through the Frobenius substitution `f ↦ f ((1 + X) ^ p - 1)`. -/
noncomputable def frobeniusNormFixedUnits : Subgroup R⟦X⟧ˣ :=
  (Units.map N).eqLocus (MonoidHom.id _)

/-- A unit is norm-fixed exactly when its underlying series is fixed by Coleman's norm. -/
@[simp]
theorem mem_frobeniusNormFixedUnits {u : R⟦X⟧ˣ} :
    u ∈ frobeniusNormFixedUnits R p ↔ N u = u :=
  Units.ext_iff

/-! ### Values of the norm -/

section Basis

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R))

include hp

/-- **Norm of a Frobenius scalar.** Coleman's norm sends `φ a` to `a ^ p`. -/
@[simp]
theorem norm_frobeniusAlgebra_frobeniusSubst (a : R⟦X⟧) :
    N (frobeniusSubst R p a) = a ^ p := by
  rw [← algebraMap_frobeniusAlgebra_apply]
  exact (letI := frobeniusAlgebra R p
    Algebra.norm_algebraMap_of_basis (frobeniusBasis R p hp) a).trans (by rw [Fintype.card_fin])

/-- **Norm of a constant.** Coleman's norm sends the constant `C c` to `C (c ^ p)`. -/
@[simp]
theorem norm_frobeniusAlgebra_C (c : R) : N (C c) = C (c ^ p) := by
  rw [← frobeniusSubst_C p c, norm_frobeniusAlgebra_frobeniusSubst p hp, map_pow]

/-- **The characteristic polynomial of `1 + X`.** For every scalar `a`, Coleman's norm of
`φ a - (1 + X)` is `a ^ p - (1 + X)`. Equivalently, multiplication by `1 + X` has characteristic
polynomial `Z ^ p - (1 + X)` over the Frobenius scalars. -/
theorem norm_frobeniusAlgebra_frobeniusSubst_sub_one_add_X (a : R⟦X⟧) :
    N (frobeniusSubst R p a - (1 + X)) = a ^ p - (1 + X) := by
  have h := (letI := frobeniusAlgebra R p
    (frobeniusPowerBasis R p hp).norm_algebraMap_sub_gen a)
  rw [frobeniusPowerBasis_gen, minpoly_frobeniusAlgebra_one_add_X p hp,
    algebraMap_frobeniusAlgebra_apply] at h
  simpa using h

/-- Coleman's norm of `(1 + X) - φ a` is `(-1) ^ (p - 1) * ((1 + X) - a ^ p)`. -/
theorem norm_frobeniusAlgebra_one_add_X_sub_frobeniusSubst (a : R⟦X⟧) :
    N (1 + X - frobeniusSubst R p a) = (-1) ^ (p - 1) * (1 + X - a ^ p) := by
  have h := (letI := frobeniusAlgebra R p
    (frobeniusPowerBasis R p hp).norm_gen_sub_algebraMap a)
  rw [frobeniusPowerBasis_gen, frobeniusPowerBasis_dim, minpoly_frobeniusAlgebra_one_add_X p hp,
    algebraMap_frobeniusAlgebra_apply] at h
  rw [h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fact.out : p.Prime).ne_zero
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Nat.add_sub_cancel]
  ring

/-- **Norm of one plus the variable.** `N (1 + X) = (-1) ^ (p - 1) * (1 + X)`; the sign is
trivial for odd `p`, and `N (1 + X) = -(1 + X)` at `p = 2`. -/
theorem norm_frobeniusAlgebra_one_add_X : N (1 + X) = (-1) ^ (p - 1) * (1 + X) := by
  simpa [(Fact.out : p.Prime).ne_zero] using
    norm_frobeniusAlgebra_one_add_X_sub_frobeniusSubst p hp 0

/-- **Norm of the variable.** `N X = (-1) ^ (p - 1) * X`; the sign is trivial for odd `p`, and
`N X = -X` at `p = 2`. -/
theorem norm_frobeniusAlgebra_X : N X = (-1) ^ (p - 1) * X := by
  simpa using norm_frobeniusAlgebra_one_add_X_sub_frobeniusSubst p hp 1

/-! ### Specialization and change of coefficients -/

/-- The determinant norm specializes when `t (φ a) = algebraMap A B (g a)` for all `a`
and `1, t (1 + X), …, t (1 + X) ^ (p - 1)` form the given `A`-basis of `B`. -/
theorem map_norm_frobeniusAlgebra_eq_norm {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (b : Module.Basis (Fin p) A B) (g : R⟦X⟧ →+* A) (t : R⟦X⟧ →+* B)
    (ht : ∀ a, t (frobeniusSubst R p a) = algebraMap A B (g a))
    (hb : ∀ i, b i = t (1 + X) ^ i.val) (f : R⟦X⟧) : g (N f) = Algebra.norm A (t f) := by
  let := frobeniusAlgebra R p
  refine (frobeniusBasis R p hp).map_norm_eq_norm b g t ?_ ?_ f
  · intro a
    rw [algebraMap_frobeniusAlgebra_apply, ht]
  · intro i
    rw [hb, frobeniusBasis_apply, map_pow]

/-- The norm specializes when `t (φ a) = algebraMap A B (g a)` for all `a` and the powers
of `t (1 + X)` form the given degree-`p` power basis of `B` over `A`. -/
theorem map_norm_frobeniusAlgebra_eq_norm_of_powerBasis {A B : Type*}
    [CommRing A] [Ring B] [Algebra A B]
    (b : PowerBasis A B) (hd : b.dim = p) (g : R⟦X⟧ →+* A) (t : R⟦X⟧ →+* B)
    (ht : ∀ a, t (frobeniusSubst R p a) = algebraMap A B (g a))
    (hx : t (1 + X) = b.gen) (f : R⟦X⟧) : g (N f) = Algebra.norm A (t f) := by
  refine map_norm_frobeniusAlgebra_eq_norm p hp (b.basis.reindex (finCongr hd)) g t ht ?_ f
  intro i
  rw [Module.Basis.reindex_apply, b.basis_eq_pow, hx, finCongr_symm_apply, Fin.val_cast]

/-- For prime `p`, the determinant norm commutes with coefficient homomorphisms
between `p`-adically complete commutative rings with regular `p`. -/
theorem map_norm_frobeniusAlgebra {S : Type*} [CommRing S]
    [IsAdicComplete (Ideal.span {(p : S)}) S]
    (hp' : IsSMulRegular S (p : S)) (ι : R →+* S) (f : R⟦X⟧) :
    map ι (N f) = @Algebra.norm S⟦X⟧ S⟦X⟧ _ _ (frobeniusAlgebra S p) (map ι f) := by
  let := frobeniusAlgebra S p
  refine map_norm_frobeniusAlgebra_eq_norm p hp (frobeniusBasis S p hp') (map ι) (map ι) ?_ ?_ f
  · intro a
    rw [algebraMap_frobeniusAlgebra_apply, map_frobeniusSubst]
  · intro i
    simp

end Basis

/-- The determinant norm commutes with every isomorphism of coefficient rings. -/
theorem map_norm_frobeniusAlgebra_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S) (f : R⟦X⟧) :
    map (e : R →+* S) (N f) =
      @Algebra.norm S⟦X⟧ S⟦X⟧ _ _ (frobeniusAlgebra S p) (map (e : R →+* S) f) := by
  let := frobeniusAlgebra R p
  let := frobeniusAlgebra S p
  let E : R⟦X⟧ ≃+* S⟦X⟧ := RingEquiv.ofRingHom (map (e : R →+* S)) (map (e.symm : S →+* R))
    (RingHom.ext (map_map_symm e)) (RingHom.ext (map_symm_map e))
  have hE (g : R⟦X⟧) : E g = map (e : R →+* S) g := RingEquiv.ofRingHom_apply ..
  have h := Algebra.norm_eq_of_equiv_equiv E E (RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, hE,
      algebraMap_frobeniusAlgebra_apply, algebraMap_frobeniusAlgebra_apply, hE,
      map_frobeniusSubst]) f
  rwa [E.eq_symm_apply, hE, hE] at h

/-! ### The corrected norm -/

open Function

variable (σ : R ≃+* R)

/-- On series units, apply the Coleman norm and then the inverse of the coefficient
automorphism `σ`. When `σ` lifts Frobenius this undoes the coefficient Frobenius twist. -/
noncomputable def correctedNorm : R⟦X⟧ˣ →* R⟦X⟧ˣ :=
  Units.map ((map (σ.symm : R →+* R)).toMonoidHom.comp N)

/-- The underlying series of the corrected norm is the inverse coefficient change of `N u`. -/
@[simp] theorem coe_correctedNorm (u : R⟦X⟧ˣ) :
    (correctedNorm p σ u : R⟦X⟧) = map (σ.symm : R →+* R) (N u) := by
  simp only [correctedNorm, Units.coe_map, MonoidHom.comp_apply, RingHom.coe_toMonoidHom]

/-- The subgroup cut out by `N u = σ u` with σ acting on coefficients. -/
noncomputable def correctedNormFixedUnits : Subgroup R⟦X⟧ˣ :=
  TauCeti.fixedSubgroup (correctedNorm p σ)

/-- Membership is the fixed-point condition for the corrected norm. -/
theorem mem_correctedNormFixedUnits_iff_correctedNorm_eq_self {u : R⟦X⟧ˣ} :
    u ∈ correctedNormFixedUnits p σ ↔ correctedNorm p σ u = u := by
  rw [correctedNormFixedUnits, TauCeti.mem_fixedSubgroup]

/-- The corrected norm fixes the underlying unit of each member of its fixed subgroup. -/
@[simp] theorem correctedNorm_coe (u : correctedNormFixedUnits p σ) :
    correctedNorm p σ u = u :=
  (mem_correctedNormFixedUnits_iff_correctedNorm_eq_self p σ).mp u.property

/-- The corrected norm sends `u` to `v` exactly when `N u = map σ v`. -/
theorem correctedNorm_eq_iff {u v : R⟦X⟧ˣ} :
    correctedNorm p σ u = v ↔ N u = map (σ : R →+* R) v := by
  rw [Units.ext_iff, coe_correctedNorm]
  rw [← (map_injective (σ : R →+* R) σ.injective).eq_iff]
  rw [map_map_symm]

/-- A unit belongs to the corrected fixed subgroup exactly when its Coleman norm equals
the result of applying `σ` to its coefficients. -/
@[simp] theorem mem_correctedNormFixedUnits {u : R⟦X⟧ˣ} :
    u ∈ correctedNormFixedUnits p σ ↔ N u = map (σ : R →+* R) u :=
  (mem_correctedNormFixedUnits_iff_correctedNorm_eq_self p σ).trans (correctedNorm_eq_iff p σ)

/-- For the identity automorphism the fixed subgroup is `frobeniusNormFixedUnits`. -/
@[simp] theorem correctedNormFixedUnits_refl :
    correctedNormFixedUnits p (RingEquiv.refl R) = frobeniusNormFixedUnits R p := by
  ext u
  simp

/-- After `n` steps the correction is the `n`-fold inverse coefficient action
on the `n`-fold norm. -/
theorem coe_iterate_correctedNorm (n : ℕ) (u : R⟦X⟧ˣ) :
    ((correctedNorm p σ)^[n] u : R⟦X⟧) = (map (σ.symm : R →+* R))^[n] (N^[n] u) := by
  have h : Semiconj Units.val (correctedNorm p σ) (map (σ.symm : R →+* R) ∘ N) :=
    coe_correctedNorm p σ
  have hc : Function.Commute (map (σ.symm : R →+* R)) N :=
    map_norm_frobeniusAlgebra_ringEquiv p σ.symm
  rw [h.iterate_right n u, hc.comp_iterate, comp_apply]

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The corrected norm fixes a constant unit exactly when the coefficient
automorphism sends it to its p-th power. -/
theorem units_map_C_mem_correctedNormFixedUnits_iff (hp : IsSMulRegular R (p : R)) (c : Rˣ) :
    Units.map ((C : R →+* R⟦X⟧) : R →* R⟦X⟧) c ∈ correctedNormFixedUnits p σ ↔
      (c : R) ^ p = σ c := by
  simp [norm_frobeniusAlgebra_C p hp, C_injective.eq_iff, -map_pow]

/-- **Norm-fixed constant units.** The constant unit `C c` is fixed by Coleman's norm if and
only if `c ^ (p - 1) = 1`. At `p = 2` only `1` is fixed, while `-1` is fixed for odd `p`. -/
theorem units_map_C_mem_frobeniusNormFixedUnits_iff (hp : IsSMulRegular R (p : R))
    (c : Rˣ) :
    Units.map ((C : R →+* R⟦X⟧) : R →* R⟦X⟧) c ∈ frobeniusNormFixedUnits R p ↔
      c ^ (p - 1) = 1 := by
  rw [← correctedNormFixedUnits_refl, units_map_C_mem_correctedNormFixedUnits_iff p _ hp,
    RingEquiv.refl_apply, ← Units.val_pow_eq_pow_val, ← Units.ext_iff]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fact.out : p.Prime).ne_zero
  rw [pow_succ, mul_eq_right, Nat.add_sub_cancel]

end PowerSeries
