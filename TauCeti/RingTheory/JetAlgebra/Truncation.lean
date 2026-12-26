/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.JetAlgebra.Basic

/-!
# Truncations, projections and constant jets

For an `R`-algebra `A` and orders `n ≤ n'` in `ℕ ∪ {∞}`, this file constructs the three structure
maps between the algebras of Hasse–Schmidt derivations of `A` and `A` itself. They are named after
the maps of jet schemes they induce, `J_{n'}(X) → J_n(X) → X → J_n(X)` for `X = Spec A`:

* the **truncation** `HasseSchmidtAlgebra R A n → HasseSchmidtAlgebra R A n'`, `a⁽ᵏ⁾ ↦ a⁽ᵏ⁾` for
  `k ≤ n`, inducing `π_{n',n} : J_{n'}(X) → J_n(X)`. On points it is the reduction
  `T[u]/(u^{m'+1}) → T[u]/(u^{m+1})` of jets, and from the arc algebra the truncation `T⟦u⟧ →
  T[u]/(u^{m+1})` of arcs;
* the **projection** `A → HasseSchmidtAlgebra R A n`, `a ↦ a⁽⁰⁾`, inducing `π_{n,0} : J_n(X) → X`.
  On points it is the evaluation of a jet or arc at `u = 0`;
* the **constant-jet map** `HasseSchmidtAlgebra R A n → A`, `a⁽⁰⁾ ↦ a` and `a⁽ᵏ⁾ ↦ 0` for `k > 0`,
  inducing the constant-jet section `X → J_n(X)`. On points it is the inclusion `T → T[u]/(u^{m+1})`
  or `T → T⟦u⟧` of constants.

The constant-jet map is a left inverse of the projection, so constant jets are a section of
`π_{n,0}`; the truncations compose, and commute with the projections, the constant-jet maps and
the maps induced by algebra maps `A → A'`. In order zero the projection and the constant-jet map
are inverse to each other, which identifies the jet algebra of order zero with `A`.

## Main definitions

* `TauCeti.HasseSchmidtAlgebra.truncation`: the truncation from order `n` to order `n' ≥ n`.
* `TauCeti.HasseSchmidtAlgebra.projection`: the projection `A → HasseSchmidtAlgebra R A n`.
* `TauCeti.HasseSchmidtAlgebra.constantJet`: the constant-jet map
  `HasseSchmidtAlgebra R A n → A`.
* `TauCeti.JetAlgebra.zeroAlgEquiv`: the jet algebra of order zero is `A`.

## Main results

* `TauCeti.HasseSchmidtAlgebra.homEquiv_comp_truncation`,
  `TauCeti.HasseSchmidtAlgebra.zerothAlgHom_homEquiv`,
  `TauCeti.HasseSchmidtAlgebra.homEquiv_comp_constantJet`: the three maps on points, in terms of
  Hasse–Schmidt derivations: restriction of the order, the component of index zero, and constant
  Hasse–Schmidt derivations.
* `TauCeti.JetAlgebra.homEquiv_comp_truncation_apply`,
  `TauCeti.JetAlgebra.homEquiv_comp_truncation_top_apply`,
  `TauCeti.JetAlgebra.jetConstantCoeff_homEquiv_apply`,
  `TauCeti.JetAlgebra.homEquiv_comp_constantJet_apply` and their arc counterparts: the three maps on
  `T[u]/(u^{m+1})`-points and `T⟦u⟧`-points.
* `TauCeti.HasseSchmidtAlgebra.constantJet_comp_projection`: constant jets are a section of the
  projection.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Definition 1.3 and Remark 1.5.
-/

public section

noncomputable section

namespace TauCeti

open HasseSchmidtDerivation

namespace HasseSchmidtAlgebra

variable {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A] {n n' n'' : ℕ∞}
variable {T : Type*} [CommRing T] [Algebra R T]

/-! ### Truncation -/

/-- The **truncation** from order `n` to order `n' ≥ n`, the `R`-algebra map
`HasseSchmidtAlgebra R A n → HasseSchmidtAlgebra R A n'` with `a⁽ᵏ⁾ ↦ a⁽ᵏ⁾` for `k ≤ n`. It
induces the truncation `π_{n',n} : J_{n'}(Spec A) → J_n(Spec A)`: on points it restricts
Hasse–Schmidt derivations from order `n'` to order `n`
(`TauCeti.HasseSchmidtAlgebra.homEquiv_comp_truncation`), that is, it reduces jets and arcs modulo
`u^{n+1}`. -/
def truncation (h : n ≤ n') : HasseSchmidtAlgebra R A n →ₐ[R] HasseSchmidtAlgebra R A n' :=
  (homEquiv R A n _).symm ((universalDerivation R A n').restrict h)

@[simp]
theorem truncation_jetCoord (h : n ≤ n') (a : A) (k : ℕ) :
    truncation h (jetCoord R n a k) = if (k : ℕ∞) ≤ n then jetCoord R n' a k else 0 := by
  simp [truncation]

theorem truncation_jetCoord_of_le (h : n ≤ n') (a : A) {k : ℕ} (hk : (k : ℕ∞) ≤ n) :
    truncation h (jetCoord R n a k) = jetCoord R n' a k := by
  rw [truncation_jetCoord, ite_eq_left hk]

/-- **The truncation on points** is the restriction of Hasse–Schmidt derivations. -/
theorem homEquiv_comp_truncation (h : n ≤ n') (g : HasseSchmidtAlgebra R A n' →ₐ[R] T) :
    homEquiv R A n T (g.comp (truncation h)) = (homEquiv R A n' T g).restrict h := by
  ext k a
  simp [apply_ite g]

@[simp]
theorem truncation_refl : truncation (le_refl n) = AlgHom.id R (HasseSchmidtAlgebra R A n) := by
  ext; simp [truncation]

/-- **The truncations compose**: `π_{n',n} ∘ π_{n'',n'} = π_{n'',n}`. -/
@[simp]
theorem truncation_comp_truncation (h : n ≤ n') (h' : n' ≤ n'') :
    (truncation h').comp (truncation h) = truncation (R := R) (A := A) (h.trans h') := by
  apply (homEquiv R A n _).injective
  rw [homEquiv_comp_truncation]
  simp [truncation]

@[simp]
theorem truncation_truncation (h : n ≤ n') (h' : n' ≤ n'') (x : HasseSchmidtAlgebra R A n) :
    truncation h' (truncation h x) = truncation (h.trans h') x :=
  AlgHom.congr_fun (truncation_comp_truncation h h') x

/-- The truncations are natural in `A`: they commute with the maps induced by `φ : A →ₐ[R] A'`. -/
theorem truncation_comp_map {A' : Type*} [CommSemiring A'] [Algebra R A'] (h : n ≤ n')
    (φ : A →ₐ[R] A') : (truncation h).comp (map φ) = (map φ).comp (truncation h) := by
  ext a k
  by_cases hk : (k : ℕ∞) ≤ n <;> simp [hk]

@[simp]
theorem map_truncation {A' : Type*} [CommSemiring A'] [Algebra R A'] (φ : A →ₐ[R] A')
    (h : n ≤ n') (x : HasseSchmidtAlgebra R A n) :
    map φ (truncation h x) = truncation h (map φ x) :=
  (AlgHom.congr_fun (truncation_comp_map h φ) x).symm

/-! ### Projection -/

variable (R A n) in
/-- The **projection** `A → HasseSchmidtAlgebra R A n`, `a ↦ a⁽⁰⁾`, the component of index zero of
the universal Hasse–Schmidt derivation. It induces the projection `π_{n,0} : J_n(Spec A) → Spec A`:
on points it takes the component of index zero of a Hasse–Schmidt derivation
(`TauCeti.HasseSchmidtAlgebra.zerothAlgHom_homEquiv`), that is, it evaluates jets and arcs at
`u = 0`. -/
def projection : A →ₐ[R] HasseSchmidtAlgebra R A n :=
  (universalDerivation R A n).zerothAlgHom

@[simp]
theorem projection_apply (a : A) : projection R A n a = jetCoord R n a 0 := by
  simp [projection]

/-- **The projection on points** takes the component of index zero. -/
theorem zerothAlgHom_homEquiv (g : HasseSchmidtAlgebra R A n →ₐ[R] T) :
    (homEquiv R A n T g).zerothAlgHom = g.comp (projection R A n) := by
  ext; simp

/-- The truncations commute with the projections: `π_{n,0} ∘ π_{n',n} = π_{n',0}`. -/
@[simp]
theorem truncation_comp_projection (h : n ≤ n') :
    (truncation h).comp (projection R A n) = projection R A n' := by
  ext; simp

/-- The projections are natural in `A`. -/
theorem map_comp_projection {A' : Type*} [CommSemiring A'] [Algebra R A'] (φ : A →ₐ[R] A') :
    (map φ).comp (projection R A n) = (projection R A' n).comp φ := by
  ext; simp

end HasseSchmidtAlgebra

/-! ### Constant jets -/

namespace HasseSchmidtAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n n' : ℕ∞}
variable {T : Type*} [CommRing T] [Algebra R T]

variable (R A n) in
/-- The **constant-jet map** `HasseSchmidtAlgebra R A n → A`, `a⁽⁰⁾ ↦ a` and `a⁽ᵏ⁾ ↦ 0` for
`k > 0`, classifying the constant Hasse–Schmidt derivation of the identity. It induces the
constant-jet section `Spec A → J_n(Spec A)`: on points it sends a point to its constant
Hasse–Schmidt derivation (`TauCeti.HasseSchmidtAlgebra.homEquiv_comp_constantJet`), that is, to the
constant jet or arc. -/
def constantJet : HasseSchmidtAlgebra R A n →ₐ[R] A :=
  (homEquiv R A n A).symm ((AlgHom.id R A).toHasseSchmidtDerivation n)

@[simp]
theorem constantJet_jetCoord (a : A) (k : ℕ) :
    constantJet R A n (jetCoord R n a k) = if k = 0 then a else 0 := by
  simp [constantJet]

/-- **The constant-jet map on points** gives the constant Hasse–Schmidt derivations. -/
theorem homEquiv_comp_constantJet (x : A →ₐ[R] T) :
    homEquiv R A n T (x.comp (constantJet R A n)) = x.toHasseSchmidtDerivation n := by
  ext k a
  simp [apply_ite x]

/-- **Constant jets are a section of the projection**: the constant-jet map is a left inverse of
the projection. -/
@[simp]
theorem constantJet_comp_projection :
    (constantJet R A n).comp (projection R A n) = AlgHom.id R A := by
  ext; simp

/-- The truncations commute with the constant-jet maps. -/
@[simp]
theorem constantJet_comp_truncation (h : n ≤ n') :
    (constantJet R A n').comp (truncation h) = constantJet R A n := by
  apply (homEquiv R A n _).injective
  rw [homEquiv_comp_truncation]
  simp [constantJet]

@[simp]
theorem constantJet_truncation (h : n ≤ n') (x : HasseSchmidtAlgebra R A n) :
    constantJet R A n' (truncation h x) = constantJet R A n x :=
  AlgHom.congr_fun (constantJet_comp_truncation h) x

/-- The constant-jet maps are natural in `A`. -/
theorem constantJet_comp_map {A' : Type*} [CommRing A'] [Algebra R A'] (φ : A →ₐ[R] A') :
    (constantJet R A' n).comp (map φ) = φ.comp (constantJet R A n) := by
  ext; simp [apply_ite φ]

end HasseSchmidtAlgebra

/-! ### Jets -/

namespace JetAlgebra

open HasseSchmidtAlgebra Polynomial

variable {R : Type*} [CommRing R] {m : ℕ} {T : Type*} [CommRing T] [Algebra R T]

section CommSemiring

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- **The truncation of jet algebras on points** is the reduction
`T[u]/(u^{m'+1}) → T[u]/(u^{m+1})` of jets. -/
theorem homEquiv_comp_truncation_apply {m' : ℕ} (h : m ≤ m') (g : JetAlgebra R A m' →ₐ[R] T)
    (a : A) :
    homEquiv R A m T (g.comp (truncation (Nat.cast_le.2 h))) a =
      AdjoinRoot.algHomOfDvd T (X ^ (m' + 1) : T[X]) (X ^ (m + 1)) (pow_dvd_pow X (by omega))
        (homEquiv R A m' T g a) := by
  rw [homEquiv_apply_eq_equivAlgHomAdjoinRoot, homEquiv_apply_eq_equivAlgHomAdjoinRoot g,
    HasseSchmidtAlgebra.homEquiv_comp_truncation]
  exact equivAlgHomAdjoinRoot_restrict_apply _ h a

/-- **The truncation from the arc algebra on points** is the truncation `T⟦u⟧ → T[u]/(u^{m+1})`
of arcs, `PowerSeries.jet`. -/
theorem homEquiv_comp_truncation_top_apply (g : ArcAlgebra R A →ₐ[R] T) (a : A) :
    homEquiv R A m T (g.comp (truncation le_top)) a =
      PowerSeries.jet T (m + 1) (ArcAlgebra.homEquiv R A T g a) := by
  rw [homEquiv_apply_eq_equivAlgHomAdjoinRoot, ArcAlgebra.homEquiv_apply_eq_equivAlgHomPowerSeries,
    HasseSchmidtAlgebra.homEquiv_comp_truncation]
  exact equivAlgHomAdjoinRoot_restrict_top_apply _ a

/-- **The projection on points** is the evaluation `T[u]/(u^{m+1}) → T` of jets at `u = 0`. -/
@[simp↓]
theorem jetConstantCoeff_homEquiv_apply (g : JetAlgebra R A m →ₐ[R] T) (a : A) :
    PowerSeries.jetConstantCoeff T m (homEquiv R A m T g a) = g (projection R A m a) := by
  rw [homEquiv_apply, map_sum, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [AdjoinRoot.algebraMap_eq]

end CommSemiring

section CommRing

variable {A : Type*} [CommRing A] [Algebra R A]

/-- **The constant-jet map on points** is the inclusion `T → T[u]/(u^{m+1})` of constants. -/
@[simp↓]
theorem homEquiv_comp_constantJet_apply (x : A →ₐ[R] T) (a : A) :
    homEquiv R A m T (x.comp (constantJet R A m)) a =
      algebraMap T (AdjoinRoot (X ^ (m + 1) : T[X])) (x a) := by
  rw [homEquiv_apply_eq_equivAlgHomAdjoinRoot, HasseSchmidtAlgebra.homEquiv_comp_constantJet,
    equivAlgHomAdjoinRoot_toHasseSchmidtDerivation_apply]

variable (R A) in
/-- **The jet algebra of order zero of `A` is `A`**: `a⁽⁰⁾ ↦ a`, the jets of order zero of `Spec A`
being its points. Its two directions are the constant-jet map and the projection. -/
def zeroAlgEquiv : JetAlgebra R A 0 ≃ₐ[R] A :=
  AlgEquiv.ofAlgHom (constantJet R A _) (projection R A _) constantJet_comp_projection
    (HasseSchmidtAlgebra.hom_ext fun a k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [HasseSchmidtAlgebra.jetCoord_eq_zero_of_lt (by exact_mod_cast hk), map_zero,
          map_zero])

@[simp]
theorem zeroAlgEquiv_apply (x : JetAlgebra R A 0) : zeroAlgEquiv R A x = constantJet R A _ x :=
  (rfl)

@[simp]
theorem zeroAlgEquiv_symm_apply (a : A) : (zeroAlgEquiv R A).symm a = jetCoord R (0 : ℕ) a 0 := by
  simp [zeroAlgEquiv]

/-- In order zero the projection is also a left inverse of the constant-jet map. -/
@[simp]
theorem jetCoord_constantJet (x : JetAlgebra R A 0) :
    jetCoord R (0 : ℕ) (constantJet R A _ x) 0 = x := by
  simpa using (zeroAlgEquiv R A).symm_apply_apply x

end CommRing

end JetAlgebra

/-! ### Arcs -/

namespace ArcAlgebra

open HasseSchmidtAlgebra

variable {R : Type*} [CommRing R] {T : Type*} [CommRing T] [Algebra R T]

/-- **The projection on points** is the evaluation `T⟦u⟧ → T` of arcs at `u = 0`. -/
@[simp]
theorem constantCoeff_homEquiv_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (g : ArcAlgebra R A →ₐ[R] T) (a : A) :
    PowerSeries.constantCoeff (homEquiv R A T g a) = g (projection R A ⊤ a) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_homEquiv_apply, projection_apply]

/-- **The constant-jet map on points** is the inclusion `T → T⟦u⟧` of constants. -/
@[simp]
theorem homEquiv_comp_constantJet_apply {A : Type*} [CommRing A] [Algebra R A] (x : A →ₐ[R] T)
    (a : A) : homEquiv R A T (x.comp (constantJet R A ⊤)) a = PowerSeries.C (x a) := by
  rw [homEquiv_apply_eq_equivAlgHomPowerSeries, HasseSchmidtAlgebra.homEquiv_comp_constantJet,
    equivAlgHomPowerSeries_toHasseSchmidtDerivation_apply]

end ArcAlgebra

end TauCeti

end
