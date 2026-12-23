/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Derivation.HasseSchmidt
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Jet algebras and arc algebras

For a commutative ring `R`, an `R`-algebra `A` and `n ∈ ℕ ∪ {∞}`, the *algebra of Hasse–Schmidt
derivations of order `n`* of `A` over `R` is the quotient of the polynomial ring on symbols
`X (a, k)`, `a : A`, `k : ℕ`, by the relations saying that `a ↦ X (a, k)` are the components of a
Hasse–Schmidt derivation of order `n`: additivity, `X (r, 0) = r` and `X (r, k) = 0` for `k > 0`
on the image of `R`, the Leibniz rule `X (a * b, k) = ∑_{i + j = k} X (a, i) * X (b, j)` for
`k ≤ n`, and `X (a, k) = 0` for `k > n`. Its `R`-algebra maps to `T` are the Hasse–Schmidt
derivations of order `n` from `A` to `T` (`TauCeti.HasseSchmidtAlgebra.homEquiv`).

For finite `n = m` this is the *jet algebra* `TauCeti.JetAlgebra R A m`, the coordinate ring of
the jet scheme `J_m(Spec A / Spec R)`: by `TauCeti.HasseSchmidtDerivation.equivAlgHomAdjoinRoot`
its `T`-points are the `T[u]/(u^{m+1})`-points of `Spec A` (`TauCeti.JetAlgebra.homEquiv`). For
`n = ∞` it is the *arc algebra* `TauCeti.ArcAlgebra R A`, the coordinate ring of the arc space,
whose `T`-points are the `T⟦u⟧`-points of `Spec A` (`TauCeti.ArcAlgebra.homEquiv`). The class
`a⁽ᵏ⁾ = jetCoord R n a k` of `X (a, k)` is the `k`-th jet coordinate of the function `a`: the
universal jet or arc is `a ↦ ∑ₖ a⁽ᵏ⁾ uᵏ`. The construction is characteristic-free and needs no
finiteness hypothesis on `A`.

## Main definitions

* `TauCeti.hasseSchmidtRelations R A n`: the relations defining Hasse–Schmidt derivations of
  order `n`, in the polynomial ring `MvPolynomial (A × ℕ) R`.
* `TauCeti.HasseSchmidtAlgebra R A n`: the algebra of Hasse–Schmidt derivations of order `n`.
* `TauCeti.HasseSchmidtAlgebra.mkₐ R A n`: its presentation as a quotient of the polynomial ring,
  with kernel `TauCeti.HasseSchmidtAlgebra.ker_mkₐ`.
* `TauCeti.JetAlgebra R A m`, `TauCeti.ArcAlgebra R A`: the jet algebra of order `m` and the arc
  algebra.
* `TauCeti.jetCoord R n a k`: the jet coordinate `a⁽ᵏ⁾`.
* `TauCeti.HasseSchmidtAlgebra.universalDerivation`: the universal Hasse–Schmidt derivation
  `a ↦ (a⁽ᵏ⁾)ₖ`.
* `TauCeti.HasseSchmidtAlgebra.map`: the map of Hasse–Schmidt algebras induced by an algebra map,
  `a⁽ᵏ⁾ ↦ (φ a)⁽ᵏ⁾`.
* `TauCeti.HasseSchmidtAlgebra.truncation`: pullback along truncation from a higher order
  to a lower one, including truncation from arcs to jets.
* `TauCeti.JetAlgebra.zeroAlgEquiv`: the jet algebra of order zero is `A`.

## Main results

* `TauCeti.HasseSchmidtAlgebra.homEquiv`: `R`-algebra maps `HasseSchmidtAlgebra R A n → T` are the
  Hasse–Schmidt derivations of order `n` from `A` to `T`.
* `TauCeti.JetAlgebra.homEquiv`: `R`-algebra maps `JetAlgebra R A m → T` are the `R`-algebra maps
  `A → T[u]/(u^{m+1})`, the map `g` giving `a ↦ ∑_{k ≤ m} g (a⁽ᵏ⁾) uᵏ`.
* `TauCeti.ArcAlgebra.homEquiv`: `R`-algebra maps `ArcAlgebra R A → T` are the `R`-algebra maps
  `A → T⟦u⟧`, the map `g` giving the power series with coefficients `g (a⁽ᵏ⁾)`.
* `TauCeti.HasseSchmidtAlgebra.adjoin_range_jetCoord`: the jet coordinates generate.
* `TauCeti.HasseSchmidtAlgebra.map_surjective`: surjections (closed immersions) induce
  surjections.
* `TauCeti.JetAlgebra.homEquiv_comp_truncation_apply` and
  `TauCeti.JetAlgebra.homEquiv_comp_truncation_top_apply`: on points, truncation reduces
  a jet or a power series modulo the smaller power of the variable.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Definition 1.3, Proposition 1.6 and Corollary 1.8.
-/

public section

noncomputable section

open MvPolynomial
open scoped Polynomial

namespace TauCeti

variable (R A : Type*) [CommRing R] [CommSemiring A] [Algebra R A]

/-- The **Hasse–Schmidt relations of order `n`** in the polynomial ring on the symbols `X (a, k)`,
which stand for the `k`-th component of a Hasse–Schmidt derivation at `a`: additivity in `a`,
`X (r, 0) = r` and `X (r, k) = 0` for `k > 0` and `r` in the image of `R`, the Leibniz rule
`X (a * b, k) = ∑_{i + j = k} X (a, i) * X (b, j)` for `k ≤ n`, and `X (a, k) = 0` for `k > n`.
For `n = ⊤` the Leibniz rule is imposed in every degree and the last family is empty. -/
def hasseSchmidtRelations (n : ℕ∞) : Set (MvPolynomial (A × ℕ) R) :=
  {p | (∃ a b : A, ∃ k : ℕ, p = X (a + b, k) - X (a, k) - X (b, k)) ∨
    (∃ r : R, p = X (algebraMap R A r, 0) - C r) ∨
    (∃ r : R, ∃ k : ℕ, 0 < k ∧ p = X (algebraMap R A r, k)) ∨
    (∃ a b : A, ∃ k : ℕ, (k : ℕ∞) ≤ n ∧
      p = X (a * b, k) - ∑ q ∈ Finset.antidiagonal k, X (a, q.1) * X (b, q.2)) ∨
    (∃ a : A, ∃ k : ℕ, n < k ∧ p = X (a, k))}

theorem mem_hasseSchmidtRelations_iff {n : ℕ∞} {p : MvPolynomial (A × ℕ) R} :
    p ∈ hasseSchmidtRelations R A n ↔
      (∃ a b : A, ∃ k : ℕ, p = X (a + b, k) - X (a, k) - X (b, k)) ∨
      (∃ r : R, p = X (algebraMap R A r, 0) - C r) ∨
      (∃ r : R, ∃ k : ℕ, 0 < k ∧ p = X (algebraMap R A r, k)) ∨
      (∃ a b : A, ∃ k : ℕ, (k : ℕ∞) ≤ n ∧
        p = X (a * b, k) - ∑ q ∈ Finset.antidiagonal k, X (a, q.1) * X (b, q.2)) ∨
      (∃ a : A, ∃ k : ℕ, n < k ∧ p = X (a, k)) :=
  Iff.rfl

/-- The **algebra of Hasse–Schmidt derivations of order `n`** of `A` over `R` (Vojta,
Definition 1.3): the quotient of the polynomial ring on the symbols `X (a, k)` by the Hasse–Schmidt
relations of order `n`. Its `R`-algebra maps to `T` are the Hasse–Schmidt derivations of order `n`
from `A` to `T`, see `TauCeti.HasseSchmidtAlgebra.homEquiv`. -/
def HasseSchmidtAlgebra (n : ℕ∞) : Type _ :=
  MvPolynomial (A × ℕ) R ⧸ Ideal.span (hasseSchmidtRelations R A n)
deriving CommRing, Algebra R

/-- The **jet algebra of order `m`** of `A` over `R`, the coordinate ring of the jet scheme
`J_m(Spec A / Spec R)`: its `T`-points are the `T[u]/(u^{m+1})`-points of `Spec A`, see
`TauCeti.JetAlgebra.homEquiv`. -/
abbrev JetAlgebra (m : ℕ) : Type _ :=
  HasseSchmidtAlgebra R A m

/-- The **arc algebra** of `A` over `R`, the coordinate ring of the arc space of `Spec A`: its
`T`-points are the `T⟦u⟧`-points of `Spec A`, see `TauCeti.ArcAlgebra.homEquiv`. -/
abbrev ArcAlgebra : Type _ :=
  HasseSchmidtAlgebra R A ⊤

namespace HasseSchmidtAlgebra

variable (n : ℕ∞)

/-- The quotient map from the polynomial ring on the symbols `X (a, k)` onto the algebra of
Hasse–Schmidt derivations of order `n`; it sends `X (a, k)` to the jet coordinate `a⁽ᵏ⁾`, see
`TauCeti.HasseSchmidtAlgebra.mkₐ_X`. -/
def mkₐ : MvPolynomial (A × ℕ) R →ₐ[R] HasseSchmidtAlgebra R A n :=
  Ideal.Quotient.mkₐ R _

/-- The kernel of the quotient map is the ideal generated by the Hasse–Schmidt relations. -/
theorem ker_mkₐ : RingHom.ker (mkₐ R A n : MvPolynomial (A × ℕ) R →+* HasseSchmidtAlgebra R A n) =
    Ideal.span (hasseSchmidtRelations R A n) :=
  Ideal.Quotient.mkₐ_ker R _

theorem mkₐ_surjective : Function.Surjective (mkₐ R A n) :=
  Ideal.Quotient.mkₐ_surjective R (Ideal.span (hasseSchmidtRelations R A n))

variable {R A n}

theorem mkₐ_eq_zero {p : MvPolynomial (A × ℕ) R} (hp : p ∈ hasseSchmidtRelations R A n) :
    mkₐ R A n p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)

end HasseSchmidtAlgebra

variable {A}

/-- The **jet coordinate** `a⁽ᵏ⁾` of `a : A` in the algebra of Hasse–Schmidt derivations of order
`n`, the class of the symbol `X (a, k)`: the `k`-th coefficient of the universal jet or arc at `a`.
It vanishes for `k > n`. -/
def jetCoord (n : ℕ∞) (a : A) (k : ℕ) : HasseSchmidtAlgebra R A n :=
  HasseSchmidtAlgebra.mkₐ R A n (X (a, k))

namespace HasseSchmidtAlgebra

open HasseSchmidtDerivation

variable {R} {n : ℕ∞}

@[simp]
theorem mkₐ_X (a : A) (k : ℕ) : mkₐ R A n (X (a, k)) = jetCoord R n a k := (rfl)

/-! ### Jet coordinates -/

@[simp]
theorem jetCoord_add (a b : A) (k : ℕ) :
    jetCoord R n (a + b) k = jetCoord R n a k + jetCoord R n b k := by
  have h := mkₐ_eq_zero (R := R) (A := A) (n := n) (Or.inl ⟨a, b, k, rfl⟩)
  rwa [map_sub, map_sub, sub_sub, sub_eq_zero, mkₐ_X, mkₐ_X, mkₐ_X] at h

theorem jetCoord_algebraMap_zero (r : R) :
    jetCoord R n (algebraMap R A r) 0 = algebraMap R (HasseSchmidtAlgebra R A n) r := by
  have h := mkₐ_eq_zero (R := R) (A := A) (n := n) (Or.inr (Or.inl ⟨r, rfl⟩))
  rwa [map_sub, sub_eq_zero, ← algebraMap_eq, AlgHom.commutes, mkₐ_X] at h

theorem jetCoord_algebraMap_of_pos (r : R) {k : ℕ} (hk : 0 < k) :
    jetCoord R n (algebraMap R A r) k = 0 := by
  rw [← mkₐ_X]
  exact mkₐ_eq_zero (Or.inr (Or.inr (Or.inl ⟨r, k, hk, rfl⟩)))

/-- The **Leibniz rule** for jet coordinates of order `k ≤ n`. -/
theorem jetCoord_mul {k : ℕ} (hk : (k : ℕ∞) ≤ n) (a b : A) :
    jetCoord R n (a * b) k =
      ∑ q ∈ Finset.antidiagonal k, jetCoord R n a q.1 * jetCoord R n b q.2 := by
  have h := mkₐ_eq_zero (R := R) (A := A) (n := n)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, k, hk, rfl⟩))))
  simpa only [map_sub, sub_eq_zero, map_sum, map_mul, mkₐ_X] using h

/-- The jet coordinates of order above `n` vanish. -/
theorem jetCoord_eq_zero_of_lt {k : ℕ} (hk : n < k) (a : A) : jetCoord R n a k = 0 := by
  rw [← mkₐ_X]
  exact mkₐ_eq_zero (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, k, hk, rfl⟩))))

@[simp]
theorem jetCoord_smul (r : R) (a : A) (k : ℕ) : jetCoord R n (r • a) k = r • jetCoord R n a k := by
  rcases lt_or_ge n k with hk | hk
  · rw [jetCoord_eq_zero_of_lt hk, jetCoord_eq_zero_of_lt hk, smul_zero]
  -- In the Leibniz rule for `algebraMap R A r * a`, only the term `(0, k)` survives.
  rw [Algebra.smul_def, jetCoord_mul hk, Finset.sum_eq_single (0, k), jetCoord_algebraMap_zero,
    Algebra.smul_def]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : 0 < i := Nat.pos_of_ne_zero fun hi ↦ hne (by rw [← hij, hi, zero_add])
    rw [jetCoord_algebraMap_of_pos r hi, zero_mul]
  · simp

/-! ### The universal Hasse–Schmidt derivation -/

variable (R A n) in
/-- The **universal Hasse–Schmidt derivation** of order `n`, `a ↦ (a⁽ᵏ⁾)ₖ`, from `A` to its
algebra of Hasse–Schmidt derivations: every Hasse–Schmidt derivation of order `n` from `A` is its
composite with a unique `R`-algebra map, see `TauCeti.HasseSchmidtAlgebra.homEquiv`. -/
def universalDerivation : HasseSchmidtDerivation R A (HasseSchmidtAlgebra R A n) n where
  toFun k :=
    { toFun a := jetCoord R n a k
      map_add' a b := jetCoord_add a b k
      map_smul' r a := jetCoord_smul r a k }
  zeroth_map_one' := by simpa using jetCoord_algebraMap_zero (R := R) (A := A) (n := n) 1
  leibniz' _ hk a b := jetCoord_mul hk a b
  eq_zero_of_lt' _ hk := LinearMap.ext fun a ↦ jetCoord_eq_zero_of_lt hk a

@[simp]
theorem universalDerivation_apply (k : ℕ) (a : A) :
    universalDerivation R A n k a = jetCoord R n a k := (rfl)

@[simp]
theorem jetCoord_zero (k : ℕ) : jetCoord R n (0 : A) k = 0 :=
  map_zero (universalDerivation R A n k)

@[simp]
theorem jetCoord_one (k : ℕ) : jetCoord R n (1 : A) k = if k = 0 then 1 else 0 :=
  (universalDerivation R A n).map_one_eq_ite k

@[simp]
theorem jetCoord_algebraMap (r : R) (k : ℕ) :
    jetCoord R n (algebraMap R A r) k =
      if k = 0 then algebraMap R (HasseSchmidtAlgebra R A n) r else 0 :=
  (universalDerivation R A n).map_algebraMap k r

/-! ### The universal property -/

variable {T : Type*} [CommRing T] [Algebra R T]

/-- The `R`-algebra map from the polynomial ring sending `X (a, k)` to `D k a`. -/
private noncomputable def liftAux (D : HasseSchmidtDerivation R A T n) :
    MvPolynomial (A × ℕ) R →ₐ[R] T :=
  aeval fun p ↦ D p.2 p.1

private theorem liftAux_eq_zero (D : HasseSchmidtDerivation R A T n) :
    ∀ p ∈ Ideal.span (hasseSchmidtRelations R A n), liftAux D p = 0 := by
  suffices Ideal.span (hasseSchmidtRelations R A n) ≤
      RingHom.ker (liftAux D : MvPolynomial (A × ℕ) R →+* T) from
    fun p hp ↦ this hp
  rw [Ideal.span_le]
  rintro p (⟨a, b, k, rfl⟩ | ⟨r, rfl⟩ | ⟨r, k, hk, rfl⟩ | ⟨a, b, k, hk, rfl⟩ | ⟨a, k, hk, rfl⟩)
  · simp [liftAux]
  · simp [liftAux, D.zeroth_map_algebraMap]
  · simp [liftAux, D.map_algebraMap_eq_zero_of_pos hk]
  · simp [liftAux, D.leibniz hk]
  · simp [liftAux, D.apply_apply_eq_zero_of_lt hk]

/-- The `R`-algebra map out of the algebra of Hasse–Schmidt derivations classifying `D`. -/
private noncomputable def lift (D : HasseSchmidtDerivation R A T n) :
    HasseSchmidtAlgebra R A n →ₐ[R] T :=
  Ideal.Quotient.liftₐ _ (liftAux D) (liftAux_eq_zero D)

private theorem lift_jetCoord (D : HasseSchmidtDerivation R A T n) (a : A) (k : ℕ) :
    lift D (jetCoord R n a k) = D k a := by
  -- `lift D` is the map induced on the quotient by `liftAux D`, and `jetCoord R n a k` is the class
  -- of `X (a, k)`, so this is `Ideal.Quotient.liftₐ_comp` followed by `aeval_X`.
  exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _ _ (liftAux_eq_zero D)) (X (a, k))).trans
    (aeval_X _ _)

/-- Two `R`-algebra maps out of the algebra of Hasse–Schmidt derivations agree if they agree on
the jet coordinates. -/
@[ext]
theorem hom_ext {g₁ g₂ : HasseSchmidtAlgebra R A n →ₐ[R] T}
    (h : ∀ a k, g₁ (jetCoord R n a k) = g₂ (jetCoord R n a k)) : g₁ = g₂ :=
  -- `jetCoord R n a k` is the image of `X (a, k)` under the quotient map.
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun p ↦ h p.1 p.2)

variable (R A n T) in
/-- **The universal property of the algebra of Hasse–Schmidt derivations** (Vojta,
Proposition 1.6): `R`-algebra maps `g : HasseSchmidtAlgebra R A n → T` are the Hasse–Schmidt
derivations of order `n` from `A` to `T`, the map `g` giving `a ↦ (g (a⁽ᵏ⁾))ₖ`, the composite of
`g` with the universal Hasse–Schmidt derivation. -/
noncomputable def homEquiv : (HasseSchmidtAlgebra R A n →ₐ[R] T) ≃ HasseSchmidtDerivation R A T n
    where
  toFun g := g.compHasseSchmidtDerivation (universalDerivation R A n)
  invFun := lift
  left_inv g := hom_ext fun a k ↦ by simp [lift_jetCoord]
  right_inv D := HasseSchmidtDerivation.ext fun k a ↦ by simp [lift_jetCoord]

theorem homEquiv_apply (g : HasseSchmidtAlgebra R A n →ₐ[R] T) :
    homEquiv R A n T g = g.compHasseSchmidtDerivation (universalDerivation R A n) := (rfl)

@[simp]
theorem homEquiv_apply_apply (g : HasseSchmidtAlgebra R A n →ₐ[R] T) (k : ℕ) (a : A) :
    homEquiv R A n T g k a = g (jetCoord R n a k) := by
  rw [homEquiv_apply, AlgHom.compHasseSchmidtDerivation_apply, universalDerivation_apply]

@[simp]
theorem homEquiv_symm_apply_jetCoord (D : HasseSchmidtDerivation R A T n) (a : A) (k : ℕ) :
    (homEquiv R A n T).symm D (jetCoord R n a k) = D k a :=
  lift_jetCoord D a k

/-- The identity of the algebra of Hasse–Schmidt derivations classifies the universal
Hasse–Schmidt derivation. -/
@[simp]
theorem homEquiv_id : homEquiv R A n _ (AlgHom.id R _) = universalDerivation R A n := by
  ext; simp

/-- `TauCeti.HasseSchmidtAlgebra.homEquiv` is natural in the target: post-composing with
`h : T →ₐ[R] T'` corresponds to composing the Hasse–Schmidt derivation with `h`. -/
theorem homEquiv_comp {T' : Type*} [CommRing T'] [Algebra R T']
    (g : HasseSchmidtAlgebra R A n →ₐ[R] T) (h : T →ₐ[R] T') :
    homEquiv R A n T' (h.comp g) = h.compHasseSchmidtDerivation (homEquiv R A n T g) := by
  ext; simp

/-- The jet coordinates generate the algebra of Hasse–Schmidt derivations. -/
theorem adjoin_range_jetCoord :
    Algebra.adjoin R (Set.range fun p : A × ℕ ↦ jetCoord R n p.1 p.2) = ⊤ := by
  have : (Set.range fun p : A × ℕ ↦ jetCoord R n p.1 p.2) =
      mkₐ R A n '' Set.range (X : A × ℕ → MvPolynomial (A × ℕ) R) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun p ↦ (mkₐ_X p.1 p.2).symm)
  rw [this, Algebra.adjoin_image, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
  exact mkₐ_surjective R A n

/-! ### Functoriality -/

variable {A' A'' : Type*} [CommSemiring A'] [Algebra R A'] [CommSemiring A''] [Algebra R A'']

/-- The `R`-algebra map of algebras of Hasse–Schmidt derivations induced by `φ : A →ₐ[R] A'`,
`a⁽ᵏ⁾ ↦ (φ a)⁽ᵏ⁾`. On points, it sends a jet or arc of `Spec A'` to its image in `Spec A`. -/
noncomputable def map (φ : A →ₐ[R] A') :
    HasseSchmidtAlgebra R A n →ₐ[R] HasseSchmidtAlgebra R A' n :=
  (homEquiv R A n _).symm ((universalDerivation R A' n).compAlgHom φ)

@[simp]
theorem map_jetCoord (φ : A →ₐ[R] A') (a : A) (k : ℕ) :
    map φ (jetCoord R n a k) = jetCoord R n (φ a) k := by
  simp [map]

@[simp]
theorem map_id : map (n := n) (AlgHom.id R A) = AlgHom.id R _ := by
  ext; simp

theorem map_comp (φ : A →ₐ[R] A') (ψ : A' →ₐ[R] A'') :
    map (n := n) (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext; simp

/-- `TauCeti.HasseSchmidtAlgebra.homEquiv` is natural in the source: pre-composing with the map
induced by `φ : A →ₐ[R] A'` corresponds to composing the Hasse–Schmidt derivation with `φ`. -/
theorem homEquiv_comp_map (g : HasseSchmidtAlgebra R A' n →ₐ[R] T) (φ : A →ₐ[R] A') :
    homEquiv R A n T (g.comp (map φ)) = (homEquiv R A' n T g).compAlgHom φ := by
  ext; simp

/-- A surjective algebra map induces a surjective map of algebras of Hasse–Schmidt derivations:
the jet and arc spaces of a closed subscheme are closed subschemes. -/
theorem map_surjective {φ : A →ₐ[R] A'} (hφ : Function.Surjective φ) :
    Function.Surjective (map (n := n) φ) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_jetCoord, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨a', k⟩, rfl⟩
  obtain ⟨a, rfl⟩ := hφ a'
  exact ⟨jetCoord R n a k, map_jetCoord φ a k⟩

variable {n' n'' : ℕ∞}

/-- The pullback along truncation, including truncation from arcs to jets. -/
def truncation (h : n ≤ n') :
    HasseSchmidtAlgebra R A n →ₐ[R] HasseSchmidtAlgebra R A n' :=
  (homEquiv R A n _).symm ((universalDerivation R A n').restrict h)

/-- Coordinates above the source order are already zero in the source. -/
theorem truncation_jetCoord (h : n ≤ n') (a : A) (k : ℕ) :
    truncation h (jetCoord R n a k) = if (k : ℕ∞) ≤ n then jetCoord R n' a k else 0 := by
  simp [truncation, HasseSchmidtDerivation.restrict_apply]

@[simp]
theorem truncation_jetCoord_of_le (h : n ≤ n') (a : A) {k : ℕ} (hk : (k : ℕ∞) ≤ n) :
    truncation h (jetCoord R n a k) = jetCoord R n' a k := by
  rw [truncation_jetCoord, ite_eq_left hk]

/-- Precomposition with truncation restricts the corresponding Hasse–Schmidt derivation. -/
@[simp]
theorem homEquiv_comp_truncation (g : HasseSchmidtAlgebra R A n' →ₐ[R] T) (h : n ≤ n') :
    homEquiv R A n T (g.comp (truncation h)) = (homEquiv R A n' T g).restrict h := by
  ext k a
  simp [truncation_jetCoord, HasseSchmidtDerivation.restrict_apply, apply_ite g]

@[simp]
theorem truncation_self : truncation (R := R) (A := A) (n := n) le_rfl = AlgHom.id R _ := by
  simp [truncation, ← homEquiv_id]

@[simp]
theorem truncation_comp_truncation (h : n ≤ n') (h' : n' ≤ n'') :
    (truncation (R := R) (A := A) h').comp (truncation h) = truncation (h.trans h') := by
  apply (homEquiv R A n _).injective
  rw [homEquiv_comp_truncation]
  simp [truncation]

@[simp]
theorem truncation_truncation (h : n ≤ n') (h' : n' ≤ n'') (x : HasseSchmidtAlgebra R A n) :
    truncation h' (truncation h x) = truncation (h.trans h') x :=
  AlgHom.congr_fun (truncation_comp_truncation h h') x

/-- Truncation commutes with the map induced by a morphism of algebras. -/
theorem map_comp_truncation {B : Type*} [CommSemiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (h : n ≤ n') :
    (map φ).comp (truncation h) = (truncation h).comp (map φ) := by
  ext a k
  simp [truncation_jetCoord, apply_ite (map φ)]

@[simp]
theorem map_truncation (φ : A →ₐ[R] A') (h : n ≤ n') (x : HasseSchmidtAlgebra R A n) :
    map φ (truncation h x) = truncation h (map φ x) :=
  AlgHom.congr_fun (map_comp_truncation φ h) x

end HasseSchmidtAlgebra

/-! ### Jets -/

namespace JetAlgebra

open HasseSchmidtAlgebra HasseSchmidtDerivation

variable (A) (m : ℕ) (T : Type*) [CommRing T] [Algebra R T]

/-- **The universal property of the jet algebra** (Vojta, Corollary 1.8): `R`-algebra maps
`g : JetAlgebra R A m → T` are the `T[u]/(u^{m+1})`-points of `Spec A`, the map `g` giving the
point `a ↦ ∑_{k ≤ m} g (a⁽ᵏ⁾) uᵏ`. -/
noncomputable def homEquiv :
    (JetAlgebra R A m →ₐ[R] T) ≃ (A →ₐ[R] AdjoinRoot (Polynomial.X ^ (m + 1) : T[X])) :=
  (HasseSchmidtAlgebra.homEquiv R A m T).trans equivAlgHomAdjoinRoot

variable {R A m T}

@[simp]
theorem homEquiv_apply (g : JetAlgebra R A m →ₐ[R] T) (a : A) :
    homEquiv R A m T g a = ∑ k ∈ Finset.range (m + 1),
      algebraMap T (AdjoinRoot (Polynomial.X ^ (m + 1) : T[X])) (g (jetCoord R m a k)) *
        AdjoinRoot.root _ ^ k := by
  simp [homEquiv]

/-- The jet algebra map classifying a `T[u]/(u^{m+1})`-point `φ` of `Spec A` sends `a⁽ᵏ⁾` to the
coefficient of `uᵏ` in `φ a`. -/
@[simp]
theorem homEquiv_symm_apply_jetCoord (φ : A →ₐ[R] AdjoinRoot (Polynomial.X ^ (m + 1) : T[X]))
    (a : A) (k : ℕ) : (homEquiv R A m T).symm φ (jetCoord R m a k) =
      (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (m + 1)) (φ a)).coeff k := by
  simp [homEquiv]

/-- `TauCeti.JetAlgebra.homEquiv` is natural in the source. -/
theorem homEquiv_comp_map {A' : Type*} [CommSemiring A'] [Algebra R A']
    (g : JetAlgebra R A' m →ₐ[R] T) (φ : A →ₐ[R] A') :
    homEquiv R A m T (g.comp (map φ)) = (homEquiv R A' m T g).comp φ := by
  simp only [homEquiv, Equiv.trans_apply, HasseSchmidtAlgebra.homEquiv_comp_map,
    equivAlgHomAdjoinRoot_compAlgHom]

/-- `TauCeti.JetAlgebra.homEquiv` is natural in the target: post-composing with `h : T →ₐ[R] T'`
corresponds to applying `h` to the coefficients of the point. -/
theorem homEquiv_comp_apply {T' : Type*} [CommRing T'] [Algebra R T']
    (g : JetAlgebra R A m →ₐ[R] T) (h : T →ₐ[R] T') (a : A) :
    homEquiv R A m T' (h.comp g) a =
      AdjoinRoot.map (h : T →+* T') (Polynomial.X ^ (m + 1)) (Polynomial.X ^ (m + 1)) (by simp)
        (homEquiv R A m T g a) := by
  simp only [homEquiv, Equiv.trans_apply, HasseSchmidtAlgebra.homEquiv_comp,
    equivAlgHomAdjoinRoot_compHasseSchmidtDerivation_apply]

section Zero

variable (R) (S : Type*) [CommRing S] [Algebra R S]

/-- **The jet algebra of order zero of `S` is `S`**: `a⁽⁰⁾ ↦ a`, the jets of order zero of `Spec S`
being its points. -/
noncomputable def zeroAlgEquiv : JetAlgebra R S 0 ≃ₐ[R] S :=
  AlgEquiv.ofAlgHom
    ((HasseSchmidtAlgebra.homEquiv R S _ S).symm
      ((equivAlgHom.symm (AlgHom.id R S)).restrict Nat.cast_zero.le))
    (universalDerivation R S _).zerothAlgHom
    (AlgHom.ext fun a ↦ by simp)
    (HasseSchmidtAlgebra.hom_ext fun a k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [HasseSchmidtAlgebra.jetCoord_eq_zero_of_lt (by exact_mod_cast hk), map_zero,
          map_zero])

variable {R S}

@[simp]
theorem zeroAlgEquiv_jetCoord_zero (a : S) : zeroAlgEquiv R S (jetCoord R (0 : ℕ) a 0) = a := by
  simp [zeroAlgEquiv]

@[simp]
theorem zeroAlgEquiv_symm_apply (a : S) : (zeroAlgEquiv R S).symm a = jetCoord R (0 : ℕ) a 0 := by
  simp [zeroAlgEquiv]

end Zero

end JetAlgebra

/-! ### Arcs -/

namespace ArcAlgebra

open HasseSchmidtAlgebra HasseSchmidtDerivation

variable (A) (T : Type*) [CommRing T] [Algebra R T]

/-- **The universal property of the arc algebra** (Vojta, Corollary 1.8 with `m = ∞`):
`R`-algebra maps `g : ArcAlgebra R A → T` are the `T⟦u⟧`-points of `Spec A`, the map `g` giving
the point whose `k`-th coefficient at `a` is `g (a⁽ᵏ⁾)`. -/
noncomputable def homEquiv : (ArcAlgebra R A →ₐ[R] T) ≃ (A →ₐ[R] PowerSeries T) :=
  (HasseSchmidtAlgebra.homEquiv R A ⊤ T).trans equivAlgHomPowerSeries

variable {R A T}

@[simp]
theorem coeff_homEquiv_apply (g : ArcAlgebra R A →ₐ[R] T) (a : A) (k : ℕ) :
    PowerSeries.coeff k (homEquiv R A T g a) = g (jetCoord R ⊤ a k) := by
  simp [homEquiv]

@[simp]
theorem homEquiv_symm_apply_jetCoord (φ : A →ₐ[R] PowerSeries T) (a : A) (k : ℕ) :
    (homEquiv R A T).symm φ (jetCoord R ⊤ a k) = PowerSeries.coeff k (φ a) := by
  simp [homEquiv]

/-- `TauCeti.ArcAlgebra.homEquiv` is natural in the source. -/
theorem homEquiv_comp_map {A' : Type*} [CommSemiring A'] [Algebra R A']
    (g : ArcAlgebra R A' →ₐ[R] T) (φ : A →ₐ[R] A') :
    homEquiv R A T (g.comp (map φ)) = (homEquiv R A' T g).comp φ := by
  ext; simp

/-- `TauCeti.ArcAlgebra.homEquiv` is natural in the target: post-composing with `h : T →ₐ[R] T'`
corresponds to applying `h` to the coefficients of the arc. -/
theorem homEquiv_comp {T' : Type*} [CommRing T'] [Algebra R T'] (g : ArcAlgebra R A →ₐ[R] T)
    (h : T →ₐ[R] T') :
    homEquiv R A T' (h.comp g) = (PowerSeries.mapAlgHom h).comp (homEquiv R A T g) := by
  ext; simp [PowerSeries.mapAlgHom_apply]

end ArcAlgebra

namespace JetAlgebra

open HasseSchmidtAlgebra

variable {R} {T : Type*} [CommRing T] [Algebra R T]
variable {m m' : ℕ}

-- Match the proof carried by truncation directly and simplify before homEquiv_apply
-- expands a jet into a sum.
/-- On points, truncation is reduction modulo the smaller power of the variable. -/
@[simp high]
theorem homEquiv_comp_truncation_apply (g : JetAlgebra R A m' →ₐ[R] T)
    (h : (m : ℕ∞) ≤ (m' : ℕ∞)) (a : A) :
    homEquiv R A m T (g.comp (truncation h)) a =
      AdjoinRoot.algHomOfDvd T (Polynomial.X ^ (m' + 1) : T[X]) (Polynomial.X ^ (m + 1))
        (pow_dvd_pow _ (Nat.succ_le_succ (Nat.cast_le.mp h))) (homEquiv R A m' T g a) := by
  have he (i : ℕ) (f : JetAlgebra R A i →ₐ[R] T) : homEquiv R A i T f a =
      HasseSchmidtDerivation.equivAlgHomAdjoinRoot
        (HasseSchmidtAlgebra.homEquiv R A i T f) a := by simp
  rw [he, he, homEquiv_comp_truncation,
    HasseSchmidtDerivation.equivAlgHomAdjoinRoot_restrict_apply _ (Nat.cast_le.mp h)]

/-- On arc points, restriction to order `m` takes the power series jet modulo `u^(m+1)`. -/
@[simp high]
theorem homEquiv_comp_truncation_top_apply (g : ArcAlgebra R A →ₐ[R] T) (m : ℕ) (a : A) :
    homEquiv R A m T (g.comp (truncation le_top)) a =
      PowerSeries.jet T (m + 1) (ArcAlgebra.homEquiv R A T g a) := by
  have he : ArcAlgebra.homEquiv R A T g = HasseSchmidtDerivation.equivAlgHomPowerSeries
      (HasseSchmidtAlgebra.homEquiv R A ⊤ T g) := by ext; simp
  rw [he, ← HasseSchmidtDerivation.equivAlgHomAdjoinRoot_restrict_top_apply,
    ← homEquiv_comp_truncation]
  simp [truncation_jetCoord, apply_ite g]

end JetAlgebra

end TauCeti

end
