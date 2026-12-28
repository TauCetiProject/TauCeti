/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.WittenTheta
public import TauCeti.Topology.KTheory.Conjugate
public import TauCeti.Topology.KTheory.ExteriorPower

/-!
# The series `Θ_q` in topological `K⁰`

For a class `V` in the topological K-theory `K⁰(X)` of a space `X`, this file defines the power
series in `q`

`Θ_q(V) = ∏_{n ≥ 1} σ_{qⁿ}(V - rank V)`

with coefficients in `K⁰(X)`, where `σ_t = λ_{-t}⁻¹` is the symmetric-power series of the exterior
pre-λ structure on `K⁰(X)` (`TauCeti.TopologicalKZero.exteriorLambda`) and `rank V` is the class
of the trivial bundle of the same, locally constant, rank. For the tangent bundle `T M` of a
closed Spin manifold of dimension `4k`, the `qⁿ`-coefficient of `Θ_q(T_ℂ M)`, where
`T_ℂ M` is the complexification (`TauCeti.TopologicalKZero.complexify`), is the bundle by which the
Dirac operator is twisted in the `qⁿ`-coefficient of the Witten genus of `M`.

The series is the abstract series `TauCeti.PreLambdaStructure.wittenTheta` of the reduced class
`V - rank V`, so its `qᵐ`-coefficient is a finite expression in exterior powers of bundles
(`TauCeti.TopologicalKZero.coeff_wittenTheta_of_le`). Subtracting the rank makes it insensitive to
trivial summands (`TauCeti.TopologicalKZero.wittenTheta_add_trivialHom`). It turns sums into
products, commutes with pullback, and begins `1 + (V - rank V) q + O(q²)`.

For a complex line bundle `L`, the complexification of its underlying real plane bundle is
`L ⊕ conj L`. Let `φ : K⁰(X) →+* B` and `ψ : A⟦x⟧ →+* B` be ring homomorphisms with `φ` sending
`L` and its conjugate to the images under `ψ` of `eˣ` and `e⁻ˣ`. For the Chern character `φ` on a
finite-dimensional complex, `ψ` is evaluation at the nilpotent first Chern class of `L`. Then `φ`
carries `Θ_q` of that plane bundle to the image under `ψ` of the `q`-dependent part of the
characteristic series `Q(x, q)` of the Witten genus
(`TauCeti.TopologicalKZero.map_wittenTheta_complexify_realify_eq_map_wittenQProduct`).

## Main definitions

* `TauCeti.TopologicalKZero.wittenTheta`: the series `Θ_q(V) = ∏_{n ≥ 1} σ_{qⁿ}(V - rank V)`.

## Main results

* `TauCeti.TopologicalKZero.coeff_wittenTheta_of_le`: the `qᵐ`-coefficient is that of the product
  of the first `M` factors, for any `M ≥ m`.
* `TauCeti.TopologicalKZero.coeff_one_wittenTheta`: `Θ_q(V) = 1 + (V - rank V) q + O(q²)`.
* `TauCeti.TopologicalKZero.wittenTheta_add`: `Θ_q(V + W) = Θ_q(V) Θ_q(W)`.
* `TauCeti.TopologicalKZero.wittenTheta_trivialHom`: trivial bundles have `Θ_q = 1`.
* `TauCeti.TopologicalKZero.map_pullbackRingHom_wittenTheta`: `f* Θ_q(V) = Θ_q(f* V)`.
* `TauCeti.TopologicalKZero.wittenTheta_complexify`: for a real class `V`, `Θ_q(V_ℂ)` is the
  series of `V_ℂ - rank V`.
* `TauCeti.TopologicalKZero.map_wittenTheta_complexify_realify_eq_map_wittenQProduct`: the
  comparison
  with the characteristic series of the Witten genus on a complex line bundle.

## References

* E. Witten, *The index of the Dirac operator in loop space*, in *Elliptic Curves and Modular
  Forms in Algebraic Topology*, Lecture Notes in Math. 1326, Springer (1988), 161–181.
* D. Zagier, *Note on the Landweber–Stong elliptic genus*, ibid., 216–224.
-/

public section

namespace TauCeti.TopologicalKZero

open Finset PowerSeries

universe u w

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- **The series `Θ_q(V) = ∏_{n ≥ 1} σ_{qⁿ}(V - rank V)`** of a class `V` of `K⁰(X)`: the series
`TauCeti.PreLambdaStructure.wittenTheta` of the exterior pre-λ structure, applied to `V` minus the
class of the trivial bundle of the rank of `V`. -/
noncomputable def wittenTheta (a : TopologicalKZero 𝕜 X) : PowerSeries (TopologicalKZero 𝕜 X) :=
  (exteriorLambda 𝕜 X).wittenTheta (a - trivialHom 𝕜 X (rankHom 𝕜 X a))

/-- `Θ_q(V)` is the series `TauCeti.PreLambdaStructure.wittenTheta` of `V - rank V`. -/
theorem wittenTheta_def (a : TopologicalKZero 𝕜 X) :
    wittenTheta a = (exteriorLambda 𝕜 X).wittenTheta (a - trivialHom 𝕜 X (rankHom 𝕜 X a)) :=
  (rfl)

/-- **Coefficientwise finiteness**: the `qᵐ`-coefficient of `Θ_q(V)` is that of the product of the
first `M` factors `σ_{qⁿ}(V - rank V)`, `1 ≤ n ≤ M`, for any `M ≥ m`. -/
theorem coeff_wittenTheta_of_le {m M : ℕ} (h : m ≤ M) (a : TopologicalKZero 𝕜 X) :
    coeff m (wittenTheta a) = coeff m (∏ n ∈ range M, expand (n + 1) n.succ_ne_zero
      ((exteriorLambda 𝕜 X).symSeries (a - trivialHom 𝕜 X (rankHom 𝕜 X a)))) :=
  (exteriorLambda 𝕜 X).coeff_wittenTheta_of_le h _

/-- `Θ_q(V)` has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_wittenTheta (a : TopologicalKZero 𝕜 X) :
    constantCoeff (wittenTheta a) = 1 :=
  (exteriorLambda 𝕜 X).constantCoeff_wittenTheta _

/-- The linear coefficient: `Θ_q(V) = 1 + (V - rank V) q + O(q²)`. -/
@[simp]
theorem coeff_one_wittenTheta (a : TopologicalKZero 𝕜 X) :
    coeff 1 (wittenTheta a) = a - trivialHom 𝕜 X (rankHom 𝕜 X a) :=
  (exteriorLambda 𝕜 X).coeff_one_wittenTheta _

/-- `Θ_q(V)` is a unit of `K⁰(X)⟦q⟧`. -/
theorem isUnit_wittenTheta (a : TopologicalKZero 𝕜 X) : IsUnit (wittenTheta a) :=
  (exteriorLambda 𝕜 X).isUnit_wittenTheta _

/-! ### Trivial bundles -/

/-- Trivial bundles have `Θ_q = 1`: the class of a trivial bundle is its own rank. -/
@[simp]
theorem wittenTheta_trivialHom (r : LocallyConstant X ℤ) : wittenTheta (trivialHom 𝕜 X r) = 1 := by
  rw [wittenTheta_def, rankHom_trivialHom, sub_self, PreLambdaStructure.wittenTheta_zero]

/-- The class of the trivial bundle of rank `n` has `Θ_q = 1`. -/
@[simp]
theorem wittenTheta_intCast (n : ℤ) : wittenTheta (n : TopologicalKZero 𝕜 X) = 1 := by
  rw [← trivialHom_intCast, wittenTheta_trivialHom]

@[simp]
theorem wittenTheta_natCast (n : ℕ) : wittenTheta (n : TopologicalKZero 𝕜 X) = 1 := by
  exact_mod_cast wittenTheta_intCast (𝕜 := 𝕜) (X := X) n

@[simp]
theorem wittenTheta_zero : wittenTheta (0 : TopologicalKZero 𝕜 X) = 1 := by
  exact_mod_cast wittenTheta_natCast (𝕜 := 𝕜) (X := X) 0

@[simp]
theorem wittenTheta_one : wittenTheta (1 : TopologicalKZero 𝕜 X) = 1 := by
  exact_mod_cast wittenTheta_natCast (𝕜 := 𝕜) (X := X) 1

@[simp]
theorem wittenTheta_ofNat (n : ℕ) [n.AtLeastTwo] :
    wittenTheta (ofNat(n) : TopologicalKZero 𝕜 X) = 1 :=
  wittenTheta_natCast n

/-- The class of the trivial bundle of locally constant rank `r` has `Θ_q = 1`. -/
@[simp]
theorem wittenTheta_of_trivial (r : LocallyConstant X ℕ) :
    wittenTheta (SplitK0.of (FiniteRankAtlas.trivial 𝕜 X r) : TopologicalKZero 𝕜 X) = 1 := by
  rw [← trivialHom_map_natCast, wittenTheta_trivialHom]

/-! ### Sums -/

/-- The sum law: `Θ_q(V + W) = Θ_q(V) Θ_q(W)`. -/
theorem wittenTheta_add (a b : TopologicalKZero 𝕜 X) :
    wittenTheta (a + b) = wittenTheta a * wittenTheta b := by
  rw [wittenTheta_def, wittenTheta_def, wittenTheta_def,
    ← PreLambdaStructure.wittenTheta_add, map_add, map_add]
  congr 1
  abel

/-- Trivial summands do not change `Θ_q`. -/
@[simp]
theorem wittenTheta_add_trivialHom (a : TopologicalKZero 𝕜 X) (r : LocallyConstant X ℤ) :
    wittenTheta (a + trivialHom 𝕜 X r) = wittenTheta a := by
  rw [wittenTheta_add, wittenTheta_trivialHom, mul_one]

/-- Trivial summands do not change `Θ_q`. -/
@[simp]
theorem wittenTheta_trivialHom_add (r : LocallyConstant X ℤ) (a : TopologicalKZero 𝕜 X) :
    wittenTheta (trivialHom 𝕜 X r + a) = wittenTheta a := by
  rw [add_comm, wittenTheta_add_trivialHom]

/-! The trivial summands of constant rank, in the simp normal forms of their classes. -/

@[simp]
theorem wittenTheta_add_intCast (a : TopologicalKZero 𝕜 X) (n : ℤ) :
    wittenTheta (a + (n : TopologicalKZero 𝕜 X)) = wittenTheta a := by
  rw [wittenTheta_add, wittenTheta_intCast, mul_one]

@[simp]
theorem wittenTheta_intCast_add (n : ℤ) (a : TopologicalKZero 𝕜 X) :
    wittenTheta ((n : TopologicalKZero 𝕜 X) + a) = wittenTheta a := by
  rw [add_comm, wittenTheta_add_intCast]

@[simp]
theorem wittenTheta_add_natCast (a : TopologicalKZero 𝕜 X) (n : ℕ) :
    wittenTheta (a + (n : TopologicalKZero 𝕜 X)) = wittenTheta a := by
  rw [wittenTheta_add, wittenTheta_natCast, mul_one]

@[simp]
theorem wittenTheta_natCast_add (n : ℕ) (a : TopologicalKZero 𝕜 X) :
    wittenTheta ((n : TopologicalKZero 𝕜 X) + a) = wittenTheta a := by
  rw [add_comm, wittenTheta_add_natCast]

@[simp]
theorem wittenTheta_add_one (a : TopologicalKZero 𝕜 X) : wittenTheta (a + 1) = wittenTheta a := by
  rw [wittenTheta_add, wittenTheta_one, mul_one]

@[simp]
theorem wittenTheta_one_add (a : TopologicalKZero 𝕜 X) : wittenTheta (1 + a) = wittenTheta a := by
  rw [add_comm, wittenTheta_add_one]

@[simp]
theorem wittenTheta_add_ofNat (a : TopologicalKZero 𝕜 X) (n : ℕ) [n.AtLeastTwo] :
    wittenTheta (a + ofNat(n)) = wittenTheta a := by
  rw [wittenTheta_add, wittenTheta_ofNat, mul_one]

@[simp]
theorem wittenTheta_ofNat_add (n : ℕ) [n.AtLeastTwo] (a : TopologicalKZero 𝕜 X) :
    wittenTheta (ofNat(n) + a) = wittenTheta a := by
  rw [add_comm, wittenTheta_add_ofNat]

@[simp]
theorem wittenTheta_add_of_trivial (a : TopologicalKZero 𝕜 X) (r : LocallyConstant X ℕ) :
    wittenTheta (a + SplitK0.of (FiniteRankAtlas.trivial 𝕜 X r)) = wittenTheta a := by
  rw [wittenTheta_add, wittenTheta_of_trivial, mul_one]

@[simp]
theorem wittenTheta_of_trivial_add (r : LocallyConstant X ℕ) (a : TopologicalKZero 𝕜 X) :
    wittenTheta (SplitK0.of (FiniteRankAtlas.trivial 𝕜 X r) + a) = wittenTheta a := by
  rw [add_comm, wittenTheta_add_of_trivial]

/-! Subtracting a trivial class, such as passing to the reduced class `V - rank V`, does not
change `Θ_q` either. -/

@[simp]
theorem wittenTheta_sub_trivialHom (a : TopologicalKZero 𝕜 X) (r : LocallyConstant X ℤ) :
    wittenTheta (a - trivialHom 𝕜 X r) = wittenTheta a := by
  rw [sub_eq_add_neg, ← map_neg, wittenTheta_add_trivialHom]

@[simp]
theorem wittenTheta_sub_intCast (a : TopologicalKZero 𝕜 X) (n : ℤ) :
    wittenTheta (a - (n : TopologicalKZero 𝕜 X)) = wittenTheta a := by
  rw [← trivialHom_intCast, wittenTheta_sub_trivialHom]

@[simp]
theorem wittenTheta_sub_natCast (a : TopologicalKZero 𝕜 X) (n : ℕ) :
    wittenTheta (a - (n : TopologicalKZero 𝕜 X)) = wittenTheta a := by
  exact_mod_cast wittenTheta_sub_intCast a n

@[simp]
theorem wittenTheta_sub_one (a : TopologicalKZero 𝕜 X) : wittenTheta (a - 1) = wittenTheta a := by
  exact_mod_cast wittenTheta_sub_natCast a 1

@[simp]
theorem wittenTheta_sub_ofNat (a : TopologicalKZero 𝕜 X) (n : ℕ) [n.AtLeastTwo] :
    wittenTheta (a - ofNat(n)) = wittenTheta a :=
  wittenTheta_sub_natCast a n

@[simp]
theorem wittenTheta_sub_of_trivial (a : TopologicalKZero 𝕜 X) (r : LocallyConstant X ℕ) :
    wittenTheta (a - SplitK0.of (FiniteRankAtlas.trivial 𝕜 X r)) = wittenTheta a := by
  rw [← trivialHom_map_natCast, wittenTheta_sub_trivialHom]

/-- The finite sum law: `Θ_q(∑ᵢ Vᵢ) = ∏ᵢ Θ_q(Vᵢ)`. -/
theorem wittenTheta_sum {ι : Type*} (s : Finset ι) (f : ι → TopologicalKZero 𝕜 X) :
    wittenTheta (∑ i ∈ s, f i) = ∏ i ∈ s, wittenTheta (f i) := by
  induction s using Finset.cons_induction with
  | empty => rw [sum_empty, prod_empty, wittenTheta_zero]
  | cons i s hi ih => rw [sum_cons, prod_cons, wittenTheta_add, ih]

/-- `Θ_q(n V) = Θ_q(V)ⁿ`. -/
theorem wittenTheta_nsmul (n : ℕ) (a : TopologicalKZero 𝕜 X) :
    wittenTheta (n • a) = wittenTheta a ^ n := by
  rw [wittenTheta_def, wittenTheta_def, map_nsmul, map_nsmul, ← nsmul_sub,
    PreLambdaStructure.wittenTheta_nsmul]

/-- `Θ_q(-V)` is the inverse of `Θ_q(V)`. -/
theorem wittenTheta_neg_mul (a : TopologicalKZero 𝕜 X) :
    wittenTheta (-a) * wittenTheta a = 1 := by
  rw [← wittenTheta_add, neg_add_cancel, wittenTheta_zero]

/-- `Θ_q(V)` is the inverse of `Θ_q(-V)`. -/
theorem wittenTheta_mul_neg (a : TopologicalKZero 𝕜 X) :
    wittenTheta a * wittenTheta (-a) = 1 := by
  rw [mul_comm, wittenTheta_neg_mul]

/-! ### Pullback -/

/-- **Naturality**: pullback along `f` carries `Θ_q(V)` to `Θ_q(f* V)`. -/
@[simp]
theorem map_pullbackRingHom_wittenTheta {Y : Type w} [TopologicalSpace Y] (f : C(X, Y))
    (a : TopologicalKZero 𝕜 Y) :
    PowerSeries.map (pullbackRingHom 𝕜 f) (wittenTheta a) = wittenTheta (pullback 𝕜 f a) := by
  have h := (pullbackLambdaHom 𝕜 f).map_wittenTheta (a - trivialHom 𝕜 Y (rankHom 𝕜 Y a))
  rw [coe_pullbackLambdaHom, map_sub, pullback_trivialHom, ← rankHom_pullback] at h
  rw [wittenTheta_def, wittenTheta_def, ← h]
  congr 2
  exact RingHom.ext fun b ↦ by simp [pullbackRingHom_apply]

/-! ### Complexification and complex line bundles -/

/-- For a real class `V`, `Θ_q(V_ℂ)` is the series of `V_ℂ - rank V`: the series
`∏_{n ≥ 1} σ_{qⁿ}(V_ℂ - rank V)` twisting the Witten genus. -/
theorem wittenTheta_complexify (a : TopologicalKZero ℝ X) :
    wittenTheta (complexify X a) =
      (exteriorLambda ℂ X).wittenTheta (complexify X a - trivialHom ℂ X (rankHom ℝ X a)) := by
  rw [wittenTheta_def, rankHom_complexify]

/-- **`Θ_q` of a complex line bundle as a real plane bundle.** Let `L` be a complex line bundle, and
let `φ : K⁰(X) →+* B` and `ψ : A⟦x⟧ →+* B` be ring homomorphisms with `φ L = ψ (eˣ)` and
`φ (conj L) = ψ (e⁻ˣ)`. For the Chern character `φ : K⁰(X) → H^{even}(X; ℚ)` on a
finite-dimensional complex, `ψ` is evaluation at the nilpotent first Chern class of `L`. Then `φ`
sends `Θ_q` of the complexification `L ⊕ conj L` of the underlying real plane bundle of `L` to the
image under `ψ` of `∏_{n ≥ 1} (1 - qⁿ)² / ((1 - qⁿ eˣ) (1 - qⁿ e⁻ˣ))`, the `q`-dependent part
`TauCeti.wittenQProduct A` of the characteristic series `Q(x, q)` of the Witten genus. -/
theorem map_wittenTheta_complexify_realify_eq_map_wittenQProduct {A B : Type*} [CommRing A]
    [Algebra ℚ A] [CommRing B] (φ : TopologicalKZero ℂ X →+* B) (ψ : PowerSeries A →+* B)
    {L : FiniteRankAtlas ℂ X} (hL : ∀ x, L.rank x = 1) (hφ : φ (SplitK0.of L) = ψ (exp A))
    (hφconj : φ (conjugate X (SplitK0.of L)) = ψ (rescale (-1) (exp A))) :
    PowerSeries.map φ (wittenTheta (complexify X (realify X (SplitK0.of L)))) =
      PowerSeries.map ψ (wittenQProduct A) := by
  have hrank : rankHom ℂ X (SplitK0.of L) = 1 :=
    LocallyConstant.ext fun x ↦ by simp [hL]
  have hconj : (exteriorLambda ℂ X).IsLine (conjugate X (SplitK0.of L)) := by
    rw [conjugate_of]
    refine isLine_exteriorLambda_of_rank_le_one fun x ↦ le_of_eq ?_
    have h := congrArg (· x) (rankHom_conjugate (SplitK0.of L))
    simp only [conjugate_of, rankHom_of_apply, hL] at h
    exact_mod_cast h
  rw [complexify_realify, wittenTheta_def, map_add, rankHom_conjugate, hrank, map_add,
    trivialHom_one, one_add_one_eq_two]
  exact PreLambdaStructure.map_wittenTheta_add_sub_two_eq_map_wittenQProduct φ ψ
    (isLine_exteriorLambda_of_rank_le_one fun x ↦ (hL x).le) hconj
    (isLine_exteriorLambda_one ℂ X) hφ hφconj

end TauCeti.TopologicalKZero
