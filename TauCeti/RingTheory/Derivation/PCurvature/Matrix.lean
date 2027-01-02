/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Matrix.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.RankOne

/-!
# The `p`-curvature of a connection on a free module

On the free module `ι → A` with `ι` finite, a Kähler-valued connection is determined along a
derivation `D` by its connection matrix `Γ(D)`, whose `j`-th column is `∇_D e_j`
(`TauCeti.ModuleConnection.connectionMatrix`): the covariant derivative is `∇_D v = D v + Γ(D) v`
(`TauCeti.ModuleConnection.evalDerivation_apply_eq_add_mulVec`). Its `p`-curvature
`ψ(D) = (∇_D) ^ p - ∇_{D^[p]}` is `A`-linear, and its matrix is `Γ_p(D) - Γ(D^[p])`. Here
`Γ_k(D)` is the matrix whose `j`-th column is `(∇_D) ^ k e_j`, computed by the recursion
`Γ_0 = 1`, `Γ_{k + 1} = D(Γ_k) + Γ(D) Γ_k` with `D` applied entrywise
(`Derivation.iteratedConnectionMatrix`, `TauCeti.ModuleConnection.pCurvature_eq_toLin'`).
In general `Γ_k(D)` is not the matrix of `(∇_D) ^ k`, which need not be `A`-linear; the formula
holds because `ψ(D)` is `A`-linear, hence determined by its values on the `e_j`.
This is how the `p`-curvature of an explicit system of linear differential equations is computed.

In rank one, the connection on `A` acts along `D` as `D + ω(D)` with `ω(D) = ∇_D 1`
(`TauCeti.ModuleConnection.evalDerivation_eq_add_mulLeft`), and Jacobson's formula in rank one
(`Derivation.rankOne_pCurvature_eq`) turns the `p`-curvature into multiplication by
`ω(D) ^ p + D^[p - 1] (ω(D)) - ω(D^[p])` (`TauCeti.ModuleConnection.pCurvature_eq_mulLeft`).

## Main statements

* `TauCeti.ModuleConnection.pCurvature_eq_toLin'`: the matrix formula
  `ψ(D) = Γ_p(D) - Γ(D^[p])`.
* `TauCeti.ModuleConnection.pCurvature_eq_zero_iff_iteratedConnectionMatrix_eq`: `ψ(D) = 0` if
  and only if `Γ_p(D) = Γ(D^[p])`.
* `TauCeti.ModuleConnection.prod_pCurvature_eq_toLin'`,
  `TauCeti.ModuleConnection.prod_pCurvature_eq_zero_iff`: matrix formula and vanishing criterion
  for finite products of `p`-curvatures.
* `TauCeti.ModuleConnection.pCurvature_eq_mulLeft`: the `p`-curvature of a connection on `A`
  is multiplication by `ω(D) ^ p + D^[p - 1] (ω(D)) - ω(D^[p])` (Jacobson's identity,
  Katz 1972, (7.1.2.3)).
* `TauCeti.ModuleConnection.pCurvature_rankOneConnection_apply`: the specialization to
  `Derivation.rankOneConnection`.
* `KaehlerDifferential.pCurvature_rankOneConnection_eq_zero_iff`,
  `KaehlerDifferential.pCurvature_rankOneConnection_add`: its vanishing criterion and its
  additivity in the form `ω`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §5.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, §7.1.
-/

public section

open scoped Matrix

namespace TauCeti.ModuleConnection

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section Matrix

variable {ι : Type*} [DecidableEq ι] (c : ModuleConnection (KaehlerDifferential.D R A) (ι → A))

/-- The connection matrix `Γ(D)` of a connection on the free module `ι → A` along the derivation
`D`: its `j`-th column is the covariant derivative `∇_D e_j` of the `j`-th standard basis
vector. -/
noncomputable def connectionMatrix (D : Derivation R A A) : Matrix ι ι A :=
  Matrix.of fun i j ↦ c.evalDerivation D (Pi.single j 1) i

@[simp]
theorem connectionMatrix_apply (D : Derivation R A A) (i j : ι) :
    c.connectionMatrix D i j = c.evalDerivation D (Pi.single j 1) i :=
  (rfl)

@[simp]
theorem connectionMatrix_add (D E : Derivation R A A) :
    c.connectionMatrix (D + E) = c.connectionMatrix D + c.connectionMatrix E := by
  ext i j
  simp

@[simp]
theorem connectionMatrix_smul (a : A) (D : Derivation R A A) :
    c.connectionMatrix (a • D) = a • c.connectionMatrix D := by
  ext i j
  simp

variable [Fintype ι]

/-- On the free module `ι → A`, the covariant derivative along `D` is the entrywise derivative
plus the connection matrix: `∇_D v = D v + Γ(D) v`. -/
theorem evalDerivation_apply_eq_add_mulVec (D : Derivation R A A) (v : ι → A) :
    c.evalDerivation D v = (fun i ↦ D (v i)) + c.connectionMatrix D *ᵥ v := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm]

/-- The `k`-th power of the covariant derivative along `D` sends the `j`-th standard basis vector
to the `j`-th column of the matrix `Γ_k(D)` defined by `Γ_0 = 1` and
`Γ_{k + 1} = D(Γ_k) + Γ(D) Γ_k`. -/
theorem evalDerivation_pow_apply_single_one (D : Derivation R A A) (k : ℕ) (j : ι) :
    (c.evalDerivation D ^ k) (Pi.single j 1) =
      (D.iteratedConnectionMatrix (c.connectionMatrix D) k).col j := by
  rw [FunLike.coe_pow_eq_iterate]
  exact D.iterate_apply_single_one_eq_col (c.evalDerivation_apply_eq_add_mulVec D) k j

/-- **The matrix formula for the `p`-curvature.** On the free module `ι → A`, the `p`-curvature
along `D` is the matrix `Γ_p(D) - Γ(D^[p])`, where `Γ_k(D)` is defined by `Γ_0 = 1` and
`Γ_{k + 1} = D(Γ_k) + Γ(D) Γ_k` with `D` applied entrywise. -/
theorem pCurvature_eq_toLin' (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    c.pCurvature p D = Matrix.toLin'
      (D.iteratedConnectionMatrix (c.connectionMatrix D) p - c.connectionMatrix (D.pPow p)) := by
  ext j i
  simp [evalDerivation_pow_apply_single_one]

/-- On the free module `ι → A`, the `p`-curvature along `D` vanishes exactly when
`Γ_p(D) = Γ(D^[p])`. -/
theorem pCurvature_eq_zero_iff_iteratedConnectionMatrix_eq (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    c.pCurvature p D = 0 ↔
      D.iteratedConnectionMatrix (c.connectionMatrix D) p = c.connectionMatrix (D.pPow p) := by
  rw [pCurvature_eq_toLin', LinearEquiv.map_eq_zero_iff, sub_eq_zero]

/-- On the free module `ι → A`, a finite product of `p`-curvatures is the linear map of the
product of the matrices `Γ_p(D) - Γ(D^[p])`. -/
theorem prod_pCurvature_eq_toLin' (p : ℕ) [ExpChar A p] (L : List (Derivation R A A)) :
    (L.map (c.pCurvature p)).prod = Matrix.toLin'
      (L.map fun D ↦ D.iteratedConnectionMatrix (c.connectionMatrix D) p -
        c.connectionMatrix (D.pPow p)).prod := by
  have h : c.pCurvature p = (Matrix.toLinAlgEquiv' (R := A) (n := ι)) ∘
      fun D ↦ D.iteratedConnectionMatrix (c.connectionMatrix D) p -
        c.connectionMatrix (D.pPow p) :=
    funext (c.pCurvature_eq_toLin' p)
  -- `Matrix.toLinAlgEquiv'` agrees definitionally with `Matrix.toLin'`.
  rw [h]
  exact List.prod_map_hom L
    (fun D ↦ D.iteratedConnectionMatrix (c.connectionMatrix D) p -
      c.connectionMatrix (D.pPow p))
    (Matrix.toLinAlgEquiv' (R := A) (n := ι))

/-- On the free module `ι → A`, a finite product of `p`-curvatures vanishes iff the product of the
corresponding `p`-curvature matrices vanishes. -/
theorem prod_pCurvature_eq_zero_iff (p : ℕ) [ExpChar A p] (L : List (Derivation R A A)) :
    (L.map (c.pCurvature p)).prod = 0 ↔
      (L.map fun D ↦ D.iteratedConnectionMatrix (c.connectionMatrix D) p -
        c.connectionMatrix (D.pPow p)).prod = 0 := by
  rw [prod_pCurvature_eq_toLin', LinearEquiv.map_eq_zero_iff]

end Matrix

section RankOne

variable (c : ModuleConnection (KaehlerDifferential.D R A) A)

/-- A connection on `A` acts along `D` as `D + ω(D)`, where `ω(D) = ∇_D 1` and `ω(D)` stands for
multiplication by it. -/
theorem evalDerivation_eq_add_mulLeft (D : Derivation R A A) :
    c.evalDerivation D = D.toLinearMap + LinearMap.mulLeft R (c.evalDerivation D 1) := by
  ext b
  simpa [mul_comm, add_comm] using c.evalDerivation_leibniz D b 1

/-- **The `p`-curvature of a connection on `A`.** In characteristic `p`, the `p`-curvature along
`D` of a connection on `A` is multiplication by `ω(D) ^ p + D^[p - 1] (ω(D)) - ω(D^[p])`, where
`ω(D) = ∇_D 1`. -/
theorem pCurvature_eq_mulLeft (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) :
    c.pCurvature p D = LinearMap.mulLeft A
      (c.evalDerivation D 1 ^ p + D^[p - 1] (c.evalDerivation D 1) -
        c.evalDerivation (D.pPow p) 1) := by
  apply LinearMap.restrictScalars_injective R
  rw [pCurvature_restrictScalars]
  conv_lhs => rw [c.evalDerivation_eq_add_mulLeft D, c.evalDerivation_eq_add_mulLeft (D.pPow p),
    Derivation.rankOne_pCurvature_eq]
  ext b
  simp

/-- In prime characteristic `p`, the `p`-curvature of
`(KaehlerDifferential.D R A).rankOneConnection ω` along `D` is multiplication by
`(ω D) ^ p + D^[p - 1] (ω D) - ω (D^[p])`, specializing `ModuleConnection.pCurvature_eq_mulLeft`
(the Jacobson-type explicit formula, Katz 1972, (7.1.2.3)). -/
theorem pCurvature_rankOneConnection_apply (p : ℕ) [Fact p.Prime] [CharP A p]
    (ω : Ω[A⁄R]) (D : Derivation R A A) (a : A) :
    ((KaehlerDifferential.D R A).rankOneConnection ω).pCurvature p D a =
      (D.liftKaehlerDifferential ω ^ p + D^[p - 1] (D.liftKaehlerDifferential ω) -
        (D.pPow p).liftKaehlerDifferential ω) * a := by
  rw [pCurvature_eq_mulLeft]
  simp only [evalDerivation_rankOneConnection, LinearMap.mulLeft_apply, LinearMap.add_apply,
    Derivation.coeFn_coe, Derivation.map_one_eq_zero, zero_add, mul_one]

/-- The `p`-curvature of `(KaehlerDifferential.D R A).rankOneConnection ω` along `D` vanishes if and
only if `ω(D) ^ p + D^[p - 1] (ω(D)) = ω(D^[p])`. -/
theorem _root_.KaehlerDifferential.pCurvature_rankOneConnection_eq_zero_iff (ω : Ω[A⁄R]) (p : ℕ)
    [Fact p.Prime] [CharP A p] (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection ω).pCurvature p D = 0 ↔
      D.liftKaehlerDifferential ω ^ p + D^[p - 1] (D.liftKaehlerDifferential ω) =
        (D.pPow p).liftKaehlerDifferential ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.ext fun a ↦ ?_⟩
  · simpa only [pCurvature_rankOneConnection_apply, mul_one, LinearMap.zero_apply, sub_eq_zero]
      using LinearMap.congr_fun h 1
  · rw [pCurvature_rankOneConnection_apply, h, sub_self, zero_mul, LinearMap.zero_apply]

/-- The `p`-curvature of a rank-one connection is additive in the form `ω`. -/
@[simp]
theorem _root_.KaehlerDifferential.pCurvature_rankOneConnection_add (ω₁ ω₂ : Ω[A⁄R]) (p : ℕ)
    [ExpChar A p] (D : Derivation R A A) :
    ((KaehlerDifferential.D R A).rankOneConnection (ω₁ + ω₂)).pCurvature p D =
      ((KaehlerDifferential.D R A).rankOneConnection ω₁).pCurvature p D +
        ((KaehlerDifferential.D R A).rankOneConnection ω₂).pCurvature p D := by
  rcases expChar_is_prime_or_one A p with hp | rfl
  · have := Fact.mk hp
    have : CharP A p := (expChar_prime_iff A hp).mp ‹_›
    refine LinearMap.ext fun a ↦ ?_
    simp only [LinearMap.add_apply, pCurvature_rankOneConnection_apply, map_add, add_pow_char,
      iterate_map_add]
    ring
  · simp only [pCurvature_one, add_zero]

end RankOne

end TauCeti.ModuleConnection
