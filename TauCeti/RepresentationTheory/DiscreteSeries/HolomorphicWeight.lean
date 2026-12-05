/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Holomorphic functions of a weight for `U(ε)`

Let `n` be a finite index type, `ε : n → ℤˣ` a sign vector with unitary group
`U(ε) = TauCeti.Fock.unitaryGroup ε`, `o : n → ℤ` an ordering of the indices, and
`u : Φ → n → ℤ` a family of weights indexed by a finite type `Φ`. This file sets up the
holomorphic-weight layer of the holomorphic discrete series of `U(ε)`:

* the sign and gap conditions `TauCeti.DiscreteSeries.IsPosFirstOrder ε o` (the indices of
  sign `+1` come first in the order `o`) and `TauCeti.DiscreteSeries.HasHolGap ε w γ` (a weight
  jumps by at least `γ` from the positive block to the negative block);
* holomorphic functions of weight `u`,
  `TauCeti.DiscreteSeries.IsHolOfWeight ε o u F`: a function `F` on `U(ε)^Φ` that extends to a
  function `F'` on tuples of matrices, analytic at every product `h * b` with `h ∈ U(ε)^Φ` and
  `b` a tuple of elements of the block triangular group `TauCeti.blockTriangularGroup ℂ o`,
  transforming by
  `F'(h * b) = (∏ τ, Matrix.diagChar (u τ) (b τ)) * F h`; an optional second sign vector `ε'`
  (default `1`, for which the restriction is vacuous) restricts the conditions to pairs
  `(h, b)` whose components are block diagonal for `ε'`;
* the minor quotients `TauCeti.DiscreteSeries.holMinors ε w b` and
  `TauCeti.DiscreteSeries.holMinorsPi ε u h` built from `Matrix.principalMinorProd`.

The layer's basic constructions live with their canonical topics: the diagonal character
`Matrix.diagChar` beside `Matrix.principalMinorProd`, the block triangular group
`TauCeti.blockTriangularGroup` with the general linear group, and the block diagonal algebra
`TauCeti.Fock.blockDiagonalSubalgebra` and the diagonal torus `TauCeti.Fock.diagTorus` beside
`TauCeti.Fock.unitaryGroup` in the Fock model.

The companion dominance notion, `TauCeti.IsKDominant ε o w` (a weight does not increase along
`o` within a sign block), already lives in
`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant` and is reused unchanged: it is
the same condition as `New.IsKDominant` of the source.

## Main definitions

* `TauCeti.DiscreteSeries.IsPosFirstOrder`, `TauCeti.DiscreteSeries.HasHolGap`: the sign
  order and holomorphic gap conditions.
* `TauCeti.DiscreteSeries.IsHolOfWeight`: holomorphic functions of a weight.
* `TauCeti.DiscreteSeries.holMinors`, `TauCeti.DiscreteSeries.holMinorsPi`: quotients of
  products of principal minors.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111
  (1980), 253–311.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): the definitions of this file follow `New.IsPosFirstOrder`, `New.HasHolGap`,
  `New.IsHolOfWeight`, `New.holMinors` and `New.holMinorsPi` in
  `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`, with `New.weightMinors` replaced by
  `Matrix.principalMinorProd` and `New.USign ε` by `TauCeti.Fock.unitaryGroup ε`; the
  source's `New.IsBorelMatrix` corresponds to the existing `TauCeti.blockTriangularGroup`
  rather than a port here.
-/

public section

namespace TauCeti.DiscreteSeries

variable {n Φ : Type*} [Fintype n] [DecidableEq n] [Fintype Φ]

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- The ordering `o : n → ℤ` is **positive-first** for the sign vector `ε : n → ℤˣ` if it is
injective and puts every index of sign `+1` before every index of sign `-1`. -/
def IsPosFirstOrder (ε : n → ℤˣ) (o : n → ℤ) : Prop :=
  Function.Injective o ∧ ∀ i j : n, ε i = 1 → ε j = -1 → o i < o j

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- Characterization of `TauCeti.DiscreteSeries.IsPosFirstOrder` as injectivity of the order
plus the positive-before-negative condition. -/
theorem isPosFirstOrder_iff {ε : n → ℤˣ} {o : n → ℤ} :
    IsPosFirstOrder ε o ↔
      Function.Injective o ∧ ∀ i j : n, ε i = 1 → ε j = -1 → o i < o j := Iff.rfl

/-- A mixed-sign witness: on `Fin 2` with signs `![1, -1]`, the order `![0, 1]` is
positive-first. -/
example : IsPosFirstOrder (n := Fin 2) ![1, -1] ![0, 1] := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- The **holomorphic gap condition** on a sign vector `ε : n → ℤˣ`, a weight `w : n → ℤ` and
a natural number `γ`: `w i + γ ≤ w j` whenever `ε i = +1` and `ε j = -1`. -/
def HasHolGap (ε : n → ℤˣ) (w : n → ℤ) (γ : ℕ) : Prop :=
  ∀ i j : n, ε i = 1 → ε j = -1 → w i + (γ : ℤ) ≤ w j

omit [Fintype n] [DecidableEq n] [Fintype Φ] in
/-- Characterization of `TauCeti.DiscreteSeries.HasHolGap` as the jump condition across the
sign blocks. -/
theorem hasHolGap_iff {ε : n → ℤˣ} {w : n → ℤ} {γ : ℕ} :
    HasHolGap ε w γ ↔ ∀ i j : n, ε i = 1 → ε j = -1 → w i + (γ : ℤ) ≤ w j := Iff.rfl

/-- A mixed-sign witness: on `Fin 2` with signs `![1, -1]`, the weight `![0, 2]` has
holomorphic gap `2`. -/
example : HasHolGap (n := Fin 2) ![1, -1] ![0, 2] 2 := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- A function `F` on `U(ε)^Φ` is **holomorphic of weight `u`** (for the ordering `o`) if
some function `F'` of tuples of matrices is analytic at every product `h * b`, with
`F' (h * b) = (∏ τ, Matrix.diagChar (u τ) (b τ)) * F h`. Here `h` ranges over all of `U(ε)^Φ` and
`b` over all tuples of elements of the block triangular group
`TauCeti.blockTriangularGroup ℂ o`, and the identity and analyticity are required for
every such pair `(h, b)` satisfying the side condition that both `h τ` and `b τ` lie in
the block diagonal algebra of the second sign vector `ε'`. The analyticity is stated on
the function space `Φ → n → n → ℂ` with its global Pi norm: `F'` composed with the
entrywise identification `Matrix.of` is analytic at the point `h * b` read as a tuple of
entries, so the notion does not depend on a scoped norm on matrices. For the default
`ε' = 1` the side condition is vacuous, since `TauCeti.Fock.blockDiagonalSubalgebra 1 = ⊤`
(`TauCeti.Fock.blockDiagonalSubalgebra_one`). -/
def IsHolOfWeight (ε : n → ℤˣ) (o : n → ℤ) (u : Φ → n → ℤ)
    (F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ) (ε' : n → ℤˣ := 1) : Prop :=
  ∃ F' : (Φ → Matrix n n ℂ) → ℂ,
    ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
      (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
        ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') →
      let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) *
        ((b τ : GL n ℂ) : Matrix n n ℂ)
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ z τ i j) ∧
        F' z = (∏ τ : Φ, Matrix.diagChar (u τ) (((b τ : GL n ℂ) : Matrix n n ℂ))) * F h

/-- Characterization of `TauCeti.DiscreteSeries.IsHolOfWeight` by its existential witness
and the analyticity and transformation conditions on that witness. -/
theorem isHolOfWeight_iff {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} {ε' : n → ℤˣ} :
    IsHolOfWeight ε o u F ε' ↔
      ∃ F' : (Φ → Matrix n n ℂ) → ℂ,
        ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → TauCeti.blockTriangularGroup ℂ o),
          (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
            ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε') →
          let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) *
            ((b τ : GL n ℂ) : Matrix n n ℂ)
          AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ z τ i j) ∧
            F' z = (∏ τ : Φ, Matrix.diagChar (u τ) (((b τ : GL n ℂ) : Matrix n n ℂ))) * F h :=
  Iff.rfl

/-- The zero function is holomorphic of every weight, with extension `F' = 0`, for every
second sign vector `ε'`. -/
@[simp]
theorem isHolOfWeight_zero (ε : n → ℤˣ) (o : n → ℤ) (u : Φ → n → ℤ) {ε' : n → ℤˣ} :
    IsHolOfWeight ε o u (0 : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ) ε' := by
  refine ⟨0, fun h b _ ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_const
  · simp

/-- The constant function `1` is holomorphic of weight `0`, with constant extension
`F' = 1`: the transformation factor is `Matrix.diagChar 0 b = 1`. This holds for every
second sign vector `ε'`. -/
@[simp]
theorem isHolOfWeight_const_one (ε : n → ℤˣ) (o : n → ℤ) {ε' : n → ℤˣ} :
    IsHolOfWeight ε o (0 : Φ → n → ℤ) (fun _ ↦ (1 : ℂ)) ε' := by
  refine ⟨fun _ ↦ 1, fun h b _ ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_const
  · simp

/- A non-degenerate witness: on the one-element index type, with `ε = 1`, the single
diagonal entry of `h`, raised to the power `k`, is holomorphic of the constant weight
`fun _ _ ↦ (k : ℤ)`. The extension is the same entry power on tuples of matrices, and the
transformation factor is genuinely exercised: `Matrix.diagChar (fun _ ↦ (k : ℤ)) b =
(b 0 0) ^ k`, which is not `1` for general `b` in the block triangular group. -/
example (k : ℕ) :
    IsHolOfWeight (n := Fin 1) (Φ := Fin 1) (1 : Fin 1 → ℤˣ) (0 : Fin 1 → ℤ)
      (fun _ _ ↦ (k : ℤ))
      (fun h ↦ (((h 0 : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ k) := by
  refine ⟨fun z ↦ (z 0 0 0) ^ k, fun h b _ ↦ ⟨?_, ?_⟩⟩
  · let e : (Fin 1 → Fin 1 → Fin 1 → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).comp
        ((ContinuousLinearMap.proj (0 : Fin 1) :
            (Fin 1 → Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)).comp
          (ContinuousLinearMap.proj (0 : Fin 1) :
            (Fin 1 → Fin 1 → Fin 1 → ℂ) →L[ℂ] (Fin 1 → Fin 1 → ℂ)))
    -- The composed projection `e` unfolds definitionally through the `ContinuousLinearMap`
    -- composition and projection evaluations to the entry map `w ↦ w 0 0 0`: `he` states
    -- that unfolding (it is proved by `rfl`), and `hfun` rewrites the goal's composed
    -- entry power into the `e`-power with it (through the entrywise identification
    -- `Matrix.of`, which is definitional), so the closing `exact` does not rely on the
    -- unfolding silently.
    have he : ∀ w, e w = w 0 0 0 := fun _ ↦ rfl
    have hfun : ((fun z ↦ (z 0 0 0) ^ k) ∘ fun w τ ↦ Matrix.of (w τ)) =
        (fun w ↦ (e w) ^ k) :=
      funext fun w ↦ congrArg (· ^ k) (he w).symm
    rw [hfun]
    exact (e.analyticAt _).pow k
  · simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagChar_def, Fin.prod_univ_one,
      zpow_natCast, mul_pow]
    exact mul_comm _ _

/-- For a sign vector `ε`, a weight `w` and a matrix `b`, the quotient
`m_{w + c}(b) / m_c(b)` of products of principal minors `m = Matrix.principalMinorProd`,
where `c i = 2 * ∑ j, |w j|` if `ε i = 1` and `c i = 0` otherwise. -/
noncomputable def holMinors (ε : n → ℤˣ) (w : n → ℤ) (b : Matrix n n ℂ) : ℂ :=
  let c : n → ℤ := fun i ↦ if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  b.principalMinorProd (fun i ↦ w i + c i) / b.principalMinorProd c

/-- Definitional unfolding of `TauCeti.DiscreteSeries.holMinors`: the quotient of the
products of principal minors of weights `w + c` and `c`, where
`c i = 2 * ∑ j, |w j|` on the positive sign block and `c i = 0` off it. -/
theorem holMinors_def (ε : n → ℤˣ) (w : n → ℤ) (b : Matrix n n ℂ) :
    holMinors ε w b =
      b.principalMinorProd
          (fun i ↦ w i + (if ε i = 1 then 2 * ∑ j : n, |w j| else 0)) /
        b.principalMinorProd (fun i ↦ if ε i = 1 then 2 * ∑ j : n, |w j| else 0) :=
  (rfl)

/-- For weights `u τ` and a tuple `h` in `U(ε)^Φ`, the product over `τ` of the minor
quotients `TauCeti.DiscreteSeries.holMinors ε (u τ)` evaluated at the matrices `h τ`. -/
noncomputable def holMinorsPi (ε : n → ℤˣ) (u : Φ → n → ℤ)
    (h : Φ → TauCeti.Fock.unitaryGroup ε) : ℂ :=
  ∏ τ : Φ, holMinors ε (u τ) ((h τ : GL n ℂ) : Matrix n n ℂ)

/-- Definitional unfolding of `TauCeti.DiscreteSeries.holMinorsPi`. -/
theorem holMinorsPi_def (ε : n → ℤˣ) (u : Φ → n → ℤ)
    (h : Φ → TauCeti.Fock.unitaryGroup ε) :
    holMinorsPi ε u h = ∏ τ : Φ, holMinors ε (u τ) ((h τ : GL n ℂ) : Matrix n n ℂ) :=
  (rfl)

end TauCeti.DiscreteSeries
