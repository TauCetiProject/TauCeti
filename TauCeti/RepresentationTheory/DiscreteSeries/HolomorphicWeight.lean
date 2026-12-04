/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

/-!
# Borel matrices, block diagonal algebras and holomorphic functions of a weight

Let `n` be a finite index type, `ε : n → ℤˣ` a sign vector with unitary group
`U(ε) = TauCeti.Fock.unitaryGroup ε`, `o : n → ℤ` an ordering of the indices, and
`u : Φ → n → ℤ` a family of weights indexed by a finite type `Φ`. This file sets up the
definition layer for the holomorphic discrete series of `U(ε)`:

* the diagonal character `TauCeti.DiscreteSeries.diagChar w b = ∏ i, b i i ^ w i` of a weight
  at a matrix;
* the Borel matrices `TauCeti.DiscreteSeries.IsBorelMatrix o b`: the invertible matrices that
  are block upper triangular for `o`;
* the sign and gap conditions `TauCeti.DiscreteSeries.IsPosFirstOrder ε o` (the indices of
  sign `+1` come first in the order `o`) and `TauCeti.DiscreteSeries.HasHolGap ε w γ` (a weight
  jumps by at least `γ` from the positive block to the negative block);
* the algebra `TauCeti.DiscreteSeries.blockDiagAlg ε'` of block diagonal matrices, the
  centralizer of `diag ε'`;
* holomorphic functions of weight `u`,
  `TauCeti.DiscreteSeries.IsHolOfWeight ε o u F`: a function `F` on `U(ε)^Φ` that extends to a
  function `F'` on tuples of matrices, analytic at every product `h * b` with `h ∈ U(ε)^Φ` and
  `b` a tuple of Borel matrices, transforming by
  `F'(h * b) = (∏ τ, diagChar (u τ) (b τ)) * F h`; an optional second sign vector `ε'`
  (default `1`, for which the condition is vacuous) further requires `h` and `b` to be block
  diagonal for `ε'`;
* the minor quotients `TauCeti.DiscreteSeries.holMinors ε w b` and
  `TauCeti.DiscreteSeries.holMinorsPi ε u h` built from `Matrix.principalMinorProd`;
* the diagonal torus `TauCeti.DiscreteSeries.diagTorus ε : (n → Circle) → U(ε)`.

The companion dominance notion, `TauCeti.IsKDominant ε o w` (a weight does not increase along
`o` within a sign block), already lives in
`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant` and is reused unchanged: it is
the same condition as `New.IsKDominant` of the source.

## Main definitions

* `TauCeti.DiscreteSeries.diagChar`: the diagonal character of a weight.
* `TauCeti.DiscreteSeries.IsBorelMatrix`: invertible block triangular matrices.
* `TauCeti.DiscreteSeries.IsPosFirstOrder`, `TauCeti.DiscreteSeries.HasHolGap`: the sign
  order and holomorphic gap conditions.
* `TauCeti.DiscreteSeries.blockDiagAlg`: the centralizer algebra of `diag ε'`.
* `TauCeti.DiscreteSeries.IsHolOfWeight`: holomorphic functions of a weight.
* `TauCeti.DiscreteSeries.holMinors`, `TauCeti.DiscreteSeries.holMinorsPi`: quotients of
  products of principal minors.
* `TauCeti.DiscreteSeries.diagTorus`: diagonal elements of `U(ε)` from the circle.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111
  (1980), 253–311.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): the definitions here follow `New.diagChar`, `New.IsBorelMatrix`,
  `New.IsPosFirstOrder`, `New.HasHolGap`, `New.blockDiagAlg`, `New.IsHolOfWeight`,
  `New.holMinors`, `New.holMinorsPi` and `New.diagTorus` in
  `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`, with `New.weightMinors` replaced by
  `Matrix.principalMinorProd` and `New.USign ε` by `TauCeti.Fock.unitaryGroup ε`.
-/

open scoped Matrix.Norms.L2Operator

public section

namespace TauCeti.DiscreteSeries

variable {n Φ : Type*} [Fintype n] [DecidableEq n] [Fintype Φ]

omit [DecidableEq n] [Fintype Φ] in
/-- The **diagonal character** of a weight `w : n → ℤ` at a complex square matrix `b`: the
product over `i` of the diagonal entries `b i i` raised to the powers `w i`. For a general
matrix `b` this is only the product of the diagonal powers — in particular it is not
multiplicative in `b`. It becomes a transformation factor under the hypotheses of
`TauCeti.IsKDominant.principalMinorProd_mul_right`: for a `K`-dominant weight `w`, an
injective ordering `o`, and a matrix `b` block diagonal for `ε` and triangular for `o` with
nonzero diagonal entries, `m_w (x * b) = m_w x * diagChar w b`. -/
noncomputable def diagChar (w : n → ℤ) (b : Matrix n n ℂ) : ℂ := ∏ i : n, b i i ^ w i

omit [DecidableEq n] [Fintype Φ] in
/-- Definitional unfolding of `TauCeti.DiscreteSeries.diagChar`. -/
theorem diagChar_def (w : n → ℤ) (b : Matrix n n ℂ) :
    diagChar w b = ∏ i : n, b i i ^ w i := (rfl)

omit [DecidableEq n] [Fintype Φ] in
/-- The diagonal character of the zero weight is `1`. -/
@[simp]
theorem diagChar_zero (b : Matrix n n ℂ) : diagChar (0 : n → ℤ) b = 1 := by
  simp [diagChar]

omit [Fintype n] [Fintype Φ] in
/-- A matrix `b` is a **Borel matrix** for the ordering `o : n → ℤ` if it is block upper
triangular for `o` (`b i j = 0` whenever `o j < o i`) and invertible, as witnessed by
`b.det ≠ 0`. For injective `o` these are the invertible upper triangular matrices in the
order given by `o`. -/
def IsBorelMatrix (o : n → ℤ) (b : Matrix n n ℂ) : Prop :=
  b.BlockTriangular o ∧ b.det ≠ 0

omit [Fintype Φ] in
/-- Characterization of `TauCeti.DiscreteSeries.IsBorelMatrix` as block triangularity plus a
nonzero determinant. -/
theorem isBorelMatrix_iff {o : n → ℤ} {b : Matrix n n ℂ} :
    IsBorelMatrix o b ↔ b.BlockTriangular o ∧ b.det ≠ 0 := Iff.rfl

/-- The identity matrix is a Borel matrix for every ordering. -/
@[simp]
theorem isBorelMatrix_one (o : n → ℤ) : IsBorelMatrix o (1 : Matrix n n ℂ) :=
  ⟨Matrix.blockTriangular_one, by simp⟩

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

/-- The algebra of complex matrices commuting with `diag ε`, that is, the block diagonal
matrices for the sign blocks of `ε`: the centralizer of the sign matrix
`TauCeti.Fock.signMatrix ε`. -/
def blockDiagAlg (ε : n → ℤˣ) : Subalgebra ℂ (Matrix n n ℂ) :=
  Subalgebra.centralizer ℂ {TauCeti.Fock.signMatrix ε}

/-- Definitional unfolding of `TauCeti.DiscreteSeries.blockDiagAlg`. -/
theorem blockDiagAlg_def (ε : n → ℤˣ) :
    blockDiagAlg ε = Subalgebra.centralizer ℂ {TauCeti.Fock.signMatrix ε} := (rfl)

/-- A matrix lies in `TauCeti.DiscreteSeries.blockDiagAlg ε` if and only if it commutes with
the sign matrix `diag ε`. -/
theorem mem_blockDiagAlg {ε : n → ℤˣ} {x : Matrix n n ℂ} :
    x ∈ blockDiagAlg ε ↔ Commute x (TauCeti.Fock.signMatrix ε) := by
  rw [blockDiagAlg_def, Subalgebra.mem_centralizer_iff]
  exact ⟨fun h ↦ (h _ (Set.mem_singleton _)).symm, fun h _ hy ↦
    (Set.mem_singleton_iff.mp hy) ▸ h.symm⟩

/-- For the default sign vector `ε' = 1` the block diagonal algebra is everything: the sign
matrix `diag 1` is the identity, which commutes with every matrix. This is the sense in which
the `ε'` side condition of `TauCeti.DiscreteSeries.IsHolOfWeight` is vacuous at the
default. -/
@[simp]
theorem blockDiagAlg_one : blockDiagAlg (1 : n → ℤˣ) = ⊤ := by
  have h1 : TauCeti.Fock.signMatrix (1 : n → ℤˣ) = 1 := by
    simp [TauCeti.Fock.signMatrix_eq_diagonal]
  rw [eq_top_iff]
  intro x _
  rw [mem_blockDiagAlg, h1]
  exact Commute.one_right x

/-- A function `F` on `U(ε)^Φ` is **holomorphic of weight `u`** (for the ordering `o`) if
some function `F'` of tuples of matrices is analytic at every product `h * b`, with
`F' (h * b) = (∏ τ, diagChar (u τ) (b τ)) * F h`. Here `h` ranges over all of `U(ε)^Φ` and
`b` over all tuples of Borel matrices for `o` — not just group elements — and the identity
and analyticity are required for every such pair `(h, b)` satisfying the side condition that
both `h τ` and `b τ` lie in the block diagonal algebra of the second sign vector `ε'`. The
analyticity is `AnalyticAt` at the single point `z = h * b` for each pair. For the default
`ε' = 1` the side condition is vacuous, since `blockDiagAlg 1 = ⊤`
(`TauCeti.DiscreteSeries.blockDiagAlg_one`). -/
def IsHolOfWeight (ε : n → ℤˣ) (o : n → ℤ) (u : Φ → n → ℤ)
    (F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ) (ε' : n → ℤˣ := 1) : Prop :=
  ∃ F' : (Φ → Matrix n n ℂ) → ℂ,
    ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → Matrix n n ℂ),
      (∀ τ : Φ, IsBorelMatrix o (b τ)) →
      (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ blockDiagAlg ε' ∧
        b τ ∈ blockDiagAlg ε') →
      let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) * b τ
      AnalyticAt ℂ F' z ∧ F' z = (∏ τ : Φ, diagChar (u τ) (b τ)) * F h

/-- Characterization of `TauCeti.DiscreteSeries.IsHolOfWeight` by its existential witness
and the analyticity and transformation conditions on that witness. -/
theorem isHolOfWeight_iff {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ} {ε' : n → ℤˣ} :
    IsHolOfWeight ε o u F ε' ↔
      ∃ F' : (Φ → Matrix n n ℂ) → ℂ,
        ∀ (h : Φ → TauCeti.Fock.unitaryGroup ε) (b : Φ → Matrix n n ℂ),
          (∀ τ : Φ, IsBorelMatrix o (b τ)) →
          (∀ τ : Φ, ((h τ : GL n ℂ) : Matrix n n ℂ) ∈ blockDiagAlg ε' ∧
            b τ ∈ blockDiagAlg ε') →
          let z : Φ → Matrix n n ℂ := fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) * b τ
          AnalyticAt ℂ F' z ∧ F' z = (∏ τ : Φ, diagChar (u τ) (b τ)) * F h :=
  Iff.rfl

/-- The zero function is holomorphic of every weight, for every second sign vector `ε'`, with
extension `F' = 0`. -/
@[simp]
theorem isHolOfWeight_zero (ε : n → ℤˣ) (o : n → ℤ) (u : Φ → n → ℤ) (ε' : n → ℤˣ := 1) :
    IsHolOfWeight ε o u (0 : (Φ → TauCeti.Fock.unitaryGroup ε) → ℂ) ε' := by
  refine ⟨0, fun h b _ _ ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_const
  · simp

/-- The constant function `1` is holomorphic of weight `0`, for every second sign vector `ε'`,
with constant extension `F' = 1`: the transformation factor is `diagChar 0 b = 1`. -/
@[simp]
theorem isHolOfWeight_const_one (ε : n → ℤˣ) (o : n → ℤ) (ε' : n → ℤˣ := 1) :
    IsHolOfWeight ε o (0 : Φ → n → ℤ) (fun _ ↦ (1 : ℂ)) ε' := by
  refine ⟨fun _ ↦ 1, fun h b _ _ ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_const
  · simp [diagChar_zero]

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

/-- The **diagonal torus**: for a tuple `t` of complex numbers of modulus one, the diagonal
matrix `diag t` as an element of the unitary group `U(ε)`. It preserves the form `diag ε`
because conjugation acts on each diagonal entry by its inverse. -/
noncomputable def diagTorus (ε : n → ℤˣ) (t : n → Circle) :
    TauCeti.Fock.unitaryGroup ε :=
  Matrix.unitaryGroupOf.ofMatrix TauCeti.Fock.isUnit_signMatrix
    (Matrix.diagonal fun i ↦ (t i : ℂ)) (by
      rw [TauCeti.Fock.signMatrix_eq_diagonal, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      simp only [Pi.star_apply]
      have hmul : star ((t i : ℂ)) * (t i : ℂ) = 1 := by
        rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
          Circle.coe_one]
      calc star ((t i : ℂ)) * ((ε i : ℤ) : ℂ) * (t i : ℂ)
          = ((ε i : ℤ) : ℂ) * (star ((t i : ℂ)) * (t i : ℂ)) := by ring
        _ = ((ε i : ℤ) : ℂ) := by rw [hmul, mul_one])

/-- The matrix underlying `TauCeti.DiscreteSeries.diagTorus ε t` is `diag t`. -/
@[simp]
theorem diagTorus_val (ε : n → ℤˣ) (t : n → Circle) :
    ((diagTorus ε t : GL n ℂ) : Matrix n n ℂ) = Matrix.diagonal fun i ↦ (t i : ℂ) :=
  Matrix.unitaryGroupOf.val_ofMatrix _ _ _

end TauCeti.DiscreteSeries
