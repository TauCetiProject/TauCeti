/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.Combinatorics.SimpleGraph.AdditiveFunction
public import TauCeti.LinearAlgebra.QuadraticForm.PosDef
public import TauCeti.RepresentationTheory.Quiver.FirstArrow
public import TauCeti.RepresentationTheory.Quiver.LastArrow
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Euler and Tits forms of a finite quiver

The Euler form records the oriented incidence data of a finite quiver. Its diagonal,
the Tits form, is the numerical form used by reflection functors and Gabriel's theorem.

`TauCeti.eulerForm_card_path_left` evaluates the Euler form against the vector counting the paths
out of a vertex `i`: it is evaluation at `i`, the last-arrow recursion for path counts cancelling
the arrow sum. `TauCeti.eulerForm_card_path_right` is the mirror statement on the right-hand
argument, for the vector counting the paths *into* a vertex, and rests on the first-arrow recursion
instead. Together the two statements say that, when every pair of vertices is joined by finitely
many paths, the Euler form is a perfect pairing over `ℤ` (`TauCeti.isPerfPair_eulerForm`): the
two families of path-count vectors are its dual bases to the standard basis.

The last section evaluates both forms on the simple dimension vectors `αᵢ = Pi.single i 1`;
in particular `TauCeti.titsPolarForm_single_single` computes the Gram matrix of the polarized
Tits form as `2·I - (A + Aᵀ)`, for `A` the matrix of arrow counts, and
`TauCeti.titsForm_posDef_iff_posDef_toMatrix` says that the Tits form is positive definite exactly
when this matrix is. When there is no loop and at most one arrow between any two vertices, counting
both directions, `A + Aᵀ` is the adjacency matrix of the underlying graph, so the Gram matrix is
the matrix `2I - A` of that graph (`TauCeti.toMatrix_titsPolarForm_eq_graphCartanMatrix`), and
positive definiteness of the Tits form is a property of the underlying graph alone
(`TauCeti.titsForm_posDef_iff_posDef_graphCartanMatrix`). A positive definite Tits form forces this
arrow condition (`TauCeti.card_hom_add_card_hom_le_one_of_titsForm_posDef`).

See Derksen--Weyman, *An Introduction to Quiver Representations*.
-/

namespace TauCeti

open scoped BigOperators

universe u v

variable (Q : Type u) [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- The Euler (or Ringel) form of a finite quiver. Arrows are counted with multiplicity. -/
public def eulerForm : LinearMap.BilinForm ℤ (Q → ℤ) :=
  LinearMap.mk₂ ℤ
    (fun d e =>
      (∑ v : Q, d v * e v) - ∑ a : Q, ∑ b : Q, ∑ _ : a ⟶ b, d a * e b)
    (by
      intro d₁ d₂ e
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (by
      intro c d e
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← mul_assoc])
    (by
      intro d e₁ e₂
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (by
      intro c d e
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [← mul_assoc, mul_comm (d _) c]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← mul_assoc])

/-- The defining sum for the Euler form. -/
@[simp]
public theorem eulerForm_def (d e : Q → ℤ) :
    eulerForm Q d e =
      (∑ v : Q, d v * e v) - ∑ a : Q, ∑ b : Q, ∑ _ : a ⟶ b, d a * e b :=
  by apply LinearMap.mk₂_apply

/-- The Euler form with the arrows between each pair of vertices counted by cardinality. -/
public theorem eulerForm_eq_sum_card (d e : Q → ℤ) :
    eulerForm Q d e =
      (∑ v : Q, d v * e v)
        - ∑ a : Q, ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (d a * e b) := by
  rw [eulerForm_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The Tits form of a finite quiver, the diagonal of its Euler form. -/
public def titsForm : QuadraticMap ℤ (Q → ℤ) ℤ :=
  (eulerForm Q).toQuadraticMap

/-- The defining equation for the Tits form. -/
@[simp]
public theorem titsForm_def (d : Q → ℤ) : titsForm Q d = eulerForm Q d d :=
  LinearMap.BilinMap.toQuadraticMap_apply _ _

/-- Only finitely many nonnegative integer vectors are roots of a positive definite Tits form. -/
public theorem finite_setOf_nonneg_titsForm_eq_one (hpd : (titsForm Q).PosDef) :
    {d : Q → ℤ | 0 ≤ d ∧ titsForm Q d = 1}.Finite :=
  (QuadraticMap.PosDef.finite_setOf_apply_eq hpd 1).subset fun _ hd ↦ hd.2

/-- The symmetric bilinear form obtained by polarizing the Tits form. -/
public def titsPolarForm : LinearMap.BilinForm ℤ (Q → ℤ) :=
  (titsForm Q).polarBilin

/-- The defining equation for the polarized Tits form. -/
@[simp]
public theorem titsPolarForm_def (d e : Q → ℤ) :
    titsPolarForm Q d e = eulerForm Q d e + eulerForm Q e d := by
  simp only [titsPolarForm, QuadraticMap.polarBilin_apply_apply, titsForm,
    LinearMap.BilinMap.polar_toQuadraticMap]

/-- The Tits form evaluated at a sum. -/
public theorem titsForm_add (d e : Q → ℤ) :
    titsForm Q (d + e) = titsForm Q d + titsForm Q e + titsPolarForm Q d e := by
  simpa only [titsPolarForm, QuadraticMap.polarBilin_apply_apply] using
    QuadraticMap.map_add (titsForm Q) d e

/-- The Tits form evaluated at a difference. -/
public theorem titsForm_sub (d e : Q → ℤ) :
    titsForm Q (d - e) = titsForm Q d + titsForm Q e - titsPolarForm Q d e := by
  rw [sub_eq_add_neg, QuadraticMap.map_add (titsForm Q) d (-e), QuadraticMap.map_neg]
  simp only [titsPolarForm, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_neg_right,
    sub_eq_add_neg]

/-- The polarized Tits form is symmetric. -/
public theorem titsPolarForm_comm (d e : Q → ℤ) :
    titsPolarForm Q d e = titsPolarForm Q e d := by
  simpa only [titsPolarForm, QuadraticMap.polarBilin_apply_apply] using
    QuadraticMap.polar_comm (titsForm Q) d e

/-! ### The Euler form against a path-count vector -/

/-- **The Euler form against a path-count vector is evaluation.** Pairing the vector counting the
paths out of `i` against any `e : Q → ℤ` returns `eᵢ`: at each vertex `b` the path count `#(i → b)`
cancels the arrow-weighted sum `∑ₐ #(a ⟶ b) · #(i → a)` up to the trivial path, by the last-arrow
recursion `TauCeti.card_path_eq_ite_add_sum_lastArrow`. -/
public theorem eulerForm_card_path_left (i : Q) [∀ a : Q, Finite (Quiver.Path i a)] (e : Q → ℤ) :
    eulerForm Q (fun v ↦ (Nat.card (Quiver.Path i v) : ℤ)) e = e i := by
  classical
  have key : ∀ b : Q,
      (Nat.card (Quiver.Path i b) : ℤ)
          - ∑ a : Q, (Fintype.card (a ⟶ b) : ℤ) * (Nat.card (Quiver.Path i a) : ℤ)
        = if i = b then 1 else 0 := by
    intro b
    have h := congrArg (fun n : ℕ ↦ (n : ℤ)) (card_path_eq_ite_add_sum_lastArrow (V := Q) i b)
    push_cast [Nat.card_eq_fintype_card] at h
    rw [h, Finset.sum_congr rfl fun a _ ↦
      mul_comm ((Fintype.card (a ⟶ b) : ℤ)) ((Nat.card (Quiver.Path i a) : ℤ))]
    ring
  have hswap : ∑ a : Q, ∑ b : Q,
        (Fintype.card (a ⟶ b) : ℤ) * ((Nat.card (Quiver.Path i a) : ℤ) * e b)
      = ∑ b : Q,
          (∑ a : Q, (Fintype.card (a ⟶ b) : ℤ) * (Nat.card (Quiver.Path i a) : ℤ)) * e b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [eulerForm_eq_sum_card, hswap, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun b _ ↦ by rw [← sub_mul, key b]]
  simp

/-- **The Euler form against a path-count vector on the right is evaluation.** Pairing any
`d : Q → ℤ` against the vector counting the paths into `i` returns `dᵢ`: at each vertex `a` the path
count `#(a → i)` cancels the arrow-weighted sum `∑_b #(a ⟶ b) · #(b → i)` up to the trivial path, by
the first-arrow recursion `TauCeti.card_path_eq_ite_add_sum_firstArrow`. This is the mirror image of
`TauCeti.eulerForm_card_path_left`, and the Euler form is not symmetric, so neither statement
follows from the other. -/
public theorem eulerForm_card_path_right (d : Q → ℤ) (i : Q)
    [∀ a : Q, Finite (Quiver.Path a i)] :
    eulerForm Q d (fun v ↦ (Nat.card (Quiver.Path v i) : ℤ)) = d i := by
  classical
  have key : ∀ a : Q,
      (Nat.card (Quiver.Path a i) : ℤ)
          - ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (Nat.card (Quiver.Path b i) : ℤ)
        = if a = i then 1 else 0 := by
    intro a
    have h := congrArg (fun n : ℕ ↦ (n : ℤ)) (card_path_eq_ite_add_sum_firstArrow (V := Q) a i)
    push_cast [Nat.card_eq_fintype_card] at h
    rw [h]
    ring
  have hgroup : ∀ a : Q,
      (∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (d a * (Nat.card (Quiver.Path b i) : ℤ)))
        = d a * ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * (Nat.card (Quiver.Path b i) : ℤ) := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [eulerForm_eq_sum_card, Finset.sum_congr rfl fun a _ ↦ hgroup a, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun a _ ↦ by rw [← mul_sub, key a]]
  simp

/-- **The Euler form of a quiver with finitely many paths is a perfect pairing over `ℤ`**: both
curried maps `(Q → ℤ) → Dual ℤ (Q → ℤ)` are bijective, so its Gram matrix `δᵢⱼ - #(i ⟶ j)` is
unimodular. The vectors counting the paths out of the vertices form the basis dual, under the
Euler form, to the standard basis (`TauCeti.eulerForm_card_path_left`), and the vectors counting
the paths into the vertices do so on the other side (`TauCeti.eulerForm_card_path_right`). -/
public instance isPerfPair_eulerForm [∀ a b : Q, Finite (Quiver.Path a b)] :
    (eulerForm Q).IsPerfPair := by
  classical
  refine .of_bijective _ ⟨fun d d' h ↦ funext fun i ↦ ?_, fun φ ↦ ?_⟩
  · simpa only [eulerForm_card_path_right] using
      LinearMap.congr_fun h fun v ↦ (Nat.card (Quiver.Path v i) : ℤ)
  · refine ⟨∑ i, φ (Pi.single i 1) • fun v ↦ (Nat.card (Quiver.Path i v) : ℤ), ?_⟩
    refine LinearMap.ext fun e ↦ ?_
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      eulerForm_card_path_left, smul_eq_mul]
    conv_rhs => rw [← Finset.univ_sum_single e, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (Pi.single i (e i) : Q → ℤ) = e i • Pi.single i 1 by ext j; simp [Pi.single_apply],
      map_smul]
    simp [mul_comm]

/-! ### The Euler and Tits forms in the simple dimension vectors -/

variable [DecidableEq Q]

/-- The Euler form with a simple dimension vector on the left counts the arrows out of `i`. -/
public theorem eulerForm_single_left (i : Q) (e : Q → ℤ) :
    eulerForm Q (Pi.single i 1) e = e i - ∑ b : Q, (Fintype.card (i ⟶ b) : ℤ) * e b := by
  have h₁ : ∑ v : Q, (Pi.single i 1 : Q → ℤ) v * e v = e i := by
    simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq']
  have h₂ : ∀ a : Q, (∑ b : Q, ∑ _f : a ⟶ b, (Pi.single i 1 : Q → ℤ) a * e b)
      = (Pi.single i 1 : Q → ℤ) a * ∑ b : Q, (Fintype.card (a ⟶ b) : ℤ) * e b := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [eulerForm_def, h₁, Finset.sum_congr rfl fun a _ ↦ h₂ a]
  simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq']

/-- The Euler form with a simple dimension vector on the right counts the arrows into `j`. -/
public theorem eulerForm_single_right (d : Q → ℤ) (j : Q) :
    eulerForm Q d (Pi.single j 1) = d j - ∑ a : Q, (Fintype.card (a ⟶ j) : ℤ) * d a := by
  have h₁ : ∑ v : Q, d v * (Pi.single j 1 : Q → ℤ) v = d j := by
    simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  have h₂ : ∀ a : Q, (∑ b : Q, ∑ _f : a ⟶ b, d a * (Pi.single j 1 : Q → ℤ) b)
      = (Fintype.card (a ⟶ j) : ℤ) * d a := by
    intro a
    have h₃ : ∀ b : Q, (∑ _f : a ⟶ b, d a * (Pi.single j 1 : Q → ℤ) b)
        = if b = j then (Fintype.card (a ⟶ b) : ℤ) * d a else 0 := by
      intro b
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.single_apply]
      split <;> simp
    rw [Finset.sum_congr rfl fun b _ ↦ h₃ b, Finset.sum_ite_eq' Finset.univ j]
    simp
  rw [eulerForm_def, h₁, Finset.sum_congr rfl fun a _ ↦ h₂ a]

/-- The Euler form in the simple dimension vectors: `⟨αᵢ, αⱼ⟩ = δᵢⱼ - #(i ⟶ j)`. -/
public theorem eulerForm_single_single (i j : Q) :
    eulerForm Q (Pi.single i 1) (Pi.single j 1)
      = (if i = j then 1 else 0) - (Fintype.card (i ⟶ j) : ℤ) := by
  rw [eulerForm_single_left]
  simp [Pi.single_apply, mul_ite, eq_comm]

/-- The Tits form of a simple dimension vector is one minus the number of loops at that vertex. -/
public theorem titsForm_single (i : Q) :
    titsForm Q (Pi.single i 1) = 1 - (Fintype.card (i ⟶ i) : ℤ) := by
  rw [titsForm_def, eulerForm_single_single]
  simp

omit [DecidableEq Q] in
/-- **A positive definite Tits form has no loops.** The simple dimension vector `αᵢ` has
`q(αᵢ) = 1 - #(i ⟶ i)`, which a loop at `i` makes non-positive. -/
public theorem isEmpty_hom_self_of_titsForm_posDef (hpd : (titsForm Q).PosDef) (i : Q) :
    IsEmpty (i ⟶ i) := by
  classical
  have hne : (Pi.single i 1 : Q → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h i
  have hpos := hpd _ hne
  rw [titsForm_single] at hpos
  rw [← Fintype.card_eq_zero_iff]
  omega

/-- A loopless vertex has a simple dimension vector of Tits norm one, that is, `αᵢ` is a root. -/
public theorem titsForm_single_of_isEmpty {i : Q} (h : IsEmpty (i ⟶ i)) :
    titsForm Q (Pi.single i 1) = 1 := by
  rw [titsForm_single, Fintype.card_eq_zero_iff.mpr h]
  simp

/-- The polarized Tits form against a simple dimension vector, in coordinates. -/
public theorem titsPolarForm_single_left (i : Q) (d : Q → ℤ) :
    titsPolarForm Q (Pi.single i 1) d
      = 2 * d i - ∑ v : Q, ((Fintype.card (i ⟶ v) : ℤ) + (Fintype.card (v ⟶ i) : ℤ)) * d v := by
  rw [titsPolarForm_def, eulerForm_single_left, eulerForm_single_right]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- The polarized Tits form against a simple dimension vector on the right, in coordinates. -/
public theorem titsPolarForm_single_right (d : Q → ℤ) (i : Q) :
    titsPolarForm Q d (Pi.single i 1)
      = 2 * d i - ∑ v : Q, ((Fintype.card (i ⟶ v) : ℤ) + (Fintype.card (v ⟶ i) : ℤ)) * d v := by
  rw [titsPolarForm_comm, titsPolarForm_single_left]

/-- The Gram matrix of the polarized Tits form in the simple dimension vectors is
`2·I - (A + Aᵀ)`, for `A` the matrix of arrow counts: the symmetrized Cartan matrix of `Q`. -/
public theorem titsPolarForm_single_single (i j : Q) :
    titsPolarForm Q (Pi.single i 1) (Pi.single j 1)
      = 2 * (if i = j then 1 else 0)
        - ((Fintype.card (i ⟶ j) : ℤ) + (Fintype.card (j ⟶ i) : ℤ)) := by
  rw [titsPolarForm_def, eulerForm_single_single, eulerForm_single_single]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left (rfl : i = i)]
    ring
  · rw [ite_eq_right hij, ite_eq_right hij.symm]
    ring

/-- The entries of the Gram matrix `2I - (A + Aᵀ)` of the polarized Tits form, `A` the matrix of
arrow counts: the diagonal entry at `i` is `2 - 2 * #(i ⟶ i)` and the off-diagonal entry at
`(i, j)` is `-(#(i ⟶ j) + #(j ⟶ i))`. -/
public theorem toMatrix_titsPolarForm_apply (i j : Q) :
    (titsPolarForm Q).toMatrix (Pi.basisFun ℤ Q) i j =
      (if i = j then (2 : ℤ) else 0) - (Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i)) := by
  rw [LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    titsPolarForm_single_single, mul_ite, mul_one, mul_zero]

/-- The off-diagonal entries of the Gram matrix of the polarized Tits form are nonpositive. -/
public theorem toMatrix_titsPolarForm_apply_nonpos_of_ne (i j : Q) (hij : i ≠ j) :
    (titsPolarForm Q).toMatrix (Pi.basisFun ℤ Q) i j ≤ 0 := by
  rw [toMatrix_titsPolarForm_apply, ite_eq_right hij]
  omega

/-- A loopless vertex has `⟨αᵢ, αᵢ⟩ = 2` for the polarized Tits form: the normalization that
makes the simple reflection at `i` an involution. -/
public theorem titsPolarForm_single_self_of_isEmpty {i : Q} (h : IsEmpty (i ⟶ i)) :
    titsPolarForm Q (Pi.single i 1) (Pi.single i 1) = 2 := by
  rw [titsPolarForm_single_single, Fintype.card_eq_zero_iff.mpr h]
  simp

/-- The Gram matrix of the polarized Tits form computes its bilinear pairing. -/
public theorem dotProduct_toMatrix_titsPolarForm_mulVec (d e : Q → ℤ) :
    d ⬝ᵥ ((titsPolarForm Q).toMatrix (Pi.basisFun ℤ Q)).mulVec e = titsPolarForm Q d e := by
  rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec, Pi.basisFun_equivFun,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply, LinearEquiv.refl_apply]

/-- **The Gram matrix of the polarized Tits form computes twice the Tits form**:
`d ⬝ᵥ B *ᵥ d = 2 q(d)` for `B = 2I - (A + Aᵀ)`. -/
public theorem dotProduct_toMatrix_titsPolarForm_mulVec_self (d : Q → ℤ) :
    d ⬝ᵥ ((titsPolarForm Q).toMatrix (Pi.basisFun ℤ Q)).mulVec d = 2 * titsForm Q d := by
  rw [dotProduct_toMatrix_titsPolarForm_mulVec, titsPolarForm_def, titsForm_def, two_mul]

/-- **The Tits form is positive definite exactly when the Gram matrix `2·I - (A + Aᵀ)` of its
polarization is**, the matrix being taken in the simple dimension vectors, as computed by
`TauCeti.titsPolarForm_single_single`. The polarized form takes the value `2 q(d)` at `(d, d)`. -/
public theorem titsForm_posDef_iff_posDef_toMatrix :
    (titsForm Q).PosDef ↔ ((titsPolarForm Q).toMatrix (Pi.basisFun ℤ Q)).PosDef := by
  rw [← LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix _ _
    ⟨fun d e ↦ titsPolarForm_comm Q d e⟩]
  refine forall₂_congr fun d _ ↦ ?_
  rw [LinearMap.BilinMap.toQuadraticMap_apply, titsPolarForm_def, ← titsForm_def]
  omega

/-- A positive definite Tits form has Gram matrix diagonal equal to two. -/
public theorem toMatrix_titsPolarForm_apply_self_of_posDef (hpd : (titsForm Q).PosDef) (i : Q) :
    (titsPolarForm Q).toMatrix (Pi.basisFun ℤ Q) i i = 2 := by
  rw [LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply]
  exact titsPolarForm_single_self_of_isEmpty Q (isEmpty_hom_self_of_titsForm_posDef Q hpd i)

omit [DecidableEq Q] in
/-- **A positive definite Tits form allows at most one arrow between two vertices**, counting both
directions, and no loop: `q(αᵢ + αⱼ) = 2 - #(i ⟶ j) - #(j ⟶ i)` for distinct `i` and `j`, and
`q(αᵢ) = 1 - #(i ⟶ i)`. -/
public theorem card_hom_add_card_hom_le_one_of_titsForm_posDef (hpd : (titsForm Q).PosDef)
    (i j : Q) : Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) ≤ 1 := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · have := isEmpty_hom_self_of_titsForm_posDef Q hpd i
    simp
  have hne : (Pi.single i 1 + Pi.single j 1 : Q → ℤ) ≠ 0 := fun h ↦ by
    simpa [Pi.single_apply, hij] using congrFun h i
  have hpos := hpd _ hne
  rw [titsForm_add, titsForm_single_of_isEmpty Q (isEmpty_hom_self_of_titsForm_posDef Q hpd i),
    titsForm_single_of_isEmpty Q (isEmpty_hom_self_of_titsForm_posDef Q hpd j),
    titsPolarForm_single_single, ite_eq_right_iff.mpr fun h ↦ absurd h hij] at hpos
  omega

variable [DecidableRel (Quiver.underlyingGraph Q).Adj]

/-- **The Gram matrix of the Tits form of a simple quiver is `2I - A` of its underlying graph.** If
there is no loop and at most one arrow between any two vertices, counting both directions, then the
matrix `2·I - (A + Aᵀ)` of the polarized Tits form in the simple dimension vectors is the matrix
`2I - A` of the underlying graph. -/
public theorem toMatrix_titsPolarForm_eq_graphCartanMatrix
    (h : ∀ i j : Q, Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) ≤ 1) :
    (titsPolarForm Q).toMatrix (Pi.basisFun ℤ Q) =
      (Quiver.underlyingGraph Q).graphCartanMatrix ℤ := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    titsPolarForm_single_single, SimpleGraph.graphCartanMatrix_apply]
  have hij := h i j
  rcases eq_or_ne i j with rfl | hne
  · simp only [↓reduceIte]
    omega
  simp only [hne, ↓reduceIte, Quiver.underlyingGraph_adj, ne_eq, not_false_eq_true, true_and,
    ← Fintype.card_pos_iff]
  split_ifs <;> omega

/-- **For a simple quiver the Tits form is positive definite exactly when `2I - A` of the
underlying graph is.** If there is no loop and at most one arrow between any two vertices, counting
both directions, then twice the Tits form is the form of the matrix `2I - A` of the underlying
graph (`TauCeti.toMatrix_titsPolarForm_eq_graphCartanMatrix`). -/
public theorem titsForm_posDef_iff_posDef_graphCartanMatrix
    (h : ∀ i j : Q, Fintype.card (i ⟶ j) + Fintype.card (j ⟶ i) ≤ 1) :
    (titsForm Q).PosDef ↔ ((Quiver.underlyingGraph Q).graphCartanMatrix ℚ).PosDef := by
  rw [titsForm_posDef_iff_posDef_toMatrix, toMatrix_titsPolarForm_eq_graphCartanMatrix Q h,
    ← Matrix.posDef_map_intCast_iff (K := ℚ),
    ← SimpleGraph.graphCartanMatrix_map _ (Int.castRingHom ℚ), Int.coe_castRingHom]

end TauCeti
