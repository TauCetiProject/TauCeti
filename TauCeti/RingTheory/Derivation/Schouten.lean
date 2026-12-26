/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.LinearAlgebra.Alternating.Curry
public import TauCeti.RingTheory.Derivation.Multiderivation

/-!
# The Schouten bracket of alternating multiderivations

Let `A` be a module over a commutative ring `R`. The Schouten bracket of alternating maps
`P : A [⋀^Fin p]→ₗ[R] A` and `Q : A [⋀^Fin q]→ₗ[R] A` is the alternating map `[P, Q]` in
`p + q - 1` arguments determined by its values in degree zero,

* `[P, f] = P(f)` for `P` in degree one and `f` in degree zero,
* `[f, Q] = -Q(f)` for `f` in degree zero and `Q` in degree one,
* `[f, g] = 0` for `f`, `g` in degree zero,

and by the rule for inserting a first argument `a`, written `ι_a P = P(a, …)`,

`ι_a [P, Q] = [ι_a P, Q] + (-1)^(p - 1) [P, ι_a Q]`,

where `ι_a` vanishes in degree zero (`AlternatingMap.curryLeft_schoutenBracket`). This rule is the
graded Jacobi identity for the bracket with `a`, read through `[a, P] = -ι_a P`. In degree one it
gives the commutator `[X, Y](a) = X(Y(a)) - Y(X(a))`
(`AlternatingMap.schoutenBracket_one_one_apply`), and for `P` in degree two and `g` in degree zero
it gives `[P, g](a) = P(a, g)` (`AlternatingMap.schoutenBracket_two_zero_apply`).

The bracket is `R`-bilinear and graded antisymmetric,
`[Q, P] = -(-1)^((p - 1)(q - 1)) [P, Q]` (`AlternatingMap.schoutenBracket_comm`). When `A` is a
commutative `R`-algebra, the bracket takes alternating multiderivations to alternating
multiderivations
(`AlternatingMap.schoutenBracket_mem_multiderivations`). On a manifold this is the Schouten bracket
of multivector fields, through the correspondence between multivector fields and multiderivations of
the smooth functions.

## Main definitions

* `AlternatingMap.schoutenBracket n p q`: the Schouten bracket of alternating maps in `p` and `q`
  arguments, as an alternating map in `n` arguments. It vanishes unless `n + 1 = p + q`
  (`AlternatingMap.schoutenBracket_eq_zero_of_ne`).

## Implementation notes

As for the Chevalley–Eilenberg differential, the bracket is first defined with values in
multilinear maps, by recursion on `n` through the insertion rule, and then shown to be alternating
by induction. Indexing the bracket by its degree `n`, rather than by `p + q - 1`, keeps the
recursion free of casts.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.1 and Theorem 2.8.
-/

public section

noncomputable section

open Fin

namespace AlternatingMap

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

local notation "Alt[" n "]" => A [⋀^Fin n]→ₗ[R] A

/-! ### Insertion of a first argument in every degree -/

/-- Insertion of `a` as first argument, `P ↦ P(a, …)`, in every degree; zero in degree zero. -/
private def ins : (p : ℕ) → A →ₗ[R] Alt[p] →ₗ[R] Alt[p - 1]
  | 0 => 0
  | _ + 1 => curryLeftLinearMap.flip

private theorem ins_zero (a : A) (P : Alt[0]) : ins 0 a P = 0 := (rfl)

private theorem ins_succ {p : ℕ} (a : A) (P : Alt[p + 1]) : ins (p + 1) a P = P.curryLeft a :=
  (rfl)

private theorem ins_ins (p : ℕ) (a : A) (P : Alt[p]) : ins (p - 1) a (ins p a P) = 0 := by
  rcases p with _ | _ | p
  · rfl
  · rfl
  · exact curryLeft_same P a

/-! ### The bracket with values in multilinear maps -/

/-- The bracket in degree zero: `[P, f] = P(f)` and `[f, Q] = -Q(f)` for `P`, `Q` in degree one and
`f` in degree zero, and zero otherwise. -/
private def schoutenZero :
    (p q : ℕ) → Alt[p] →ₗ[R] Alt[q] →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) A
  | 1, 0 => LinearMap.mk₂ R (fun P Q ↦ MultilinearMap.constOfIsEmpty (RingHom.id R) _ (P ![Q ![]]))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp [map_vecCons_add]) (fun _ _ _ ↦ by ext; simp [map_vecCons_smul])
  | 0, 1 => LinearMap.mk₂ R (fun P Q ↦ MultilinearMap.constOfIsEmpty (RingHom.id R) _ (-Q ![P ![]]))
      (fun _ _ _ ↦ by ext; simp [map_vecCons_add, add_comm])
      (fun _ _ _ ↦ by ext; simp [map_vecCons_smul]) (fun _ _ _ ↦ by ext; simp [add_comm])
      (fun _ _ _ ↦ by ext; simp)
  | _, _ => 0

/-- The insertion rule as a bilinear map: from brackets `S₁` and `S₂` in `n` arguments, the
family `a ↦ S₁ (ι_a P) Q + (-1)^(p + 1) S₂ P (ι_a Q)` of multilinear maps. -/
private def schoutenStep {n p q : ℕ}
    (S₁ : Alt[p - 1] →ₗ[R] Alt[q] →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A)
    (S₂ : Alt[p] →ₗ[R] Alt[q - 1] →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) :
    Alt[p] →ₗ[R] Alt[q] →ₗ[R] A →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A :=
  LinearMap.mk₂ R
    (fun P Q ↦ S₁.flip Q ∘ₗ (ins p).flip P + (-1 : R) ^ (p + 1) • S₂ P ∘ₗ (ins q).flip Q)
    (fun _ _ _ ↦ by ext; simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.smul_apply, smul_add]; abel_nf)
    (fun c P Q ↦ by
      ext a v
      simp only [map_smul, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        LinearMap.smul_apply, smul_add, _root_.add_apply, _root_.smul_apply]
      rw [smul_comm c ((-1 : R) ^ (p + 1))])
    (fun _ _ _ ↦ by ext; simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.smul_apply, smul_add]; abel_nf)
    (fun c P Q ↦ by
      ext a v
      simp only [map_smul, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        LinearMap.smul_apply, smul_add, _root_.add_apply, _root_.smul_apply]
      rw [smul_comm c ((-1 : R) ^ (p + 1))])

/-- The bracket in `n` arguments with values in multilinear maps, through the insertion rule
`ι_a [P, Q] = [ι_a P, Q] + (-1)^(p + 1) [P, ι_a Q]`. -/
private def schoutenAux :
    (n p q : ℕ) → Alt[p] →ₗ[R] Alt[q] →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A
  | 0, p, q => schoutenZero p q
  | n + 1, p, q => (schoutenStep (schoutenAux n (p - 1) q) (schoutenAux n p (q - 1))).compr₂
      (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) A).symm

private theorem schoutenAux_succ_apply (n p q : ℕ) (P : Alt[p]) (Q : Alt[q])
    (v : Fin (n + 1) → A) :
    schoutenAux (n + 1) p q P Q v =
      schoutenAux n (p - 1) q (ins p (v 0) P) Q (tail v) +
        (-1 : R) ^ (p + 1) • schoutenAux n p (q - 1) P (ins q (v 0) Q) (tail v) := by
  simp [schoutenAux, schoutenStep]

/-- Inserting the first argument of the bracket a second time gives zero. -/
private theorem schoutenAux_cons_ins (m p q : ℕ) (P : Alt[p]) (Q : Alt[q]) (a : A)
    (w : Fin m → A) :
    schoutenAux (m + 1) (p - 1) q (ins p a P) Q (Matrix.vecCons a w) +
      (-1 : R) ^ (p + 1) • schoutenAux (m + 1) p (q - 1) P (ins q a Q) (Matrix.vecCons a w) =
        0 := by
  have h₁ : schoutenAux m (p - 1 - 1) q (ins (p - 1) a (ins p a P)) Q = 0 := by
    rw [ins_ins, LinearMap.map_zero₂]
  have h₂ : schoutenAux m p (q - 1 - 1) P (ins (q - 1) a (ins q a Q)) = 0 := by
    rw [ins_ins]
    exact (schoutenAux m p (q - 1 - 1) P).map_zero
  rw [schoutenAux_succ_apply, schoutenAux_succ_apply]
  simp only [Matrix.cons_val_zero, h₁, h₂, _root_.zero_apply, zero_add, smul_zero, add_zero]
  rcases p with _ | p
  · simp only [ins_zero, LinearMap.map_zero₂, _root_.zero_apply, smul_zero, add_zero]
  · have h : (-1 : R) ^ (p + 1 - 1 + 1) = -((-1 : R) ^ (p + 1 + 1)) := by
      rw [Nat.add_sub_cancel, pow_succ _ (p + 1)]
      ring
    rw [h, neg_smul, neg_add_cancel]

/-- The multilinear bracket vanishes on tuples with two equal entries. -/
private theorem schoutenAux_map_eq_zero_of_eq :
    ∀ (n p q : ℕ) (P : Alt[p]) (Q : Alt[q]) (v : Fin n → A) (i j : Fin n),
      v i = v j → i ≠ j → schoutenAux n p q P Q v = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ i ↦ i.elim0
  | succ n ih =>
    intro p q P Q v i j hv hij
    cases n with
    | zero => exact absurd (Subsingleton.elim (α := Fin 1) i j) hij
    | succ m =>
    -- By induction, `schoutenAux (m + 1)` is alternating; assemble it into the bilinear map `D`.
    let D (p q : ℕ) : Alt[p] →ₗ[R] Alt[q] →ₗ[R] Alt[m + 1] :=
      LinearMap.mk₂ R (fun P Q ↦ ⟨schoutenAux (m + 1) p q P Q, ih p q P Q⟩)
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    have hD (p q : ℕ) (P : Alt[p]) (Q : Alt[q]) (w : Fin (m + 1) → A) :
        D p q P Q w = schoutenAux (m + 1) p q P Q w := (rfl)
    let g : A →ₗ[R] Alt[m + 1] :=
      (D (p - 1) q).flip Q ∘ₗ (ins p).flip P + (-1 : R) ^ (p + 1) • D p (q - 1) P ∘ₗ (ins q).flip Q
    have hg : ∀ a, (g a).curryLeft a = 0 := fun a ↦ by
      ext w
      simpa [g, hD] using schoutenAux_cons_ins m p q P Q a w
    have h := (uncurryLeft g hg).map_eq_zero_of_eq v hv hij
    rw [uncurryLeft_apply] at h
    rw [schoutenAux_succ_apply]
    simpa [g, hD] using h

/-! ### The Schouten bracket -/

/-- The **Schouten bracket** of alternating maps `P` in `p` arguments and `Q` in `q` arguments, as
an alternating map in `n` arguments. It is determined by `[P, f] = P(f)` and `[f, Q] = -Q(f)` for
`P`, `Q` in one and `f` in zero arguments, and by the rule
`ι_a [P, Q] = [ι_a P, Q] + (-1)^(p - 1) [P, ι_a Q]` for inserting a first argument `a`. It vanishes
unless `n + 1 = p + q`. -/
def schoutenBracket (n p q : ℕ) : Alt[p] →ₗ[R] Alt[q] →ₗ[R] Alt[n] :=
  LinearMap.mk₂ R
    (fun P Q ↦ ⟨schoutenAux n p q P Q, schoutenAux_map_eq_zero_of_eq n p q P Q⟩)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

private theorem schoutenBracket_apply_eq (n p q : ℕ) (P : Alt[p]) (Q : Alt[q]) (v : Fin n → A) :
    schoutenBracket n p q P Q v = schoutenAux n p q P Q v := (rfl)

private theorem schoutenBracket_succ_apply (n p q : ℕ) (P : Alt[p]) (Q : Alt[q])
    (v : Fin (n + 1) → A) :
    schoutenBracket (n + 1) p q P Q v =
      schoutenBracket n (p - 1) q (ins p (v 0) P) Q (tail v) +
        (-1 : R) ^ (p + 1) • schoutenBracket n p (q - 1) P (ins q (v 0) Q) (tail v) :=
  schoutenAux_succ_apply n p q P Q v

/-- In degree zero, `[P, f] = P(f)` for `P` in one argument and `f` in none. -/
@[simp]
theorem schoutenBracket_one_zero_apply (P : Alt[1]) (Q : Alt[0]) (v : Fin 0 → A) :
    schoutenBracket 0 1 0 P Q v = P ![Q ![]] := (rfl)

/-- In degree zero, `[f, Q] = -Q(f)` for `f` in no argument and `Q` in one. -/
@[simp]
theorem schoutenBracket_zero_one_apply (P : Alt[0]) (Q : Alt[1]) (v : Fin 0 → A) :
    schoutenBracket 0 0 1 P Q v = -Q ![P ![]] := (rfl)

theorem schoutenBracket_succ_succ_apply (n p q : ℕ) (P : Alt[p + 1]) (Q : Alt[q + 1])
    (v : Fin (n + 1) → A) :
    schoutenBracket (n + 1) (p + 1) (q + 1) P Q v =
      schoutenBracket n p (q + 1) (P.curryLeft (v 0)) Q (tail v) +
        (-1 : R) ^ p • schoutenBracket n (p + 1) q P (Q.curryLeft (v 0)) (tail v) := by
  rw [schoutenBracket_succ_apply, show (-1 : R) ^ (p + 1 + 1) = (-1) ^ p by ring]
  rfl

theorem schoutenBracket_zero_succ_apply (n q : ℕ) (P : Alt[0]) (Q : Alt[q + 1])
    (v : Fin (n + 1) → A) :
    schoutenBracket (n + 1) 0 (q + 1) P Q v =
      -schoutenBracket n 0 q P (Q.curryLeft (v 0)) (tail v) := by
  rw [schoutenBracket_succ_apply, ins_zero, LinearMap.map_zero₂, zero_apply, zero_add, zero_add,
    pow_one, neg_one_smul]
  rfl

theorem schoutenBracket_succ_zero_apply (n p : ℕ) (P : Alt[p + 1]) (Q : Alt[0])
    (v : Fin (n + 1) → A) :
    schoutenBracket (n + 1) (p + 1) 0 P Q v =
      schoutenBracket n p 0 (P.curryLeft (v 0)) Q (tail v) := by
  rw [schoutenBracket_succ_apply, ins_zero, LinearMap.map_zero, zero_apply, smul_zero, add_zero]
  rfl

/-- The bracket of two alternating maps in no argument vanishes. -/
@[simp]
theorem schoutenBracket_zero_zero (n : ℕ) : schoutenBracket n 0 0 = (0 : Alt[0] →ₗ[R] _) := by
  ext P Q v
  cases n with
  | zero => rfl
  | succ n =>
    rw [schoutenBracket_succ_apply, ins_zero, ins_zero, LinearMap.map_zero₂, LinearMap.map_zero]
    simp

/-- **The insertion rule** `ι_a [P, Q] = [ι_a P, Q] + (-1)^(p - 1) [P, ι_a Q]` for `P` in `p + 1`
arguments and `Q` in `q + 1` arguments. -/
theorem curryLeft_schoutenBracket (n p q : ℕ) (P : Alt[p + 1]) (Q : Alt[q + 1]) (a : A) :
    (schoutenBracket (n + 1) (p + 1) (q + 1) P Q).curryLeft a =
      schoutenBracket n p (q + 1) (P.curryLeft a) Q +
        (-1 : R) ^ p • schoutenBracket n (p + 1) q P (Q.curryLeft a) := by
  ext w
  simp [schoutenBracket_succ_succ_apply]

/-- The insertion rule for `f` in no argument: `ι_a [f, Q] = -[f, ι_a Q]`. -/
theorem curryLeft_schoutenBracket_zero_left (n q : ℕ) (P : Alt[0]) (Q : Alt[q + 1]) (a : A) :
    (schoutenBracket (n + 1) 0 (q + 1) P Q).curryLeft a =
      -schoutenBracket n 0 q P (Q.curryLeft a) := by
  ext w
  simp [schoutenBracket_zero_succ_apply]

/-- The insertion rule for `g` in no argument: `ι_a [P, g] = [ι_a P, g]`. -/
theorem curryLeft_schoutenBracket_zero_right (n p : ℕ) (P : Alt[p + 1]) (Q : Alt[0]) (a : A) :
    (schoutenBracket (n + 1) (p + 1) 0 P Q).curryLeft a =
      schoutenBracket n p 0 (P.curryLeft a) Q := by
  ext w
  simp [schoutenBracket_succ_zero_apply]

/-- In degree one, the bracket of `X` and `Y` in one argument is the commutator
`[X, Y](a) = X(Y(a)) - Y(X(a))`. -/
theorem schoutenBracket_one_one_apply (X Y : Alt[1]) (v : Fin 1 → A) :
    schoutenBracket 1 1 1 X Y v = X ![Y ![v 0]] - Y ![X ![v 0]] := by
  rw [schoutenBracket_succ_succ_apply, pow_zero, one_smul, schoutenBracket_zero_one_apply,
    schoutenBracket_one_zero_apply, curryLeft_apply_apply, curryLeft_apply_apply, neg_add_eq_sub]

/-- In degree one, the bracket of `P` in two arguments and `g` in none is `[P, g](a) = P(a, g)`. -/
theorem schoutenBracket_two_zero_apply (P : Alt[2]) (Q : Alt[0]) (v : Fin 1 → A) :
    schoutenBracket 1 2 0 P Q v = P ![v 0, Q ![]] := by
  rw [schoutenBracket_succ_zero_apply, schoutenBracket_one_zero_apply, curryLeft_apply_apply]

/-- In degree one, the bracket of `f` in no argument and `Q` in two is `[f, Q](a) = Q(a, f)`. -/
theorem schoutenBracket_zero_two_apply (P : Alt[0]) (Q : Alt[2]) (v : Fin 1 → A) :
    schoutenBracket 1 0 2 P Q v = Q ![v 0, P ![]] := by
  rw [schoutenBracket_zero_succ_apply, schoutenBracket_zero_one_apply, curryLeft_apply_apply,
    neg_neg]

/-- The bracket of alternating maps in `p` and `q` arguments has `p + q - 1` arguments: in any other
number of arguments it vanishes. -/
theorem schoutenBracket_eq_zero_of_ne {n p q : ℕ} (h : p + q ≠ n + 1) :
    schoutenBracket n p q = (0 : Alt[p] →ₗ[R] Alt[q] →ₗ[R] Alt[n]) := by
  induction n generalizing p q with
  | zero =>
    ext P Q v
    rcases p with _ | _ | p <;> rcases q with _ | _ | q <;> first | rfl | omega
  | succ n ih =>
    ext P Q v
    rcases p with _ | p <;> rcases q with _ | q
    · simp
    · simp [schoutenBracket_zero_succ_apply, ih (show 0 + q ≠ n + 1 by omega)]
    · simp [schoutenBracket_succ_zero_apply, ih (show p + 0 ≠ n + 1 by omega)]
    · simp [schoutenBracket_succ_succ_apply, ih (show p + (q + 1) ≠ n + 1 by omega),
        ih (show p + 1 + q ≠ n + 1 by omega)]

/-! ### Graded antisymmetry -/

/-- `(-1)^b = (-1)^a` when `b - a` is even. -/
private theorem neg_one_pow_eq_of_eq_add_two_mul {a b : ℕ} (k : ℕ) (h : b = a + 2 * k) :
    (-1 : R) ^ b = (-1) ^ a := by
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Graded antisymmetry** of the Schouten bracket: `[P, Q] = -(-1)^((p - 1)(q - 1)) [Q, P]`, the
sign being written with `(p + 1)(q + 1)`, which has the same parity. -/
theorem schoutenBracket_comm (n p q : ℕ) (P : Alt[p]) (Q : Alt[q]) :
    schoutenBracket n p q P Q = -(-1 : R) ^ ((p + 1) * (q + 1)) • schoutenBracket n q p Q P := by
  induction n generalizing p q with
  | zero =>
    by_cases h : p + q = 1
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : p = 1 ∧ q = 0 ∨ p = 0 ∧ q = 1 := by omega
      · ext v
        simp
      · ext v
        simp
    · rw [schoutenBracket_eq_zero_of_ne h, schoutenBracket_eq_zero_of_ne (by omega)]
      simp
  | succ n ih =>
    refine curryLeft_injective (LinearMap.ext fun a ↦ ?_)
    rw [curryLeft_smul', LinearMap.smul_apply]
    rcases p with _ | p <;> rcases q with _ | q
    · simp
    · rw [curryLeft_schoutenBracket_zero_left, curryLeft_schoutenBracket_zero_right, ih]
      module
    · rw [curryLeft_schoutenBracket_zero_right, curryLeft_schoutenBracket_zero_left, ih]
      module
    · rw [curryLeft_schoutenBracket, curryLeft_schoutenBracket, ih p (q + 1), ih (p + 1) q,
        ← neg_one_pow_eq_of_eq_add_two_mul (a := (p + 1) * (q + 1 + 1))
          (b := (p + 1 + 1) * (q + 1 + 1) + q) (q + 1) (by ring)]
      module

/-! ### The bracket of multiderivations -/

end AlternatingMap

namespace AlternatingMap

section Multiderivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

local notation "Alt[" n "]" => A [⋀^Fin n]→ₗ[R] A
local notation "Der[" n "]" => multiderivations R A A (Fin n)

/-- `Fin.update_cons_zero` for `Matrix.vecCons`, in the form `simp` can use. -/
private theorem update_vecCons_zero {α : Type*} {k : ℕ} (x a : α) (w : Fin k → α) :
    Function.update (Matrix.vecCons x w) 0 a = Matrix.vecCons a w :=
  Fin.update_cons_zero ..

/-- An alternating map in one argument that is a derivation is a multiderivation. -/
private theorem mem_multiderivations_one_of_eq_derivation {D : Alt[1]} (δ : Derivation R A A)
    (h : ∀ a, D ![a] = δ a) : D ∈ Der[1] := by
  refine mem_multiderivations_of_leibniz 0 fun v a b ↦ ?_
  have hv (c : A) : Function.update v 0 c = ![c] := funext fun i ↦ by fin_cases i; rfl
  simp only [hv, h, δ.leibniz]

/-- An alternating map in at least two arguments whose interior products are multiderivations is
a multiderivation. -/
private theorem mem_multiderivations_of_curryLeft_mem {m : ℕ} {D : Alt[m + 2]}
    (h : ∀ a, D.curryLeft a ∈ Der[m + 1]) : D ∈ Der[m + 2] := by
  refine mem_multiderivations_of_leibniz 1 fun v a b ↦ ?_
  have hv (c : A) :
      D (Function.update v 1 c) = D.curryLeft (v 0) (Function.update (tail v) 0 c) := by
    simp only [curryLeft_apply_apply, Matrix.vecCons, Fin.cons_update, Fin.cons_self_tail]
    rfl
  rw [hv, hv, hv]
  exact (mem_multiderivations.1 (h (v 0)) (tail v) 0).2 a b

/-- **The Schouten bracket of multiderivations is a multiderivation.** -/
theorem schoutenBracket_mem_multiderivations {n p q : ℕ} {P : Alt[p]} {Q : Alt[q]}
    (hP : P ∈ Der[p]) (hQ : Q ∈ Der[q]) : schoutenBracket n p q P Q ∈ Der[n] := by
  induction n generalizing p q with
  | zero => exact mem_multiderivations.2 fun _ i ↦ i.elim0
  | succ n ih =>
    cases n with
    | zero =>
      by_cases h : p + q = 2
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
            p = 2 ∧ q = 0 ∨ p = 1 ∧ q = 1 ∨ p = 0 ∧ q = 2 := by omega
        · refine mem_multiderivations_one_of_eq_derivation
            (derivationAt P hP ![0, Q ![]] 0) fun a ↦ ?_
          simp [schoutenBracket_two_zero_apply, update_vecCons_zero]
        · refine mem_multiderivations_one_of_eq_derivation
            ⁅derivationAt P hP ![0] 0, derivationAt Q hQ ![0] 0⁆ fun a ↦ ?_
          simp [schoutenBracket_one_one_apply, Derivation.commutator_apply, update_vecCons_zero]
        · refine mem_multiderivations_one_of_eq_derivation
            (derivationAt Q hQ ![0, P ![]] 0) fun a ↦ ?_
          simp [schoutenBracket_zero_two_apply, update_vecCons_zero]
      · rw [schoutenBracket_eq_zero_of_ne h]
        exact zero_mem _
    | succ m =>
      refine mem_multiderivations_of_curryLeft_mem fun a ↦ ?_
      rcases p with _ | p <;> rcases q with _ | q
      · simp
      · rw [curryLeft_schoutenBracket_zero_left]
        exact neg_mem (ih hP (curryLeft_mem_multiderivations hQ a))
      · rw [curryLeft_schoutenBracket_zero_right]
        exact ih (curryLeft_mem_multiderivations hP a) hQ
      · rw [curryLeft_schoutenBracket]
        exact add_mem (ih (curryLeft_mem_multiderivations hP a) hQ)
          (Submodule.smul_of_tower_mem _ _ (ih hP (curryLeft_mem_multiderivations hQ a)))

end Multiderivation

end AlternatingMap
