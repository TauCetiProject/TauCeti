/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Line.Derivation
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Iterated directional derivatives of multivariate polynomials

For a list of directions `v₁, …, vₙ : σ → R`, the iterated directional derivative
`MvPolynomial.iteratedLineDerivation [v₁, …, vₙ] = ∂_{v₁} ⋯ ∂_{vₙ}` is the composite of the line
derivations `MvPolynomial.lineDerivation vᵢ`. It is symmetric and multilinear in the directions,
and it lowers homogeneous components by `n` degrees. In particular its constant term only sees the
component of degree `n`, and for `p` homogeneous of degree `n` the constant term of `(∂_v)ⁿ p` is
`n! p(v)`.

## Main definitions

* `MvPolynomial.iteratedLineDerivation vs`: the composite of the derivatives in the directions of
  the list `vs`, as a linear endomorphism of `MvPolynomial σ R`.

## Main results

* `MvPolynomial.iteratedLineDerivation_eq_of_perm`: permuting the directions does not change the
  iterated derivative.
* `MvPolynomial.iteratedLineDerivation_ofFn_update_add`,
  `MvPolynomial.iteratedLineDerivation_ofFn_update_smul`: it is multilinear in the directions.
* `MvPolynomial.homogeneousComponent_iteratedLineDerivation`,
  `MvPolynomial.constantCoeff_iteratedLineDerivation`: its effect on homogeneous components, and
  the component that contributes to its constant term.
* `MvPolynomial.IsHomogeneous.constantCoeff_iteratedLineDerivation_replicate`: the constant term of
  `(∂_v)ⁿ p` is `n! p(v)` for `p` homogeneous of degree `n`.
-/

public section

open scoped Nat

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The iterated directional derivative `∂_{v₁} ⋯ ∂_{vₙ}` along a list `[v₁, …, vₙ]` of
directions. The order of the directions is irrelevant
(`MvPolynomial.iteratedLineDerivation_eq_of_perm`). -/
noncomputable def iteratedLineDerivation (vs : List (σ → R)) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (vs.map fun v ↦ ((lineDerivation v).toLinearMap : Module.End R (MvPolynomial σ R))).prod

/-- The iterated derivative along the empty list is the identity. -/
@[simp]
theorem iteratedLineDerivation_nil :
    iteratedLineDerivation ([] : List (σ → R)) = LinearMap.id := by
  rw [iteratedLineDerivation, List.map_nil, List.prod_nil, Module.End.one_eq_id]

/-- Consing a direction applies one more directional derivative on the outside. -/
@[simp]
theorem iteratedLineDerivation_cons_apply (v : σ → R) (vs : List (σ → R)) (p : MvPolynomial σ R) :
    iteratedLineDerivation (v :: vs) p = lineDerivation v (iteratedLineDerivation vs p) := by
  simp [iteratedLineDerivation]

/-- Permuting the directions does not change an iterated directional derivative. -/
theorem iteratedLineDerivation_eq_of_perm {vs ws : List (σ → R)} (h : vs.Perm ws) :
    iteratedLineDerivation vs = iteratedLineDerivation ws :=
  (h.map _).prod_eq' <| List.pairwise_map.2 <| List.pairwise_of_forall fun u v ↦
    LinearMap.ext (lineDerivation_comm u v)

/-- The outermost directional derivative may instead be taken innermost. -/
theorem iteratedLineDerivation_lineDerivation (v : σ → R) (vs : List (σ → R))
    (p : MvPolynomial σ R) :
    iteratedLineDerivation vs (lineDerivation v p) = iteratedLineDerivation (v :: vs) p := by
  induction vs with
  | nil => simp
  | cons w vs ih =>
    rw [iteratedLineDerivation_cons_apply, ih]
    simp only [iteratedLineDerivation_cons_apply, lineDerivation_comm v w]

/-- Iterated directional derivatives commute with partial derivatives. -/
theorem pderiv_iteratedLineDerivation (j : σ) (vs : List (σ → R)) (p : MvPolynomial σ R) :
    pderiv j (iteratedLineDerivation vs p) = iteratedLineDerivation vs (pderiv j p) := by
  classical
  rw [← lineDerivation_single, iteratedLineDerivation_lineDerivation,
    iteratedLineDerivation_cons_apply]

/-- In the directions of standard basis vectors the iterated directional derivative is the
iterated partial derivative. -/
theorem iteratedLineDerivation_map_single [DecidableEq σ] (l : List σ) (p : MvPolynomial σ R) :
    iteratedLineDerivation (l.map fun i ↦ Pi.single i 1) p = l.foldr (fun i q ↦ pderiv i q) p := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

/-- Coefficient maps commute with iterated directional derivatives. -/
theorem map_iteratedLineDerivation {S : Type*} [CommSemiring S] (g : R →+* S)
    (vs : List (σ → R)) (p : MvPolynomial σ R) :
    map g (iteratedLineDerivation vs p) =
      iteratedLineDerivation (vs.map fun v i ↦ g (v i)) (map g p) := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [map_lineDerivation, ih]

/-- Iterated derivatives in `n` directions lower homogeneous components by `n` degrees. -/
theorem homogeneousComponent_iteratedLineDerivation (n : ℕ) (vs : List (σ → R))
    (p : MvPolynomial σ R) :
    homogeneousComponent n (iteratedLineDerivation vs p) =
      iteratedLineDerivation vs (homogeneousComponent (n + vs.length) p) := by
  induction vs generalizing n with
  | nil => simp
  | cons v vs ih =>
    rw [iteratedLineDerivation_cons_apply, homogeneousComponent_lineDerivation, ih,
      iteratedLineDerivation_cons_apply, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

/-- The constant term of an iterated derivative in `n` directions only sees the homogeneous
component of degree `n`. -/
theorem constantCoeff_iteratedLineDerivation (vs : List (σ → R)) (p : MvPolynomial σ R) :
    constantCoeff (iteratedLineDerivation vs p) =
      constantCoeff (iteratedLineDerivation vs (homogeneousComponent vs.length p)) := by
  have h := congrArg constantCoeff (homogeneousComponent_iteratedLineDerivation 0 vs p)
  rwa [homogeneousComponent_zero, constantCoeff_C, ← constantCoeff_eq, zero_add] at h

/-- Differentiating a homogeneous polynomial in the direction `v` as often as its degree `n` gives
`n!` times its value at `v`. -/
theorem IsHomogeneous.constantCoeff_iteratedLineDerivation_replicate {n : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) (v : σ → R) :
    constantCoeff (iteratedLineDerivation (List.replicate n v) p) = n ! * eval v p := by
  induction n generalizing p with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hp.totalDegree_le)]
    simp
  | succ n ih =>
    rw [List.replicate_succ, ← iteratedLineDerivation_lineDerivation, ih (hp.lineDerivation v),
      hp.eval_lineDerivation_self, Nat.factorial_succ, Nat.cast_mul]
    ring

/-! ### Multilinearity in the directions -/

/-- The iterated directional derivative is a multilinear function of its directions. -/
private theorem exists_multilinearMap_eq_iteratedLineDerivation (m : ℕ) :
    ∃ F : (Π (_ : Fin m), σ → R) →ₘₗ[R] Module.End R (MvPolynomial σ R),
      ∀ u, F u = iteratedLineDerivation (List.ofFn u) := by
  let L : (σ → R) →ₗ[R] Module.End R (MvPolynomial σ R) :=
    { toFun v := (lineDerivation v).toLinearMap
      map_add' v w := by rw [lineDerivation_add, Derivation.coe_add_linearMap]
      map_smul' c v := by rw [lineDerivation_smul, Derivation.coe_smul_linearMap,
        RingHom.id_apply] }
  refine ⟨(MultilinearMap.mkPiAlgebraFin R m _).compLinearMap fun _ ↦ L, fun u ↦ ?_⟩
  rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
    iteratedLineDerivation, List.map_ofFn]
  simp [L, Function.comp_def]

/-- An iterated directional derivative is additive in each direction. -/
theorem iteratedLineDerivation_ofFn_update_add {m : ℕ} (u : Fin m → σ → R) (i : Fin m)
    (v w : σ → R) :
    iteratedLineDerivation (List.ofFn (Function.update u i (v + w))) =
      iteratedLineDerivation (List.ofFn (Function.update u i v)) +
        iteratedLineDerivation (List.ofFn (Function.update u i w)) := by
  obtain ⟨F, hF⟩ := exists_multilinearMap_eq_iteratedLineDerivation (R := R) (σ := σ) m
  simp only [← hF, F.map_update_add]

/-- An iterated directional derivative is homogeneous in each direction. -/
theorem iteratedLineDerivation_ofFn_update_smul {m : ℕ} (u : Fin m → σ → R) (i : Fin m)
    (c : R) (v : σ → R) :
    iteratedLineDerivation (List.ofFn (Function.update u i (c • v))) =
      c • iteratedLineDerivation (List.ofFn (Function.update u i v)) := by
  obtain ⟨F, hF⟩ := exists_multilinearMap_eq_iteratedLineDerivation (R := R) (σ := σ) m
  simp only [← hF, F.map_update_smul, RingHom.id_apply]

end MvPolynomial
