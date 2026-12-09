/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo.RealRotation
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Inequivalence of the representations of `SO(n)` on harmonic polynomials

For `n ≥ 2` the spaces `H_l` of harmonic homogeneous polynomials of degree `l` in `n` real
variables carry pairwise inequivalent representations of the rotation group `SO(n)`: for
`l ≠ l'` no linear isomorphism `H_l ≃ H_{l'}` intertwines the actions.

For `n ≥ 3` the dimension of `H_l` is strictly increasing in `l`
(`MvPolynomial.strictMono_finrank_harmonicSubmodule`), so the two spaces are not even isomorphic
as vector spaces. For `n = 2` the spaces `H_l` with `l ≥ 1` are all planes, and the argument uses
the action of a rotation. Over a field of characteristic zero with a square root `a` of `-1`,
the powers `(X₀ + a X₁)^l` and `(X₀ - a X₁)^l` span `H_l`, and the substitution along
`!![c, s; -s, c]` multiplies them by `(c - a s)^l` and `(c + a s)^l`. Hence this substitution
`T` satisfies the quadratic relation

`T² q = ((c - a s)^l + (c + a s)^l) T q - (c² + s²)^l q` on `H_l`.

Over `ℝ`, by passing to `ℂ`, the rotation by `θ` satisfies `T² p = 2 cos (l θ) T p - p` on `H_l`:
it acts on `H_l` with the eigenvalues `e^{± i l θ}`, and `2 cos (l θ)` is its trace for `l ≥ 1`.
At `θ = π / (l + l')` the numbers `cos (l θ)` and `cos (l' θ)` differ when `l ≠ l'`, which
excludes an intertwining isomorphism.

## Main results

* `MvPolynomial.linearSubst_linearSubst_of_mem_harmonicSubmodule_fin_two`: the quadratic relation
  of the substitution along `!![c, s; -s, c]` on `H_l`.
* `MvPolynomial.linearSubst_linearSubst_cos_sin_of_mem_harmonicSubmodule` and
  `MvPolynomial.harmonicRep_harmonicRep_of_coe_eq_planeRotation`: over `ℝ`, the rotation by
  `θ` satisfies `T² p = 2 cos (l θ) T p - p` on `H_l`.
* `MvPolynomial.not_exists_linearEquiv_harmonicRep`: for `n ≥ 2` and `l ≠ l'`, no linear
  isomorphism `H_l ≃ H_{l'}` intertwines the actions of `SO(n)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer (1993), §9.2.6, pp. 35–36.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel (1984), §9.1, p. 323.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS (1980), §7, pp. 23–24.
-/

public section

open Matrix

namespace MvPolynomial

section Field

variable {K : Type*} [Field K] [CharZero K] {a : K}

/-- Over a field of characteristic zero with a square root `a` of `-1`, the substitution `T`
along `!![c, s; -s, c]` satisfies on the harmonic homogeneous polynomials of degree `l` in two
variables the quadratic relation `T² q = ((c - a s)^l + (c + a s)^l) T q - (c² + s²)^l q`: it
multiplies `(X₀ + a X₁)^l` by `(c - a s)^l` and `(X₀ - a X₁)^l` by `(c + a s)^l`. -/
theorem linearSubst_linearSubst_of_mem_harmonicSubmodule_fin_two (ha : a ^ 2 = -1) (c s : K)
    {l : ℕ} {q : MvPolynomial (Fin 2) K} (hq : q ∈ harmonicSubmodule (Fin 2) K l) :
    linearSubst !![c, s; -s, c] (linearSubst !![c, s; -s, c] q) =
      C ((c - a * s) ^ l + (c + a * s) ^ l) * linearSubst !![c, s; -s, c] q -
        C ((c ^ 2 + s ^ 2) ^ l) * q := by
  have hneg : (X 0 - C a * X 1 : MvPolynomial (Fin 2) K) = X 0 + C (-a) * X 1 := by
    rw [map_neg, neg_mul, sub_eq_add_neg]
  have hcs : c ^ 2 + s ^ 2 = (c - a * s) * (c + a * s) := by linear_combination s ^ 2 * ha
  rw [harmonicSubmodule_fin_two_eq_span ha] at hq
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hq
  -- The two generators are eigenvectors of the substitution.
  have hT (b : K) (hb : b ^ 2 = -1) (z : K) :
      linearSubst !![c, s; -s, c] (z • (X 0 + C b * X 1 : MvPolynomial (Fin 2) K) ^ l) =
        (c - b * s) ^ l • z • (X 0 + C b * X 1 : MvPolynomial (Fin 2) K) ^ l := by
    rw [map_smul, map_pow, linearSubst_X_add_C_mul_X hb, mul_pow, ← map_pow, ← smul_eq_C_mul,
      smul_comm]
  rw [hneg, hcs, mul_pow, map_add, hT a ha, hT (-a) (by rw [neg_sq, ha]), map_add, map_smul,
    hT a ha, map_smul, hT (-a) (by rw [neg_sq, ha])]
  simp only [smul_eq_C_mul, map_add, map_mul, map_pow, map_sub, map_neg]
  ring

end Field

section Real

/-- On the harmonic homogeneous polynomials of degree `l` in two real variables, the substitution
`T` along the rotation matrix `!![cos θ, sin θ; -sin θ, cos θ]` satisfies
`T² p = 2 cos (l θ) T p - p`. -/
theorem linearSubst_linearSubst_cos_sin_of_mem_harmonicSubmodule (θ : ℝ) {l : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ harmonicSubmodule (Fin 2) ℝ l) :
    linearSubst !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
        (linearSubst !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] p) =
      C (2 * Real.cos (l * θ)) *
        linearSubst !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] p - p := by
  have hM : (!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]).map Complex.ofRealHom =
      !![Complex.cos θ, Complex.sin θ; -Complex.sin θ, Complex.cos θ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : (Complex.cos θ - Complex.I * Complex.sin θ) ^ l =
      Complex.cos (l * θ) - Complex.sin (l * θ) * Complex.I := by
    have h := Complex.cos_add_sin_mul_I_pow l (-θ : ℂ)
    rw [Complex.cos_neg, Complex.sin_neg, mul_neg, Complex.cos_neg, Complex.sin_neg] at h
    linear_combination h
  have h2 : (Complex.cos θ + Complex.I * Complex.sin θ) ^ l =
      Complex.cos (l * θ) + Complex.sin (l * θ) * Complex.I := by
    rw [← Complex.cos_add_sin_mul_I_pow, mul_comm Complex.I]
  apply map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_linearSubst, map_linearSubst, map_sub, map_mul, map_linearSubst, hM,
    linearSubst_linearSubst_of_mem_harmonicSubmodule_fin_two Complex.I_sq _ _
      (map_mem_harmonicSubmodule Complex.ofRealHom hp), h1, h2, Complex.cos_sq_add_sin_sq,
    one_pow, map_one, one_mul, map_C]
  congr 3
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

open Matrix.SpecialOrthogonalGroup in
/-- An orthogonal matrix `g` that is the rotation of the plane by `θ` acts on the harmonic
homogeneous polynomials of degree `l` in two real variables with
`g • (g • p) = 2 cos (l θ) • (g • p) - p`. -/
theorem harmonicRep_harmonicRep_of_coe_eq_planeRotation {g : Matrix.orthogonalGroup (Fin 2) ℝ}
    {θ : ℝ} (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = planeRotation θ) (l : ℕ)
    (p : harmonicSubmodule (Fin 2) ℝ l) :
    harmonicRep (Fin 2) ℝ l g (harmonicRep (Fin 2) ℝ l g p) =
      (2 * Real.cos (l * θ)) • harmonicRep (Fin 2) ℝ l g p - p := by
  have hM : (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by
    rw [hg, coe_planeRotation]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine Subtype.ext ?_
  simp only [coe_harmonicRep_apply, Submodule.coe_sub, Submodule.coe_smul, smul_eq_C_mul, hM]
  exact linearSubst_linearSubst_cos_sin_of_mem_harmonicSubmodule θ p.property

open Matrix.SpecialOrthogonalGroup Matrix.specialOrthogonalGroup in
/-- **Inequivalence of the harmonic representations.** For `n ≥ 2` and `l ≠ l'`, no linear
isomorphism between the spaces of harmonic homogeneous polynomials of degrees `l` and `l'` in
`n` real variables intertwines the actions of `SO(n)`, which acts through
`MvPolynomial.harmonicRep` and the inclusion of `SO(n)` in `O(n)`. For `n = 1` the spaces of
degrees `0` and `1` are both lines with the trivial action of `SO(1)`, so the hypothesis on `n`
cannot be dropped. -/
theorem not_exists_linearEquiv_harmonicRep {n : ℕ} (hn : 2 ≤ n) {l l' : ℕ} (hll' : l ≠ l') :
    ¬ ∃ e : harmonicSubmodule (Fin n) ℝ l ≃ₗ[ℝ] harmonicSubmodule (Fin n) ℝ l',
      ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ p,
        e (harmonicRep (Fin n) ℝ l (toOrthogonalGroup g) p) =
          harmonicRep (Fin n) ℝ l' (toOrthogonalGroup g) (e p) := by
  rintro ⟨e, he⟩
  rcases hn.eq_or_lt with rfl | hn
  swap
  · exact hll' ((strictMono_finrank_harmonicSubmodule (K := ℝ)
      (by rwa [Fintype.card_fin])).injective e.finrank_eq)
  have hpos : (0 : ℝ) < l + l' := by
    have : 0 < l + l' := by omega
    exact_mod_cast this
  -- At the angle `θ = π / (l + l')` both `l θ` and `l' θ` lie in `[0, π]`, where `cos` is
  -- injective.
  have hmem (k : ℕ) (hk : k ≤ l + l') : (k : ℝ) * (Real.pi / (l + l')) ∈ Set.Icc 0 Real.pi := by
    have hk' : (k : ℝ) ≤ l + l' := by exact_mod_cast hk
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith [Real.pi_pos]
  obtain ⟨q, hq⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).1
    (finrank_harmonicSubmodule_pos (σ := Fin 2) (K := ℝ) (by rw [Fintype.card_fin]) l)
  -- Transporting the quadratic relation of a rotation along `e` and comparing it with the
  -- relation on the target gives `cos (l' θ) = cos (l θ)` for every angle `θ`.
  have hcos (θ : ℝ) : Real.cos (l' * θ) = Real.cos (l * θ) := by
    have hg := coe_toOrthogonalGroup (planeRotation θ)
    have h := congrArg e (harmonicRep_harmonicRep_of_coe_eq_planeRotation hg l q)
    rw [he, he, map_sub, map_smul, he, harmonicRep_harmonicRep_of_coe_eq_planeRotation hg,
      sub_left_inj] at h
    have hv : harmonicRep (Fin 2) ℝ l' (toOrthogonalGroup (planeRotation θ)) (e q) ≠ 0 :=
      fun h0 ↦ hq <| e.injective <| by
        rw [map_zero, ← Representation.inv_self_apply (harmonicRep (Fin 2) ℝ l')
          (toOrthogonalGroup (planeRotation θ)) (e q), h0, map_zero]
    linear_combination smul_left_injective ℝ hv h / 2
  have hne : Real.pi / (l + l') ≠ 0 := by positivity
  have h := mul_right_cancel₀ hne
    (Real.injOn_cos (hmem l' (by omega)) (hmem l (by omega)) (hcos _))
  exact hll' (by exact_mod_cast h.symm)

end Real

end MvPolynomial
