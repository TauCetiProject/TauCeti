/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation

/-!
# Rescaling the generators of a quiver Hecke algebra

Let `μ i` (`i ∈ I`) and `κ i j` (`i ≠ j`) be units of `k`, and let `P' = P.rescale μ κ`, so that
`Q' i j (μ i * u, μ j * v) = κ i j * κ j i * Q i j (u, v)` for distinct colours
(`TauCeti.KLR.Parameters.mvPolynomialRescale_Q_rescale`). Then
`TauCeti.KLR.QuiverHeckeAlgebra.rescaleAlgEquiv` is the isomorphism
`QuiverHeckeAlgebra P' n ≃ₐ[k] QuiverHeckeAlgebra P n` which fixes every sequence idempotent and
sends

* `y_r e(i)` to `μ (i r) • y_r e(i)`;
* `ψ_r e(i)` to `κ (i r) (i (r+1)) • ψ_r e(i)` when `i r ≠ i (r+1)`, and to
  `(μ (i r))⁻¹ • ψ_r e(i)` when `i r = i (r+1)`.

The scalar on a crossing is `TauCeti.KLR.crossingScale μ κ`. The inverse dot scale on
equal-colour crossings is forced by the dot–crossing relation
`ψ_r y_(r+1) e(i) = (y_r ψ_r + 1) e(i)`. The braid defect acquires an extra inverse dot scale
of the outside colour (`TauCeti.KLR.Parameters.mvPolynomialRescale_braidPolynomial_rescale`),
which matches the product of the three crossing scales of a braid. The direction matters: the
formula is a homomorphism from the algebra of the rescaled parameters `P'` to the algebra of `P`.

The construction works over every commutative ring and for all parameters, homogeneous or not.
In particular (`μ = 1`), multiplying each `Q i j = Q j i` by a unit `κ i j * κ j i` does not
change the quiver Hecke algebra up to isomorphism. Rescalings compose
(`TauCeti.KLR.QuiverHeckeAlgebra.rescaleAlgHom_comp`), and the inverse of a rescaling is the
rescaling by the inverse units.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §§1–2.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR

variable {I k : Type*} [CommRing k]

section CrossingScale

variable [DecidableEq I] (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)

/-- The scale of a crossing of a strand of colour `i` with a strand of colour `j` under the
rescaling by dot scales `μ` and crossing scales `κ`: `κ i j` for distinct colours and `(μ i)⁻¹`
for equal colours. -/
def crossingScale (i j : I) : kˣ :=
  if h : i = j then (μ i)⁻¹ else κ i j h

@[simp]
theorem crossingScale_self (i : I) : crossingScale μ κ i i = (μ i)⁻¹ :=
  by simp [crossingScale]

theorem crossingScale_of_ne {i j : I} (h : i ≠ j) : crossingScale μ κ i j = κ i j h :=
  by simp [crossingScale, h]

/-- Crossing scales multiply when rescalings are composed. -/
theorem crossingScale_mul (μ' : I → kˣ) (κ' : ∀ i j : I, i ≠ j → kˣ) (i j : I) :
    crossingScale μ κ i j * crossingScale μ' κ' i j =
      crossingScale (fun i => μ i * μ' i) (fun i j h => κ i j h * κ' i j h) i j := by
  by_cases h : i = j
  · subst h
    simp [mul_comm]
  · simp [crossingScale_of_ne _ _ h]

@[simp]
theorem crossingScale_one (i j : I) :
    crossingScale (fun _ => (1 : kˣ)) (fun _ _ _ => 1) i j = 1 := by
  by_cases h : i = j
  · subst h
    simp
  · simp [crossingScale_of_ne _ _ h]

end CrossingScale

namespace QuiverHeckeAlgebra

variable [Fintype I] [DecidableEq I] {A : SymmetrizableDatum I} {P P' : Parameters A k} {n : ℕ}

section Diagonal

/-- The diagonal element `∑ᵢ f(i) e(i)` attached to a function on colour sequences. -/
private def diag (f : (Fin n → I) → k) : QuiverHeckeAlgebra P n :=
  ∑ i, f i • e i

private theorem diag_mul_e (f : (Fin n → I) → k) (i : Fin n → I) :
    diag (P := P) f * e i = f i • e i := by
  simp [diag, Finset.sum_mul]

private theorem e_mul_diag (f : (Fin n → I) → k) (i : Fin n → I) :
    e i * diag (P := P) f = f i • e i := by
  simp [diag, Finset.mul_sum]

/-- Two elements agreeing after right multiplication by every sequence idempotent agree. -/
private theorem ext_mul_e {a b : QuiverHeckeAlgebra P n} (h : ∀ i, a * e i = b * e i) :
    a = b := by
  rw [← mul_one a, ← mul_one b, ← sum_e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

private theorem commute_diag_e (f : (Fin n → I) → k) (i : Fin n → I) :
    Commute (diag (P := P) f) (e i) := by
  rw [commute_iff_eq, diag_mul_e, e_mul_diag]

private theorem commute_diag_y (f : (Fin n → I) → k) (r : Fin n) :
    Commute (diag (P := P) f) (y r) :=
  Commute.sum_left _ _ _ fun i _ => ((commute_y_e r i).symm).smul_left _

private theorem commute_diag_diag (f g : (Fin n → I) → k) :
    Commute (diag (P := P) f) (diag g) :=
  Commute.sum_right _ _ _ fun i _ => (commute_diag_e f i).smul_right _

/-- Diagonal elements move past a crossing by permuting the two colours it crosses. -/
private theorem diag_mul_psi (f : (Fin n → I) → k) (r : Fin (n - 1)) :
    diag (P := P) f * psi r =
      psi r * diag (fun i => f (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) := by
  refine ext_mul_e fun i => ?_
  rw [mul_assoc, psi_mul_e, ← mul_assoc, diag_mul_e, mul_assoc, diag_mul_e, smul_mul_assoc,
    mul_smul_comm, psi_mul_e]

private theorem diag_mul_psi_assoc (f : (Fin n → I) → k) (r : Fin (n - 1))
    (z : QuiverHeckeAlgebra P n) :
    diag f * (psi r * z) =
      psi r * (diag (fun i => f (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩)) * z) := by
  rw [← mul_assoc, diag_mul_psi, mul_assoc]

private theorem diag_mul_y_assoc (f : (Fin n → I) → k) (r : Fin n)
    (z : QuiverHeckeAlgebra P n) :
    diag f * (y r * z) = y r * (diag f * z) := by
  rw [← mul_assoc, (commute_diag_y f r).eq, mul_assoc]

/-- A dot power on `e(i)` splits off one dot on `e(i)`, since `e(i)` is an idempotent commuting
with the dots. -/
private theorem y_pow_succ_mul_e (r : Fin n) (m : ℕ) (i : Fin n → I) :
    y (P := P) r ^ (m + 1) * e i = y r ^ m * e i * (y r * e i) := by
  rw [mul_assoc, ← mul_assoc (e i), ← (commute_y_e r i).eq, mul_assoc, e_mul_e,
    ite_eq_left rfl, ← mul_assoc, ← pow_succ]

end Diagonal

section Images

variable (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)

/-- The image `∑ᵢ μ(i r) y_r e(i)` of a dot under rescaling. -/
private def rescaledY (r : Fin n) : QuiverHeckeAlgebra P n :=
  y r * diag fun i => (μ (i r) : k)

/-- The image `∑ᵢ c(i) ψ_r e(i)` of a crossing under rescaling, with `c` the crossing scale. -/
private def rescaledPsi (r : Fin (n - 1)) : QuiverHeckeAlgebra P n :=
  psi r * diag fun i =>
    (crossingScale μ κ (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) : k)

private theorem rescaledY_eq_sum (r : Fin n) :
    rescaledY (P := P) μ r = ∑ i, (μ (i r) : k) • (y r * e i) := by
  simp [rescaledY, diag, Finset.mul_sum]

private theorem rescaledPsi_eq_sum (r : Fin (n - 1)) :
    rescaledPsi (P := P) μ κ r =
      ∑ i, (crossingScale μ κ (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) : k) • (psi r * e i) := by
  simp [rescaledPsi, diag, Finset.mul_sum]

private theorem rescaledY_mul_e (r : Fin n) (i : Fin n → I) :
    rescaledY (P := P) μ r * e i = (μ (i r) : k) • (y r * e i) := by
  rw [rescaledY, mul_assoc, diag_mul_e, mul_smul_comm]

private theorem commute_rescaledY_e (r : Fin n) (i : Fin n → I) :
    Commute (rescaledY (P := P) μ r) (e i) :=
  ((commute_y_e r i).mul_left (commute_diag_e _ i))

/-- Ordered evaluation of a polynomial at rescaled dots, next to a sequence idempotent, is
ordered evaluation of the rescaled polynomial at the original dots. -/
private theorem orderedProdEval_rescaledY_mul_e {m : ℕ} (r : Fin m → Fin n)
    (p : MvPolynomial (Fin m) k) (i : Fin n → I) :
    orderedProdEval (fun t => rescaledY (P := P) μ (r t)) p * e i =
      orderedProdEval (fun t => y (r t)) (rescale (fun t => (μ (i (r t)) : k)) p) * e i := by
  rw [orderedProdEval_rescale]
  refine orderedProdEval_mul_eq_of_mul_eq (fun t => ?_) (fun t => ?_) p
  · rw [rescaledY_mul_e, smul_mul_assoc]
  · exact (commute_y_e _ i).smul_left _

private theorem orderedProdEval_rescaledY_vec2 (a b : Fin n) (p : MvPolynomial (Fin 2) k)
    (i : Fin n → I) :
    orderedProdEval ![rescaledY (P := P) μ a, rescaledY μ b] p * e i =
      orderedProdEval ![y a, y b] (rescale ![(μ (i a) : k), μ (i b)] p) * e i := by
  have hμ : (fun t => (μ (i (![a, b] t)) : k)) = ![(μ (i a) : k), μ (i b)] := by
    funext t; fin_cases t <;> rfl
  have hy : (fun t => y (P := P) (![a, b] t)) = ![y a, y b] := by
    funext t; fin_cases t <;> rfl
  rw [show ![rescaledY (P := P) μ a, rescaledY μ b] = fun t => rescaledY μ (![a, b] t) by
    funext t; fin_cases t <;> rfl, orderedProdEval_rescaledY_mul_e, hμ, hy]

private theorem orderedProdEval_rescaledY_vec3 (a b c : Fin n) (p : MvPolynomial (Fin 3) k)
    (i : Fin n → I) :
    orderedProdEval ![rescaledY (P := P) μ a, rescaledY μ b, rescaledY μ c] p * e i =
      orderedProdEval ![y a, y b, y c] (rescale ![(μ (i a) : k), μ (i b), μ (i c)] p) *
        e i := by
  have hμ : (fun t => (μ (i (![a, b, c] t)) : k)) = ![(μ (i a) : k), μ (i b), μ (i c)] := by
    funext t; fin_cases t <;> rfl
  have hy : (fun t => y (P := P) (![a, b, c] t)) = ![y a, y b, y c] := by
    funext t; fin_cases t <;> rfl
  rw [show ![rescaledY (P := P) μ a, rescaledY μ b, rescaledY μ c] =
      fun t => rescaledY μ (![a, b, c] t) by
    funext t; fin_cases t <;> rfl, orderedProdEval_rescaledY_mul_e, hμ, hy]

private theorem rescaledPsi_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    rescaledPsi (P := P) μ κ r * e i =
      (crossingScale μ κ (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) : k) • (psi r * e i) := by
  rw [rescaledPsi, mul_assoc, diag_mul_e, mul_smul_comm]

/-- Rescaled crossings on disjoint pairs of strands commute. -/
private theorem rescaledPsi_commute {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s) :
    rescaledPsi (P := P) μ κ r * rescaledPsi μ κ s = rescaledPsi μ κ s * rescaledPsi μ κ r := by
  refine ext_mul_e fun i => ?_
  have hr₀ : (Equiv.swap (⟨s, by omega⟩ : Fin n) ⟨s + 1, by omega⟩) ⟨r, by omega⟩ =
      ⟨r, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
  have hr₁ : (Equiv.swap (⟨s, by omega⟩ : Fin n) ⟨s + 1, by omega⟩) ⟨r + 1, by omega⟩ =
      ⟨r + 1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
  have hs₀ : (Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩) ⟨s, by omega⟩ =
      ⟨s, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
  have hs₁ : (Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩) ⟨s + 1, by omega⟩ =
      ⟨s + 1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
  simp only [rescaledPsi, mul_assoc, diag_mul_psi_assoc, diag_mul_e, mul_smul_comm, smul_smul,
    Function.comp_apply, hr₀, hr₁, hs₀, hs₁]
  rw [mul_comm, ← mul_assoc (psi r), (commute_psi (.inl h)).eq, mul_assoc]

/-- The rescaled crossings satisfy the braid relation of the rescaled parameters. -/
private theorem rescaledPsi_braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) (i : Fin n → I) :
    (rescaledPsi (P := P) μ κ s * rescaledPsi μ κ r * rescaledPsi μ κ s -
        rescaledPsi μ κ r * rescaledPsi μ κ s * rescaledPsi μ κ r) * e i =
      if i ⟨r, by omega⟩ = i ⟨s + 1, by omega⟩ then
        orderedProdEval ![rescaledY μ ⟨r, by omega⟩, rescaledY μ ⟨s + 1, by omega⟩,
          rescaledY μ ⟨s, by omega⟩]
          ((P.rescale μ κ).braidPolynomial (i ⟨r, by omega⟩) (i ⟨s, by omega⟩)) * e i
      else 0 := by
  obtain ⟨s, hs⟩ := s
  simp only at h
  subst h
  rw [orderedProdEval_rescaledY_vec3]
  have hP := psi_braid (P := P) (r := r) (s := ⟨r + 1, hs⟩) rfl i
  simp only [sub_mul, mul_assoc] at hP
  simp only [rescaledPsi, sub_mul, mul_assoc, diag_mul_psi_assoc, diag_mul_e, mul_smul_comm,
    smul_smul, Function.comp_apply]
  have h₀ : (r : ℕ) ≠ r + 1 + 1 := by omega
  have h₁ : (r : ℕ) + 1 + 1 ≠ r := by omega
  have h₂ : (r : ℕ) ≠ r + 1 := by omega
  have h₃ : (r : ℕ) + 1 ≠ r := by omega
  have h₄ : (r : ℕ) + 1 + 1 ≠ r + 1 := by omega
  simp only [Equiv.swap_apply_def, Fin.mk.injEq, h₀, h₁, h₂, h₃, h₄, ↓reduceIte]
  rw [show ∀ (F₁ F₂ : k) (X Y : QuiverHeckeAlgebra P n), F₁ = F₂ →
      F₁ • X - F₂ • Y = F₁ • (X - Y) from fun F₁ F₂ X Y h => by rw [h, smul_sub], hP]
  · split_ifs with hac
    · by_cases hab : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩
      · rw [← hab]
        simp [Parameters.braidPolynomial_self]
      · rw [← hac, Parameters.mvPolynomialRescale_braidPolynomial_rescale P μ κ hab, C_mul',
          map_smul, smul_mul_assoc, crossingScale_self,
          crossingScale_of_ne _ _ hab, crossingScale_of_ne _ _ (Ne.symm hab)]
        congr 1
        ring
    · simp
  · ring

/-- The rescaled generators satisfy the relations of the rescaled parameters. -/
private theorem relations_rescale :
    Relations (P := P.rescale μ κ) (e (P := P) (n := n)) (rescaledY μ) (rescaledPsi μ κ) where
  idempotents := e_mul_e
  sum_idempotents := sum_e
  dot_idempotent r i := (commute_rescaledY_e μ r i).eq
  crossing_idempotent r i := by
    rw [rescaledPsi_mul_e, rescaledPsi, ← mul_assoc, ← psi_mul_e, mul_assoc, e_mul_diag,
      mul_smul_comm]
  dots r s := by
    simp only [rescaledY]
    exact (((commute_y r s).mul_right (commute_diag_y _ r).symm).mul_left
      (((commute_diag_y _ s).mul_right (commute_diag_diag _ _))))
  distant_dot r s h₀ h₁ := by
    refine ext_mul_e fun i => ?_
    have hs : (Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩) s = s :=
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h₀) (Fin.ne_of_val_ne h₁)
    simp only [rescaledY, rescaledPsi, mul_assoc, diag_mul_psi_assoc, diag_mul_y_assoc,
      diag_mul_e, mul_smul_comm, smul_smul, Function.comp_apply, hs]
    rw [mul_comm (μ (i s) : k), ← mul_assoc (psi r), (commute_psi_y r s h₀ h₁).eq, mul_assoc]
  distant_crossing h := rescaledPsi_commute μ κ h
  psi_mul_y r i := by
    simp only [rescaledY, rescaledPsi, mul_assoc, add_mul, diag_mul_psi_assoc, diag_mul_y_assoc,
      diag_mul_e, mul_smul_comm, smul_smul, Function.comp_apply, Equiv.swap_apply_left]
    rw [← mul_assoc (psi r), psi_mul_y, add_mul, smul_add, mul_assoc, mul_comm (μ _ : k)]
    congr 1
    split_ifs with h
    · rw [h, crossingScale_self]
      simp
    · simp
  y_mul_psi r i := by
    simp only [rescaledY, rescaledPsi, mul_assoc, add_mul, diag_mul_psi_assoc, diag_mul_y_assoc,
      diag_mul_e, mul_smul_comm, smul_smul, Function.comp_apply, Equiv.swap_apply_right]
    rw [← mul_assoc (y _), y_mul_psi, add_mul, smul_add, mul_assoc, mul_comm (μ _ : k)]
    congr 1
    split_ifs with h
    · rw [h, crossingScale_self]
      simp
    · simp
  quadratic r i := by
    rw [orderedProdEval_rescaledY_vec2]
    simp only [rescaledPsi, mul_assoc, diag_mul_psi_assoc, diag_mul_e, mul_smul_comm, smul_smul,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← mul_assoc, psi_mul_self_mul_e]
    by_cases hab : i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩
    · rw [hab]
      simp [Parameters.Q_self]
    · rw [Parameters.mvPolynomialRescale_Q_rescale P μ κ hab, C_mul', map_smul, smul_mul_assoc,
        crossingScale_of_ne _ _ hab, crossingScale_of_ne _ _ (Ne.symm hab)]
  braid h i := rescaledPsi_braid μ κ h i

end Images

section Rescale

variable (μ : I → kˣ) (κ : ∀ i j : I, i ≠ j → kˣ)

/-- The rescaling homomorphism from the quiver Hecke algebra of the rescaled parameters
`P' = P.rescale μ κ` to that of `P`. It fixes the sequence idempotents, sends `y_r e(i)` to
`μ (i r) • y_r e(i)` and `ψ_r e(i)` to `crossingScale μ κ (i r) (i (r+1)) • ψ_r e(i)`. -/
def rescaleAlgHom (hP : P.rescale μ κ = P') :
    QuiverHeckeAlgebra P' n →ₐ[k] QuiverHeckeAlgebra P n :=
  lift e (rescaledY μ) (rescaledPsi μ κ) (by subst hP; exact relations_rescale μ κ)

variable {μ κ} (hP : P.rescale μ κ = P')

@[simp]
theorem rescaleAlgHom_e (i : Fin n → I) : rescaleAlgHom μ κ hP (e i) = e i :=
  lift_e _ i

/-- Rescaling sends the dot `y_r` to `∑ᵢ μ(i r) y_r e(i)`. -/
theorem rescaleAlgHom_y (r : Fin n) :
    rescaleAlgHom μ κ hP (y r) = ∑ i, (μ (i r) : k) • (y r * e i) :=
  (lift_y _ r).trans (rescaledY_eq_sum μ r)

/-- Rescaling sends the crossing `ψ_r` to `∑ᵢ c(i) ψ_r e(i)`, with `c` the crossing scale of the
colours `i r` and `i (r+1)`. -/
theorem rescaleAlgHom_psi (r : Fin (n - 1)) :
    rescaleAlgHom μ κ hP (psi r) =
      ∑ i, (crossingScale μ κ (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) : k) • (psi r * e i) :=
  (lift_psi _ r).trans (rescaledPsi_eq_sum μ κ r)

/-- Rescaling multiplies the dot `y_r e(i)` by the dot scale of the colour `i r`. -/
@[simp]
theorem rescaleAlgHom_y_mul_e (r : Fin n) (i : Fin n → I) :
    rescaleAlgHom μ κ hP (y r * e i) = (μ (i r) : k) • (y r * e i) := by
  rw [map_mul, rescaleAlgHom, lift_y, lift_e, rescaledY_mul_e]

/-- Rescaling multiplies the crossing `ψ_r e(i)` by the crossing scale of the colours
`i r` and `i (r+1)`. -/
@[simp]
theorem rescaleAlgHom_psi_mul_e (r : Fin (n - 1)) (i : Fin n → I) :
    rescaleAlgHom μ κ hP (psi r * e i) =
      (crossingScale μ κ (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩) : k) • (psi r * e i) := by
  rw [map_mul, rescaleAlgHom, lift_psi, lift_e, rescaledPsi_mul_e]

/-- Rescaling multiplies a power of the dot `y_r` on `e(i)` by the corresponding power of the
dot scale of the colour `i r`. -/
@[simp]
theorem rescaleAlgHom_y_pow_mul_e (r : Fin n) (m : ℕ) (i : Fin n → I) :
    rescaleAlgHom μ κ hP (y r ^ m * e i) = (μ (i r) : k) ^ m • (y r ^ m * e i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [y_pow_succ_mul_e, map_mul, ih, rescaleAlgHom_y_mul_e, smul_mul_smul_comm,
      ← y_pow_succ_mul_e, ← pow_succ]

/-- Rescaling by trivial scales is the identity. -/
@[simp]
theorem rescaleAlgHom_one :
    rescaleAlgHom (n := n) (fun _ => 1) (fun _ _ _ => 1) P.rescale_one = AlgHom.id k _ := by
  apply hom_ext <;> intro r
  · simp
  · simp [rescaleAlgHom_y, ← Finset.mul_sum, sum_e]
  · simp [rescaleAlgHom_psi, ← Finset.mul_sum, sum_e]

/-- Successive rescalings compose to the rescaling by the products of the scales. -/
theorem rescaleAlgHom_comp {P'' : Parameters A k} (μ' : I → kˣ) (κ' : ∀ i j : I, i ≠ j → kˣ)
    (hP' : P'.rescale μ' κ' = P'') :
    (rescaleAlgHom μ κ hP).comp (rescaleAlgHom (n := n) μ' κ' hP') =
      rescaleAlgHom (fun i => μ i * μ' i) (fun i j h => κ i j h * κ' i j h)
        (by rw [← hP', ← hP, Parameters.rescale_rescale]) := by
  apply hom_ext <;> intro r
  · simp
  · simp [rescaleAlgHom_y, map_sum, smul_smul, mul_comm]
  · simp [rescaleAlgHom_psi, map_sum, smul_smul, mul_comm, ← crossingScale_mul]

/-- The rescaling isomorphism `R(P') ≃ₐ[k] R(P)` for `P' = P.rescale μ κ`, with inverse the
rescaling by the inverse units. -/
def rescaleAlgEquiv : QuiverHeckeAlgebra P' n ≃ₐ[k] QuiverHeckeAlgebra P n :=
  AlgEquiv.ofAlgHom (rescaleAlgHom μ κ hP)
    (rescaleAlgHom (fun i => (μ i)⁻¹) (fun i j h => (κ i j h)⁻¹)
      (by rw [← hP, Parameters.rescale_rescale_inv]))
    (by rw [rescaleAlgHom_comp]; simp)
    (by rw [rescaleAlgHom_comp]; simp)

@[simp]
theorem rescaleAlgEquiv_apply (a : QuiverHeckeAlgebra P' n) :
    rescaleAlgEquiv hP a = rescaleAlgHom μ κ hP a :=
  (rfl)

@[simp]
theorem coe_rescaleAlgEquiv :
    (rescaleAlgEquiv (n := n) hP : QuiverHeckeAlgebra P' n →ₐ[k] QuiverHeckeAlgebra P n) =
      rescaleAlgHom μ κ hP :=
  (rfl)

/-- The inverse of a rescaling isomorphism is the rescaling by the inverse units. -/
@[simp]
theorem rescaleAlgEquiv_symm :
    (rescaleAlgEquiv (n := n) hP).symm =
      rescaleAlgEquiv (μ := fun i => (μ i)⁻¹) (κ := fun i j h => (κ i j h)⁻¹)
        (by rw [← hP, Parameters.rescale_rescale_inv]) :=
  AlgEquiv.ext fun _ => (rfl)

/-- Rescaling undoes the rescaling by the inverse units. -/
@[simp]
theorem rescaleAlgHom_rescaleAlgHom_inv (a : QuiverHeckeAlgebra P n) :
    rescaleAlgHom μ κ hP (rescaleAlgHom (fun i => (μ i)⁻¹) (fun i j h => (κ i j h)⁻¹)
      (by rw [← hP, Parameters.rescale_rescale_inv]) a) = a :=
  (rescaleAlgEquiv hP).apply_symm_apply a

/-- Rescaling by the inverse units undoes the rescaling. -/
@[simp]
theorem rescaleAlgHom_inv_rescaleAlgHom (a : QuiverHeckeAlgebra P' n) :
    rescaleAlgHom (fun i => (μ i)⁻¹) (fun i j h => (κ i j h)⁻¹)
      (by rw [← hP, Parameters.rescale_rescale_inv]) (rescaleAlgHom μ κ hP a) = a :=
  (rescaleAlgEquiv hP).symm_apply_apply a

end Rescale

end QuiverHeckeAlgebra

end TauCeti.KLR
