/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.Algebra.OreExtension.Derivation
public import TauCeti.RingTheory.Derivation.LogDeriv

/-!
# Differential operators under a change of variables

Let `B` and `B'` be commutative semirings with derivations `D` and `D'`, and let `σ : B →+* B'`
satisfy the chain rule `D' (σ b) = v σ(D b)` for a unit `v` of `B'`. The basic example is the
substitution `f ↦ f ∘ g` of a function `g` of one variable, with `v = g'`. In the new variable `D`
becomes `v⁻¹ X`. More generally, for `w` in `B'` there is a ring homomorphism from the ring
`D.OperatorRing` of differential operators `∑ bᵢ Xⁱ` to `D'.OperatorRing` which applies `σ` to the
coefficients and substitutes `v⁻¹ (X + w)` for `X`. The choice of `w` for operators between powers
of the line bundle of differentials is in `TauCeti.RingTheory.Derivation.ChangeOfVariables.Density`.

## Main definitions

* `Derivation.OperatorRing.pullback`: the ring homomorphism `X ↦ v⁻¹ (X + w)` between rings of
  differential operators.

## Main results

* `Derivation.OperatorRing.pullback_comp_pullback`: changes of variables compose.
* `Derivation.OperatorRing.map_comp_pullback`: naturality in the semirings with derivations.
* `Derivation.OperatorRing.C_mul_pullback_add_logDeriv`: adding the logarithmic derivative of a unit
  to `w` conjugates the change of variables by this unit.
* `Derivation.OperatorRing.pullback_smul_map`: for `w = 0` the change of variables is compatible
  with the actions of the operators on functions.
* `Derivation.OperatorRing.natDegree_pullback_le`: a change of variables does not raise the degree.
* `Derivation.OperatorRing.pow_mul_coeff_pullback`,
  `Derivation.OperatorRing.pow_succ_mul_coeff_pullback`: the two highest coefficients.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7.
-/

public noncomputable section

open TauCeti TauCeti.OreExtension

namespace Derivation

section Semiring

variable {R B R' B' : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [CommSemiring R']
  [CommSemiring B'] [Algebra R' B'] {D : Derivation R B B} {D' : Derivation R' B' B'}
  {σ : B →+* B'} {v : B'ˣ}

namespace OperatorRing

/-- **The change of variables on differential operators.** Let `σ : B →+* B'` satisfy the chain rule
`D' (σ b) = v * σ (D b)` for a unit `v`, as the substitution of a function `g` does for `v = g'`.
The ring homomorphism `D.OperatorRing →+* D'.OperatorRing` applies `σ` to the coefficients and sends
`X` to `v⁻¹ (X + w)`, for an element `w` of `B'`. For `w = 0` it describes the operators in the new
variable (`Derivation.OperatorRing.pullback_smul_map`). If `w` is the logarithmic derivative of a
unit `s`, the operators are moreover conjugated by `s`
(`Derivation.OperatorRing.C_mul_pullback_add_logDeriv`). -/
def pullback (hσ : ∀ b, D' (σ b) = v * σ (D b)) (w : B') : D.OperatorRing →+* D'.OperatorRing :=
  lift (CRingHom.comp σ) (C (↑v⁻¹ : B') * (X + C w)) fun b ↦ by
    have h : (↑v⁻¹ : B') * D' (σ b) = σ (D b) := by rw [hσ, v.inv_mul_cancel_left]
    simp only [RingHom.comp_apply, CRingHom_eq_C, AlgHom.id_apply, toSigmaDerivation_apply]
    rw [mul_assoc, OperatorRing.X_add_C_mul_C, mul_add, OperatorRing.C_mul_left_comm, ← C_mul, h]

variable (hσ : ∀ b, D' (σ b) = v * σ (D b))

@[simp]
theorem pullback_C (w : B') (b : B) : pullback hσ w (C b) = C (σ b) :=
  (lift_C ..).trans (CRingHom_eq_C _)

@[simp]
theorem pullback_X (w : B') : pullback hσ w X = C (↑v⁻¹ : B') * (X + C w) :=
  lift_X ..

/-- The image of `X` in the form `v * pullback X = X + w`. -/
theorem C_mul_pullback_X (w : B') : C (v : B') * pullback hσ w X = X + C w := by
  rw [pullback_X, ← mul_assoc, ← C_mul, v.mul_inv, C_one, one_mul]

/-- For `v = 1`, where `σ` commutes with the derivations, and `w = 0`, the change of variables is
the map `Derivation.OperatorRing.map` on coefficients. -/
@[simp]
theorem pullback_one (hσ : ∀ b, D' (σ b) = (1 : B'ˣ) * σ (D b)) :
    pullback hσ 0 = map σ fun b ↦ by rw [hσ, Units.val_one, one_mul] :=
  ringHom_ext (by simp) (by simp)

/-- **Changes of variables compose.** The change of variables by `(σ, v, w)` followed by the one by
`(τ, u, w')` is the one by `(τ ∘ σ, u τ(v), w' + u τ(w))`. -/
theorem pullback_comp_pullback {R'' B'' : Type*} [CommSemiring R''] [CommSemiring B'']
    [Algebra R'' B''] {D'' : Derivation R'' B'' B''} {τ : B' →+* B''} {u : B''ˣ}
    (hτ : ∀ b, D'' (τ b) = u * τ (D' b)) (w : B') (w' : B'') :
    (pullback hτ w').comp (pullback hσ w) =
      pullback (σ := τ.comp σ) (v := u * Units.map (τ : B' →* B'') v)
        (fun b ↦ by simp [hτ, hσ, mul_assoc]) (w' + u * τ w) := by
  refine ringHom_ext (by simp) ?_
  have hu : (C (↑u⁻¹ : B'') : D''.OperatorRing) * C (u * τ w) = C (τ w) := by
    rw [← C_mul, u.inv_mul_cancel_left]
  have hv : ((u * Units.map (τ : B' →* B'') v)⁻¹ : B''ˣ) = τ ↑v⁻¹ * (↑u⁻¹ : B'') := by
    rw [mul_inv_rev, ← map_inv, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]
  simp only [RingHom.comp_apply, pullback_X, pullback_C, map_mul, map_add, hv, C_mul (τ ↑v⁻¹),
    mul_assoc]
  rw [← hu, ← mul_add, add_assoc]

/-- **Naturality of the change of variables.** Let `ρ` and `ρ'` be ring homomorphisms that commute
with the derivations. If `ρ' ∘ σ = τ ∘ ρ` and `ρ'(v) = u`, the induced maps on operators carry the
change of variables by `(σ, v, w)` to the one by `(τ, u, ρ'(w))`. -/
theorem map_comp_pullback {S C S' C' : Type*} [CommSemiring S] [CommSemiring C] [Algebra S C]
    [CommSemiring S'] [CommSemiring C'] [Algebra S' C'] {E : Derivation S C C}
    {E' : Derivation S' C' C'} {τ : C →+* C'} {u : C'ˣ} (hτ : ∀ c, E' (τ c) = u * τ (E c))
    {ρ : B →+* C} (hρ : ∀ b, ρ (D b) = E (ρ b)) {ρ' : B' →+* C'} (hρ' : ∀ b, ρ' (D' b) = E' (ρ' b))
    (hcomm : ρ'.comp σ = τ.comp ρ) (hu : Units.map (ρ' : B' →* C') v = u) (w : B') :
    (map ρ' hρ').comp (pullback hσ w) = (pullback hτ (ρ' w)).comp (map ρ hρ) := by
  subst hu
  refine ringHom_ext (fun b ↦ ?_) ?_
  · simpa using congrArg (OreExtension.C : C' → E'.OperatorRing) (RingHom.congr_fun hcomm b)
  · simp only [RingHom.comp_apply, pullback_X, map_X, map_C, map_mul, map_add, ← map_inv,
      Units.coe_map, MonoidHom.coe_ofClass]

/-- Adding the logarithmic derivative of a unit `s` to `w` conjugates the change of variables by
`s`: the image of `P` becomes `s⁻¹ P' s`, where `P'` is its image for `w`. -/
theorem C_mul_pullback_add_logDeriv (w : B') (s : B'ˣ) (P : D.OperatorRing) :
    C (s : B') * pullback hσ (w + D'.logDeriv (.ofMul s)) P = pullback hσ w P * C (s : B') := by
  induction P using induction_on_mul with
  | C b => simp only [pullback_C, ← C_mul, mul_comm]
  | X =>
    have hs : C (s : B') * (X + C (w + D'.logDeriv (.ofMul s))) =
        (X + C w) * (C (s : B') : D'.OperatorRing) := by
      rw [OperatorRing.X_add_C_mul_C, ← D'.val_smul_logDeriv, smul_eq_mul, C_mul, ← mul_add,
        add_assoc, ← map_add C]
    rw [pullback_X, pullback_X, mul_assoc, ← hs, OperatorRing.C_mul_left_comm]
  | add P Q hP hQ => rw [map_add, map_add, mul_add, add_mul, hP, hQ]
  | mul P Q hP hQ => rw [map_mul, map_mul, ← mul_assoc, hP, mul_assoc, hQ, mul_assoc]

/-- The change of variables with `w = 0` is compatible with the actions on functions: `σ` carries
`P • b` to the action of the image of `P` on `σ b`. -/
theorem pullback_smul_map (P : D.OperatorRing) (b : B) :
    pullback hσ 0 P • σ b = σ (P • b) := by
  induction P using induction_on_mul generalizing b with
  | C a => simp [C_smul]
  | X => simp [mul_smul, C_smul, hσ, -C_mul_monomial]
  | add P Q hP hQ => rw [map_add, add_smul, add_smul, hP, hQ, map_add]
  | mul P Q hP hQ => rw [map_mul, mul_smul, mul_smul, hQ, hP]

/-! ### Degree and leading coefficients -/

private theorem pullback_monomial (w : B') (k : ℕ) (b : B) :
    pullback hσ w (monomial k b) = C (σ b) * pullback hσ w X ^ k := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, pullback_C]

private theorem natDegree_pullback_X_pow_le (w : B') (k : ℕ) :
    (pullback hσ w X ^ k).natDegree ≤ k := by
  have hX : (pullback hσ w X).natDegree ≤ 1 := natDegree_le_iff.2 fun i hi ↦ by
    simp [coeff_X, coeff_C, show i ≠ 0 by lia, show i ≠ 1 by lia]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact (natDegree_mul_le _ _).trans (add_le_add ih hX)

private theorem coeff_pullback_X_mul_succ (w : B') (P : D'.OperatorRing) (k : ℕ) :
    coeff (pullback hσ w X * P) (k + 1) =
      ↑v⁻¹ * (coeff P k + D' (coeff P (k + 1)) + w * coeff P (k + 1)) := by
  rw [pullback_X, mul_assoc, coeff_C_mul, add_mul, coeff_add, coeff_X_mul_succ, coeff_C_mul,
    AlgHom.id_apply, toSigmaDerivation_apply]

private theorem coeff_pullback_X_pow_self (w : B') (k : ℕ) :
    coeff (pullback hσ w X ^ k) k = (↑(v⁻¹ ^ k) : B') := by
  induction k with
  | zero => simp [← C_one, coeff_C, -map_one]
  | succ k ih =>
    rw [pow_succ', coeff_pullback_X_mul_succ, ih,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (natDegree_pullback_X_pow_le hσ w k))]
    simp [pow_succ']

private theorem coeff_pullback_X_pow_succ (w : B') (k : ℕ) :
    coeff (pullback hσ w X ^ (k + 1)) k = (↑(v⁻¹ ^ (k + 1)) : B') *
      (((k + 1 : ℕ) : B') * w + ((k + 1).choose 2 : B') * D'.logDeriv (.ofMul v⁻¹)) := by
  induction k with
  | zero => simp [coeff_C, coeff_X]
  | succ k ih =>
    have hD : D' (↑(v⁻¹ ^ (k + 1)) : B') =
        (↑(v⁻¹ ^ (k + 1)) : B') * (((k + 1 : ℕ) : B') * D'.logDeriv (.ofMul v⁻¹)) := by
      rw [← D'.val_smul_logDeriv, ofMul_pow, map_nsmul, nsmul_eq_mul, smul_eq_mul]
    rw [pow_succ', coeff_pullback_X_mul_succ, ih, coeff_pullback_X_pow_self, hD,
      Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, pow_succ' _ (k + 1), Units.val_mul]
    push_cast
    ring

private theorem coeff_pullback_of_natDegree_le (w : B') {L : D.OperatorRing} {n : ℕ}
    (hL : L.natDegree ≤ n) (k : ℕ) :
    coeff (pullback hσ w L) k =
      ∑ i : Fin (n + 1), σ (coeff L i) * coeff (pullback hσ w X ^ (i : ℕ)) k := by
  conv_lhs => rw [eq_sum_fin_monomial (n := n + 1) fun i hi ↦ natDegree_le_iff.1 hL i hi]
  simp only [map_sum, finsetSum_coeff, pullback_monomial, coeff_C_mul]

/-- A change of variables does not raise the degree of an operator. -/
theorem natDegree_pullback_le (w : B') (L : D.OperatorRing) :
    (pullback hσ w L).natDegree ≤ L.natDegree :=
  natDegree_le_iff.2 fun i hi ↦ by
    rw [coeff_pullback_of_natDegree_le hσ w le_rfl]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [natDegree_le_iff.1 (natDegree_pullback_X_pow_le hσ w j) i (by lia), mul_zero]

/-- The coefficient `l` of degree `n` of an operator of degree at most `n` becomes `v⁻ⁿ σ(l)` under a
change of variables. -/
theorem pow_mul_coeff_pullback (w : B') {L : D.OperatorRing} {n : ℕ} (hL : L.natDegree ≤ n) :
    (v : B') ^ n * coeff (pullback hσ w L) n = σ (coeff L n) := by
  rw [coeff_pullback_of_natDegree_le hσ w hL, Finset.sum_eq_single_of_mem (Fin.last n)
    (Finset.mem_univ _) fun i _ hi ↦ ?_]
  · rw [Fin.val_last, coeff_pullback_X_pow_self, mul_left_comm, ← Units.val_pow_eq_pow_val,
      inv_pow, Units.mul_inv, mul_one]
  · rw [natDegree_le_iff.1 (natDegree_pullback_X_pow_le hσ w i) n (Fin.val_lt_last hi), mul_zero]

/-- The coefficient of degree `n` of the image of an operator `L` of degree at most `n + 1` under a
change of variables. The logarithmic derivative of `v⁻¹` is `-(D' v / v)`. -/
theorem pow_succ_mul_coeff_pullback (w : B') {L : D.OperatorRing} {n : ℕ}
    (hL : L.natDegree ≤ n + 1) :
    (v : B') ^ (n + 1) * coeff (pullback hσ w L) n =
      v * σ (coeff L n) + σ (coeff L (n + 1)) * (((n + 1 : ℕ) : B') * w +
        ((n + 1).choose 2 : B') * D'.logDeriv (.ofMul v⁻¹)) := by
  have hv (k : ℕ) : (v : B') ^ k * (↑(v⁻¹ ^ k) : B') = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv]
  have hlt : ∑ i : Fin n, σ (coeff L i) * coeff (pullback hσ w X ^ (i : ℕ)) n = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [natDegree_le_iff.1 (natDegree_pullback_X_pow_le hσ w i) n i.is_lt, mul_zero]
  rw [coeff_pullback_of_natDegree_le hσ w hL, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [hlt, coeff_pullback_X_pow_self, coeff_pullback_X_pow_succ]
  set K := ((n + 1 : ℕ) : B') * w + ((n + 1).choose 2 : B') * D'.logDeriv (.ofMul v⁻¹)
  calc _ = v * σ (coeff L n) * (v ^ n * (↑(v⁻¹ ^ n) : B')) +
        σ (coeff L (n + 1)) * K * (v ^ (n + 1) * (↑(v⁻¹ ^ (n + 1)) : B')) := by ring
    _ = _ := by rw [hv, hv, mul_one, mul_one]

end OperatorRing

end Semiring

end Derivation
