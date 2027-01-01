/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.BorelCohomology.Basic
public import TauCeti.RepresentationTheory.GL2.BorelResonance
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Vanishing of Borel cohomology for symmetric powers

This module deduces vanishing of `H¹` of twisted symmetric powers from the resonance criterion
of `TauCeti.GL2.BorelResonance` and the cocycle computations in
`TauCeti.RepresentationTheory.GL2.BorelCohomology.Basic`.

## Main results

* `TauCeti.GL2.subsingleton_H1_borelCoeffRep`: `H¹(B, Symᵏ ⊗ detʲ) = 0` for a Borel
  subgroup `B` attached to a diagonal subtorus when every resonance has Frobenius index `0`
  and monomial index below `k`.
* `TauCeti.GL2.subsingleton_H1_of_borel_le`: `H¹(G, Symᵏ ⊗ detʲ) = 0` for `B ≤ G ≤ GL₂(F)` with
  `p ∤ [G : B]`.
* `TauCeti.GL2.subsingleton_H1_sl2_symPower`: `H¹(SL₂(F), Symᵏ) = 0` for `p ≥ 5`,
  `k < p`, unless `r = 1` and `k = p - 3`.
* `TauCeti.GL2.subsingleton_H1_gl2_symTwoDetInv`: `H¹(GL₂(F), Sym² ⊗ det⁻¹) = 0` for `p ≥ 5`.

The symmetric-power and adjoint-coefficient vanishing statements use the split-torus resonance
criterion from `TauCeti.GL2.BorelResonance`. For the cohomological application see
Clozel–Harris–Taylor (2008), proof of Corollary 2.5.4, and Darmon–Diamond–Taylor (2007),
Lemma 2.48.
-/

public section

open TauCeti Matrix Polynomial CategoryTheory
open _root_.groupCohomology TauCeti.groupCohomology
open scoped TensorProduct

namespace TauCeti.GL2

section BorelH1

universe u

variable {F E : Type u} [Field F] [Field E] {p r : ℕ} [Fact p.Prime]

/-- `torusToBorel` is multiplicative. -/
theorem torusToBorel_mul {T : Subgroup (Fˣ × Fˣ)} (t s : T) :
    torusToBorel (t * s) = torusToBorel t * torusToBorel s := by
  rw [← torusToBorelHom_apply (T := T) (t * s), map_mul, torusToBorelHom_apply,
    torusToBorelHom_apply]

/-- `torusToBorel` preserves inverses. -/
theorem torusToBorel_inv {T : Subgroup (Fˣ × Fˣ)} (t : T) :
    torusToBorel t⁻¹ = (torusToBorel t)⁻¹ := by
  have h := map_inv (torusToBorelHom T) t
  simpa only [torusToBorelHom_apply] using h

/-- Conjugation by the inverse diagonal element scales the unipotent parameter by `t₂ / t₁`. -/
theorem torus_conj_inv_unipotent {T : Subgroup (Fˣ × Fˣ)} (t : T) (x : F) :
    (torusToBorel t)⁻¹ * unipotentToBorel T x * torusToBorel t =
      unipotentToBorel T ((((t.val.2 / t.val.1 : Fˣ) : F)) * x) := by
  have h := torus_conj_unipotent (T := T) t⁻¹ x
  rw [torusToBorel_inv, inv_inv] at h
  have hparam : ((((t⁻¹).val.1 / (t⁻¹).val.2 : Fˣ) : F)) =
      (((t.val.2 / t.val.1 : Fˣ) : F)) := by
    simp [div_eq_mul_inv, mul_comm]
  rw [hparam] at h
  exact h

/-- A Borel one-cocycle vanishing on the torus is equivariant under conjugation on the unipotent
radical. -/
theorem cocycle_torus_conj (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c' : borelSubgroup T → Sym[E]^k(Fin 2 → E))
    (hc' : ∀ g h, c' (g * h) = borelCoeffRep φ T k j g (c' h) + c' g)
    (hc't : ∀ t : T, c' (torusToBorel t) = 0)
    (t : T) (x : F) :
    c' (unipotentToBorel T (((t.val.1 / t.val.2 : Fˣ) : F) * x)) =
      borelCoeffRep φ T k j (torusToBorel t) (c' (unipotentToBorel T x)) := by
  have hc'1 : c' 1 = 0 := by
    have h := hc' 1 1
    rw [mul_one, map_one, one_apply_eq_self] at h
    have h' := congrArg (fun z : Sym[E]^k(Fin 2 → E) => z - c' 1) h
    simpa using h'.symm
  have hc't_inv : c' (torusToBorel t)⁻¹ = 0 := by
    have h0 : borelCoeffRep φ T k j (torusToBorel t) (c' (torusToBorel t)⁻¹) = 0 := by
      have h := hc' (torusToBorel t) (torusToBorel t)⁻¹
      simpa only [mul_inv_cancel, hc't t, map_zero, add_zero, hc'1] using h.symm
    have h1 := congrArg (borelCoeffRep φ T k j (torusToBorel t)⁻¹) h0
    have hmul : borelCoeffRep φ T k j (torusToBorel t)⁻¹ *
        borelCoeffRep φ T k j (torusToBorel t) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [← mul_apply_eq_comp, hmul] at h1
    simpa using h1
  rw [← torus_conj_unipotent (T := T) t x]
  rw [hc' (torusToBorel t * unipotentToBorel T x) (torusToBorel t)⁻¹,
    hc't_inv, map_zero, zero_add]
  rw [hc' (torusToBorel t) (unipotentToBorel T x), hc't t, add_zero]

/-- Under the resonance criterion, a torus-normalized Borel cocycle restricts on the unipotent
radical to a coboundary. -/
theorem exists_unipotent_coboundary (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (c' : borelSubgroup T → Sym[E]^k(Fin 2 → E))
    (hc' : ∀ g h, c' (g * h) = borelCoeffRep φ T k j g (c' h) + c' g)
    (hc't : ∀ t : T, c' (torusToBorel t) = 0) :
    ∃ v : Sym[E]^k(Fin 2 → E), ∀ x : F,
      c' (unipotentToBorel T x) =
        borelCoeffRep φ T k j (unipotentToBorel T x) v - v := by
  let f : F → E[X] := fun x => symToPoly (E := E) k (c' (unipotentToBorel T x))
  have hd : ∀ x, (f x).natDegree ≤ k := fun x => natDegree_symToPoly_le k _
  have hf : ∀ x y, f (x + y) = f x + Polynomial.taylor (φ x) (f y) := by
    intro x y
    dsimp only [f]
    rw [unipotentToBorel_add, hc' (unipotentToBorel T x) (unipotentToBorel T y)]
    rw [map_add, symToPoly_borelCoeffRep_unipotent]
    rw [add_comm]
  have ht : ∀ (t : T) (x : F) (m : ℕ),
      (f (((t.val.1 / t.val.2 : Fˣ) : F) * x)).coeff m =
        φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) *
          (f x).coeff m := by
    intro t x m
    dsimp only [f]
    rw [cocycle_torus_conj φ T k j c' hc' hc't t x]
    have hcoeff := symToPoly_borelCoeffRep_torus_coeff φ T k j t
      (c' (unipotentToBorel T x)) m
    by_cases hm : m ≤ k
    · simpa only [hm, ↓reduceIte] using hcoeff
    · rw [hcoeff]
      simp only [hm, ↓reduceIte]
      have hzero : (symToPoly (E := E) k (c' (unipotentToBorel T x))).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_le_of_lt (natDegree_symToPoly_le k _) (Nat.lt_of_not_le hm))
      rw [hzero, mul_zero]
  obtain ⟨P, hPdeg, hP⟩ := exists_eq_taylor_sub_of_forall_isResonance
    (φ := φ) (a := fun t : T => t.val.1) (d := fun t : T => t.val.2)
    (k := k) (j := j) hF hk hres f hd hf ht
  let v : Sym[E]^k(Fin 2 → E) := polyToSym k P
  have hv : symToPoly (E := E) k v = P := symToPoly_polyToSym k hPdeg
  refine ⟨v, fun x => ?_⟩
  apply symToPoly_injective k
  rw [map_sub, symToPoly_borelCoeffRep_unipotent, hv]
  exact hP x

/-- The inverse diagonal difference of a unipotent primitive is fixed by every unipotent
element. -/
theorem torus_inverse_diff_fixed (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ)
    (c' : borelSubgroup T → Sym[E]^k(Fin 2 → E))
    (hc' : ∀ g h, c' (g * h) = borelCoeffRep φ T k j g (c' h) + c' g)
    (hc't : ∀ t : T, c' (torusToBorel t) = 0)
    (v : Sym[E]^k(Fin 2 → E))
    (hcU : ∀ x : F, c' (unipotentToBorel T x) =
      borelCoeffRep φ T k j (unipotentToBorel T x) v - v)
    (t : T) (x : F) :
    (borelCoeffRep φ T k j) (unipotentToBorel T x)
        ((borelCoeffRep φ T k j) (torusToBorel t)⁻¹ v - v) =
      (borelCoeffRep φ T k j) (torusToBorel t)⁻¹ v - v := by
  have h_inv_left : ∀ (t : T) (w : Sym[E]^k(Fin 2 → E)),
      (borelCoeffRep φ T k j) (torusToBorel t)⁻¹
        ((borelCoeffRep φ T k j) (torusToBorel t) w) = w := by
    intro t w
    have hmul : (borelCoeffRep φ T k j) (torusToBorel t)⁻¹ *
        (borelCoeffRep φ T k j) (torusToBorel t) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [← mul_apply_eq_comp, hmul]
    rfl
  have h := hcU (((t.val.1 / t.val.2 : Fˣ) : F) * x)
  rw [cocycle_torus_conj φ T k j c' hc' hc't t x, hcU x] at h
  rw [← torus_conj_unipotent t x] at h
  have hcomp :
      (borelCoeffRep φ T k j)
          (torusToBorel t * unipotentToBorel T x * (torusToBorel t)⁻¹) =
        ((borelCoeffRep φ T k j) (torusToBorel t)).comp
          (((borelCoeffRep φ T k j) (unipotentToBorel T x)).comp
            ((borelCoeffRep φ T k j) (torusToBorel t)⁻¹)) := by
    rw [map_mul, map_mul]
    rfl
  rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  have h' := congrArg ((borelCoeffRep φ T k j) (torusToBorel t)⁻¹) h
  simp only [map_sub, h_inv_left] at h'
  rw [map_sub]
  rw [sub_eq_sub_iff_add_eq_add] at h' ⊢
  rw [← h', add_comm]

/-- Conjugating a unipotent-fixed vector by a diagonal torus element gives another
unipotent-fixed vector. -/
theorem torus_conj_unipotent_fixed (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (t : T) (w : Sym[E]^k(Fin 2 → E))
    (hw : ∀ y : F, borelCoeffRep φ T k j (unipotentToBorel T y) w = w) (x : F) :
    borelCoeffRep φ T k j (unipotentToBorel T x)
        (borelCoeffRep φ T k j (torusToBorel t) w) =
      borelCoeffRep φ T k j (torusToBorel t) w := by
  have hconj' := torus_conj_inv_unipotent (T := T) t x
  have hgroup : torusToBorel t * ((torusToBorel t)⁻¹ * unipotentToBorel T x * torusToBorel t) =
      unipotentToBorel T x * torusToBorel t := by group
  calc
    (borelCoeffRep φ T k j) (unipotentToBorel T x)
        ((borelCoeffRep φ T k j) (torusToBorel t) w)
        = (borelCoeffRep φ T k j) (unipotentToBorel T x * torusToBorel t) w := by
          rw [map_mul]
          rfl
    _ = (borelCoeffRep φ T k j)
          (torusToBorel t * ((torusToBorel t)⁻¹ * unipotentToBorel T x *
            torusToBorel t)) w := by
          rw [hgroup]
    _ = (borelCoeffRep φ T k j) (torusToBorel t)
          ((borelCoeffRep φ T k j)
            ((torusToBorel t)⁻¹ * unipotentToBorel T x * torusToBorel t) w) := by
          rw [map_mul]
          rfl
    _ = (borelCoeffRep φ T k j) (torusToBorel t) w := by
          rw [hconj', hw (((t.val.2 / t.val.1 : Fˣ) : F) * x)]

/-- The diagonal difference of a primitive for a torus-normalized cocycle lies in the
unipotent-invariant submodule. -/
theorem torus_coboundary_diff_mem (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ)
    (c' : borelSubgroup T → Sym[E]^k(Fin 2 → E))
    (hc' : ∀ g h, c' (g * h) = borelCoeffRep φ T k j g (c' h) + c' g)
    (hc't : ∀ t : T, c' (torusToBorel t) = 0)
    (v : Sym[E]^k(Fin 2 → E))
    (hcU : ∀ x : F, c' (unipotentToBorel T x) =
      borelCoeffRep φ T k j (unipotentToBorel T x) v - v) :
    ∀ t : T, borelCoeffRep φ T k j (torusToBorel t) v - v ∈
      unipotentInvariantSubmodule φ T k j := by
  intro t
  rw [mem_unipotentInvariantSubmodule_iff]
  have h_inv_right : ∀ (t : T) (w : Sym[E]^k(Fin 2 → E)),
      (borelCoeffRep φ T k j) (torusToBorel t)
        ((borelCoeffRep φ T k j) (torusToBorel t)⁻¹ w) = w := by
    intro t w
    have hmul : (borelCoeffRep φ T k j) (torusToBorel t) *
        (borelCoeffRep φ T k j) (torusToBorel t)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [← mul_apply_eq_comp, hmul]
    rfl
  have hfix_tB :
      ∀ (t : T) (x : F), (borelCoeffRep φ T k j) (unipotentToBorel T x)
          ((borelCoeffRep φ T k j) (torusToBorel t)⁻¹ v - v) =
        (borelCoeffRep φ T k j) (torusToBorel t)⁻¹ v - v :=
    fun t x => torus_inverse_diff_fixed φ T k j c' hc' hc't v hcU t x
  intro x
  let w : Sym[E]^k(Fin 2 → E) := (borelCoeffRep φ T k j) (torusToBorel t)⁻¹ v - v
  have hfixw : ∀ y : F,
      (borelCoeffRep φ T k j) (unipotentToBorel T y) w = w := fun y => hfix_tB t y
  have hstab : ∀ y : F,
      (borelCoeffRep φ T k j) (unipotentToBorel T y)
          ((borelCoeffRep φ T k j) (torusToBorel t) w) =
        (borelCoeffRep φ T k j) (torusToBorel t) w :=
    fun y => torus_conj_unipotent_fixed φ T k j t w hfixw y
  have hδeq : (borelCoeffRep φ T k j) (torusToBorel t) v - v =
      - (borelCoeffRep φ T k j) (torusToBorel t) w := by
    dsimp only [w]
    rw [map_sub, h_inv_right]
    abel
  rw [hδeq, map_neg, hstab x]

/-- After solving the unipotent part by a primitive `v`, one can adjust `v` by a
unipotent-invariant vector so that it is also fixed by the diagonal torus, without changing
its coboundary on the unipotent radical. -/
theorem exists_unipotent_coboundary_torus_fixed (φ : F →+* E)
    (hF : Nat.card F = p ^ r) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c' : borelSubgroup T → Sym[E]^k(Fin 2 → E))
    (hc' : ∀ g h, c' (g * h) = borelCoeffRep φ T k j g (c' h) + c' g)
    (hc't : ∀ t : T, c' (torusToBorel t) = 0)
    (v : Sym[E]^k(Fin 2 → E))
    (hcU : ∀ x : F, c' (unipotentToBorel T x) =
      borelCoeffRep φ T k j (unipotentToBorel T x) v - v) :
    ∃ v1 : Sym[E]^k(Fin 2 → E),
      (∀ t : T, borelCoeffRep φ T k j (torusToBorel t) v1 - v1 = 0) ∧
      (∀ x : F, borelCoeffRep φ T k j (unipotentToBorel T x) v1 - v1 =
        c' (unipotentToBorel T x)) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := Nat.finite_of_card_ne_zero
    (by rw [hF]; exact pow_ne_zero r hp.ne_zero)
  have : Fintype T := Fintype.ofFinite T
  let B := borelSubgroup T
  let M := Sym[E]^k(Fin 2 → E)
  let ρ : Representation E B M := borelCoeffRep φ T k j
  let ρT : Representation E T M := ρ.comp (torusToBorelHom T)
  have hcardT : IsUnit (Nat.card T : E) := isUnit_natCard_borelTorus φ hF T
  let δ : T → M := fun t => ρ (torusToBorel t) v - v
  have hδW : ∀ t : T, δ t ∈ unipotentInvariantSubmodule φ T k j :=
    torus_coboundary_diff_mem φ T k j c' hc' hc't v hcU
  have hδc : ∀ t s : T, δ (t * s) = ρT t (δ s) + δ t := by
    intro t s
    dsimp only [δ, ρT, MonoidHom.comp_apply]
    rw [torusToBorelHom_apply, torusToBorel_mul, map_mul, mul_apply_eq_comp, map_sub]
    abel
  obtain ⟨z, hzW, hz⟩ := exists_sub_eq_of_isCocycle₁_of_mem ρT hcardT
    (unipotentInvariantSubmodule φ T k j) hδc hδW
  have hzT : ∀ t : T, ρ (torusToBorel t) z - z = δ t := by
    intro t
    have h := hz t
    dsimp only [ρT, MonoidHom.comp_apply] at h
    rw [torusToBorelHom_apply] at h
    exact h
  let v1 : M := v - z
  have hv1T : ∀ t : T, ρ (torusToBorel t) v1 - v1 = 0 := by
    intro t
    have hz' := hzT t
    dsimp only [δ] at hz'
    dsimp only [v1]
    rw [map_sub, sub_eq_zero]
    rw [sub_eq_sub_iff_add_eq_add] at hz' ⊢
    simpa only [add_comm] using hz'.symm
  have hv1U : ∀ x : F, ρ (unipotentToBorel T x) v1 - v1 = c' (unipotentToBorel T x) := by
    intro x
    have hzW' : ρ (unipotentToBorel T x) z = z :=
      (mem_unipotentInvariantSubmodule_iff.1 hzW) x
    rw [hcU x]
    dsimp only [v1]
    rw [map_sub, hzW']
    abel
  exact ⟨v1, hv1T, hv1U⟩

/-- A Borel one-cocycle vanishing on the diagonal torus and satisfying the resonance condition
on the unipotent radical is a coboundary. -/
theorem exists_coboundary_of_torus_normalized (φ : F →+* E)
    (hF : Nat.card F = p ^ r) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (c' : borelSubgroup T → Sym[E]^k(Fin 2 → E))
    (hc' : ∀ g h, c' (g * h) = borelCoeffRep φ T k j g (c' h) + c' g)
    (hc't : ∀ t : T, c' (torusToBorel t) = 0) :
    ∃ w : Sym[E]^k(Fin 2 → E), ∀ g : borelSubgroup T,
      borelCoeffRep φ T k j g w - w = c' g := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := Nat.finite_of_card_ne_zero
    (by rw [hF]; exact pow_ne_zero r hp.ne_zero)
  have : Fintype T := Fintype.ofFinite T
  obtain ⟨v, hcU⟩ := exists_unipotent_coboundary φ hF T k j hk hres c' hc' hc't
  obtain ⟨v1, hv1T, hv1U⟩ :=
    exists_unipotent_coboundary_torus_fixed φ hF T k j c' hc' hc't v hcU
  refine ⟨v1, fun g => ?_⟩
  obtain ⟨t, x, hg⟩ := exists_torus_mul_unipotent g
  rw [hg, hc' (torusToBorel t) (unipotentToBorel T x), hc't t, add_zero, ← hv1U x]
  have hmul : borelCoeffRep φ T k j (torusToBorel t * unipotentToBorel T x) =
      (borelCoeffRep φ T k j (torusToBorel t)).comp
        (borelCoeffRep φ T k j (unipotentToBorel T x)) := by
    rw [map_mul]
    rfl
  rw [hmul, LinearMap.comp_apply, map_sub, sub_eq_zero.mp (hv1T t)]

/-- Subtracting a torus-averaged primitive makes a Borel cocycle vanish on the diagonal
torus. -/
private theorem torus_normalized_cocycle (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (c : cocycles₁ (Rep.of (borelCoeffRep φ T k j))) :
    ∃ (v0 : Sym[E]^k(Fin 2 → E)) (c' : borelSubgroup T → Sym[E]^k(Fin 2 → E)),
      (∀ g h, c' (g * h) = borelCoeffRep φ T k j g (c' h) + c' g) ∧
      (∀ t : T, c' (torusToBorel t) = 0) ∧
      (∀ g, c g = c' g + (borelCoeffRep φ T k j g v0 - v0)) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := Nat.finite_of_card_ne_zero
    (by rw [hF]; exact pow_ne_zero r hp.ne_zero)
  have : Fintype T := Fintype.ofFinite T
  let B := borelSubgroup T
  let M := Sym[E]^k(Fin 2 → E)
  let ρ : Representation E B M := borelCoeffRep φ T k j
  let cT : T → M := fun t => c (torusToBorel t)
  let ρT : Representation E T M := ρ.comp (torusToBorelHom T)
  have hcT : ∀ t s : T, cT (t * s) = ρT t (cT s) + cT t := by
    intro t s
    have hc := cocycles₁_map_mul c (torusToBorel t) (torusToBorel s)
    simp only [cT, ρT, MonoidHom.comp_apply, torusToBorel_mul]
    rw [torusToBorelHom_apply]
    simpa only [Rep.of_ρ, ρ] using hc
  have hcardT : IsUnit (Nat.card T : E) := isUnit_natCard_borelTorus φ hF T
  obtain ⟨v0, -, hv0⟩ :=
    exists_sub_eq_of_isCocycle₁_of_mem ρT hcardT ⊤ hcT (fun _ => Submodule.mem_top)
  let c' : B → M := fun g => c g - (ρ g v0 - v0)
  have hc' : ∀ g h : B, c' (g * h) = ρ g (c' h) + c' g := by
    intro g h
    have hgh : c (g * h) = ρ g (c h) + c g := by
      simpa only [Rep.of_ρ] using cocycles₁_map_mul c g h
    have hρmul : ρ (g * h) = (ρ g).comp (ρ h) := by
      rw [map_mul]
      rfl
    dsimp only [c']
    rw [hgh, hρmul]
    simp only [LinearMap.comp_apply, map_sub]
    abel
  have hc't : ∀ t : T, c' (torusToBorel t) = 0 := by
    intro t
    have h := hv0 t
    simp only [ρT, MonoidHom.comp_apply, cT] at h
    rw [torusToBorelHom_apply] at h
    dsimp only [c']
    rw [h, sub_self]
  refine ⟨v0, c', hc', hc't, fun g => ?_⟩
  dsimp only [c']
  abel

/-- Vanishing of `H¹(B, Symᵏ ⊗ detʲ)` for a Borel subgroup under the resonance criterion. -/
theorem subsingleton_H1_borelCoeffRep (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k) :
    Subsingleton (H1 (Rep.of (borelCoeffRep φ T k j))) := by
  classical
  refine subsingleton_of_forall_eq 0 fun ξ => ?_
  induction ξ using H1_induction_on with
  | h c =>
    rw [H1π_eq_zero_iff_exists_forall]
    let B := borelSubgroup T
    let M := Sym[E]^k(Fin 2 → E)
    let ρ : Representation E B M := borelCoeffRep φ T k j
    obtain ⟨v0, c', hc', hc't, hc_decomp⟩ := torus_normalized_cocycle φ hF T k j c
    obtain ⟨w, hw⟩ := exists_coboundary_of_torus_normalized φ hF T k j hk hres c' hc' hc't
    refine ⟨w + v0, fun g => ?_⟩
    have hw' : ρ g w - w = c' g := by simpa only [ρ] using hw g
    rw [hc_decomp g, ← hw', map_add]
    abel

/-- If `B` is a Borel subgroup of `GL₂(F)` and `B ≤ G ≤ GL₂(F)` with `p ∤ [G : B]`, then
`H¹(G, Symᵏ(E²) ⊗ detʲ) = 0`. -/
theorem subsingleton_H1_of_borel_le (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) (G : Subgroup (GL (Fin 2) F))
    (hB : borelSubgroup T ≤ G) (k : ℕ) (j : ℤ) (hk : k < p)
    (hres : ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : T => t.val.1) (fun t : T => t.val.2)
        p k j i s → s.val = 0 ∧ i.val < k)
    (hcop : Nat.Coprime ((borelSubgroup T).relIndex G) p) :
    Subsingleton (H1 (Rep.of ((gl2CoeffMapRep φ k j).comp G.subtype))) := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := Nat.finite_of_card_ne_zero
    (by rw [hF]; exact pow_ne_zero r hp.ne_zero)
  have : CharP F p := TauCeti.FiniteField.charP_of_natCard_eq_prime_pow hF
  have : CharP E p := charP_of_injective_ringHom φ.injective p
  let A : Rep E G := Rep.of ((gl2CoeffMapRep φ k j).comp G.subtype)
  let S : Subgroup G := (borelSubgroup T).subgroupOf G
  have hS : Function.Injective (groupCohomology.map S.subtype
      (𝟙 (Rep.res S.subtype A)) 1) := by
    refine TauCeti.groupCohomology.map_subtype_injective_of_coprime S (m := p) ?_ ?_ 1
    · intro a
      rw [← Nat.cast_smul_eq_nsmul E p a, CharP.cast_eq_zero, zero_smul]
    · exact hcop
  have hResSub : Subsingleton (H1 (Rep.res S.subtype A)) := by
    apply subsingleton_H1_of_mulEquiv
      (e := (Subgroup.subgroupOfEquivOfLe hB).symm)
      (ρ := borelCoeffRep φ T k j)
      (σ := (Rep.res S.subtype A).ρ)
    · intro b
      rw [borelCoeffRep_eq_comp]
      simp only [MonoidHom.comp_apply]
      congr 1
    · exact subsingleton_H1_borelCoeffRep φ hF T k j hk hres
  constructor
  intro x y
  apply hS
  exact Subsingleton.elim _ _

/-- The determinant-one diagonal torus `{(a, a⁻¹)}` of `GL₂(F)`. -/
def diagTorusSL2 (F : Type u) [Field F] : Subgroup (Fˣ × Fˣ) where
  carrier := {p | p.1 * p.2 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul]
    rw [mul_mul_mul_comm, ha, hb, one_mul]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv]
    rw [← mul_inv, ha, inv_one]

/-- The determinant-one diagonal torus is equivalent to the multiplicative group of the
field. -/
noncomputable def diagTorusSL2EquivUnits : diagTorusSL2 F ≃ Fˣ where
  toFun t := t.val.1
  invFun a := ⟨(a, a⁻¹), mul_inv_cancel a⟩
  left_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have ht : t.val.2 = t.val.1⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact t.property)
      exact ht.symm
  right_inv a := rfl

/-- The cardinality of the determinant-one diagonal torus is `#F - 1`. -/
theorem natCard_diagTorusSL2 :
    Nat.card (diagTorusSL2 F) = Nat.card F - 1 := by
  rw [Nat.card_congr diagTorusSL2EquivUnits, Nat.card_units]

omit [Fact p.Prime] in
/-- Resonance on the determinant-one diagonal torus agrees with resonance on `Fˣ` under the
identification `a ↦ (a, a⁻¹)`. -/
theorem isResonance_diagTorusSL2_iff {k : ℕ} {j : ℤ}
    (i : Fin (k + 1)) (s : Fin r) :
    IsResonance (fun t : diagTorusSL2 F => t.val.1) (fun t : diagTorusSL2 F => t.val.2)
      p k j i s ↔ IsResonance (id : Fˣ → Fˣ) (·⁻¹) p k j i s := by
  rw [isResonance_iff, isResonance_iff]
  constructor
  · intro h a
    let t : diagTorusSL2 F := ⟨(a, a⁻¹), by exact mul_inv_cancel a⟩
    simpa [t, _root_.inv_zpow] using h t
  · intro h t
    have ht : t.val.2 = t.val.1⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact t.property)
    have hh := h t.val.1
    simpa [ht, _root_.inv_zpow] using hh

omit [Fact p.Prime] in
/-- For `p ≥ 5`, `k < p`, and `k ≠ p - 3` over the prime field, every resonance on the
determinant-one torus has Frobenius index `0` and monomial index below `k`. -/
theorem diagTorusSL2_hres (hF : Nat.card F = p ^ r) (k : ℕ) (hk : k < p)
    (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    ∀ (i : Fin (k + 1)) (s : Fin r),
      IsResonance (fun t : diagTorusSL2 F => t.val.1) (fun t : diagTorusSL2 F => t.val.2)
        p k 0 i s → s.val = 0 ∧ i.val < k := by
  intro i s h
  rw [isResonance_diagTorusSL2_iff] at h
  have h' := (isResonance_sl2_iff_of_lt hF hp hk 0 i s).1 h
  refine ⟨h'.1, ?_⟩
  rcases h'.2 with hk2 | ⟨hr, hk2⟩
  · have := i.isLt
    omega
  · have := i.isLt
    by_contra hge
    exact hnot ⟨hr, by omega⟩

/-- Borel `H¹` vanishing for the symmetric power `Symᵏ` on the determinant-one Borel subgroup
of `GL₂(F)`. -/
theorem subsingleton_H1_borelCoeffRep_sl2 (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (k : ℕ) (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    Subsingleton (H1 (Rep.of (borelCoeffRep φ (diagTorusSL2 F) k 0))) :=
  subsingleton_H1_borelCoeffRep φ hF (diagTorusSL2 F) k 0 hk (diagTorusSL2_hres hF k hk hp hnot)

/-- The Borel subgroup attached to `T` is the product of `T` with the additive unipotent
coordinate. -/
noncomputable def borelSubgroupEquivProd (T : Subgroup (Fˣ × Fˣ)) :
    borelSubgroup T ≃ T × F where
  toFun g :=
    let b : GL2Borel F := ⟨g.val, (mem_borelSubgroup_iff.1 g.property).1⟩
    (⟨GL2Borel.diag b, (mem_borelSubgroup_iff.1 g.property).2⟩, (GL2Borel.equivProd b).2)
  invFun p :=
    let b : GL2Borel F := GL2Borel.equivProd.symm (p.1.val, p.2)
    ⟨b.val, by
      refine (mem_borelSubgroup_iff).2 ⟨b.property, ?_⟩
      have h : GL2Borel.diag ⟨b.val, b.property⟩ = p.1.val := by simp [b]
      rw [h]
      exact p.1.property⟩
  left_inv g := by
    apply Subtype.ext
    let b : GL2Borel F := ⟨g.val, (mem_borelSubgroup_iff.1 g.property).1⟩
    have hb : GL2Borel.equivProd.symm (GL2Borel.diag b, (GL2Borel.equivProd b).2) = b := by
      have hprod : (GL2Borel.diag b, (GL2Borel.equivProd b).2) = GL2Borel.equivProd b := by
        rw [GL2Borel.equivProd_apply]
      rw [hprod, Equiv.symm_apply_apply]
    exact congrArg (fun x : GL2Borel F => (x : GL (Fin 2) F)) hb
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp

/-- The cardinality of the Borel subgroup attached to `T` is `#T · #F`. -/
theorem natCard_borelSubgroup (T : Subgroup (Fˣ × Fˣ)) :
    Nat.card (borelSubgroup T) = Nat.card T * Nat.card F := by
  rw [Nat.card_congr (borelSubgroupEquivProd T), Nat.card_prod]

/-- The determinant-one Borel subgroup is contained in the image of `SL₂(F)`. -/
theorem diagTorusSL2_le_toGL_range :
    borelSubgroup (diagTorusSL2 F) ≤
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range := by
  intro g hg
  obtain ⟨hb, hT⟩ := (mem_borelSubgroup_iff).1 hg
  rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]
  let b : GL2Borel F := ⟨g, hb⟩
  rw [GL2Borel.det_diag b]
  exact hT

/-- A type whose cardinality is a positive natural power is finite. -/
private theorem finite_of_natCard_eq_pow {F : Type u} {p r : ℕ}
    (hp : p ≠ 0) (hF : Nat.card F = p ^ r) : Finite F :=
  Nat.finite_of_card_ne_zero (by rw [hF]; exact pow_ne_zero r hp)

/-- The relative index of the determinant-one Borel subgroup in `SL₂(F)` is `#F + 1`. -/
theorem relIndex_diagTorusSL2_toGL_range (hF : Nat.card F = p ^ r) :
    ((borelSubgroup (diagTorusSL2 F)).relIndex
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range) = Nat.card F + 1 := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := finite_of_natCard_eq_pow hp.ne_zero hF
  set B := borelSubgroup (diagTorusSL2 F)
  set G := (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range
  have hB := diagTorusSL2_le_toGL_range (F := F)
  set S : Subgroup G := B.subgroupOf G
  have hbij : Function.Bijective (MonoidHom.rangeRestrict
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F))) := by
    constructor
    · intro a b h
      apply SpecialLinearGroup.toGL_injective
      exact congrArg Subtype.val h
    · exact MonoidHom.rangeRestrict_surjective _
  have hcardG : Nat.card G = Nat.card (SpecialLinearGroup (Fin 2) F) := by
    exact Nat.card_congr (Equiv.ofBijective _ hbij).symm
  have hcardS : Nat.card S = (Nat.card F - 1) * Nat.card F := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB).toEquiv, natCard_borelSubgroup,
      natCard_diagTorusSL2]
  have hq1 : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hq0 : 0 < Nat.card F := by omega
  have hcardG' : Nat.card G = Nat.card F * (Nat.card F ^ 2 - 1) := by
    rw [hcardG, TauCeti.natCard_SL_fin_two]
  have hsq : Nat.card F ^ 2 - 1 = (Nat.card F - 1) * (Nat.card F + 1) := by
    have h := Nat.sq_sub_sq (Nat.card F) 1
    norm_num at h
    rw [h]
    exact Nat.mul_comm _ _
  have hmul : S.index * ((Nat.card F - 1) * Nat.card F) =
      (Nat.card F + 1) * ((Nat.card F - 1) * Nat.card F) := by
    calc
      S.index * ((Nat.card F - 1) * Nat.card F) = S.index * Nat.card S := by rw [hcardS]
      _ = Nat.card G := Subgroup.index_mul_card S
      _ = Nat.card F * (Nat.card F ^ 2 - 1) := hcardG'
      _ = (Nat.card F + 1) * ((Nat.card F - 1) * Nat.card F) := by
        rw [hsq]
        ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hq1 hq0) hmul

omit [Fact p.Prime] in
/-- For `r ≠ 0`, the number `p ^ r + 1` is prime to `p`. -/
theorem coprime_pow_add_one {p r : ℕ} (hr : r ≠ 0) :
    Nat.Coprime (p ^ r + 1) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have h : 1 + p ^ k * p = p ^ (k + 1) + 1 := by
    rw [pow_succ']
    ring
  rw [Nat.coprime_comm, ← h, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right p

/-- The relative index of the determinant-one Borel subgroup in `SL₂(F)` is prime to `p`. -/
theorem coprime_relIndex_diagTorusSL2_toGL_range (hF : Nat.card F = p ^ r) :
    Nat.Coprime ((borelSubgroup (diagTorusSL2 F)).relIndex
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range) p := by
  have hp : p.Prime := Fact.out
  have : Finite F := finite_of_natCard_eq_pow hp.ne_zero hF
  rw [relIndex_diagTorusSL2_toGL_range (p := p) (r := r) hF, hF]
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hcard : Nat.card F = 1 := by simpa using hF
    have hgt : 1 < Nat.card F := Finite.one_lt_card
    omega
  exact coprime_pow_add_one hr0

/-- Vanishing of `H¹(SL₂(F), Symᵏ)` for `p ≥ 5`, `k < p`, and either `r ≥ 2` or
`k ≠ p - 3`. -/
theorem subsingleton_H1_sl2_symPower (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (k : ℕ) (hk : k < p) (hp : 5 ≤ p) (hnot : ¬ (r = 1 ∧ k = p - 3)) :
    Subsingleton (H1 (Rep.of
      ((gl2CoeffMapRep φ k 0).comp
        (SpecialLinearGroup.toGL (n := Fin 2) (R := F))))) := by
  classical
  let T := diagTorusSL2 F
  let G := (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range
  have hB := diagTorusSL2_le_toGL_range (F := F)
  have hcop : Nat.Coprime ((borelSubgroup T).relIndex G) p := by
    simpa [T, G] using coprime_relIndex_diagTorusSL2_toGL_range (p := p) (r := r) (F := F) hF
  have hmain := subsingleton_H1_of_borel_le φ hF T G hB k 0 hk
    (diagTorusSL2_hres hF k hk hp hnot) hcop
  let f : SpecialLinearGroup (Fin 2) F →* G :=
    MonoidHom.rangeRestrict (SpecialLinearGroup.toGL (n := Fin 2) (R := F))
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply SpecialLinearGroup.toGL_injective
      exact congrArg Subtype.val h
    · exact MonoidHom.rangeRestrict_surjective _
  let e : SpecialLinearGroup (Fin 2) F ≃* G := MulEquiv.ofBijective f hf
  have hmain' : Subsingleton (H1 (Rep.of ((gl2CoeffMapRep φ k 0).comp G.subtype))) := hmain
  refine subsingleton_H1_of_mulEquiv (e := e.symm)
    (ρ := ((gl2CoeffMapRep φ k 0).comp G.subtype))
    (σ := ((gl2CoeffMapRep φ k 0).comp
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)))) ?_ hmain'
  intro g
  have h : (SpecialLinearGroup.toGL (n := Fin 2) (R := F)) (e.symm g) = G.subtype g := by
    have hsymm := e.apply_symm_apply g
    rw [MulEquiv.ofBijective_apply f hf (e.symm g)] at hsymm
    exact congrArg Subtype.val hsymm
  simp only [MonoidHom.comp_apply]
  rw [h]

/-- The Borel subgroup attached to the full diagonal torus is `GL₂Borel`. -/
theorem borelSubgroup_top :
    borelSubgroup (⊤ : Subgroup (Fˣ × Fˣ)) = GL2Borel F := by
  ext g
  rw [mem_borelSubgroup_iff]
  constructor
  · rintro ⟨hg, -⟩
    exact hg
  · intro hg
    exact ⟨hg, Subgroup.mem_top _⟩

/-- The relative index of the full Borel subgroup in `GL₂(F)` is prime to `p`. -/
theorem coprime_relIndex_borelSubgroup_top (hF : Nat.card F = p ^ r) :
    Nat.Coprime ((borelSubgroup (⊤ : Subgroup (Fˣ × Fˣ))).relIndex
      (⊤ : Subgroup (GL (Fin 2) F))) p := by
  classical
  have hp : p.Prime := Fact.out
  have : Finite F := finite_of_natCard_eq_pow hp.ne_zero hF
  have : Fintype F := Fintype.ofFinite F
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hcard : Nat.card F = 1 := by simpa using hF
    have hgt : 1 < Nat.card F := Finite.one_lt_card
    omega
  rw [Subgroup.relIndex_top_right, borelSubgroup_top, GL2Borel.index_eq,
    ← Nat.card_eq_fintype_card, hF]
  exact coprime_pow_add_one hr0

/-- Vanishing of `H¹(GL₂(F), Sym² ⊗ det⁻¹)` for `p ≥ 5`. -/
theorem subsingleton_H1_gl2_symTwoDetInv (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (hp : 5 ≤ p) :
    Subsingleton (H1 (Rep.of (gl2CoeffMapRep φ 2 (-1)))) := by
  classical
  have hk : 2 < p := by omega
  have hres : ∀ (i : Fin (2 + 1)) (s : Fin r),
      IsResonance (fun t : (⊤ : Subgroup (Fˣ × Fˣ)) => t.val.1)
        (fun t : (⊤ : Subgroup (Fˣ × Fˣ)) => t.val.2) p 2 (-1) i s →
        s.val = 0 ∧ i.val < 2 := by
    intro i s h
    have h' : IsResonance (Prod.fst : Fˣ × Fˣ → Fˣ) Prod.snd p 2 (-1) i s := by
      rw [isResonance_iff]
      intro t
      simpa using (isResonance_iff.1 h) ⟨t, Subgroup.mem_top t⟩
    have h'' := (isResonance_gl2_adjoint_iff hF hp i s).1 h'
    exact ⟨h''.2, by omega⟩
  have hcop := coprime_relIndex_borelSubgroup_top (p := p) (r := r) (F := F) hF
  have hmain := subsingleton_H1_of_borel_le φ hF (⊤ : Subgroup (Fˣ × Fˣ))
    (⊤ : Subgroup (GL (Fin 2) F)) le_top 2 (-1) hk hres hcop
  let e : (⊤ : Subgroup (GL (Fin 2) F)) ≃* GL (Fin 2) F := Subgroup.topEquiv
  refine subsingleton_H1_of_mulEquiv (e := e)
    (ρ := ((gl2CoeffMapRep φ 2 (-1)).comp
      (⊤ : Subgroup (GL (Fin 2) F)).subtype))
    (σ := gl2CoeffMapRep φ 2 (-1)) ?_ hmain
  intro g
  have h : e g = (⊤ : Subgroup (GL (Fin 2) F)).subtype g := rfl
  simp only [MonoidHom.comp_apply]
  rw [h]

end BorelH1

end TauCeti.GL2

