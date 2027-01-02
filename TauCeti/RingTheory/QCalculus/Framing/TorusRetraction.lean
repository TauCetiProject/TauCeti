/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusPower
public import TauCeti.RingTheory.KoszulComplex.DividedRetraction

/-!
# The divided toric power comparison is a quasi-isomorphism

Project onto the characters divisible by `p` and divide their exponents by `p`.
For every other character, choose one coordinate whose exponent is not divisible
by `p`. If the corresponding q-integer divides `[p]_q`, a diagonal combination
of the logarithmic operators on these characters is multiplication by `[p]_q`.
-/

public section

noncomputable section

open AddMonoidAlgebra TauCeti.QCrys CategoryTheory

namespace TauCeti.QTorus

variable {R ι : Type*} [CommRing R] (q : Rˣ) (p : ℕ)

local notation "A" => AddMonoidAlgebra R (ι →₀ ℤ)

private def extend (g : (ι →₀ ℤ) → A) : Module.End R A :=
  Finsupp.lift A R (ι →₀ ℤ) g ∘ₗ (coeffLinearEquiv R).toLinearMap

private lemma extend_single (g : (ι →₀ ℤ) → A) (m : ι →₀ ℤ) (r : R) :
    extend g (single m r) = r • g m := by
  change Finsupp.lift A R (ι →₀ ℤ) g (Finsupp.single m r) = _
  simp

open Classical in
/-- Keep only the monomials whose exponents are all divisible by `p`, then
divide the exponents by `p`. -/
def powerRetraction : Module.End R A :=
  extend fun m ↦ if ∀ s, (p : ℤ) ∣ m s then
    single (m.mapRange (· / (p : ℤ)) (Int.zero_ediv _)) 1 else 0

lemma powerRetraction_single_of_not_dvd (m : ι →₀ ℤ) (r : R)
    (h : ¬ ∀ s, (p : ℤ) ∣ m s) : powerRetraction p (single m r) = 0 := by
  simp only [powerRetraction, extend_single, ite_eq_right h, smul_zero]

lemma powerRetraction_single_smul (hp : p ≠ 0) (m : ι →₀ ℤ) (r : R) :
    powerRetraction p (single (p • m) r) = single m r := by
  have hd : ∀ s, (p : ℤ) ∣ (p • m) s := fun s ↦ by
    rw [smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have he : (p • m).mapRange (· / (p : ℤ)) (Int.zero_ediv _) = m := by
    ext s
    rw [Finsupp.mapRange_apply, smul_apply, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (by omega)]
  simp only [powerRetraction, extend_single, ite_eq_left hd, he, smul_single, smul_eq_mul, mul_one]

lemma powerRetraction_powerSubstitution (hp : p ≠ 0) (x : A) :
    powerRetraction p (powerSubstitution p x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m r => rw [powerSubstitution_single, powerRetraction_single_smul p hp]

private lemma eq_smul_of_all_dvd (m : ι →₀ ℤ) (hd : ∀ s, (p : ℤ) ∣ m s) :
    ∃ b : ι →₀ ℤ, m = p • b := by
  refine ⟨m.mapRange (· / (p : ℤ)) (Int.zero_ediv _), ?_⟩
  ext s
  rw [smul_apply, nsmul_eq_mul, Finsupp.mapRange_apply, Int.mul_ediv_cancel' (hd s)]

lemma powerRetraction_logDerivative (hp : p ≠ 0) (s : ι) (x : A) :
    powerRetraction p (logDerivative q s x) =
      qInteger (q : R) p • logDerivative (q ^ p) s (powerRetraction p x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | single m r =>
    by_cases hd : ∀ s, (p : ℤ) ∣ m s
    · obtain ⟨b, rfl⟩ := eq_smul_of_all_dvd p m hd
      rw [← powerSubstitution_single, logDerivative_powerSubstitution, map_smul,
        powerRetraction_powerSubstitution p hp, powerRetraction_powerSubstitution p hp]
    · rw [logDerivative_single, powerRetraction_single_of_not_dvd p m _ hd,
        powerRetraction_single_of_not_dvd p m _ hd, map_zero, smul_zero]

private def diagonal (c : (ι →₀ ℤ) → R) : Module.End R A :=
  extend fun m ↦ single m (c m)

private lemma diagonal_single (c : (ι →₀ ℤ) → R) (m : ι →₀ ℤ) (r : R) :
    diagonal c (single m r) = single m (r * c m) := by
  rw [diagonal, extend_single, smul_single, smul_eq_mul]

private lemma commute_diagonal (c : (ι →₀ ℤ) → R) (s : ι) :
    Commute (logDerivative q s) (diagonal c) := by
  refine LinearMap.ext fun x ↦ ?_
  change logDerivative q s (diagonal c x) = diagonal c (logDerivative q s x)
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single m r => simp only [diagonal_single, logDerivative_single, mul_right_comm r]

variable (hp : p ≠ 0)
  (hd : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → laurentQInteger q n ∣ qInteger (q : R) p)

include hp hd in
private lemma exists_coeff [Fintype ι] (m : ι →₀ ℤ) :
    ∃ c : ι → R, ∀ r : R,
      ∑ i, single m (r * laurentQInteger q (m i) * c i) =
        qInteger (q : R) p •
          (single m r - powerSubstitution p (powerRetraction p (single m r))) := by
  classical
  by_cases h : ∀ s, (p : ℤ) ∣ m s
  · obtain ⟨b, rfl⟩ := eq_smul_of_all_dvd p m h
    exact ⟨0, fun r ↦ by simp [powerRetraction_single_smul p hp]⟩
  · obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨c, hc⟩ := hd (m s) hs
    refine ⟨fun i ↦ if i = s then c else 0, fun r ↦ ?_⟩
    rw [powerRetraction_single_of_not_dvd p m _ (fun h ↦ hs (h s)), map_zero, sub_zero,
      smul_single, smul_eq_mul, Finset.sum_eq_single s]
    · beta_reduce
      rw [ite_eq_left rfl, mul_assoc, ← hc, mul_comm]
    · intro b _ hb
      beta_reduce
      rw [ite_eq_right hb, mul_zero, single_zero]
    · simp

include hp hd in
lemma exists_contraction_coefficients [Fintype ι] :
    ∃ a : ι → Module.End R A, (∀ i j, Commute (logDerivative q j) (a i)) ∧
      ∀ x : A, ∑ i, a i (logDerivative q i x) =
        qInteger (q : R) p • (x - powerSubstitution p (powerRetraction p x)) := by
  choose c hc using (exists_coeff q p hp hd (ι := ι))
  refine ⟨fun i ↦ diagonal (fun m ↦ c m i), fun i j ↦ commute_diagonal q _ j, fun x ↦ ?_⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, add_sub_add_comm, smul_add]
  | single m r =>
    simp only [logDerivative_single, diagonal_single]
    exact hc m r

variable [LinearOrder ι] [Finite ι]

include hp hd in
/-- The divided power map is a quasi-isomorphism if `[p]_q` is regular and
`[n]_q` divides it for exponents not divisible by `p`. -/
theorem quasiIso_dividedPowerMap (hf : IsSMulRegular R (qInteger (q : R) p)) :
    QuasiIso (dividedPowerMap q p ι hf) := by
  let := Fintype.ofFinite ι
  obtain ⟨a, ha, hs⟩ := exists_contraction_coefficients q p hp hd (ι := ι)
  exact quasiIso_koszulPrincipalDecalageLift (powerSubstitution p).toLinearMap
    (powerRetraction p) _ _ (isSMulRegular_torus hf) (isSMulRegular_torus hf)
    (logDerivative_powerSubstitution q p) (powerRetraction_logDerivative q p hp)
    (powerRetraction_powerSubstitution p hp) a ha hs

end TauCeti.QTorus
