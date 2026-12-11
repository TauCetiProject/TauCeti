/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Non-uniqueness of representations and conjugacy classes from annihilating polynomials

While the `B`-linear extensions `β_{s,m}` over all Weil pairs uniquely determine a Weil-group
representation `r` on `D_B(V)` (`TauCeti.RepresentationTheory.PeriodRing.LinearExtension.WeilPair`),
recording only which polynomials `P ∈ E[X]` annihilate each operator `β_w` (equivalently, `r w` by
`Representation.eval₂_periodLinearExt_eq_zero_iff`) determines neither the conjugacy class of
`r s` nor the isomorphism class of `r`.

For any family of multiplicative characters `χ : ι → W →* E` of a monoid `W`, the diagonal
representation `Representation.diagonalCharRep χ` on `ι → E` has
`Polynomial.aeval (diagonalCharRep χ w) P = 0 ↔ ∀ i, P.eval (χ i w) = 0`
(`Representation.aeval_diagonalCharRep_eq_zero_iff`), which depends only on the set of values
`{χ i w | i}` and not on their multiplicities. Over a field `E`, however, the eigenspace dimension
`Module.finrank E (LinearMap.ker (f - a • 1))` is a conjugacy invariant
(`Representation.finrank_ker_sub_smul_eq_of_isConj`) that equals the multiplicity
`#{i | χ i w = a}` (`Representation.finrank_ker_diagonalCharRep_sub_smul`).

Hence, given any two characters `χ₁ χ₂ : W →* E` with `χ₁ s ≠ χ₂ s`, the three-dimensional
representations `χ₁ ⊕ χ₁ ⊕ χ₂` and `χ₁ ⊕ χ₂ ⊕ χ₂` share the exact same annihilating polynomials
at every `w : W`, yet fail to be conjugate at `s` and fail to be isomorphic
(`Representation.exists_nonIsomorphic_same_annihilator`). The same holds for their `B`-linear
extensions via `Representation.periodLinearExt`
(`Representation.exists_periodLinearExt_same_annihilator_not_isConj`).

## Main definitions

* `Representation.diagonalCharRep`: the diagonal representation of `W` on `ι → R` attached to a
  family of characters `χ : ι → W →* R`.

## Main results

* `Representation.aeval_diagonalCharRep_apply`, `Representation.aeval_diagonalCharRep_eq_zero_iff`:
  polynomial evaluation and annihilation on a diagonal character representation.
* `Representation.finrank_ker_diagonalCharRep_sub_smul`: eigenspace dimension equals multiplicity.
* `Representation.finrank_ker_sub_smul_eq_of_isConj`: conjugacy invariance of eigenspace dimension.
* `Representation.exists_nonIsomorphic_same_annihilator`: `χ₁ ⊕ χ₁ ⊕ χ₂` and `χ₁ ⊕ χ₂ ⊕ χ₂`
  share all annihilating polynomials at every `w : W` without being conjugate at `s` or isomorphic.
* `Representation.exists_periodLinearExt_same_annihilator_not_isConj`: the corresponding
  non-uniqueness statement for `Representation.periodLinearExt`.

## Provenance

Original formalization written directly in Tau Ceti's `Representation.periodLinearExt` framework.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque **223**
  (1994), Exp. VIII.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

open Module Polynomial

namespace Representation

section Diagonal

variable {R W ι : Type*} [CommRing R] [Monoid W]

/-- The diagonal representation of a monoid `W` on `ι → R` attached to a family of multiplicative
characters `χ : ι → W →* R`. -/
def diagonalCharRep (χ : ι → W →* R) : Representation R W (ι → R) where
  toFun w := LinearMap.pi fun i ↦ χ i w • LinearMap.proj i
  map_one' := by ext x i; simp
  map_mul' w₁ w₂ := by ext x i; simp [mul_assoc]

/-- Coordinatewise action of `diagonalCharRep`. -/
@[simp]
theorem diagonalCharRep_apply (χ : ι → W →* R) (w : W) (x : ι → R) (i : ι) :
    diagonalCharRep χ w x i = χ i w * x i := by
  simp [diagonalCharRep]

/-- Evaluating a polynomial `P ∈ R[X]` at `diagonalCharRep χ w` acts coordinatewise by
`P.eval (χ i w)`. -/
theorem aeval_diagonalCharRep_apply (χ : ι → W →* R) (w : W) (P : Polynomial R) (x : ι → R)
    (i : ι) : Polynomial.aeval (diagonalCharRep χ w) P x i = P.eval (χ i w) * x i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, add_mul]
  | monomial n r =>
    have hpow : ∀ k : ℕ, ((diagonalCharRep χ w) ^ k) x i = (χ i w) ^ k * x i := by
      intro k
      induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ', mul_apply_eq_comp, diagonalCharRep_apply, hk, pow_succ', mul_assoc]
    simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, hpow, mul_assoc]

/-- A polynomial `P ∈ R[X]` annihilates `diagonalCharRep χ w` if and only if `P` vanishes at
`χ i w` for every `i : ι`. -/
theorem aeval_diagonalCharRep_eq_zero_iff (χ : ι → W →* R) (w : W) (P : Polynomial R) :
    Polynomial.aeval (diagonalCharRep χ w) P = 0 ↔ ∀ i : ι, P.eval (χ i w) = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ funext fun i ↦ ?_⟩
  · have hi := congrFun (congrArg (fun f : Module.End R (ι → R) ↦ f (fun _ ↦ 1)) h) i
    simpa only [aeval_diagonalCharRep_apply, mul_one, LinearMap.zero_apply, Pi.zero_apply] using hi
  · simp [aeval_diagonalCharRep_apply, h i]

end Diagonal

section Eigenspace

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- Conjugate endomorphisms of an `E`-vector space have the same eigenspace dimensions. -/
theorem finrank_ker_sub_smul_eq_of_isConj {f g : Module.End E V} (h : IsConj f g) (a : E) :
    Module.finrank E (LinearMap.ker (f - a • 1)) =
      Module.finrank E (LinearMap.ker (g - a • 1)) := by
  obtain ⟨u, hu⟩ := h
  have hconj : (u : Module.End E V) * (f - a • 1) * (↑u⁻¹ : Module.End E V) = g - a • 1 := by
    rw [mul_sub, sub_mul, hu, mul_assoc, Units.mul_inv, mul_one, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, mul_one, Units.mul_inv]
  let e : V ≃ₗ[E] V := LinearEquiv.ofLinearMap u.val (↑u⁻¹) u.mul_inv u.inv_mul
  have hker : LinearMap.ker (g - a • 1) = (LinearMap.ker (f - a • 1)).map e.toLinearMap := by
    ext v
    constructor
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      have h0 : e ((f - a • 1) (e.symm v)) = 0 := by
        have hgv := LinearMap.mem_ker.mp hv
        rw [← hconj] at hgv
        simpa [e, mul_apply_eq_comp] using hgv
      exact LinearMap.mem_ker.mpr (e.injective (by simpa using h0))
    · rintro ⟨w, hw, rfl⟩
      have huw : (↑u⁻¹ : Module.End E V) (u.val w) = w := e.symm_apply_apply w
      have h0 : (g - a • 1) (e w) = e ((f - a • 1) w) := by
        rw [← hconj]
        simp [e, mul_apply_eq_comp, huw]
      simp [LinearMap.mem_ker, h0, LinearMap.mem_ker.mp hw]
  rw [hker, LinearEquiv.finrank_map_eq]

/-- Over a field `E`, the `a`-eigenspace of `diagonalCharRep χ w` on `ι → E` has dimension equal
to the multiplicity of `a` among `χ i w`. -/
theorem finrank_ker_diagonalCharRep_sub_smul {W ι : Type*} [Monoid W] [Fintype ι]
    [DecidableEq E] (χ : ι → W →* E) (w : W) (a : E) :
    Module.finrank E (LinearMap.ker (diagonalCharRep χ w - a • 1)) =
      (Finset.univ.filter fun i ↦ χ i w = a).card := by
  let e : LinearMap.ker (diagonalCharRep χ w - a • 1) ≃ₗ[E] ({i : ι // χ i w = a} → E) :=
    { toFun := fun x i ↦ x.val i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨fun i ↦ if hi : χ i w = a then y ⟨i, hi⟩ else 0, by
        ext i
        simp only [LinearMap.sub_apply, diagonalCharRep_apply, LinearMap.smul_apply,
          one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hi : χ i w = a
        · simp [hi]
        · simp [hi]⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        by_cases hi : χ i w = a
        · simp [hi]
        · have hx := congrFun (LinearMap.mem_ker.mp x.prop) i
          simp only [LinearMap.sub_apply, diagonalCharRep_apply, LinearMap.smul_apply,
            one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            ← sub_mul, mul_eq_zero, sub_eq_zero] at hx
          simpa [hi] using (hx.resolve_left hi).symm
      right_inv := fun y ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

/-- **Annihilating polynomials do not determine conjugacy or isomorphism classes.** Given two
characters `χ₁ χ₂ : W →* E` of a monoid `W` into a field `E` with `χ₁ s ≠ χ₂ s`, the diagonal
representations `χ₁ ⊕ χ₁ ⊕ χ₂` and `χ₁ ⊕ χ₂ ⊕ χ₂` on `Fin 3 → E` have the exact same annihilating
polynomials at every `w : W`, yet fail to be conjugate at `s` and fail to be isomorphic. -/
theorem exists_nonIsomorphic_same_annihilator {W : Type*} [Monoid W]
    (χ₁ χ₂ : W →* E) {s : W} (hs : χ₁ s ≠ χ₂ s) :
    ∃ r₁ r₂ : Representation E W (Fin 3 → E),
      (∀ (w : W) (P : Polynomial E), Polynomial.aeval (r₁ w) P = 0 ↔
        Polynomial.aeval (r₂ w) P = 0) ∧
      ¬ IsConj (r₁ s) (r₂ s) ∧ IsEmpty (r₁.Equiv r₂) := by
  classical
  have hnc : ¬ IsConj (diagonalCharRep ![χ₁, χ₁, χ₂] s) (diagonalCharRep ![χ₁, χ₂, χ₂] s) := by
    intro hconj
    have hdim := finrank_ker_sub_smul_eq_of_isConj hconj (χ₁ s)
    rw [finrank_ker_diagonalCharRep_sub_smul, finrank_ker_diagonalCharRep_sub_smul] at hdim
    have h1 : (Finset.univ.filter fun i : Fin 3 ↦ (![χ₁, χ₁, χ₂] i) s = χ₁ s).card = 2 := by
      rw [Finset.card_eq_two]
      refine ⟨0, 1, by decide, ?_⟩
      ext i; fin_cases i <;> simp [hs.symm]
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦ (![χ₁, χ₂, χ₂] i) s = χ₁ s).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext i; fin_cases i <;> simp [hs.symm]
    rw [h1, h2] at hdim
    omega
  refine ⟨diagonalCharRep ![χ₁, χ₁, χ₂], diagonalCharRep ![χ₁, χ₂, χ₂], ?_, hnc, ⟨fun e ↦ ?_⟩⟩
  · intro w P
    rw [aeval_diagonalCharRep_eq_zero_iff, aeval_diagonalCharRep_eq_zero_iff]
    simp [Fin.forall_fin_succ]
  · refine hnc ⟨⟨e.toLinearEquiv.toLinearMap, e.toLinearEquiv.symm.toLinearMap,
      e.toLinearEquiv.comp_symm, e.toLinearEquiv.symm_comp⟩, ?_⟩
    simpa [SemiconjBy, Module.End.mul_eq_comp] using e.isIntertwining' s

end Eigenspace

section PeriodLinearExt

variable {F G B E V W : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] [Monoid W]

/-- For an admissible representation `ρ` whose period invariants `D_B(ρ)` have dimension `3` over
`E`, any two characters `χ₁ χ₂ : W →* E` with `χ₁ s ≠ χ₂ s` yield representations `r₁, r₂` of `W`
on `D_B(ρ)` whose `B`-linear extensions `ρ.periodLinearExt B E hbij (rᵢ w)` have the exact same
annihilating polynomials over `E` at every `w : W`, while `r₁ s` and `r₂ s` are not conjugate and
`r₁`, `r₂` are not isomorphic. -/
theorem exists_periodLinearExt_same_annihilator_not_isConj (ρ : Representation F G V)
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (e : (Fin 3 → E) ≃ₗ[E] ρ.periodInvariants B E)
    (χ₁ χ₂ : W →* E) {s : W} (hs : χ₁ s ≠ χ₂ s) :
    ∃ r₁ r₂ : Representation E W (ρ.periodInvariants B E),
      (∀ (w : W) (P : Polynomial E),
        Polynomial.eval₂ ((ρ.periodLinearExt B E hbij).toRingHom.comp (algebraMap E _))
            (ρ.periodLinearExt B E hbij (r₁ w)) P = 0 ↔
          Polynomial.eval₂ ((ρ.periodLinearExt B E hbij).toRingHom.comp (algebraMap E _))
            (ρ.periodLinearExt B E hbij (r₂ w)) P = 0) ∧
      ¬ IsConj (r₁ s) (r₂ s) ∧ IsEmpty (r₁.Equiv r₂) := by
  obtain ⟨r₁, r₂, hann, hnc, hni⟩ := exists_nonIsomorphic_same_annihilator χ₁ χ₂ hs
  let t₁ : Representation E W (ρ.periodInvariants B E) :=
    (e.conjAlgEquiv E).toMonoidHom.comp r₁
  let t₂ : Representation E W (ρ.periodInvariants B E) :=
    (e.conjAlgEquiv E).toMonoidHom.comp r₂
  have heq₁ : r₁.Equiv t₁ :=
    { toLinearEquiv := e, isIntertwining' := fun w ↦ by ext x; simp [t₁] }
  have heq₂ : r₂.Equiv t₂ :=
    { toLinearEquiv := e, isIntertwining' := fun w ↦ by ext x; simp [t₂] }
  refine ⟨t₁, t₂, ?_, ?_, ⟨fun h ↦ hni.false (heq₁.trans (h.trans heq₂.symm))⟩⟩
  · intro w P
    rw [eval₂_periodLinearExt_eq_zero_iff, eval₂_periodLinearExt_eq_zero_iff,
      ← Polynomial.aeval_def, ← Polynomial.aeval_def]
    have ht₁ : t₁ w = e.conjAlgEquiv E (r₁ w) := rfl
    have ht₂ : t₂ w = e.conjAlgEquiv E (r₂ w) := rfl
    have hmap : ∀ f : Module.End E (Fin 3 → E),
        Polynomial.aeval (e.conjAlgEquiv E f) P = e.conjAlgEquiv E (Polynomial.aeval f P) :=
      fun f ↦ Polynomial.aeval_algHom_apply (e.conjAlgEquiv E).toAlgHom f P
    rw [ht₁, ht₂, hmap, hmap, map_eq_zero_iff _ (e.conjAlgEquiv E).injective,
      map_eq_zero_iff _ (e.conjAlgEquiv E).injective]
    exact hann w P
  · intro hconj
    exact hnc <| by
      obtain ⟨u, hu⟩ := hconj
      let v : (Module.End E (Fin 3 → E))ˣ :=
        ⟨(e.conjAlgEquiv E).symm u.val, (e.conjAlgEquiv E).symm (↑u⁻¹),
          by rw [← map_mul, u.mul_inv, map_one], by rw [← map_mul, u.inv_mul, map_one]⟩
      refine ⟨v, ?_⟩
      have h := congrArg (e.conjAlgEquiv E).symm hu
      simpa [v, t₁, t₂, SemiconjBy, map_mul] using h

end PeriodLinearExt

end Representation
