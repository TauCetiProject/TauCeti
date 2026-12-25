/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.ExtendDual
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Complex
public import TauCeti.RepresentationTheory.Rep.Dual
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.CyclicNorm

/-!
# Duality for the tame complex

Let `F` and `τ` be elements of a group `Γ` with `F * τ = τ ^ q * F`, and let `A` be a representation
of `Γ` on a finite module over a commutative ring `k`. The tame complex `A → A × A → A` has the
differentials `m ↦ (τ m - m, F m - m)` and `(a, b) ↦ F a - S a + b - τ ^ q b`, where
`S = 1 + τ + ⋯ + τ ^ (q - 1)`. Let `χ` be a character of `Γ` with `χ F = q` and `χ τ = 1`; in
particular `q` is a unit of `k`. This file proves that the dual of the tame complex of `A` is the
tame complex of the twisted dual `A^∨(χ)`, shifted by two, naturally in `A`
(`TauCeti.TameCohomology.tameDualityIso`).

In degrees zero and two, the identifications of the terms are given by the pairings
`(n, m) ↦ - n m` and `(n, m) ↦ - n (F τ m)`. In degree one, a pair `(u, v)` of linear forms is sent
to the linear form `x ↦ (u, v) (P x)`, for the endomorphism `P` of `A × A` with
`P (a, b) = (T a + τ S b, - F a)`, where `T` is the sum of the `τ ^ (j + 1)` for `0 ≤ j < i < q`.
This endomorphism is `TauCeti.TameCohomology.dualityMap`. It is bijective because `F`, `τ` and `S`
are bijective, and `S` is bijective because `q` is a unit
(`Module.End.bijective_sum_pow_of_mul_eq_pow_mul`).

When `q` is the order of the residue field of a local field and `Γ` is the tame group, `F` is a lift
of the arithmetic Frobenius, and `χ` is the cyclotomic character. So `A^∨(χ)` is the Tate dual.

## Main declarations

* `TauCeti.TameCohomology.dualityMap`, `TauCeti.TameCohomology.bijective_dualityMap`: the
  endomorphism `P` and its bijectivity.
* `TauCeti.TameCohomology.dualityEquiv`: the identifications of the terms.
* `TauCeti.TameCohomology.tameDualityIso`: the duality isomorphism of complexes, given by
  `dualityEquiv` in each degree (`linearDualXEquiv_tameDualityIso_hom_f_apply`).
* `TauCeti.TameCohomology.tameDualityIso_hom_naturality`: it is natural in the representation.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.2 and its proof.
-/

public section

noncomputable section

universe u v

namespace TauCeti.TameCohomology

open CategoryTheory Limits Module Representation

section Pairing

variable {k M : Type*} [Semiring k] [AddCommGroup M] [Module k M] (q : ℕ) (F τ : End k M)

/-- The endomorphism `(a, b) ↦ (T a + τ S b, - F a)` of `M × M`, where `S` is the sum of the `τ ^ i`
for `i < q` and `T` is the sum of the `τ ^ (j + 1)` for `j < i < q`. It gives the duality pairing of
the tame complex in degree one. -/
def dualityMap : M × M →ₗ[k] M × M :=
  ((∑ i ∈ Finset.range q, τ * ∑ j ∈ Finset.range i, τ ^ j).coprod
    (τ * ∑ i ∈ Finset.range q, τ ^ i)).prod (-(F ∘ₗ LinearMap.fst k M M))

variable {q F τ}

@[simp]
theorem dualityMap_apply (x : M × M) :
    dualityMap q F τ x = (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, τ ((τ ^ j) x.1) +
      ∑ i ∈ Finset.range q, τ ((τ ^ i) x.2), -F x.1) := by
  simp [dualityMap]

/-- The endomorphism `dualityMap` is bijective if `F`, `τ` and `1 + τ + ⋯ + τ ^ (q - 1)` are. -/
theorem bijective_dualityMap (hF : Function.Bijective F) (hτ : Function.Bijective τ)
    (hS : Function.Bijective (∑ i ∈ Finset.range q, τ ^ i : End k M)) :
    Function.Bijective (dualityMap q F τ) := by
  have hS' : Function.Bijective fun m ↦ ∑ i ∈ Finset.range q, τ ((τ ^ i) m) := by
    simpa [Function.comp_def] using hτ.comp hS
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    rw [dualityMap_apply, Prod.mk_eq_zero, neg_eq_zero, map_eq_zero_iff F hF.1] at hx
    obtain ⟨h₁, h₂⟩ := hx
    exact Prod.ext h₂ (hS'.1 (by simpa [h₂] using h₁))
  · rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hF.2 (-b)
    obtain ⟨y, hy⟩ := hS'.2 (a - ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, τ ((τ ^ j) x))
    exact ⟨(x, y), by simp [hx, hy]⟩

/-- A linear map that commutes with `F` and `τ` commutes with `dualityMap`. -/
theorem map_dualityMap {N : Type*} [AddCommGroup N] [Module k N] {F' τ' : End k N} (f : M →ₗ[k] N)
    (hF : f ∘ₗ F = F' ∘ₗ f) (hτ : f ∘ₗ τ = τ' ∘ₗ f) (x : M × M) :
    f.prodMap f (dualityMap q F τ x) = dualityMap q F' τ' (f.prodMap f x) := by
  have hF' (m : M) : f (F m) = F' (f m) := LinearMap.congr_fun hF m
  have hτ' (m : M) : f (τ m) = τ' (f m) := LinearMap.congr_fun hτ m
  have hpow (i : ℕ) (m : M) : f ((τ ^ i) m) = (τ' ^ i) (f m) :=
    (Module.End.pow_apply_of_comp_eq hτ i m).symm
  simp [hF', hτ', hpow]

end Pairing

section Representation

variable {k G M : Type*} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  (ρ : Representation k G M) {χ : G →* kˣ} {q : ℕ} {F τ : G}

/-- Let `n` be a linear form on `M`. The differential `d₀ n` of the tame complex of the twisted
dual, composed with `dualityMap`, is the linear form `n ∘ d₁`. -/
theorem coprod_d₀_dualityMap (hF : (χ F : k) = q) (hτ : χ τ = 1) (n : Dual k M) (x : M × M) :
    ((d₀ (ρ.dual.charTwist χ F) (ρ.dual.charTwist χ τ) n).1.coprod
      (d₀ (ρ.dual.charTwist χ F) (ρ.dual.charTwist χ τ) n).2) (dualityMap q (ρ F) (ρ τ) x) =
      n (d₁ q (ρ F) (ρ τ) x) := by
  have hn : ∑ i ∈ Finset.range q, n ((ρ τ ^ i) x.2) -
      ∑ i ∈ Finset.range q, n (ρ τ ((ρ τ ^ i) x.2)) = n x.2 - n ((ρ τ ^ q) x.2) := by
    simpa using congrArg n (End.one_sub_apply_sum_pow_apply (ρ τ) q x.2)
  have hsum : ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, n ((ρ τ ^ j) x.1) -
      ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, n (ρ τ ((ρ τ ^ j) x.1)) =
        q * n x.1 - ∑ i ∈ Finset.range q, n ((ρ τ ^ i) x.1) := by
    simpa using congrArg n (End.one_sub_apply_sum_sum_pow_apply (ρ τ) q x.1)
  simp only [dualityMap_apply, d₀_apply, d₁_apply, charTwist_apply, hF, hτ, Units.val_one, one_smul,
    dual_apply, inv_self_apply, Module.Dual.transpose_apply, LinearMap.coprod_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_add,
    map_sub, map_neg, map_sum, smul_eq_mul, Finset.sum_sub_distrib]
  linear_combination hsum + hn

/-- Let `n` be a pair of linear forms on `M`. The differential `d₁ n` of the tame complex of the
twisted dual, composed with `F τ`, is minus the linear form `n ∘ dualityMap ∘ d₀`. -/
theorem d₁_charTwist_dual_apply (h : F * τ = τ ^ q * F) (hF : (χ F : k) = q) (hτ : χ τ = 1)
    (n : Dual k M × Dual k M) (m : M) :
    d₁ q (ρ.dual.charTwist χ F) (ρ.dual.charTwist χ τ) n (ρ (F * τ) m) =
      -(n.1.coprod n.2) (dualityMap q (ρ F) (ρ τ) (d₀ (ρ F) (ρ τ) m)) := by
  have hFτ : ρ (F * τ) m = ρ (τ ^ q) (ρ F m) := by rw [h, map_mul, mul_apply_eq_comp]
  have hcancel {i : ℕ} (hi : i ≤ q) (x : M) :
      ρ (τ ^ i)⁻¹ (ρ (τ ^ q) x) = ρ (τ ^ (q - i)) x := by
    rw [← mul_apply_eq_comp, ← map_mul, ← pow_mul_pow_sub τ hi, inv_mul_cancel_left]
  have hpow {i : ℕ} (hi : i ≤ q) (f : Dual k M) :
      (ρ.dual.charTwist χ τ ^ i) f (ρ (F * τ) m) = f (ρ (τ ^ (q - i)) (ρ F m)) := by
    rw [← map_pow, hFτ, ← hcancel hi]
    simp [charTwist_apply, hτ, Module.Dual.transpose_apply]
  have hsum (f : Dual k M) : ∑ i ∈ Finset.range q, f (ρ (τ ^ (q - i)) (ρ F m)) =
      ∑ i ∈ Finset.range q, f (ρ τ ((ρ τ ^ i) (ρ F m))) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : q - (q - 1 - i) = i + 1 := by
      have := Finset.mem_range.1 hi
      lia
    rw [hi', pow_succ', map_mul, map_pow, mul_apply_eq_comp]
  have hcomm (i : ℕ) : (ρ τ ^ i) (ρ τ m) = ρ τ ((ρ τ ^ i) m) :=
    LinearMap.congr_fun (Commute.pow_self (ρ τ) i).eq m
  have hB : ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, n.1 (ρ τ ((ρ τ ^ j) m)) -
      ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range i, n.1 (ρ τ ((ρ τ ^ j) (ρ τ m))) =
        q * n.1 (ρ τ m) - ∑ i ∈ Finset.range q, n.1 (ρ τ ((ρ τ ^ i) m)) := by
    simpa [hcomm] using congrArg n.1 (End.one_sub_apply_sum_sum_pow_apply (ρ τ) q (ρ τ m))
  have hF' : (ρ.dual.charTwist χ F) n.1 (ρ (F * τ) m) = q * n.1 (ρ τ m) := by
    simp [hF, Module.Dual.transpose_apply]
  rw [d₁_apply]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply]
  rw [hF', hpow le_rfl, Finset.sum_congr rfl fun i hi ↦ hpow (Finset.mem_range.1 hi).le n.1, hsum]
  simp only [map_mul, mul_apply_eq_comp, tsub_self, pow_zero, map_one, one_apply_eq_self, d₀_apply,
    dualityMap_apply, LinearMap.coprod_apply, map_sub, map_neg, map_add, map_sum,
    Finset.sum_sub_distrib]
  linear_combination -hB

end Representation

section Complex

variable {k : Type u} {Γ : Type v} [CommRing k] [Group Γ] {q : ℕ} {F τ : Γ} (h : F * τ = τ ^ q * F)
  {χ : Γ →* kˣ} (hF : (χ F : k) = q) (hτ : χ τ = 1) (A : Rep.{u} k Γ) [Module.Finite k A]

/-- **The terms of the duality.** For `i + j = 2`, the term in degree `i` of the tame complex of the
twisted dual `A^∨(χ)` is the dual of the term in degree `j` of the tame complex of `A`. The
identification is `n ↦ -n` for `i = 0`, the transpose of `dualityMap` for `i = 1`, and
`n ↦ -n ∘ F τ` for `i = 2`. -/
def dualityEquiv : ∀ i j : ℕ, i + j = 2 →
    ((tameComplex h (Rep.twistedDual χ A)).X i ≃ₗ[k] Dual k ((tameComplex h A).X j))
  | 0, 2, _ => LinearEquiv.neg k
  | 1, 1, _ => (LinearMap.coprodEquiv k).trans (LinearEquiv.ofBijective
      (dualityMap q (A.ρ F) (A.ρ τ)) (bijective_dualityMap (A.ρ.apply_bijective F)
        (A.ρ.apply_bijective τ) (Module.End.bijective_sum_pow_of_mul_eq_pow_mul
          (by rw [← map_mul, h, map_mul, map_pow]) (A.ρ.apply_bijective F).2
          (hF ▸ (χ F).isUnit)))).dualMap
  | 2, 0, _ => (LinearEquiv.neg k).trans
      (LinearEquiv.ofBijective (A.ρ (F * τ)) (A.ρ.apply_bijective _)).dualMap
  | 0, 0, h | 0, 1, h | 0, _ + 3, h | 1, 0, h | 1, _ + 2, h | 2, _ + 1, h | _ + 3, _, h =>
    absurd h (by lia)

/-- In degree zero, `dualityEquiv` sends `n` to `-n`. -/
@[simp]
theorem dualityEquiv_zero_two_apply (n : Dual k A) (m : A) :
    dualityEquiv h hF A 0 2 rfl n m = -n m :=
  (rfl)

/-- In degree one, `dualityEquiv` composes a pair of linear forms with `dualityMap`. -/
@[simp]
theorem dualityEquiv_one_one_apply (n : Dual k A × Dual k A) (x : A × A) :
    dualityEquiv h hF A 1 1 rfl n x = n.1.coprod n.2 (dualityMap q (A.ρ F) (A.ρ τ) x) :=
  (rfl)

/-- In degree two, `dualityEquiv` sends `n` to `-n ∘ F τ`. -/
@[simp]
theorem dualityEquiv_two_zero_apply (n : Dual k A) (m : A) :
    dualityEquiv h hF A 2 0 rfl n m = -n (A.ρ (F * τ) m) :=
  (rfl)

include hτ in
/-- For `i + j + 1 = 2`, the differential from degree `i` to degree `i + 1` of the tame complex of
`A^∨(χ)` is, under `dualityEquiv`, the transpose of the differential from degree `j` to degree
`j + 1` of the tame complex of `A`, up to the sign `(-1) ^ (2 + j)` of shifted duality. -/
theorem dualityEquiv_comm : ∀ (i j : ℕ) (hij : i + (j + 1) = 2)
    (x : (tameComplex h (Rep.twistedDual χ A)).X i) (y : (tameComplex h A).X j),
      dualityEquiv h hF A (i + 1) j ((Nat.add_right_comm i 1 j).trans hij)
          (((tameComplex h (Rep.twistedDual χ A)).d i (i + 1)).hom x) y =
        (2 + j : ℤ).negOnePow • dualityEquiv h hF A i (j + 1) hij x
          (((tameComplex h A).d j (j + 1)).hom y)
  | 0, 1, _, n, x => by
    have key (n : Dual k A) (x : A × A) : dualityEquiv h hF A 1 1 rfl
        (d₀ (A.ρ.dual.charTwist χ F) (A.ρ.dual.charTwist χ τ) n) x =
          -dualityEquiv h hF A 0 2 rfl n (d₁ q (A.ρ F) (A.ρ τ) x) := by
      rw [dualityEquiv_one_one_apply, dualityEquiv_zero_two_apply, neg_neg,
        coprod_d₀_dualityMap A.ρ hF hτ]
    rw [Int.negOnePow_odd _ (by decide), Units.neg_smul, one_smul, tameComplex_d_zero_one,
      tameComplex_d_one_two]
    -- `key` states the goal for elements of `Dual k A` and `A × A`, which are the terms of the tame
    -- complexes by definition, but not syntactically; so `rw` applies only to `key`.
    exact key n x
  | 1, 0, _, n, m => by
    have key (n : Dual k A × Dual k A) (m : A) : dualityEquiv h hF A 2 0 rfl
        (d₁ q (A.ρ.dual.charTwist χ F) (A.ρ.dual.charTwist χ τ) n) m =
          dualityEquiv h hF A 1 1 rfl n (d₀ (A.ρ F) (A.ρ τ) m) := by
      rw [dualityEquiv_two_zero_apply, dualityEquiv_one_one_apply,
        d₁_charTwist_dual_apply A.ρ h hF hτ, neg_neg]
    rw [Int.negOnePow_even _ (by decide), one_smul, tameComplex_d_zero_one, tameComplex_d_one_two]
    -- As above, `key` is the goal with the terms of the tame complexes written out.
    exact key n m
  | 0, 0, h, _, _ | 0, _ + 2, h, _, _ | 1, _ + 1, h, _, _ | _ + 2, _, h, _, _ =>
    absurd h (by lia)

/-- **Duality for the tame complex.** Let `F * τ = τ ^ q * F`, and let `χ` be a character with
`χ F = q` and `χ τ = 1`. For a representation `A` on a finite module, the dual of the tame complex
of `A` is the tame complex of `A^∨(χ)`, shifted by two. -/
def tameDualityIso :
    ((tameComplex h (Rep.twistedDual χ A)).extend ComplexShape.embeddingUpNat)⟦(2 : ℤ)⟧ ≅
      CochainComplex.linearDual k ((tameComplex h A).extend ComplexShape.embeddingUpNat) :=
  CochainComplex.extendShiftIsoLinearDual Nat.cast_ofNat (fun _ ↦ isZero_tameComplex_X h A)
    (fun _ ↦ isZero_tameComplex_X h _) (dualityEquiv h hF A) (dualityEquiv_comm h hF hτ A)

/-- The duality isomorphism is given in degree `n` by the identification `dualityEquiv` of the term
of degree `i = n + 2` of the tame complex of `A^∨(χ)` with the dual of the term of degree `j = -n`
of the tame complex of `A`. -/
theorem linearDualXEquiv_tameDualityIso_hom_f_apply {n m : ℤ} (hmn : m + n = 0) {i j : ℕ}
    (hij : i + j = 2) (hi : ComplexShape.embeddingUpNat.f i = n + 2)
    (hj : ComplexShape.embeddingUpNat.f j = m)
    (x : (((tameComplex h (Rep.twistedDual χ A)).extend ComplexShape.embeddingUpNat)⟦(2 : ℤ)⟧).X n)
    (y : ((tameComplex h A).extend ComplexShape.embeddingUpNat).X m) :
    CochainComplex.linearDualXEquiv ((tameComplex h A).extend ComplexShape.embeddingUpNat) hmn
        (((tameDualityIso h hF hτ A).hom.f n).hom x) y =
      dualityEquiv h hF A i j hij
        (((tameComplex h (Rep.twistedDual χ A)).extendXIso
          ComplexShape.embeddingUpNat hi).hom.hom x)
        (((tameComplex h A).extendXIso ComplexShape.embeddingUpNat hj).hom.hom y) :=
  -- `tameDualityIso` is by definition an instance of `CochainComplex.extendShiftIsoLinearDual`.
  CochainComplex.linearDualXEquiv_extendShiftIsoLinearDual_hom_f_apply _ _ _ _ _ _ hij hi hj x y

variable {A} {B : Rep.{u} k Γ} [Module.Finite k B] (φ : A ⟶ B)

/-- The identifications `dualityEquiv` carry the transpose of a morphism of representations to the
transpose of the induced map of tame complexes. -/
theorem dualityEquiv_naturality : ∀ (i j : ℕ) (hij : i + j = 2)
    (x : (tameComplex h (Rep.twistedDual χ B)).X i) (y : (tameComplex h A).X j),
      dualityEquiv h hF A i j hij (((tameComplexMap h (Rep.twistedDualMap χ φ)).f i).hom x) y =
        dualityEquiv h hF B i j hij x (((tameComplexMap h φ).f j).hom y)
  | 0, 2, _, n, m => by
    have key (n : Dual k B) (m : A) : dualityEquiv h hF A 0 2 rfl
        ((Rep.twistedDualMap χ φ).hom n) m = dualityEquiv h hF B 0 2 rfl n (φ.hom m) := by
      rw [dualityEquiv_zero_two_apply, dualityEquiv_zero_two_apply, Rep.twistedDualMap_hom_apply]
    rw [tameComplexMap_f_zero, tameComplexMap_f_two]
    -- `key` states the goal for elements of `Dual k B` and `A`, which are the terms of the tame
    -- complexes by definition, but not syntactically; so `rw` applies only to `key`.
    exact key n m
  | 1, 1, _, n, x => by
    have key (n : Dual k B × Dual k B) (x : A × A) : dualityEquiv h hF A 1 1 rfl
        ((Rep.twistedDualMap χ φ).hom n.1, (Rep.twistedDualMap χ φ).hom n.2) x =
          dualityEquiv h hF B 1 1 rfl n (φ.hom.toLinearMap.prodMap φ.hom.toLinearMap x) := by
      rw [dualityEquiv_one_one_apply, dualityEquiv_one_one_apply,
        ← map_dualityMap φ.hom.toLinearMap (φ.hom.isIntertwining' F) (φ.hom.isIntertwining' τ),
        LinearMap.coprod_apply, LinearMap.coprod_apply, LinearMap.prodMap_apply,
        Rep.twistedDualMap_hom_apply, Rep.twistedDualMap_hom_apply]
      simp only [Representation.IntertwiningMap.toLinearMap_apply]
    rw [tameComplexMap_f_one, tameComplexMap_f_one]
    -- As above, `key` is the goal with the terms of the tame complexes written out.
    exact key n x
  | 2, 0, _, n, m => by
    have key (n : Dual k B) (m : A) : dualityEquiv h hF A 2 0 rfl
        ((Rep.twistedDualMap χ φ).hom n) m = dualityEquiv h hF B 2 0 rfl n (φ.hom m) := by
      rw [dualityEquiv_two_zero_apply, dualityEquiv_two_zero_apply, Rep.twistedDualMap_hom_apply,
        Rep.hom_comm_apply]
    rw [tameComplexMap_f_zero, tameComplexMap_f_two]
    -- As above, `key` is the goal with the terms of the tame complexes written out.
    exact key n m
  | 0, 0, h, _, _ | 0, 1, h, _, _ | 0, _ + 3, h, _, _ | 1, 0, h, _, _ | 1, _ + 2, h, _, _
  | 2, _ + 1, h, _, _ | _ + 3, _, h, _, _ => absurd h (by lia)

/-- **Duality for the tame complex is natural**: it carries the transpose of a morphism of
representations to the transpose of the induced map of tame complexes. -/
@[reassoc]
theorem tameDualityIso_hom_naturality :
    (HomologicalComplex.extendMap (tameComplexMap h (Rep.twistedDualMap χ φ))
        ComplexShape.embeddingUpNat)⟦(2 : ℤ)⟧' ≫ (tameDualityIso h hF hτ A).hom =
      (tameDualityIso h hF hτ B).hom ≫ linearHomComplexPrecomp k
        (HomologicalComplex.extendMap (tameComplexMap h φ) ComplexShape.embeddingUpNat) _ :=
  -- `tameDualityIso` is by definition an instance of `CochainComplex.extendShiftIsoLinearDual`.
  CochainComplex.extendShiftIsoLinearDual_hom_naturality _ _ _ _ _ _ _ _ _ _ _
    (dualityEquiv_naturality h hF φ)

end Complex

end TauCeti.TameCohomology
