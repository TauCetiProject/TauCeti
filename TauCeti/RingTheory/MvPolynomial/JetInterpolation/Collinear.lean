/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.InformationTheory.Coding.ReedSolomon

/-!
# Double points on a line in the plane

Let `a : ι → k` be distinct elements of a field and consider the points `(a i, 0)` on the first
coordinate axis of the plane. For a polynomial `f` of total degree at most `d` in the variables
`x = X 0` and `y = X 1`, the values and the `x`-derivatives of `f` at these points only depend on
the restriction `f(x, 0)`, a univariate polynomial of degree at most `d`, while the
`y`-derivatives only depend on `(∂f/∂y)(x, 0)`, a univariate polynomial of degree less than `d`.
Both restrictions can be prescribed independently, by `g(x) + y h(x)`. So the first-jet matrix
of the points splits into univariate Hermite interpolation of `g` at the double points `a i`,
of rank `min (d + 1) (2 n)`, and ordinary interpolation of `h` at the points `a i`, of rank
`min d n`, where `n = card ι` (`TauCeti.rank_firstJetMatrix_axis`). The points are well poised in
degree `d` exactly when `2 n ≤ d + 1` (`TauCeti.wellPoised_axis_iff`), the univariate Hermite
condition, while the dimension count `3 n ≤ (d + 2).choose 2` allows many more points.

For instance the seven points `(0, 0), …, (6, 0)` give `21` conditions on the `21` coefficients
of a polynomial of degree at most five, yet over every field of characteristic zero the rank of
their first-jet matrix is `6 + 5 = 11`
(`TauCeti.rank_firstJetMatrix_fin_seven_axis`, `TauCeti.not_wellPoised_fin_seven_axis`). So the
dimension inequality alone does not make every configuration of distinct points well poised; only
general configurations are.

## Main results

* `TauCeti.rank_firstJetMatrix_axis`: points `(a i, 0)` with distinct `a i` have first-jet rank
  `min (d + 1) (2 * card ι) + min d (card ι)` in degree `d`.
* `TauCeti.wellPoised_axis_iff`: such points are well poised in degree `d` iff
  `2 * card ι ≤ d + 1`.
* `TauCeti.rank_firstJetMatrix_fin_seven_axis`, `TauCeti.not_wellPoised_fin_seven_axis`: the
  seven collinear points `(i, 0)`, `0 ≤ i ≤ 6`, have rank `11` rather than `21` in degree five.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), no. 2, 487–497, §3,
  where interpolation is asked of points in general position.
-/

public section

namespace TauCeti

open MvPolynomial

section Axis

variable {k ι : Type*} [Field k]

/-- Restriction of a polynomial in two variables to the first coordinate axis `y = 0`. -/
private noncomputable def axisRestrict : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial Unit k :=
  aeval ![X (), 0]

private theorem eval_axisRestrict (f : MvPolynomial (Fin 2) k) (t : k) :
    eval (fun _ ↦ t) (axisRestrict f) = eval ![t, 0] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [axisRestrict]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => fin_cases j <;> simp [axisRestrict, ← hp]

private theorem eval_uniqueAlgEquiv_axisRestrict (f : MvPolynomial (Fin 2) k) (t : k) :
    (uniqueAlgEquiv k Unit (axisRestrict f)).eval t = eval ![t, 0] f := by
  rw [← eval_axisRestrict, ← eval_uniqueAlgEquiv (fun _ ↦ t)]

private theorem pderiv_axisRestrict (f : MvPolynomial (Fin 2) k) :
    pderiv () (axisRestrict f) = axisRestrict (pderiv 0 f) := by
  rw [axisRestrict, pderiv_aeval, Fin.sum_univ_two]
  simp

private theorem totalDegree_axisRestrict_le (f : MvPolynomial (Fin 2) k) :
    (axisRestrict f).totalDegree ≤ f.totalDegree := by
  have h : ∀ j ∈ f.vars, (![X (), 0] j : MvPolynomial Unit k).totalDegree ≤ 1 :=
    fun j _ ↦ by fin_cases j <;> simp
  simpa [axisRestrict] using totalDegree_aeval_le f h

/-- The first-jet rows of a univariate jet, placed in the value and `x`-derivative rows of a point
of the plane, with zero `y`-derivative rows. -/
private noncomputable def axisRows : (ι → Option Unit → k) →ₗ[k] ι → Option (Fin 2) → k where
  toFun v i z := z.elim (v i none) fun j ↦ if j = 0 then v i (some ()) else 0
  map_add' v w := by
    funext i z
    cases z with
    | none => simp
    | some j => by_cases hj : j = 0 <;> simp [hj]
  map_smul' c v := by
    funext i z
    cases z with
    | none => simp
    | some j => by_cases hj : j = 0 <;> simp [hj]

@[simp]
private theorem axisRows_apply_none (v : ι → Option Unit → k) (i : ι) :
    axisRows v i none = v i none := rfl

@[simp]
private theorem axisRows_apply_some (v : ι → Option Unit → k) (i : ι) (j : Fin 2) :
    axisRows v i (some j) = if j = 0 then v i (some ()) else 0 := rfl

private theorem axisRows_injective : Function.Injective (axisRows (ι := ι) (k := k)) := by
  intro v w h
  funext i z
  cases z with
  | none => simpa using congr_fun (congr_fun h i) none
  | some u => simpa using congr_fun (congr_fun h i) (some 0)

/-- A family of values, placed in the `y`-derivative rows of points of the plane, with zero value
and `x`-derivative rows. -/
private noncomputable def transverseRows : (ι → k) →ₗ[k] ι → Option (Fin 2) → k where
  toFun w i z := z.elim 0 fun j ↦ if j = 1 then w i else 0
  map_add' v w := by
    funext i z
    cases z with
    | none => simp
    | some j => by_cases hj : j = 1 <;> simp [hj]
  map_smul' c v := by
    funext i z
    cases z with
    | none => simp
    | some j => by_cases hj : j = 1 <;> simp [hj]

@[simp]
private theorem transverseRows_apply_none (w : ι → k) (i : ι) :
    transverseRows w i none = 0 := rfl

@[simp]
private theorem transverseRows_apply_some (w : ι → k) (i : ι) (j : Fin 2) :
    transverseRows w i (some j) = if j = 1 then w i else 0 := rfl

private theorem transverseRows_injective :
    Function.Injective (transverseRows (ι := ι) (k := k)) := by
  intro v w h
  funext i
  simpa using congr_fun (congr_fun h i) (some 1)

variable (a : ι → k) (d : ℕ)

/-- The jets at the points `(a i, 0)` of the polynomials `g(x)` of degree at most `d`. -/
private noncomputable def axisJet : restrictTotalDegree Unit k d →ₗ[k] ι → Option (Fin 2) → k :=
  axisRows ∘ₗ firstJetMap (fun i _ ↦ a i) d

/-- The jets at the points `(a i, 0)` of the polynomials `y h(x)` with `h` of degree less than
`d`. -/
private noncomputable def transverseJet :
    Polynomial.degreeLT k d →ₗ[k] ι → Option (Fin 2) → k :=
  transverseRows ∘ₗ (grsEval a 1).domRestrict (Polynomial.degreeLT k d)

/-- The derivative `(∂f/∂y)(x, 0)` of a polynomial of degree at most `d` has degree less than
`d`. -/
private theorem uniqueAlgEquiv_axisRestrict_pderiv_one_mem_degreeLT {d : ℕ}
    {f : MvPolynomial (Fin 2) k} (hf : f ∈ restrictTotalDegree (Fin 2) k d) :
    uniqueAlgEquiv k Unit (axisRestrict (pderiv 1 f)) ∈ Polynomial.degreeLT k d := by
  rw [mem_restrictTotalDegree] at hf
  cases d with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hf)]
    simp
  | succ e =>
    rw [← map_restrictTotalDegree_uniqueAlgEquiv (σ := Unit)]
    refine Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).2 ?_)
    refine (totalDegree_axisRestrict_le _).trans ((totalDegree_pderiv_le _ _).trans ?_)
    omega

/-- The polynomial `y h(x)` has degree at most `d` when `h` has degree less than `d`. -/
private theorem X_one_mul_toMvPolynomial_mem_restrictTotalDegree {d : ℕ} {h : Polynomial k}
    (hh : h ∈ Polynomial.degreeLT k d) :
    X 1 * h.toMvPolynomial 0 ∈ restrictTotalDegree (Fin 2) k d := by
  cases d with
  | zero =>
    have h0 : h = 0 := by simpa using Polynomial.mem_degreeLT.1 hh
    simp [h0]
  | succ e =>
    rw [← map_restrictTotalDegree_uniqueAlgEquiv (σ := Unit)] at hh
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hh
    rw [mem_restrictTotalDegree] at hg ⊢
    rw [Polynomial.toMvPolynomial_eq_rename_comp]
    refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_X, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
    have := totalDegree_rename_le (fun _ : Unit ↦ (0 : Fin 2)) g
    omega

/-- A polynomial in `x` alone has no `y`-derivative. -/
private theorem pderiv_one_rename_zero (g : MvPolynomial Unit k) :
    pderiv 1 (rename (fun _ ↦ (0 : Fin 2)) g) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h ↦ by
    obtain ⟨_, _, h⟩ := Finset.mem_image.1 (vars_rename _ _ h)
    exact absurd h (by decide)

/-- Every jet at the points `(a i, 0)` splits into the jet of `f(x, 0)` and the jet of
`y (∂f/∂y)(x, 0)`. -/
private theorem range_firstJetMap_axis_le :
    LinearMap.range (firstJetMap (fun i ↦ ![a i, 0]) d) ≤
      LinearMap.range (axisJet a d) ⊔ LinearMap.range (transverseJet a d) := by
  rintro _ ⟨f, rfl⟩
  have hg : axisRestrict (f : MvPolynomial (Fin 2) k) ∈ restrictTotalDegree Unit k d :=
    (mem_restrictTotalDegree _ _ _).2 ((totalDegree_axisRestrict_le _).trans
      ((mem_restrictTotalDegree _ _ _).1 f.property))
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨_, hg⟩, rfl⟩, _,
    ⟨⟨_, uniqueAlgEquiv_axisRestrict_pderiv_one_mem_degreeLT f.property⟩, rfl⟩, ?_⟩
  funext i z
  rcases z with _ | j
  · simp [axisJet, transverseJet, eval_axisRestrict]
  · fin_cases j <;>
      simp [axisJet, transverseJet, pderiv_axisRestrict, eval_axisRestrict,
        eval_uniqueAlgEquiv_axisRestrict, -uniqueAlgEquiv_apply]

/-- The jets at the points `(a i, 0)` of the polynomials of degree at most `d` are the sums of
a jet of some `g(x)` and a jet of some `y h(x)`. -/
private theorem range_firstJetMap_axis :
    LinearMap.range (firstJetMap (fun i ↦ ![a i, 0]) d) =
      LinearMap.range (axisJet a d) ⊔ LinearMap.range (transverseJet a d) := by
  refine le_antisymm (range_firstJetMap_axis_le a d) (sup_le ?_ ?_)
  · rintro _ ⟨g, rfl⟩
    have hg : rename (fun _ : Unit ↦ (0 : Fin 2)) (g : MvPolynomial Unit k) ∈
        restrictTotalDegree (Fin 2) k d :=
      (mem_restrictTotalDegree _ _ _).2 ((totalDegree_rename_le _ _).trans
        ((mem_restrictTotalDegree _ _ _).1 g.property))
    refine ⟨⟨_, hg⟩, ?_⟩
    funext i z
    rcases z with _ | j
    · simp [axisJet, eval_rename, Function.comp_def]
    · fin_cases j
      · simp [axisJet, eval_rename, Function.comp_def,
          pderiv_rename (f := fun _ : Unit ↦ (0 : Fin 2)) (fun _ _ _ ↦ Subsingleton.elim _ _) ()]
      · simp [axisJet, pderiv_one_rename_zero]
  · rintro _ ⟨h, rfl⟩
    refine ⟨⟨_, X_one_mul_toMvPolynomial_mem_restrictTotalDegree h.property⟩, ?_⟩
    funext i z
    rcases z with _ | j
    · simp [transverseJet]
    · fin_cases j <;> simp [transverseJet, Derivation.leibniz]

/-- A jet of `g(x)` and a jet of `y h(x)` at the points `(a i, 0)` agree only when both vanish:
the first has zero `y`-derivative rows, the second zero value and `x`-derivative rows. -/
private theorem range_axisJet_inf_range_transverseJet :
    LinearMap.range (axisJet a d) ⊓ LinearMap.range (transverseJet a d) = ⊥ := by
  refine eq_bot_iff.2 fun v hv ↦ ?_
  obtain ⟨⟨g, rfl⟩, ⟨h, hh⟩⟩ := Submodule.mem_inf.1 hv
  rw [Submodule.mem_bot]
  funext i z
  rcases z with _ | j
  · simp [← hh, transverseJet]
  · fin_cases j
    · simp [← hh, transverseJet]
    · simp [axisJet]

variable {a}

/-- **Double points on a line in the plane.** For distinct `a i` in a field, the first-jet matrix
of the points `(a i, 0)` in degree `d` has rank `min (d + 1) (2 n) + min d n`, where
`n = card ι`: the univariate Hermite rank of the restrictions `f(x, 0)`, plus the interpolation
rank of the restrictions `(∂f/∂y)(x, 0)`, of degree less than `d`. -/
theorem rank_firstJetMatrix_axis [Fintype ι] (ha : Function.Injective a) (d : ℕ) :
    (firstJetMatrix (fun i ↦ ![a i, 0]) d).rank =
      min (d + 1) (2 * Fintype.card ι) + min d (Fintype.card ι) := by
  have hQ : Function.Injective fun i (_ : Unit) ↦ a i :=
    fun i j hij ↦ ha (congr_fun hij ())
  have hA : Module.finrank k (LinearMap.range (axisJet a d)) =
      min (d + 1) (2 * Fintype.card ι) := by
    rw [axisJet, LinearMap.range_comp, ← LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ axisRows_injective _),
      ← rank_firstJetMatrix_eq_finrank_range, rank_firstJetMatrix_of_unique_of_injective hQ]
  have hB : Module.finrank k (LinearMap.range (transverseJet a d)) = min d (Fintype.card ι) := by
    rw [transverseJet, LinearMap.range_comp, ← LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ transverseRows_injective _), LinearMap.range_domRestrict,
      ← grsCode_def]
    rcases le_total d (Fintype.card ι) with hd | hd
    · rw [min_eq_left hd, finrank_grsCode (v := 1) ha (fun _ ↦ one_ne_zero) hd]
    · rw [min_eq_right hd, grsCode_eq_top (v := 1) ha (fun _ ↦ one_ne_zero) hd, finrank_top,
        Module.finrank_fintype_fun_eq_card]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (axisJet a d))
    (LinearMap.range (transverseJet a d))
  rw [range_axisJet_inf_range_transverseJet, finrank_bot, add_zero, hA, hB] at hsum
  rw [rank_firstJetMatrix_eq_finrank_range, range_firstJetMap_axis, hsum]

/-- Distinct points `(a i, 0)` on a line in the plane are well poised in degree `d` exactly when
`2 * card ι ≤ d + 1`, the condition for univariate Hermite interpolation of their first
coordinates. -/
theorem wellPoised_axis_iff [Fintype ι] (ha : Function.Injective a) (d : ℕ) :
    WellPoised (fun i ↦ ![a i, 0]) d ↔ 2 * Fintype.card ι ≤ d + 1 := by
  rw [wellPoised_iff_rank, rank_firstJetMatrix_axis ha, Fintype.card_fin]
  omega

end Axis

section FinSeven

variable (k : Type*) [Field k] [CharZero k]

private theorem injective_natCast_fin_seven : Function.Injective fun i : Fin 7 ↦ ((i : ℕ) : k) :=
  Nat.cast_injective.comp Fin.val_injective

/-- **Special collinear configurations are not well poised.** The seven points `(i, 0)`,
`0 ≤ i ≤ 6`, of the plane impose `7 * 3 = 21` value and first-derivative conditions on the
`(5 + 2).choose 2 = 21` coefficients of a polynomial of degree at most five, but their first-jet
matrix only has rank `6 + 5 = 11`. -/
theorem rank_firstJetMatrix_fin_seven_axis :
    (firstJetMatrix (fun i : Fin 7 ↦ ![((i : ℕ) : k), 0]) 5).rank = 11 := by
  rw [rank_firstJetMatrix_axis (injective_natCast_fin_seven k), Fintype.card_fin]
  rfl

/-- The seven points `(i, 0)`, `0 ≤ i ≤ 6`, of the plane are not well poised in degree five,
although their number of conditions `7 * 3` does not exceed the dimension `(5 + 2).choose 2`. -/
theorem not_wellPoised_fin_seven_axis :
    ¬WellPoised (fun i : Fin 7 ↦ ![((i : ℕ) : k), 0]) 5 := by
  rw [wellPoised_axis_iff (injective_natCast_fin_seven k), Fintype.card_fin]
  omega

end FinSeven

end TauCeti
