/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
public import TauCeti.RingTheory.Node.Threefold.Basic

/-!
# The charts of the blowup of the threefold node along a plane

Let `A = k[x, y, z, w] ⧸ (xy - zw)` be the coordinate ring of the threefold node over a commutative
ring `k`. The coordinates fall into the two opposite pairs `{x, y}` and `{z, w}`, with
`xy = zw`. Two coordinates `s`, `t` from different pairs generate the ideal of a plane through the
vertex, for instance `(x, z)` or `(x, w)`. Write `s'` and `t'` for the opposite coordinates, so that
`s s' = t t'`.

This file computes the affine blowup algebra `A[(s, t)/s]`, the coordinate ring of one of the two
charts of the blowup of `Spec A` along `V(s, t)`. It is the polynomial ring `k[X₀, X₁, X₂]` with
`X₀ = s`, `X₁ = t/s` and `X₂ = t'`; the remaining two coordinates are `t = X₀ X₁` and
`s' = X₁ X₂`. The other chart is obtained by exchanging `s` and `t`.

## Main definitions

* `TauCeti.ThreefoldNodeRing.opposite`: the involution `x ↔ y`, `z ↔ w` of the coordinates.
* `TauCeti.ThreefoldNodeRing.planeChartHom`: the map `A → k[X₀, X₁, X₂]` from functions on the node
  to functions on the chart.
* `TauCeti.ThreefoldNodeRing.affineBlowupEquivMvPolynomial`: the isomorphism
  `A[(s, t)/s] ≃ k[X₀, X₁, X₂]`.

## References

* M. F. Atiyah, *On analytic surfaces with double points*, Proc. Roy. Soc. London Ser. A 247 (1958),
  237-244.
* [The Stacks Project, Section *Blow up algebras*](https://stacks.math.columbia.edu/tag/052P)
-/

public section

noncomputable section

open MvPolynomial TauCeti.Localization

universe u

namespace TauCeti.ThreefoldNodeRing

/-! ### Opposite coordinates -/

/-- The index of the coordinate opposite to the `i`-th one in the equation `xy = zw`: the
coordinates `x` and `y` are opposite, and so are `z` and `w`. -/
def opposite : Fin 4 → Fin 4 :=
  ![1, 0, 3, 2]

@[simp]
theorem opposite_zero : opposite 0 = 1 :=
  (rfl)

@[simp]
theorem opposite_one : opposite 1 = 0 :=
  (rfl)

@[simp]
theorem opposite_two : opposite 2 = 3 :=
  (rfl)

@[simp]
theorem opposite_three : opposite 3 = 2 :=
  (rfl)

/-- Passing to the opposite coordinate is an involution. -/
@[simp]
theorem opposite_opposite (i : Fin 4) : opposite (opposite i) = i := by
  decide +revert

/-- No coordinate is opposite to itself. -/
@[simp]
theorem opposite_ne (i : Fin 4) : opposite i ≠ i := by
  decide +revert

/-- The opposite of a coordinate can be moved across an equality. -/
theorem opposite_eq_iff {i j : Fin 4} : opposite i = j ↔ i = opposite j := by
  decide +revert

/-- Two coordinates from different opposite pairs, together with their opposites, are all the
coordinates. -/
theorem eq_or_eq_opposite_or {i j : Fin 4} (hij : j ≠ i) (hij' : j ≠ opposite i) (l : Fin 4) :
    l = i ∨ l = opposite i ∨ l = j ∨ l = opposite j := by
  decide +revert

/-- The equation of the threefold node: the product of a coordinate and its opposite does not depend
on the coordinate. -/
theorem coord_mul_coord_opposite (k : Type u) [CommRing k] (i : Fin 4) :
    coord k i * coord k (opposite i) = coord k 2 * coord k 3 := by
  fin_cases i <;> simp [mul_comm (coord k 1), mul_comm (coord k 3)]

/-! ### The map to the chart -/

variable {k : Type u} [CommRing k] {i j : Fin 4}

/-- The functions `s = X₀`, `t = X₀ X₁`, `t' = X₂`, `s' = X₁ X₂` on the chart. -/
private def planeChartCoord (k : Type u) [CommRing k] (i j l : Fin 4) : MvPolynomial (Fin 3) k :=
  if l = i then X 0 else if l = j then X 0 * X 1 else if l = opposite j then X 2 else X 1 * X 2

private theorem planeChartCoord_mul (hij : j ≠ i) (hij' : j ≠ opposite i) :
    planeChartCoord k i j 0 * planeChartCoord k i j 1 =
      planeChartCoord k i j 2 * planeChartCoord k i j 3 := by
  fin_cases i <;> fin_cases j <;> simp at hij hij' <;> simp [planeChartCoord] <;> ring

/-- For coordinates `s = coord k i` and `t = coord k j` from different opposite pairs, the map
`k[x, y, z, w] ⧸ (xy - zw) → k[X₀, X₁, X₂]` with `s ↦ X₀` and `t ↦ X₀ X₁`, and with `t' ↦ X₂` and
`s' ↦ X₁ X₂` for the opposite coordinates. It describes the chart `s ≠ 0` of the blowup of the plane
`V(s, t)` in the threefold node. -/
def planeChartHom (hij : j ≠ i) (hij' : j ≠ opposite i) :
    ThreefoldNodeRing k →ₐ[k] MvPolynomial (Fin 3) k :=
  lift _ _ _ _ (planeChartCoord_mul hij hij')

section planeChartHom

variable (hij : j ≠ i) (hij' : j ≠ opposite i)

private theorem planeChartHom_coord (l : Fin 4) :
    planeChartHom hij hij' (coord k l) = planeChartCoord k i j l := by
  rw [planeChartHom, lift_coord]
  fin_cases l <;> rfl

@[simp]
theorem planeChartHom_coord_left : planeChartHom hij hij' (coord k i) = X 0 := by
  simp [planeChartHom_coord, planeChartCoord]

@[simp]
theorem planeChartHom_coord_right : planeChartHom hij hij' (coord k j) = X 0 * X 1 := by
  simp [planeChartHom_coord, planeChartCoord, hij]

@[simp]
theorem planeChartHom_coord_opposite_left :
    planeChartHom hij hij' (coord k (opposite i)) = X 1 * X 2 := by
  simp [planeChartHom_coord, planeChartCoord, hij.symm, hij'.symm, opposite_eq_iff]

@[simp]
theorem planeChartHom_coord_opposite_right :
    planeChartHom hij hij' (coord k (opposite j)) = X 2 := by
  simp [planeChartHom_coord, planeChartCoord, hij', opposite_eq_iff]

end planeChartHom

/-! ### The chart -/

section Chart

variable (S : Type*) [CommRing S] [Algebra (ThreefoldNodeRing k) S]
  [IsLocalization.Away (coord k i) S]

local notation "P" => Ideal.span {coord k i, coord k j}

/-- The fraction `t/s` in the chart `A[(s, t)/s]`. -/
private def planeRatio : (P).affineBlowup (coord k i) S :=
  ⟨divBy (coord k j) (coord k i),
    Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

private theorem algebraMap_mul_planeRatio :
    algebraMap _ ((P).affineBlowup (coord k i) S) (coord k i) * planeRatio S =
      algebraMap _ _ (coord k j) :=
  Subtype.ext (algebraMap_mul_divBy _ _)

variable [Algebra k S] [IsScalarTower k (ThreefoldNodeRing k) S]

private def ofMvPolynomial : MvPolynomial (Fin 3) k →ₐ[k] (P).affineBlowup (coord k i) S :=
  aeval ![algebraMap _ _ (coord k i), planeRatio S, algebraMap _ _ (coord k (opposite j))]

private theorem ofMvPolynomial_comp_planeChartHom (hij : j ≠ i) (hij' : j ≠ opposite i) :
    (ofMvPolynomial S).comp (planeChartHom hij hij') =
      IsScalarTower.toAlgHom k _ ((P).affineBlowup (coord k i) S) := by
  ext1 l
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rcases eq_or_eq_opposite_or hij hij' l with rfl | rfl | rfl | rfl
  · simp [ofMvPolynomial]
  · -- cancel `s` in `s (t/s) t' = t t' = s s'`
    refine (Ideal.isRegular_algebraMap_affineBlowup (a := coord k i)).left ?_
    simp only [planeChartHom_coord_opposite_left, map_mul, ofMvPolynomial, aeval_X, Matrix.cons_val]
    rw [← mul_assoc, algebraMap_mul_planeRatio, ← map_mul, ← map_mul, coord_mul_coord_opposite,
      coord_mul_coord_opposite]
  · simp [ofMvPolynomial, algebraMap_mul_planeRatio]
  · simp [ofMvPolynomial]

private theorem map_span_le (hij : j ≠ i) (hij' : j ≠ opposite i) :
    (P).map (planeChartHom hij hij').toRingHom ≤
      Ideal.span {(planeChartHom hij hij').toRingHom (coord k i)} := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, rfl | rfl, rfl⟩
  · exact Ideal.subset_span rfl
  · exact Ideal.mem_span_singleton'.mpr ⟨X 1, by simp [mul_comm]⟩

/-- **The charts of the blowup of the threefold node along a plane are affine spaces.** Let
`A = k[x, y, z, w] ⧸ (xy - zw)` and let `s = coord k i` and `t = coord k j` be coordinates from
different opposite pairs. The affine blowup algebra `A[(s, t)/s]` is the polynomial ring
`k[X₀, X₁, X₂]`, with `X₀ = s`, `X₁ = t/s` and `X₂ = t'` the coordinate opposite to `t`. -/
def affineBlowupEquivMvPolynomial (hij : j ≠ i) (hij' : j ≠ opposite i) :
    (P).affineBlowup (coord k i) S ≃ₐ[k] MvPolynomial (Fin 3) k :=
  letI := (planeChartHom (k := k) hij hij').toAlgebra
  haveI : IsScalarTower k (ThreefoldNodeRing k) (MvPolynomial (Fin 3) k) :=
    .of_algebraMap_eq' (planeChartHom hij hij').comp_algebraMap.symm
  haveI hreg : IsLeftRegular
      (algebraMap (ThreefoldNodeRing k) (MvPolynomial (Fin 3) k) (coord k i)) := by
    simp [RingHom.algebraMap_toAlgebra]
  let F := Ideal.affineBlowupLift (B := MvPolynomial (Fin 3) k) P (coord k i) S
    (map_span_le hij hij') hreg
  have hF (r) : F (algebraMap _ _ r) = planeChartHom hij hij' r := F.commutes r
  .ofAlgHom (F.restrictScalars k) (ofMvPolynomial S) (by
    ext1 l
    simp only [AlgHom.comp_apply, ofMvPolynomial, aeval_X, AlgHom.id_apply,
      AlgHom.restrictScalars_apply]
    fin_cases l
    · simp [hF]
    · apply hreg
      refine (Ideal.algebraMap_mul_algHom_divBy F
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).trans ?_
      simp [RingHom.algebraMap_toAlgebra]
    · simp [hF]) (by
    let G : MvPolynomial (Fin 3) k →ₐ[ThreefoldNodeRing k] (P).affineBlowup (coord k i) S :=
      { toRingHom := (ofMvPolynomial S).toRingHom
        commutes' := DFunLike.congr_fun (ofMvPolynomial_comp_planeChartHom S hij hij') }
    have hG : G.comp F = .id _ _ := Ideal.affineBlowup_algHom_ext
      Ideal.isRegular_algebraMap_affineBlowup.left
    exact AlgHom.ext fun x ↦ show G (F x) = x from DFunLike.congr_fun hG x)

section affineBlowupEquivMvPolynomial

variable (hij : j ≠ i) (hij' : j ≠ opposite i)

/-- On functions of the threefold node, the chart isomorphism is `planeChartHom`. -/
@[simp]
theorem affineBlowupEquivMvPolynomial_algebraMap (r : ThreefoldNodeRing k) :
    affineBlowupEquivMvPolynomial S hij hij'
      (algebraMap _ ((P).affineBlowup (coord k i) S) r) = planeChartHom hij hij' r := by
  rw [← AlgEquiv.eq_symm_apply]
  exact (DFunLike.congr_fun (ofMvPolynomial_comp_planeChartHom S hij hij') r).symm

/-- The variable `X₀` of the chart is the coordinate `s`. -/
@[simp]
theorem affineBlowupEquivMvPolynomial_symm_X_zero :
    (affineBlowupEquivMvPolynomial S hij hij').symm (X 0 : MvPolynomial (Fin 3) k) =
      algebraMap _ _ (coord k i) := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- The variable `X₁` of the chart is the fraction `t/s`. -/
@[simp]
theorem coe_affineBlowupEquivMvPolynomial_symm_X_one :
    ((affineBlowupEquivMvPolynomial S hij hij').symm (X 1 : MvPolynomial (Fin 3) k) : S) =
      divBy (coord k j) (coord k i) :=
  congrArg Subtype.val (show ofMvPolynomial S (X 1) = planeRatio S by simp [ofMvPolynomial])

/-- The variable `X₂` of the chart is the coordinate opposite to `t`. -/
@[simp]
theorem affineBlowupEquivMvPolynomial_symm_X_two :
    (affineBlowupEquivMvPolynomial S hij hij').symm (X 2 : MvPolynomial (Fin 3) k) =
      algebraMap _ _ (coord k (opposite j)) := by
  rw [AlgEquiv.symm_apply_eq]
  simp

end affineBlowupEquivMvPolynomial

end Chart

end TauCeti.ThreefoldNodeRing
