/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.HomogenizeEquiv
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Homogeneous first jets and affine first jets

For a family of points `Q : ι → τ → R` in homogeneous coordinates, the homogeneous first-jet map
`TauCeti.homogeneousJetMap Q d` sends a form `F` of degree `d` to the family of its homogeneous
partial derivatives `∂ᵥ F (Q i)`; its kernel is the space of forms all of whose partial derivatives
vanish at every point. When `d` is a unit, Euler's identity `d F = ∑ᵥ Xᵥ ∂ᵥ F` shows that such a
form also vanishes at the points, so the kernel consists of the forms singular at every point, and
the rank of the range is the number of conditions the double points impose on forms of degree `d`.
Without this hypothesis the two notions differ: in characteristic `2` the form `X₀ ^ 2` has all
partial derivatives zero but does not vanish at `[1 : 0]`.

On the affine chart `X₀ ≠ 0` of the variables `Option σ` (the homogenizing variable `X₀` is
`none`), this is the affine first-jet map `TauCeti.firstJetMap` in disguise. Homogenization
`MvPolynomial.homogenizeEquiv` identifies the polynomials of total degree at most `d` with the forms
of degree `d`, and at the point `(1, x)` Euler's identity gives

  `∂₀ F (1, x) = d f(x) - ∑ⱼ xⱼ ∂ⱼ f(x)`, `∂ⱼ F (1, x) = ∂ⱼ f(x)`

for `F` the homogenization of `f`. Thus at each point the homogeneous partials are obtained from the
value and the affine partials by the linear map `TauCeti.eulerJetMap`, whose block matrix has first
row `(d, -x₁, …, -xᵣ)` and remaining rows `(0, I)`. When `d` is a unit, for instance over a field
of characteristic zero with `d ≥ 1`, this map is invertible (`TauCeti.eulerJetEquiv`), so the
homogeneous and affine first-jet maps have the same rank, the same kernel up to homogenization, and
are surjective, or injective, together. Rescaling a point by a unit `c` rescales its rows by
`c ^ (d - 1)`, so over a field homogeneous points off the hyperplane `X₀ = 0` impose as many
conditions on forms of degree `d` as the first-jet matrix of their affine coordinates has rank.

The hypothesis on `d` cannot be dropped: in degree `0` all homogeneous partials of a constant
vanish (`TauCeti.homogeneousJetMap_zero_right`), while its affine value does not.

## Main definitions

* `TauCeti.homogeneousJetMap Q d`: the homogeneous partial derivatives at the points `Q i` of the
  forms of degree `d`.
* `TauCeti.eulerJetMap P d`: the transformation from values and affine partial derivatives at the
  points `P i` to homogeneous partial derivatives at the points `(1, P i)`.
* `TauCeti.eulerJetEquiv P d hd`: the Euler transformation as a linear equivalence, when `d` is a
  unit.

## Main results

* `TauCeti.homogeneousJetMap_homogenizeEquiv`: the homogeneous first jets of a homogenization are
  the Euler transformation of the affine first jets.
* `TauCeti.ker_homogeneousJetMap_chart`, `TauCeti.homogeneousJetMap_chart_injective_iff`,
  `TauCeti.homogeneousJetMap_chart_surjective_iff`,
  `TauCeti.finrank_range_homogeneousJetMap_chart`: when `d` is a unit, the homogeneous first-jet
  map at the points `(1, P i)` has the kernel, injectivity, surjectivity and rank of the affine
  first-jet map at the points `P i`; it is surjective iff `P` is well poised in degree `d`.
* `TauCeti.homogeneousJetMap_smul_apply`, `TauCeti.ker_homogeneousJetMap_smul`,
  `TauCeti.finrank_range_homogeneousJetMap_smul`: rescaling the points by units does not change
  the kernel or the rank.
* `TauCeti.finrank_range_homogeneousJetMap_eq_rank_firstJetMatrix`: over a field in which `d` is
  nonzero, homogeneous points off `X₀ = 0` impose as many conditions on forms of degree `d` as the
  first-jet matrix of their affine coordinates has rank.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), 1229–1251, Proposition 2.1.
* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), no. 2, 487–497, §3.
-/

public section

namespace TauCeti

open MvPolynomial

variable {ι κ τ σ R : Type*}

section CommSemiring

variable [CommSemiring R] (Q : ι → τ → R) (d : ℕ)

/-- The homogeneous first-jet map of the points `Q i` in degree `d`: a homogeneous polynomial `F`
of degree `d` is sent to the family whose `(i, v)` entry is the partial derivative `∂ᵥ F (Q i)`.
Its kernel consists of the forms all of whose partial derivatives vanish at every point `Q i`;
when `d` is a unit these are the forms singular at every point `Q i`. It is
`MvPolynomial.ordinaryJetAeval` with first derivatives in every variable, restricted to the forms
of degree `d` and curried in the row index. -/
noncomputable def homogeneousJetMap : homogeneousSubmodule τ R d →ₗ[R] ι → τ → R :=
  (LinearEquiv.curry R R ι τ).toLinearMap ∘ₗ ordinaryJetAeval (fun z ↦ Q z.1) Prod.snd 1 ∘ₗ
    (homogeneousSubmodule τ R d).subtype

@[simp]
theorem homogeneousJetMap_apply (F : homogeneousSubmodule τ R d) (i : ι) (v : τ) :
    homogeneousJetMap Q d F i v = eval (Q i) (pderiv v (F : MvPolynomial τ R)) := by
  simp [homogeneousJetMap]

/-- A form lies in the kernel of the homogeneous first-jet map iff all of its partial derivatives
vanish at every point. -/
theorem mem_ker_homogeneousJetMap_iff (F : homogeneousSubmodule τ R d) :
    F ∈ LinearMap.ker (homogeneousJetMap Q d) ↔
      ∀ i v, eval (Q i) (pderiv v (F : MvPolynomial τ R)) = 0 := by
  simp [funext_iff]

/-- Reindexing the points reindexes the homogeneous first jets. -/
theorem homogeneousJetMap_comp (e : κ → ι) :
    homogeneousJetMap (Q ∘ e) d = LinearMap.funLeft R (τ → R) e ∘ₗ homogeneousJetMap Q d := by
  ext F k v
  simp

/-- In degree `0` every form is constant, so all of its partial derivatives vanish. -/
@[simp]
theorem homogeneousJetMap_zero_right : homogeneousJetMap Q 0 = 0 := by
  ext F i v
  have hF : (F : MvPolynomial τ R).IsHomogeneous 0 := F.property
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hF
  obtain ⟨c, hc⟩ : ∃ c, (F : MvPolynomial τ R) = C c := ⟨_, hF⟩
  simp [hc]

/-- Rescaling the point `Q i` by `c i` rescales its homogeneous first jets by `c i ^ (d - 1)`,
the partial derivatives of a form of degree `d` being forms of degree `d - 1`. -/
theorem homogeneousJetMap_smul_apply (c : ι → R) (F : homogeneousSubmodule τ R d) (i : ι)
    (v : τ) :
    homogeneousJetMap (fun i ↦ c i • Q i) d F i v =
      c i ^ (d - 1) * homogeneousJetMap Q d F i v := by
  rw [homogeneousJetMap_apply, homogeneousJetMap_apply]
  exact (IsHomogeneous.pderiv F.property).eval_smul _ _

variable {Q d}

/-- Rescaling the points by units does not change the forms all of whose partial derivatives
vanish at every point. -/
theorem ker_homogeneousJetMap_smul {c : ι → R} (hc : ∀ i, IsUnit (c i)) :
    LinearMap.ker (homogeneousJetMap (fun i ↦ c i • Q i) d) =
      LinearMap.ker (homogeneousJetMap Q d) := by
  ext F
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, homogeneousJetMap_smul_apply,
    ((hc _).pow _).mul_right_eq_zero]

end CommSemiring

section CommRing

variable [CommRing R]

/-- Rescaling the points by units does not change the rank of the homogeneous first-jet map. -/
theorem finrank_range_homogeneousJetMap_smul {Q : ι → τ → R} {d : ℕ} {c : ι → R}
    (hc : ∀ i, IsUnit (c i)) :
    Module.finrank R (LinearMap.range (homogeneousJetMap (fun i ↦ c i • Q i) d)) =
      Module.finrank R (LinearMap.range (homogeneousJetMap Q d)) := by
  -- Multiplying the rows of the point `Q i` by the unit `c i ^ (d - 1)` is a linear equivalence.
  let e : (ι → τ → R) ≃ₗ[R] ι → τ → R :=
    LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfUnit ((hc i).unit ^ (d - 1))
  have h : homogeneousJetMap (fun i ↦ c i • Q i) d = e.toLinearMap ∘ₗ homogeneousJetMap Q d := by
    ext F i v
    simp [e, LinearEquiv.smulOfUnit, homogeneousJetMap_smul_apply, Units.smul_def,
      -homogeneousJetMap_apply]
  rw [h, LinearMap.range_comp, e.finrank_map_eq]

section Fintype

variable [Fintype σ] (P : ι → σ → R) (d : ℕ)

/-- The Euler transformation at the points `P i` in degree `d`. It sends a family of values
`w i none` and affine partial derivatives `w i (some j)` at the points `P i` to the family of
homogeneous partial derivatives at the points `(1, P i)` that they determine for forms of degree
`d`: the `(i, none)` entry is `d * w i none - ∑ⱼ P i j * w i (some j)` and the `(i, some j)` entry
is `w i (some j)`. See `TauCeti.homogeneousJetMap_homogenizeEquiv`. -/
noncomputable def eulerJetMap : (ι → Option σ → R) →ₗ[R] ι → Option σ → R where
  toFun w i := Option.elim' (d * w i none - ∑ j, P i j * w i (some j)) fun j ↦ w i (some j)
  map_add' w w' := by
    funext i z
    cases z
    · simp [Finset.sum_add_distrib, mul_add]
      ring
    · simp
  map_smul' c w := by
    funext i z
    cases z
    · simp [Finset.mul_sum, mul_sub, mul_left_comm]
    · simp

@[simp]
theorem eulerJetMap_apply_none (w : ι → Option σ → R) (i : ι) :
    eulerJetMap P d w i none = d * w i none - ∑ j, P i j * w i (some j) :=
  (rfl)

@[simp]
theorem eulerJetMap_apply_some (w : ι → Option σ → R) (i : ι) (j : σ) :
    eulerJetMap P d w i (some j) = w i (some j) :=
  (rfl)

/-- The Euler transformation as a linear equivalence when `d` is a unit: the inverse recovers the
value as `d⁻¹ (w i none + ∑ⱼ P i j * w i (some j))`. -/
noncomputable def eulerJetEquiv (hd : IsUnit (d : R)) :
    (ι → Option σ → R) ≃ₗ[R] ι → Option σ → R where
  __ := eulerJetMap P d
  invFun w i :=
    Option.elim' (hd.unit⁻¹ * (w i none + ∑ j, P i j * w i (some j))) fun j ↦ w i (some j)
  left_inv w := by
    funext i z
    cases z
    · simp [← mul_assoc, hd.val_inv_mul]
    · rfl
  right_inv w := by
    funext i z
    cases z
    · simp [← mul_assoc, hd.mul_val_inv]
    · rfl

@[simp]
theorem coe_eulerJetEquiv (hd : IsUnit (d : R)) : ⇑(eulerJetEquiv P d hd) = eulerJetMap P d :=
  (rfl)

@[simp]
theorem eulerJetEquiv_symm_apply_none (hd : IsUnit (d : R)) (w : ι → Option σ → R) (i : ι) :
    (eulerJetEquiv P d hd).symm w i none = hd.unit⁻¹ * (w i none + ∑ j, P i j * w i (some j)) :=
  (rfl)

@[simp]
theorem eulerJetEquiv_symm_apply_some (hd : IsUnit (d : R)) (w : ι → Option σ → R) (i : ι)
    (j : σ) : (eulerJetEquiv P d hd).symm w i (some j) = w i (some j) :=
  (rfl)

@[simp]
theorem eulerJetEquiv_toLinearMap (hd : IsUnit (d : R)) :
    (eulerJetEquiv P d hd).toLinearMap = eulerJetMap P d :=
  (rfl)

/-- The homogeneous first jets of the homogenization of `f` at the points `(1, P i)` of the affine
chart are the Euler transformation of the affine first jets of `f` at the points `P i`. -/
theorem homogeneousJetMap_homogenizeEquiv (f : restrictTotalDegree σ R d) :
    homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d (homogenizeEquiv σ R d f) =
      eulerJetMap P d (firstJetMap P d f) := by
  funext i z
  cases z <;> simp

variable {P d}

/-- When `d` is a unit, the homogeneous first-jet map at the points `(1, P i)` is the affine
first-jet map at the points `P i`, up to homogenization and the Euler transformation. -/
theorem homogeneousJetMap_chart_eq (hd : IsUnit (d : R)) :
    homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d =
      (eulerJetEquiv P d hd).toLinearMap ∘ₗ firstJetMap P d ∘ₗ
        (homogenizeEquiv σ R d).symm.toLinearMap := by
  ext F : 1
  obtain ⟨f, rfl⟩ := (homogenizeEquiv σ R d).surjective F
  simp [homogeneousJetMap_homogenizeEquiv, -homogeneousJetMap_apply]

end Fintype

variable [Finite σ] {P : ι → σ → R} {d : ℕ}

/-- When `d` is a unit, the forms singular at the points `(1, P i)` are the homogenizations of the
polynomials of total degree at most `d` whose values and first partial derivatives vanish at the
points `P i`. -/
theorem ker_homogeneousJetMap_chart (hd : IsUnit (d : R)) :
    LinearMap.ker (homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d) =
      (LinearMap.ker (firstJetMap P d)).map (homogenizeEquiv σ R d).toLinearMap := by
  -- The statement does not mention the Euler transformation, which needs `Fintype σ`.
  have := Fintype.ofFinite σ
  rw [homogeneousJetMap_chart_eq hd, LinearEquiv.ker_comp, LinearMap.ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

/-- When `d` is a unit, the homogeneous first-jet map at the points `(1, P i)` is injective iff
the affine first-jet map at the points `P i` is. -/
theorem homogeneousJetMap_chart_injective_iff (hd : IsUnit (d : R)) :
    Function.Injective (homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d) ↔
      Function.Injective (firstJetMap P d) := by
  have := Fintype.ofFinite σ
  rw [homogeneousJetMap_chart_eq hd]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_injective,
    EquivLike.injective_comp]

/-- When `d` is a unit, the homogeneous first-jet map at the points `(1, P i)` is surjective iff
the points `P i` are well poised in degree `d`. -/
theorem homogeneousJetMap_chart_surjective_iff (hd : IsUnit (d : R)) :
    Function.Surjective (homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d) ↔
      WellPoised P d := by
  have := Fintype.ofFinite σ
  rw [homogeneousJetMap_chart_eq hd, wellPoised_iff]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_surjective,
    EquivLike.surjective_comp]

/-- When `d` is a unit, the double points at `(1, P i)` impose on forms of degree `d` as many
conditions as the first-jet matrix of the points `P i` has rank. -/
theorem finrank_range_homogeneousJetMap_chart [Finite ι] (hd : IsUnit (d : R)) :
    Module.finrank R (LinearMap.range (homogeneousJetMap (fun i ↦ Option.elim' 1 (P i)) d)) =
      (firstJetMatrix P d).rank := by
  have := Fintype.ofFinite σ
  rw [rank_firstJetMatrix_eq_finrank_range, homogeneousJetMap_chart_eq hd, LinearMap.range_comp,
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]

end CommRing

section Field

variable {k : Type*} [Field k] [Finite σ] [Finite ι]

/-- Over a field in which `d` is nonzero, homogeneous points `Q i` off the hyperplane `X₀ = 0`
impose on forms of degree `d` as many conditions as the first-jet matrix of their affine
coordinates `Q i (some j) / Q i none` has rank. -/
theorem finrank_range_homogeneousJetMap_eq_rank_firstJetMatrix {Q : ι → Option σ → k} {d : ℕ}
    (hQ : ∀ i, Q i none ≠ 0) (hd : (d : k) ≠ 0) :
    Module.finrank k (LinearMap.range (homogeneousJetMap Q d)) =
      (firstJetMatrix (fun i j ↦ Q i (some j) / Q i none) d).rank := by
  have h : (fun i ↦ (Q i none)⁻¹ • Q i) = fun i ↦ Option.elim' 1 fun j ↦ Q i (some j) / Q i none :=
    by
      funext i z
      cases z <;> simp [hQ i, div_eq_inv_mul]
  rw [← finrank_range_homogeneousJetMap_smul (Q := Q) (d := d) fun i ↦ (inv_ne_zero (hQ i)).isUnit,
    h, finrank_range_homogeneousJetMap_chart hd.isUnit]

end Field

end TauCeti
