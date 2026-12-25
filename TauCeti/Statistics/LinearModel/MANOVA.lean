/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Statistics.LinearModel.WilksLambda
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Multivariate one-way analysis of variance: the sum-of-squares-and-products decomposition

In a multivariate one-way layout, a map `g : ι → G` assigns a group to each observation of a finite
type `ι` (empty groups are allowed), and `Y : ι → EuclideanSpace ℝ (Fin p)` records `p` real
responses per observation. Letting `Ybarⱼ` be the mean of the rows in group `j` (`groupMeanVec`) and
`Ybar` be the grand mean (`finiteMean`), the total scatter matrix
`∑ᵣ (Yᵣ - Ybar)(Yᵣ - Ybar)ᵀ` splits into the within-groups matrix
`withinSSCP g Y = ∑ᵣ (Yᵣ - Ybar_{g r})(Yᵣ - Ybar_{g r})ᵀ` and the
between-groups matrix `betweenSSCP g Y = ∑ᵣ (Ybar_{g r} - Ybar)(Ybar_{g r} - Ybar)ᵀ`.

Geometrically, the group space `groupSpace g` is the span of the group indicator vectors in
`EuclideanSpace ℝ ι`, and `constantSpace ι` is the line of constant vectors. The constant vectors
lie inside `groupSpace g`, the orthogonal projection onto `groupSpace g` replaces each coordinate
by its group mean, and the orthogonal projection onto `constantSpace ι` replaces each coordinate by
the grand mean. Consequently, `withinSSCP g Y` is the matrix of projected columns onto
`(groupSpace g)ᗮ`, `betweenSSCP g Y` is the matrix of projected columns onto
`groupSpace g ⊓ (constantSpace ι)ᗮ`, and their sum is the total scatter matrix.

## Main definitions

* `TauCeti.groupSpace`: the span of the indicator vectors of the groups `{r | g r = j}`.
* `TauCeti.constantSpace`: the line spanned by the all-ones vector in `EuclideanSpace ℝ ι`.
* `TauCeti.groupMeanVec`: the mean of the observation vectors in group `j`.
* `TauCeti.withinSSCP`: the within-groups sum-of-squares-and-products matrix.
* `TauCeti.betweenSSCP`: the between-groups sum-of-squares-and-products matrix.

## Main statements

* `TauCeti.constantSpace_le_groupSpace`, `TauCeti.constantSpace_le_groupSpace_of_finite_range`:
  the constant space is contained in the group space whenever `g` takes finitely many values (in
  particular on every finite observation type).
* `TauCeti.starProjection_groupSpace`: orthogonal projection onto the group space averages each
  coordinate over its group.
* `TauCeti.starProjection_constantSpace`: orthogonal projection onto the constant space replaces
  every coordinate by the grand mean.
* `TauCeti.finrank_groupSpace`, `TauCeti.finrank_constantSpace`,
  `TauCeti.finrank_groupSpace_inf_orthogonal_constantSpace`: the dimensions of the one-way
  subspaces (`k`, `1`, and `k - 1`, where `k` is the number of nonempty groups).
* `TauCeti.withinSSCP_betweenSSCP_eq`: the multivariate one-way decomposition identifying
  `withinSSCP g Y` with `(groupSpace g)ᗮ.projectedSSCP Y`, `betweenSSCP g Y` with
  `(groupSpace g ⊓ (constantSpace ι)ᗮ).projectedSSCP Y`, and their sum with the total scatter
  matrix `wishartGram fun r ↦ Y r - finiteMean ℝ Y`.
* `TauCeti.withinSSCP_eq_zero_of_injective`: with at most one observation per group, the
  within-groups matrix vanishes.
* `TauCeti.betweenSSCP_eq_zero_of_forall_eq`, `TauCeti.betweenSSCP_eq_zero_of_subsingleton`: with
  at most one nonempty group, the between-groups matrix vanishes.

## References

* J. I. Marden, *Multivariate Statistics: Old School*, 2015,
  http://istics.net/pdfs/multivariate.pdf: Section 7.2.5 ((7.47)–(7.50) and Exercise 7.6.6).
-/

public section

noncomputable section

open Submodule TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace TauCeti

/-! ### One-way subspaces and definitions -/

section Definitions

variable {p : ℕ} {ι G : Type*} [DecidableEq G]

/-- The group space of a one-way layout `g`: the span of the indicator vectors of the groups
`{r | g r = j}`. -/
def groupSpace (g : ι → G) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ (Set.range fun j : G ↦ WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0)

/-- The line of constant vectors in the observation space. -/
def constantSpace (ι : Type*) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  ℝ ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ))

/-- The indicator vector of group `j` lies in `groupSpace g`. -/
private theorem indicator_mem_groupSpace (g : ι → G) (j : G) :
    (WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0 : EuclideanSpace ℝ ι) ∈
      groupSpace g :=
  Submodule.subset_span ⟨j, rfl⟩

/-- The constant space has dimension `1` when the observation type is nonempty. -/
theorem finrank_constantSpace [Nonempty ι] :
    Module.finrank ℝ (constantSpace ι) = 1 := by
  obtain ⟨r₀⟩ := ‹Nonempty ι›
  have hne : (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ) : EuclideanSpace ℝ ι) ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v r₀) h0
    simp at this
  exact finrank_span_singleton hne

/-- The constant space is contained in the group space whenever `g` takes finitely many values. -/
theorem constantSpace_le_groupSpace_of_finite_range (g : ι → G) (hg : (Set.range g).Finite) :
    constantSpace ι ≤ groupSpace g := by
  rw [constantSpace, Submodule.span_singleton_le_iff_mem]
  have hone : (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ) : EuclideanSpace ℝ ι) =
      ∑ j ∈ hg.toFinset, WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0 := by
    ext r
    simp [Finset.sum_ite_eq]
  rw [hone]
  exact Submodule.sum_mem _ fun j _ ↦ indicator_mem_groupSpace g j

/-- The constant space is contained in the group space of every layout `g` on a finite
observation type. -/
theorem constantSpace_le_groupSpace [Finite ι] (g : ι → G) :
    constantSpace ι ≤ groupSpace g :=
  constantSpace_le_groupSpace_of_finite_range g (Set.finite_range g)

variable [Fintype ι]

/-- The mean of the observations in group `j`. For an empty group this is `0`. -/
def groupMeanVec (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) (j : G) :
    EuclideanSpace ℝ (Fin p) :=
  finiteMean ℝ fun r : {r // g r = j} ↦ Y r

/-- The within-groups sum-of-squares-and-products matrix
`∑ᵣ (Yᵣ - Ybar_{g r})(Yᵣ - Ybar_{g r})ᵀ`. -/
def withinSSCP (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  wishartGram fun r ↦ Y r - groupMeanVec g Y (g r)

/-- The between-groups sum-of-squares-and-products matrix
`∑ᵣ (Ybar_{g r} - Ybar)(Ybar_{g r} - Ybar)ᵀ`, where `Ybar` is the grand mean. -/
def betweenSSCP (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  wishartGram fun r ↦ groupMeanVec g Y (g r) - finiteMean ℝ Y

end Definitions

/-! ### Subspace containment, projections, and dimensions -/

section Projections

variable {ι G : Type*} [Fintype ι] [DecidableEq G]

/-- The vector of group means of `y` lies in `groupSpace g`. -/
private theorem groupMean_vec_mem_groupSpace (g : ι → G) (y : EuclideanSpace ℝ ι) :
    (WithLp.toLp 2 fun r ↦ finiteMean ℝ fun s : {s // g s = g r} ↦ y s :
      EuclideanSpace ℝ ι) ∈ groupSpace g := by
  have hsum : (WithLp.toLp 2 fun r ↦ finiteMean ℝ fun s : {s // g s = g r} ↦ y s :
        EuclideanSpace ℝ ι) =
      ∑ j ∈ Finset.univ.image g,
        (finiteMean ℝ fun s : {s // g s = j} ↦ y s) •
          WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0 := by
    ext r
    simp [Finset.sum_ite_eq]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (indicator_mem_groupSpace g j)

/-- Subtracting the group means of `y` leaves a vector orthogonal to `groupSpace g`. -/
private theorem sub_groupMean_mem_orthogonal_groupSpace (g : ι → G) (y : EuclideanSpace ℝ ι) :
    y - WithLp.toLp 2 (fun r ↦ finiteMean ℝ fun s : {s // g s = g r} ↦ y s) ∈
      (groupSpace g)ᗮ := by
  rw [groupSpace, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
    rw [inner_add_left, hx, hy, add_zero]) (fun a _ _ hx ↦ by
    rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨j, rfl⟩
  have hinner : ⟪(WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0 : EuclideanSpace ℝ ι),
      y - WithLp.toLp 2 (fun r ↦ finiteMean ℝ fun s : {s // g s = g r} ↦ y s)⟫ =
      ∑ r : {r // g r = j},
        (y r - finiteMean ℝ fun s : {s // g s = j} ↦ y s) := by
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    rw [Finset.sum_subtype (Finset.univ.filter fun r ↦ g r = j) (p := fun r ↦ g r = j)
      (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
    have hmean : finiteMean ℝ (fun s : {s // g s = g r} ↦ y s) =
        finiteMean ℝ (fun s : {s // g s = j} ↦ y s) :=
      congrArg (fun k ↦ finiteMean ℝ fun s : {s // g s = k} ↦ y s) hr
    rw [hmean]
  rw [hinner]
  exact sum_sub_finiteMean (R := ℝ) fun s : {s // g s = j} ↦ y s

/-- Orthogonal projection onto `groupSpace g` replaces each coordinate by the mean of `y` over its
group. -/
theorem starProjection_groupSpace (g : ι → G) (y : EuclideanSpace ℝ ι) :
    (groupSpace g).starProjection y =
      WithLp.toLp 2 fun r ↦ finiteMean ℝ fun s : {s // g s = g r} ↦ y s :=
  Submodule.eq_starProjection_of_mem_orthogonal
    (groupMean_vec_mem_groupSpace g y)
    (sub_groupMean_mem_orthogonal_groupSpace g y)

/-- Orthogonal projection onto `constantSpace ι` replaces every coordinate by the finite mean. -/
theorem starProjection_constantSpace (y : EuclideanSpace ℝ ι) :
    (constantSpace ι).starProjection y = WithLp.toLp 2 fun _ ↦ finiteMean ℝ y.ofLp := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [constantSpace, Submodule.mem_span_singleton]
    refine ⟨finiteMean ℝ y.ofLp, ?_⟩
    ext r
    simp
  · rw [constantSpace, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [PiLp.inner_apply]
    simpa [RCLike.inner_apply] using sum_sub_finiteMean (R := ℝ) y.ofLp

/-- For nested subspaces `U ≤ V` in a finite Euclidean space, projection onto `V ⊓ Uᗮ` is the
difference `P_V - P_U`. -/
private theorem starProjection_inf_orthogonal_of_le {U V : Submodule ℝ (EuclideanSpace ℝ ι)}
    (h : U ≤ V) (y : EuclideanSpace ℝ ι) :
    (V ⊓ Uᗮ).starProjection y = V.starProjection y - U.starProjection y := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine Submodule.mem_inf.mpr
      ⟨V.sub_mem (V.starProjection_apply_mem y) (h (U.starProjection_apply_mem y)), ?_⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hV : ⟪u, y - V.starProjection y⟫ = 0 := V.sub_starProjection_mem_orthogonal y u (h hu)
    have hU : ⟪u, y - U.starProjection y⟫ = 0 := U.sub_starProjection_mem_orthogonal y u hu
    have hsplit : V.starProjection y - U.starProjection y =
        (y - U.starProjection y) - (y - V.starProjection y) := by abel
    rw [hsplit, inner_sub_right, hU, hV, sub_zero]
  · rw [Submodule.mem_orthogonal]
    intro w ⟨hwV, hwU⟩
    have hsplit : y - (V.starProjection y - U.starProjection y) =
        (y - V.starProjection y) + U.starProjection y := by abel
    rw [hsplit, inner_add_right, V.sub_starProjection_mem_orthogonal y w hwV,
      inner_eq_zero_symm.mp (hwU _ (U.starProjection_apply_mem y)), add_zero]

/-- Orthogonal projection onto `groupSpace g ⊓ (constantSpace ι)ᗮ` sends each coordinate to its
group mean minus the grand mean. -/
theorem starProjection_groupSpace_inf_orthogonal_constantSpace (g : ι → G)
    (y : EuclideanSpace ℝ ι) :
    (groupSpace g ⊓ (constantSpace ι)ᗮ).starProjection y =
      WithLp.toLp 2 fun r ↦
        (finiteMean ℝ fun s : {s // g s = g r} ↦ y s) - finiteMean ℝ y.ofLp := by
  rw [starProjection_inf_orthogonal_of_le (constantSpace_le_groupSpace g) y,
    starProjection_groupSpace, starProjection_constantSpace]
  ext r
  simp

/-- The dimension of `groupSpace g` is the number of nonempty groups. -/
theorem finrank_groupSpace (g : ι → G) :
    Module.finrank ℝ (groupSpace g) = (Finset.univ.image g).card := by
  let v : (Finset.univ.image g) → EuclideanSpace ℝ ι :=
    fun j ↦ WithLp.toLp 2 fun r ↦ if g r = j.val then (1 : ℝ) else 0
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp j.property
    have h0 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x r) hc
    have heval : (∑ k : Finset.univ.image g, c k • v k) r = c j := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp [v, hr]
      · intro k _ hkj
        have hne : g r ≠ k.val := by
          rw [hr]
          exact fun h ↦ hkj (Subtype.ext h.symm)
        simp [v, hne]
      · simp
    exact heval.symm.trans (h0.trans rfl)
  have hv_span : Submodule.span ℝ (Set.range v) = groupSpace g := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact indicator_mem_groupSpace g j.val
    · rintro _ ⟨j, rfl⟩
      dsimp only
      by_cases hj : j ∈ Finset.univ.image g
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · have hzero : (WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0 :
            EuclideanSpace ℝ ι) = 0 := by
          ext r
          have hne : g r ≠ j := fun h ↦ hj (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩)
          simp [hne]
        rw [hzero]
        exact Submodule.zero_mem _
  rw [← hv_span, finrank_span_eq_card hv_li, Fintype.card_coe]

/-- The dimension of `groupSpace g ⊓ (constantSpace ι)ᗮ` is one less than the number of nonempty
groups (and `0` when `ι` is empty). -/
theorem finrank_groupSpace_inf_orthogonal_constantSpace (g : ι → G) :
    Module.finrank ℝ (groupSpace g ⊓ (constantSpace ι)ᗮ : Submodule ℝ (EuclideanSpace ℝ ι)) =
      (Finset.univ.image g).card - 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Module.finrank_zero_of_subsingleton]
  · have hsup : constantSpace ι ⊔ (groupSpace g ⊓ (constantSpace ι)ᗮ) = groupSpace g := by
      rw [inf_comm]
      exact sup_orthogonal_inf_of_hasOrthogonalProjection (constantSpace_le_groupSpace g)
    have hinf : constantSpace ι ⊓ (groupSpace g ⊓ (constantSpace ι)ᗮ) = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxC, _, hxO⟩
      exact (Submodule.eq_bot_iff _).mp (Submodule.inf_orthogonal_eq_bot (constantSpace ι))
        x ⟨hxC, hxO⟩
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (constantSpace ι) (groupSpace g ⊓ (constantSpace ι)ᗮ)
    rw [hsup, hinf, finrank_bot, add_zero, finrank_constantSpace, finrank_groupSpace] at hdim
    omega

end Projections

/-! ### The one-way SSCP decomposition -/

section Decomposition

variable {p : ℕ} {ι G : Type*} [Fintype ι] [DecidableEq G]

/-- The `k`-th coordinate of the finite mean of a family of vectors is the finite mean of its
`k`-th coordinates. -/
private theorem finiteMean_apply {κ : Type*} [Fintype κ]
    (Z : κ → EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    finiteMean ℝ Z k = finiteMean ℝ fun s ↦ Z s k := by
  simp [finiteMean_eq_inv_smul_sum]

/-- The `k`-th coordinate of `groupMeanVec g Y j` is the mean of the `k`-th coordinates of `Y`
over group `j`. -/
theorem groupMeanVec_apply (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) (j : G) (k : Fin p) :
    groupMeanVec g Y j k = finiteMean ℝ fun s : {s // g s = j} ↦ Y s k :=
  finiteMean_apply _ k

/-- The within-groups matrix is the projected SSCP matrix onto `(groupSpace g)ᗮ`. -/
theorem withinSSCP_eq_projectedSSCP (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    withinSSCP g Y = (groupSpace g)ᗮ.projectedSSCP Y := by
  refine Subtype.ext ?_
  rw [withinSSCP, coe_wishartGram_eq_gram, coe_projectedSSCP]
  congr 1
  ext k r
  rw [Submodule.starProjection_orthogonal_val, PiLp.sub_apply, starProjection_groupSpace]
  simp [groupMeanVec_apply]

/-- The between-groups matrix is the projected SSCP matrix onto
`groupSpace g ⊓ (constantSpace ι)ᗮ`. -/
theorem betweenSSCP_eq_projectedSSCP (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    betweenSSCP g Y = (groupSpace g ⊓ (constantSpace ι)ᗮ).projectedSSCP Y := by
  refine Subtype.ext ?_
  rw [betweenSSCP, coe_wishartGram_eq_gram, coe_projectedSSCP]
  congr 1
  ext k r
  rw [starProjection_groupSpace_inf_orthogonal_constantSpace]
  simp [groupMeanVec_apply, finiteMean_apply]

/-- Projecting the columns of `Y` onto `(constantSpace ι)ᗮ` gives the total scatter matrix
`∑ᵣ (Yᵣ - Ybar)(Yᵣ - Ybar)ᵀ`. -/
theorem projectedSSCP_orthogonal_constantSpace (Y : ι → EuclideanSpace ℝ (Fin p)) :
    (constantSpace ι)ᗮ.projectedSSCP Y = wishartGram fun r ↦ Y r - finiteMean ℝ Y := by
  refine Subtype.ext ?_
  rw [coe_projectedSSCP, coe_wishartGram_eq_gram]
  congr 1
  ext k r
  rw [Submodule.starProjection_orthogonal_val, PiLp.sub_apply, starProjection_constantSpace]
  simp [finiteMean_apply]

/-- **The multivariate one-way decomposition.** The within-groups matrix is the matrix of columns
projected onto `(groupSpace g)ᗮ`, the between-groups matrix is the matrix of columns projected
onto `groupSpace g ⊓ (constantSpace ι)ᗮ`, and their sum is the total scatter matrix
`∑ᵣ (Yᵣ - Ybar)(Yᵣ - Ybar)ᵀ`. -/
theorem withinSSCP_betweenSSCP_eq (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    withinSSCP g Y = (groupSpace g)ᗮ.projectedSSCP Y ∧
      betweenSSCP g Y = (groupSpace g ⊓ (constantSpace ι)ᗮ).projectedSSCP Y ∧
      withinSSCP g Y + betweenSSCP g Y = wishartGram fun r ↦ Y r - finiteMean ℝ Y := by
  refine ⟨withinSSCP_eq_projectedSSCP g Y, betweenSSCP_eq_projectedSSCP g Y, ?_⟩
  rw [withinSSCP_eq_projectedSSCP, betweenSSCP_eq_projectedSSCP,
    projectedSSCP_orthogonal_add_projectedSSCP_inf (constantSpace_le_groupSpace g) Y,
    projectedSSCP_orthogonal_constantSpace]

/-! ### Degenerate layouts -/

/-- With at most one observation per group (`g` injective), the within-groups matrix is `0`. -/
theorem withinSSCP_eq_zero_of_injective {g : ι → G} (hg : Function.Injective g)
    (Y : ι → EuclideanSpace ℝ (Fin p)) : withinSSCP g Y = 0 := by
  have hmean (r : ι) : groupMeanVec g Y (g r) = Y r := by
    let _ : Unique {s // g s = g r} :=
      { default := ⟨r, rfl⟩, uniq := fun ⟨s, hs⟩ ↦ Subtype.ext (hg hs) }
    simp [groupMeanVec, finiteMean_eq_inv_smul_sum]
    rfl
  refine Subtype.ext ?_
  simp [withinSSCP, hmean, coe_wishartGram]

/-- When all observations belong to the same group, the between-groups matrix is `0`. -/
theorem betweenSSCP_eq_zero_of_forall_eq {g : ι → G} (hg : ∀ r s, g r = g s)
    (Y : ι → EuclideanSpace ℝ (Fin p)) : betweenSSCP g Y = 0 := by
  have hmean (r : ι) : groupMeanVec g Y (g r) = finiteMean ℝ Y := by
    let e : {s // g s = g r} ≃ ι :=
      { toFun := Subtype.val
        invFun := fun s ↦ ⟨s, hg s r⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact finiteMean_comp_equiv Y e
  refine Subtype.ext ?_
  simp [betweenSSCP, hmean, coe_wishartGram]

/-- When the group label type is a subsingleton (at most one group), the between-groups matrix is
`0`. -/
theorem betweenSSCP_eq_zero_of_subsingleton [Subsingleton G] (g : ι → G)
    (Y : ι → EuclideanSpace ℝ (Fin p)) : betweenSSCP g Y = 0 :=
  betweenSSCP_eq_zero_of_forall_eq (fun _ _ ↦ Subsingleton.elim _ _) Y

end Decomposition

/-! ### Concrete checks and sharpness examples -/

/-- Two planar groups `(1, 2), (0, -1)` and `(3, 1), (2, 5), (-1, 0)` with an unused third label
in `Fin 3` yield `withinSSCP = [[55/6, 13/2], [13/2, 37/2]]` and
`betweenSSCP = [[5/6, 3/2], [3/2, 27/10]]`. -/
example :
    let g : Fin 5 → Fin 3 := ![0, 0, 1, 1, 1]
    let Y : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![3, 1],
        WithLp.toLp 2 ![2, 5], WithLp.toLp 2 ![-1, 0]]
    (withinSSCP g Y : Matrix (Fin 2) (Fin 2) ℝ) = !![55 / 6, 13 / 2; 13 / 2, 37 / 2] ∧
      (betweenSSCP g Y : Matrix (Fin 2) (Fin 2) ℝ) = !![5 / 6, 3 / 2; 3 / 2, 27 / 10] := by
  intro g Y
  have hmean0 : groupMeanVec g Y 0 = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
    ext k
    rw [groupMeanVec_apply, finiteMean_eq_inv_smul_sum,
      show Fintype.card {s : Fin 5 // g s = 0} = 2 by decide,
      ← Finset.sum_subtype (Finset.univ.filter fun s : Fin 5 ↦ g s = 0)
        (p := fun s ↦ g s = 0) (fun _ ↦ by simp) (fun s ↦ Y s k),
      show Finset.univ.filter (fun s : Fin 5 ↦ g s = 0) = {0, 1} by decide]
    fin_cases k <;> norm_num [Y]
  have hmean1 : groupMeanVec g Y 1 = WithLp.toLp 2 ![4 / 3, 2] := by
    ext k
    rw [groupMeanVec_apply, finiteMean_eq_inv_smul_sum,
      show Fintype.card {s : Fin 5 // g s = 1} = 3 by decide,
      ← Finset.sum_subtype (Finset.univ.filter fun s : Fin 5 ↦ g s = 1)
        (p := fun s ↦ g s = 1) (fun _ ↦ by simp) (fun s ↦ Y s k),
      show Finset.univ.filter (fun s : Fin 5 ↦ g s = 1) = {2, 3, 4} by decide]
    fin_cases k <;> norm_num [Y]
  have hgrand : finiteMean ℝ Y = WithLp.toLp 2 ![1, 7 / 5] := by
    ext k
    rw [finiteMean_apply, finiteMean_eq_inv_smul_sum]
    fin_cases k <;> norm_num [Fin.sum_univ_five, Y]
  constructor
  · ext i j
    rw [withinSSCP, coe_wishartGram]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, Matrix.sum_apply, Matrix.vecMulVec_apply, g, Y, hmean0, hmean1]
  · ext i j
    rw [betweenSSCP, coe_wishartGram]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, Matrix.sum_apply, Matrix.vecMulVec_apply, g, hmean0, hmean1,
        hgrand]

/-- Sharpness of `withinSSCP_eq_zero_of_injective`: a non-injective layout can have nonzero
within-groups matrix. -/
example :
    withinSSCP (fun _ : Fin 2 ↦ ()) ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
    (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  have hmean : groupMeanVec (fun _ : Fin 2 ↦ ())
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] () = WithLp.toLp 2 ![1] := by
    have heq : groupMeanVec (fun _ : Fin 2 ↦ ())
        ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] () =
        finiteMean ℝ (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] :
          Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
      finiteMean_comp_equiv _
        { toFun := Subtype.val, invFun := fun s ↦ ⟨s, rfl⟩,
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [heq]
    ext k
    fin_cases k
    rw [finiteMean_apply, finiteMean_eq_inv_smul_sum]
    norm_num [Fin.sum_univ_two]
  norm_num [withinSSCP, coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, hmean] at h00

/-- Sharpness of `betweenSSCP_eq_zero_of_forall_eq` and `betweenSSCP_eq_zero_of_subsingleton`:
a layout with two nonempty groups can have nonzero between-groups matrix. -/
example :
    betweenSSCP (id : Fin 2 → Fin 2) ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
    (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  have hm (r : Fin 2) :
      groupMeanVec (id : Fin 2 → Fin 2) ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] r =
        (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] : Fin 2 → EuclideanSpace ℝ (Fin 1)) r := by
    let _ : Unique {s : Fin 2 // id s = r} :=
      { default := ⟨r, rfl⟩, uniq := fun ⟨s, hs⟩ ↦ Subtype.ext hs }
    simp [groupMeanVec, finiteMean_eq_inv_smul_sum]
  have hgrand : finiteMean ℝ
      (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] : Fin 2 → EuclideanSpace ℝ (Fin 1)) =
        WithLp.toLp 2 ![1] := by
    ext k
    fin_cases k
    rw [finiteMean_apply, finiteMean_eq_inv_smul_sum]
    norm_num [Fin.sum_univ_two]
  norm_num [betweenSSCP, coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, hm, hgrand] at h00

/-- Sharpness of `finrank_constantSpace`: on an empty observation type, `constantSpace` has
dimension `0`. -/
example : Module.finrank ℝ (constantSpace Empty) = 0 := by
  simp [Module.finrank_zero_of_subsingleton]

/-- Sharpness of `constantSpace_le_groupSpace`: on an infinite observation type with infinitely
many nonempty groups, the constant vector need not lie in the group space. -/
example : ¬ constantSpace ℕ ≤ groupSpace (id : ℕ → ℕ) := by
  intro hle
  have hone : (WithLp.toLp 2 fun _ : ℕ ↦ (1 : ℝ) : EuclideanSpace ℝ ℕ) ∈
      groupSpace (id : ℕ → ℕ) :=
    hle (Submodule.mem_span_singleton_self _)
  have hfin : ∀ v ∈ groupSpace (id : ℕ → ℕ), ∃ N : ℕ, ∀ n ≥ N, v n = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ⟨0, fun _ _ ↦ rfl⟩ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      refine ⟨j + 1, fun n hn ↦ ?_⟩
      have hne : n ≠ j := by omega
      simp [hne]
    · rintro _ _ _ _ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
      exact ⟨max N₁ N₂, fun n hn ↦ by
        simp [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]⟩
    · rintro a _ _ ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩
  obtain ⟨N, hN⟩ := hfin _ hone
  have := hN N le_rfl
  simp at this

end TauCeti
