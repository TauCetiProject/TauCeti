/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.InnerProductSpace.Projection.Constant
public import TauCeti.Analysis.Matrix.Scatter
public import TauCeti.Statistics.LinearModel.OneWay
public import TauCeti.Statistics.LinearModel.WilksLambda
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Projection.Nested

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
the grand mean. Consequently, `withinSSCP g Y` is the Gram matrix of the columns projected
onto `(groupSpace g)ᗮ`, and `betweenSSCP g Y` is the Gram matrix of the columns projected onto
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
* `EuclideanSpace.starProjection_span_const`: the mean projection onto the constant line.
* `TauCeti.finrank_groupSpace`, `TauCeti.finrank_constantSpace`,
  `TauCeti.finrank_groupSpace_inf_orthogonal_constantSpace`: the dimensions of the one-way
  subspaces (`k`, `1`, and `k - 1`, where `k` is the number of nonempty groups).
* `TauCeti.withinSSCP_betweenSSCP_eq`: the multivariate one-way decomposition identifying
  `withinSSCP g Y` with `(groupSpace g)ᗮ.projectedSSCP Y`, `betweenSSCP g Y` with
  `(groupSpace g ⊓ (constantSpace ι)ᗮ).projectedSSCP Y`, and their sum with the total scatter
  matrix `wishartGram fun r ↦ Y r - finiteMean ℝ Y`.
* `TauCeti.withinSSCP_eq_zero_of_injective`: with at most one observation per group, the
  within-groups matrix vanishes.
* `TauCeti.betweenSSCP_eq_zero_of_forall_eq`: with at most one nonempty group,
  the between-groups matrix vanishes.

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

/-- The indicator vector of group `j` lies in `groupSpace g`. -/
theorem indicator_mem_groupSpace (g : ι → G) (j : G) :
    (WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0 : EuclideanSpace ℝ ι) ∈
      groupSpace g :=
  Submodule.subset_span ⟨j, rfl⟩

/-- For any layout with finite range, the span of group indicators consists exactly of
vectors that are constant on each group. The observations themselves may be infinite. -/
theorem mem_groupSpace_iff_of_finite_range {g : ι → G} (hg : (Set.range g).Finite)
    {v : EuclideanSpace ℝ ι} :
    v ∈ groupSpace g ↔ ∀ r s, g r = g s → v r = v s := by
  constructor
  · intro hv r s hrs
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ ?_)
      (fun a _ _ hx ↦ ?_) hv
    · rintro _ ⟨j, rfl⟩
      simp [hrs]
    · simp only [PiLp.add_apply, hx, hy]
    · simp only [PiLp.smul_apply, hx]
  · intro hv
    obtain ⟨f, hf⟩ := (Function.factorsThrough_iff (f := g) v.ofLp).mp
      (fun {r s} hrs ↦ hv r s hrs)
    have he : v = ∑ j ∈ hg.toFinset, f j •
        (WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0 : EuclideanSpace ℝ ι) := by
      ext r
      simp [hf, Finset.sum_ite_eq]
    rw [he]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (indicator_mem_groupSpace g j)

/-- A vector in a finite sample belongs to the group space exactly when its coordinates
agree on observations with the same group label. -/
theorem mem_groupSpace_iff [Finite ι] {g : ι → G} {v : EuclideanSpace ℝ ι} :
    v ∈ groupSpace g ↔ ∀ r s, g r = g s → v r = v s :=
  mem_groupSpace_iff_of_finite_range (Set.finite_range g)

/-- The constant space is contained in the group space whenever `g` takes finitely many values. -/
theorem constantSpace_le_groupSpace_of_finite_range (g : ι → G) (hg : (Set.range g).Finite) :
    constantSpace ι ≤ groupSpace g := by
  rw [constantSpace, Submodule.span_singleton_le_iff_mem, mem_groupSpace_iff_of_finite_range hg]
  exact fun _ _ _ ↦ rfl

/-- The constant space is contained in the group space of every layout `g` on a finite
observation type. -/
theorem constantSpace_le_groupSpace [Finite ι] (g : ι → G) :
    constantSpace ι ≤ groupSpace g :=
  constantSpace_le_groupSpace_of_finite_range g (Set.finite_range g)

/-- The indicator span has one basis vector per occupied label, even for infinite samples.
Both sides are zero by convention for an infinite set of occupied labels. -/
theorem finrank_groupSpace (g : ι → G) :
    Module.finrank ℝ (groupSpace g) = Nat.card (Set.range g) := by
  let v : Set.range g → EuclideanSpace ℝ ι :=
    fun j ↦ WithLp.toLp 2 fun r ↦ if g r = j.val then (1 : ℝ) else 0
  have hv_li : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    obtain ⟨r, hr⟩ := j.property
    have h0 : (∑ k ∈ s, c k • v k) r = 0 := by rw [hc, PiLp.zero_apply]
    have heval : (∑ k ∈ s, c k • v k) r = c j := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j hj]
      · simp [v, hr]
      · intro k _ hkj
        have hne : g r ≠ k.val := fun he ↦ hkj (Subtype.ext (he.symm.trans hr))
        simp [v, hne]
    exact heval.symm.trans h0
  have hv_span : Submodule.span ℝ (Set.range v) = groupSpace g := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact indicator_mem_groupSpace g j.val
    · rintro _ ⟨j, rfl⟩
      dsimp only
      by_cases hj : j ∈ Set.range g
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · have hzero : (WithLp.toLp 2 fun r ↦ if g r = j then (1 : ℝ) else 0 :
            EuclideanSpace ℝ ι) = 0 := by
          ext r
          have hne : g r ≠ j := fun h ↦ hj (⟨r, h⟩)
          simp [hne]
        rw [hzero]
        exact Submodule.zero_mem _
  rw [← hv_span]
  exact Module.finrank_eq_nat_card_basis (Module.Basis.span hv_li)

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


/-- The group mean is a finite mean over the corresponding fibre. -/
theorem groupMeanVec_def (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) (j : G) :
    groupMeanVec g Y j = finiteMean ℝ fun r : {r // g r = j} ↦ Y r := by
  rw [groupMeanVec]

/-- The mean of an unoccupied group is zero. -/
theorem groupMeanVec_eq_zero_of_forall_ne {g : ι → G} (Y : ι → EuclideanSpace ℝ (Fin p))
    {j : G} (hj : ∀ r, g r ≠ j) : groupMeanVec g Y j = 0 := by
  have : IsEmpty {r // g r = j} := ⟨fun r ↦ hj r r.property⟩
  rw [groupMeanVec_def, finiteMean_of_isEmpty]

/-- The within-groups matrix is the Gram matrix of the columns of the residuals. -/
theorem withinSSCP_def (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    withinSSCP g Y = wishartGram fun r ↦ Y r - groupMeanVec g Y (g r) := by
  rw [withinSSCP]

/-- The between-groups matrix is the Gram matrix of the columns of the centred group means,
repeated once per observation. -/
theorem betweenSSCP_def (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    betweenSSCP g Y = wishartGram fun r ↦ groupMeanVec g Y (g r) - finiteMean ℝ Y := by
  rw [betweenSSCP]

end Definitions

/-! ### Subspace containment, projections, and dimensions -/

section Projections

variable {ι G : Type*} [Fintype ι] [DecidableEq G]

/-- The scalar group mean coincides with the finite mean over the fibre. -/
theorem finiteMean_fiber_eq_groupMean {K : Type*} [Field K]
    (g : ι → G) (y : ι → K) (j : G) :
    finiteMean K (fun i : {i // g i = j} ↦ y i) = groupMean g y j := by
  rw [groupMean_def, finiteMean_eq_inv_smul_sum, smul_eq_mul, div_eq_inv_mul,
    Finset.sum_subtype _ (p := fun i ↦ g i = j) (fun _ ↦ by simp),
    Fintype.card_subtype]

/-- Projection onto the indicator span replaces each coordinate by its group mean. -/
theorem starProjection_groupSpace (g : ι → G) (y : EuclideanSpace ℝ ι) :
    (groupSpace g).starProjection y =
      WithLp.toLp 2 fun r ↦ groupMean g y.ofLp (g r) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (mem_groupSpace_iff.mpr fun r s h ↦ congrArg (groupMean g y.ofLp) h) ?_
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.isOrtho_iff_le,
    Submodule.isOrtho_comm, groupSpace, Submodule.isOrtho_span]
  rintro _ ⟨j, rfl⟩ _ (rfl : _ = _)
  rw [PiLp.inner_apply]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter]
  rw [Finset.sum_subtype (Finset.univ.filter fun r ↦ g r = j) (p := fun r ↦ g r = j)
    (fun _ ↦ by simp)]
  · have hj (a : {r // g r = j}) : g a = j := a.property
    simpa only [hj, finiteMean_fiber_eq_groupMean] using
      (sum_sub_finiteMean (R := ℝ) fun s : {s // g s = j} ↦ y s)

/-- Projection onto the between-groups space gives each group mean minus the grand mean. -/
theorem starProjection_groupSpace_inf_orthogonal_constantSpace (g : ι → G)
    (y : EuclideanSpace ℝ ι) :
    (groupSpace g ⊓ (constantSpace ι)ᗮ).starProjection y =
      WithLp.toLp 2 fun r ↦ groupMean g y.ofLp (g r) - finiteMean ℝ y.ofLp := by
  simp only [inf_comm (groupSpace g), ← Submodule.starProjection_sub_starProjection_of_le
    (constantSpace_le_groupSpace g)]
  ext r
  simp [starProjection_groupSpace, EuclideanSpace.starProjection_span_const]

/-- The between-groups dimension is one less than the number of occupied labels. -/
theorem finrank_groupSpace_inf_orthogonal_constantSpace (g : ι → G) :
    Module.finrank ℝ (groupSpace g ⊓ (constantSpace ι)ᗮ : Submodule ℝ (EuclideanSpace ℝ ι)) =
      Nat.card (Set.range g) - 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [Module.finrank_zero_of_subsingleton]
  have hd := Submodule.finrank_add_inf_finrank_orthogonal (constantSpace_le_groupSpace g)
  rw [finrank_constantSpace, finrank_groupSpace, inf_comm] at hd
  omega

end Projections

section Decomposition

variable {p : ℕ} {ι G : Type*} [Fintype ι] [DecidableEq G]

/-- Each coordinate of the vector group mean is a scalar group mean. -/
theorem groupMeanVec_apply (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) (j : G) (k : Fin p) :
    groupMeanVec g Y j k = groupMean g (fun r ↦ Y r k) j := by
  rw [groupMeanVec_def, ← finiteMean_fiber_eq_groupMean]
  simp [finiteMean_eq_inv_smul_sum, WithLp.ofLp_sum]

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
  simp [groupMeanVec_apply, finiteMean_eq_inv_smul_sum, WithLp.ofLp_sum]

/-- The projected SSCP onto the orthogonal complement of the constant space is the total
scatter matrix, expressed as the Gram matrix of the centred columns. -/
theorem projectedSSCP_orthogonal_constantSpace (Y : ι → EuclideanSpace ℝ (Fin p)) :
    (constantSpace ι)ᗮ.projectedSSCP Y = wishartGram fun r ↦ Y r - finiteMean ℝ Y := by
  refine Subtype.ext ?_
  rw [coe_projectedSSCP, coe_wishartGram_eq_gram]
  congr 1
  ext k r
  rw [Submodule.starProjection_orthogonal_val, PiLp.sub_apply,
    EuclideanSpace.starProjection_span_const]
  simp [finiteMean_eq_inv_smul_sum, WithLp.ofLp_sum]

/-- **The multivariate one-way decomposition.** The within-groups and between-groups matrices
are the Gram matrices of the columns projected onto the respective subspaces. Their sum
is the Gram matrix of the centred columns. -/
theorem withinSSCP_betweenSSCP_eq (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    withinSSCP g Y = (groupSpace g)ᗮ.projectedSSCP Y ∧
      betweenSSCP g Y = (groupSpace g ⊓ (constantSpace ι)ᗮ).projectedSSCP Y ∧
      withinSSCP g Y + betweenSSCP g Y = wishartGram fun r ↦ Y r - finiteMean ℝ Y := by
  refine ⟨withinSSCP_eq_projectedSSCP g Y, betweenSSCP_eq_projectedSSCP g Y, ?_⟩
  rw [withinSSCP_eq_projectedSSCP, betweenSSCP_eq_projectedSSCP,
    projectedSSCP_orthogonal_add_projectedSSCP_inf (constantSpace_le_groupSpace g) Y,
    projectedSSCP_orthogonal_constantSpace]

/-- The projection off the constant line gives the ordinary scatter matrix. -/
theorem coe_projectedSSCP_orthogonal_constantSpace (Y : ι → EuclideanSpace ℝ (Fin p)) :
    ((constantSpace ι)ᗮ.projectedSSCP Y : Matrix (Fin p) (Fin p) ℝ) = scatterMatrix Y := by
  rw [projectedSSCP_orthogonal_constantSpace, coe_wishartGram, scatterMatrix_eq_sum_vecMulVec]

/-- The within-groups matrix is the sum of the group scatter matrices. -/
theorem coe_withinSSCP [Fintype G] (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    (withinSSCP g Y : Matrix (Fin p) (Fin p) ℝ) =
      ∑ j, scatterMatrix fun r : {r // g r = j} ↦ Y r := by
  rw [withinSSCP_def, coe_wishartGram, ← Fintype.sum_fiberwise g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scatterMatrix_eq_sum_vecMulVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [r.property, groupMeanVec_def]

/-- The between-groups matrix weights each centred group mean by the group size. -/
theorem coe_betweenSSCP [Fintype G] (g : ι → G) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    (betweenSSCP g Y : Matrix (Fin p) (Fin p) ℝ) =
      ∑ j, (Fintype.card {r // g r = j} : ℝ) •
        Matrix.vecMulVec (groupMeanVec g Y j - finiteMean ℝ Y).ofLp
          (groupMeanVec g Y j - finiteMean ℝ Y).ofLp := by
  rw [betweenSSCP_def, coe_wishartGram, ← Fintype.sum_fiberwise g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj (r : {r // g r = j}) : g r = j := r.property
  simp only [hj, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-! ### Degenerate layouts -/

/-- When every occupied group is a singleton, each row equals its group mean. -/
theorem groupMeanVec_eq_of_injective {g : ι → G} (hg : Function.Injective g)
    (Y : ι → EuclideanSpace ℝ (Fin p)) (r : ι) : groupMeanVec g Y (g r) = Y r := by
  let _ : Unique {s // g s = g r} :=
    { default := ⟨r, rfl⟩, uniq := fun ⟨s, hs⟩ ↦ Subtype.ext (hg hs) }
  rw [groupMeanVec_def, finiteMean_eq_inv_smul_sum,
    Fintype.sum_subsingleton _ (⟨r, rfl⟩ : {s // g s = g r})]
  simp

/-- With only one occupied group, its mean is the grand mean. -/
theorem groupMeanVec_eq_finiteMean_of_forall_eq {g : ι → G} (hg : ∀ r s, g r = g s)
    (Y : ι → EuclideanSpace ℝ (Fin p)) (r : ι) : groupMeanVec g Y (g r) = finiteMean ℝ Y := by
  rw [groupMeanVec_def]
  exact finiteMean_comp_equiv Y
    { toFun := Subtype.val
      invFun := fun s ↦ ⟨s, hg s r⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- With at most one observation per group (`g` injective), the within-groups matrix is `0`. -/
theorem withinSSCP_eq_zero_of_injective {g : ι → G} (hg : Function.Injective g)
    (Y : ι → EuclideanSpace ℝ (Fin p)) : withinSSCP g Y = 0 := by
  refine Subtype.ext ?_
  simp [withinSSCP, groupMeanVec_eq_of_injective hg, coe_wishartGram]

/-- When all observations belong to the same group, the between-groups matrix is `0`. -/
theorem betweenSSCP_eq_zero_of_forall_eq {g : ι → G} (hg : ∀ r s, g r = g s)
    (Y : ι → EuclideanSpace ℝ (Fin p)) : betweenSSCP g Y = 0 := by
  refine Subtype.ext ?_
  simp [betweenSSCP, groupMeanVec_eq_finiteMean_of_forall_eq hg, coe_wishartGram]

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
    rw [groupMeanVec_apply, groupMean_def,
      show Finset.univ.filter (fun s : Fin 5 ↦ g s = 0) = {0, 1} by decide]
    fin_cases k <;> norm_num [Y]
  have hmean1 : groupMeanVec g Y 1 = WithLp.toLp 2 ![4 / 3, 2] := by
    ext k
    rw [groupMeanVec_apply, groupMean_def,
      show Finset.univ.filter (fun s : Fin 5 ↦ g s = 1) = {2, 3, 4} by decide]
    fin_cases k <;> norm_num [Y]
  have hgrand : finiteMean ℝ Y = WithLp.toLp 2 ![1, 7 / 5] := by
    ext k
    rw [finiteMean_eq_inv_smul_sum]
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

/-- The two-point sample consisting of zero and two has mean one. -/
private theorem finiteMean_zero_two :
    finiteMean ℝ (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] :
      Fin 2 → EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![1] := by
  ext k
  fin_cases k
  norm_num [finiteMean_eq_inv_smul_sum, Fin.sum_univ_two]

/-- Sharpness of `withinSSCP_eq_zero_of_injective`: a non-injective layout can have nonzero
within-groups matrix. -/
example :
    withinSSCP (fun _ : Fin 2 ↦ ()) ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
    (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  have hmean : groupMeanVec (fun _ : Fin 2 ↦ ())
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] () = WithLp.toLp 2 ![1] := by
    exact (groupMeanVec_eq_finiteMean_of_forall_eq
      (g := fun _ : Fin 2 ↦ ()) (fun _ _ ↦ rfl) _ 0).trans finiteMean_zero_two
  norm_num [withinSSCP, coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, hmean] at h00

/-- Sharpness of `betweenSSCP_eq_zero_of_forall_eq`: a layout with two occupied groups
can have a nonzero between-groups matrix. -/
example :
    betweenSSCP (id : Fin 2 → Fin 2) ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
    (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  have hm (r : Fin 2) :
      groupMeanVec (id : Fin 2 → Fin 2) ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] r =
        (![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]] : Fin 2 → EuclideanSpace ℝ (Fin 1)) r := by
    exact groupMeanVec_eq_of_injective Function.injective_id _ r
  norm_num [betweenSSCP, coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, hm, finiteMean_zero_two] at h00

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
