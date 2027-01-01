/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Monoid.Compactification.Basic

import TauCeti.Topology.Algebra.Group.Compact
import TauCeti.Topology.Algebra.Monoid.CompactUnits

/-!
# Compactifications that are topological monoids and topological groups

Let `A` be a closed star subalgebra of the bounded continuous functions on a semigroup `M` with
separately continuous multiplication. If `A` is `m`-admissible, its compactification is a compact
Hausdorff semigroup whose multiplication is continuous in the left variable. This file shows that
the multiplication is jointly continuous if and only if the translates `y ↦ f (a * y)` of every
`f ∈ A` form a totally bounded set for the supremum norm, that is, if every `f ∈ A` is almost
periodic. In that case, `A` is `m`-admissible as soon as it is invariant under left and right
translations, and if `M` is a group then so is the compactification.

Applied to the algebra of all almost periodic functions on a topological group, this constructs the
Bohr compactification as a compact Hausdorff topological group.

## Main results

* `StarSubalgebra.IsMAdmissible.of_totallyBounded`: a closed algebra of almost periodic functions
  that is invariant under translations on both sides is `m`-admissible.
* `StarSubalgebra.Compactification.continuousMul_iff_totallyBounded`: the multiplication of the
  compactification is jointly continuous if and only if the translates of every function in the
  algebra form a totally bounded set.
* The instances `Group A.Compactification` and `IsTopologicalGroup A.Compactification`, when `M` is
  a group and the multiplication of the compactification is jointly continuous.

## References

* J. F. Berglund, H. D. Junghenn, P. Milnes, *Analysis on Semigroups*, Wiley 1989.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace StarSubalgebra

/-- Let `F` be a continuous function on the product of a compact space `Y` and the compactification
of `X`. The functions on `X` obtained from `F` by fixing the first variable form a totally bounded
set. -/
private theorem totallyBounded_range_of_apply_eq {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {A : StarSubalgebra ℂ (X →ᵇ ℂ)}
    [IsClosed (A : Set (X →ᵇ ℂ))] (F : C(Y × A.Compactification, ℂ)) (y : ι → Y)
    {g : ι → X →ᵇ ℂ} (h : ∀ i x, g i x = F (y i, A.toCompactification x)) :
    TotallyBounded (Set.range g) := by
  have hF : Continuous fun z ↦ (A.extend.symm (F.curry z) : X →ᵇ ℂ) :=
    continuous_subtypeVal.comp
      ((StarAlgEquiv.isometry A.extend.symm).continuous.comp F.curry.continuous)
  refine (isCompact_range hF).totallyBounded.subset ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨y i, ?_⟩
  ext x
  simp [h]

section Mul

variable {M : Type*} [TopologicalSpace M] [Mul M] [SeparatelyContinuousMul M]
  {A : StarSubalgebra ℂ (M →ᵇ ℂ)} [IsClosed (A : Set (M →ᵇ ℂ))]

/-- A closed algebra of bounded continuous functions that is invariant under translations on both
sides is `m`-admissible if the translates `y ↦ f (a * y)` of each of its elements form a totally
bounded set for the supremum norm. -/
@[to_additive /-- A closed algebra of bounded continuous functions that is invariant under
translations on both sides is `m`-admissible if the translates `y ↦ f (a + y)` of each of its
elements form a totally bounded set for the supremum norm. -/]
theorem IsMAdmissible.of_totallyBounded
    (hl : ∀ f ∈ A, ∀ a, f.compContinuous (ContinuousMap.mulLeft a) ∈ A)
    (hr : ∀ f ∈ A, ∀ a, f.compContinuous (ContinuousMap.mulRight a) ∈ A)
    (h : ∀ f ∈ A, TotallyBounded (Set.range fun a ↦ f.compContinuous (ContinuousMap.mulLeft a))) :
    A.IsMAdmissible where
  compContinuous_mulLeft_mem hf a := hl _ hf a
  exists_forall_apply_eq f q := by
    let L (x : M) : A := ⟨_, hl f f.property x⟩
    let R (b : M) : A := ⟨_, hr f f.property b⟩
    have hL : TotallyBounded (Set.range L) := by
      rw [← totallyBounded_image_iff isUniformEmbedding_subtypeVal.isUniformInducing,
        ← Set.range_comp]
      exact h f f.property
    -- The right translates of `f` are uniformly close to `x ↦ q (L x)` near `q`, so they converge
    -- uniformly along the filter of neighbourhoods of `q`.
    have hq (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ b in Filter.comap A.toCompactification (𝓝 q), ∀ x, ‖(R b : M →ᵇ ℂ) x - q (L x)‖ < ε := by
      filter_upwards [preimage_mem_comap (q.eventually_forall_norm_sub_lt hL hε)] with b hb x
      have hx := hb (L x) ⟨x, rfl⟩
      rw [toCompactification_apply] at hx
      exact hx
    have : (Filter.comap A.toCompactification (𝓝 q)).NeBot :=
      comap_neBot fun t ht ↦ by
        obtain ⟨_, hb, b, rfl⟩ := mem_closure_iff_nhds.1 (A.denseRange_toCompactification q) t ht
        exact ⟨b, hb⟩
    have hR : Cauchy (Filter.map R (Filter.comap A.toCompactification (𝓝 q))) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
      refine ⟨_, image_mem_map (hq (ε / 3) (by positivity)), ?_⟩
      rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
      refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (C := 2 * (ε / 3))
        (by positivity)).2 fun x ↦ ?_) (by linarith)
      have := dist_triangle_right ((R b : M →ᵇ ℂ) x) ((R c : M →ᵇ ℂ) x) (q (L x))
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at this
      rw [dist_eq_norm]
      linarith [hb x, hc x]
    obtain ⟨g, hg⟩ := CompleteSpace.complete hR
    refine ⟨g, fun x ↦ tendsto_nhds_unique (f := fun b ↦ (R b : M →ᵇ ℂ) x)
      (l := Filter.comap A.toCompactification (𝓝 q)) ?_ ?_⟩
    · exact (((BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
        continuous_subtypeVal).tendsto g).comp hg
    · refine Metric.tendsto_nhds.2 fun ε hε ↦ (hq ε hε).mono fun b hb ↦ ?_
      simpa [dist_eq_norm] using hb x

namespace Compactification

variable [A.IsMAdmissible]

/-- If the translates of `f ∈ A` form a totally bounded set, then the function
`x ↦ q (y ↦ f (x * y))` depends continuously on the point `q` for the supremum norm. -/
@[to_additive continuous_addSlice_apply /-- If the translates of `f ∈ A` form a totally bounded set,
then the function `x ↦ q (y ↦ f (x + y))` depends continuously on the point `q` for the supremum
norm. -/]
theorem continuous_slice_apply {f : A}
    (h : TotallyBounded (Set.range fun a ↦ f.val.compContinuous (ContinuousMap.mulLeft a))) :
    Continuous fun q : A.Compactification ↦ slice q f := by
  have hL : TotallyBounded (Set.range fun a ↦ A.compMulLeft a f) := by
    rw [← totallyBounded_image_iff isUniformEmbedding_subtypeVal.isUniformInducing,
      ← Set.range_comp]
    simpa only [Function.comp_def, coe_compMulLeft] using h
  refine continuous_iff_continuousAt.2 fun q ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [q.eventually_forall_norm_sub_lt hL (half_pos hε)] with p hp
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x ↦ ?_)
    (half_lt_self hε)
  simpa [dist_eq_norm] using (hp _ ⟨x, rfl⟩).le

/-- The multiplication of the compactification attached to an `m`-admissible algebra `A` is jointly
continuous if and only if the translates `y ↦ f (a * y)` of every `f ∈ A` form a totally bounded set
for the supremum norm. -/
@[to_additive /-- The addition of the compactification attached to an `m`-admissible algebra `A` is
jointly continuous if and only if the translates `y ↦ f (a + y)` of every `f ∈ A` form a totally
bounded set for the supremum norm. -/]
theorem continuousMul_iff_totallyBounded :
    ContinuousMul A.Compactification ↔
      ∀ f ∈ A, TotallyBounded (Set.range fun a ↦ f.compContinuous (ContinuousMap.mulLeft a)) := by
  refine ⟨fun _ f hf ↦ ?_, fun h ↦ ⟨continuous_iff.2 fun f ↦ ?_⟩⟩
  · exact totallyBounded_range_of_apply_eq
      ⟨fun z : A.Compactification × A.Compactification ↦ (z.1 * z.2) ⟨f, hf⟩,
        (continuous_eval_const _).comp continuous_mul⟩
      A.toCompactification fun a x ↦ by simp
  · simp_rw [mul_apply]
    exact continuous_eval.comp
      (continuous_fst.prodMk ((continuous_slice_apply (h f f.property)).comp continuous_snd))

end Compactification

end Mul

section Group

variable {G : Type*} [TopologicalSpace G] [Group G] [SeparatelyContinuousMul G]
  {A : StarSubalgebra ℂ (G →ᵇ ℂ)} [IsClosed (A : Set (G →ᵇ ℂ))] [A.IsMAdmissible]
  [ContinuousMul A.Compactification]

/-- If the multiplication of the compactification of a group is jointly continuous, then every point
of the compactification is a unit. -/
@[to_additive /-- If the addition of the compactification of an additive group is jointly
continuous, then every point of the compactification is an additive unit. -/]
theorem Compactification.isUnit (p : A.Compactification) : IsUnit p :=
  Dense.isUnit (A.denseRange_toCompactification.mono <| by
    rintro _ ⟨x, rfl⟩
    simpa using (Group.isUnit x).map A.toCompactificationHom) p

/-- The compactification of a group attached to an `m`-admissible algebra is a group if its
multiplication is jointly continuous. -/
@[to_additive /-- The compactification of an additive group attached to an `m`-admissible algebra is
an additive group if its addition is jointly continuous. -/]
instance : Group A.Compactification where
  inv p := ↑(Compactification.isUnit p).unit⁻¹
  inv_mul_cancel p := (Compactification.isUnit p).val_inv_mul

@[to_additive]
instance : IsTopologicalGroup A.Compactification :=
  .of_compactSpace _

@[to_additive (attr := simp)]
theorem toCompactification_inv (x : G) :
    A.toCompactification x⁻¹ = (A.toCompactification x)⁻¹ := by
  simpa using map_inv A.toCompactificationHom x

end Group

end StarSubalgebra
