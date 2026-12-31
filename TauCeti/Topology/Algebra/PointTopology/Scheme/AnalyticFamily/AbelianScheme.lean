/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.Topology.Algebra.Group.ChartExponential
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.ContDiff.VanishingOnAxes
import TauCeti.Topology.Algebra.Group.ChartExponential.Analytic
import TauCeti.Topology.Algebra.Group.ChartExponential.Factorization
import TauCeti.Topology.Algebra.Group.ChartExponential.Lattice
import TauCeti.Topology.Algebra.Module.FiniteDimension.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Chart
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.GroupScheme
import TauCeti.Topology.Algebra.PointTopology.Scheme.Proper
import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup

/-!
# Uniformisation of complex abelian schemes

Let `A` be a commutative group scheme over `Spec ℂ` whose group of complex points `A(ℂ)` is compact
and divisible, for instance an abelian scheme over `Spec ℂ`. Suppose that `A(ℂ)` has a holomorphic
chart at the unit: maps `φ : A(ℂ) → V` and `ψ : V → A(ℂ)`, for a complex normed space `V`, with
`φ 1 = 0`, `ψ ∘ φ = id` near `1`, `φ ∘ ψ = id` near `0`, `φ` continuous near `1` and `ψ` a
holomorphic family at `0`, such that for every family `γ` of complex points that is holomorphic at a
parameter `w` with `γ w = 1`, the map `φ ∘ γ` is analytic at `w` and its derivative there vanishes
on the directions in which `γ` is constant to first order. Then the exponential `e` of the compact
group `A(ℂ)` in this chart (`TauCeti.chartExp`) is a uniformisation of `A` by `V`
(`TauCeti.SchemePointTopology.IsUniformization`).

The product read in the chart, `(p, q) ↦ φ (ψ p * ψ q)`, is `φ` along the holomorphic family
`(p, q) ↦ ψ p * ψ q`, hence analytic at `0`; this needs only a monoid scheme, `ψ 0 = 1`, and the
analyticity of `φ` along families through the unit. If moreover `A(ℂ)` is locally compact, `V` is
finite-dimensional, since a neighbourhood of `0` in `V` is the image under `φ` of a compact set, so
this map is `C²` at `0` and satisfies the bound `‖φ (ψ p * ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`
that `TauCeti.tendsto_nsmul_chartExp` asks for.
The kernel of `e` is then a full lattice, and its image an open subgroup of finite index `m`; this
subgroup contains every `m`-th power, so `e` is onto when `A(ℂ)` is divisible. Near `0`,
`e = ψ ∘ (φ ∘ e)` with `φ ∘ e` analytic (`TauCeti.analyticAt_φ_chartExp`), so `e` is holomorphic at
`0`. The derivative of `φ ∘ e` at `0` is the identity, so by the hypothesis on derivatives `e` is
constant to first order only in the direction `0`; at every other point `e` is a translate of its
germ at `0` (`TauCeti.SchemePointTopology.IsAnalyticImmersionAt.const_mul`). A homomorphism `γ`
that is holomorphic at `0` has `φ ∘ γ` complex differentiable at `0`, so it factors through `e` by
that derivative (`TauCeti.eq_chartExp_of_hasFDerivAt`).

For an abelian scheme `A` over `Spec ℂ`, the complex points are compact because `A` is proper
(`TauCeti.SchemePointTopology.compactSpace_of_isProper`), the group law is commutative, and
multiplication by a nonzero integer `n` is surjective, hence the `n`-th power map of `A(ℂ)` is
onto (`TauCeti.AlgebraicGeometry.AbelianScheme.surjective_pow_points`). There the chart may be
given as an open partial homeomorphism `c` of `A(ℂ)` with `V` whose source contains the unit and
whose inverse is holomorphic at `c 1`, the shape of
`TauCeti.SchemePointTopology.exists_isEtaleCoordinates_openPartialHomeomorph`, which provides such
a chart from étale coordinates on an open neighbourhood of the unit; the two conditions on families
through the unit then follow from its definition by regular functions. So every abelian scheme over
`Spec ℂ` is uniformised by `ℂᵍ`, for `g` its relative dimension.

## Main results

* `TauCeti.SchemePointTopology.analyticAt_mul_of_chart`,
  `TauCeti.SchemePointTopology.exists_norm_mul_sub_sub_le_of_chart`: the product of a monoid
  scheme read in a chart at the unit is analytic at `0`, and satisfies the bound of
  `TauCeti.tendsto_nsmul_chartExp` when the points are locally compact.
* `TauCeti.SchemePointTopology.isAnalyticImmersionAt_chartExp`: for a holomorphic chart `(φ, ψ)`
  at the unit of a commutative group scheme over `ℂ` with compact complex points, the exponential
  `TauCeti.chartExp` in the chart is a holomorphic immersion at every point.
* `TauCeti.SchemePointTopology.isUniformization_chartExp`: if moreover the complex points are
  divisible, this exponential is a uniformisation.
* `TauCeti.AlgebraicGeometry.AbelianScheme.exists_isUniformization_of_chart`: an abelian scheme
  over `Spec ℂ` with a holomorphic chart at the unit, given as an open partial homeomorphism of its
  complex points with `V`, is uniformised by `V`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.exists_isUniformization`: every abelian scheme over
  `Spec ℂ` is uniformised by `ℂᵍ`, for `g` its relative dimension. The version
  `exists_isUniformization_of_smoothOfRelativeDimension` takes `g` as an argument.
* `TauCeti.AlgebraicGeometry.AbelianScheme.finrank_eq_of_isUniformization`: every complex normed
  space that uniformises an abelian scheme of relative dimension `g` has complex dimension `g`;
  `finiteDimensional_of_isUniformization`: such a space is finite-dimensional.

## References

* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
-/

public section

open CategoryTheory AlgebraicGeometry Filter Topology

universe v

namespace TauCeti.SchemePointTopology

section Chart

variable {A : Over (Spec (.of ℂ))}

section Monoid

/- A chart `(φ, ψ)` at the unit of the complex points of a monoid scheme `A` over `Spec ℂ`, with
values in a complex normed space `V`: `ψ 0 = 1`, `φ ∘ ψ = id` near `0`, `φ` is continuous near
`1`, `ψ` is a holomorphic family at `0`, and along every family `γ` holomorphic at `w` with
`γ w = 1`, the map `φ ∘ γ` is analytic at `w`. -/
variable [MonObj A] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {φ : Points (R := ℂ) A.hom → V} {ψ : V → Points (R := ℂ) A.hom}
  (hψ1 : ψ 0 = 1) (hφψ : ∀ᶠ v in 𝓝 0, φ (ψ v) = v) (hφ : ∀ᶠ x in 𝓝 1, ContinuousAt φ x)
  (hψ : IsAnalyticFamilyAt ψ 0)
  (hca : ∀ (P : Type v) [NormedAddCommGroup P] [NormedSpace ℂ P]
    (γ : P → Points (R := ℂ) A.hom) (w : P), IsAnalyticFamilyAt γ w → γ w = 1 →
      AnalyticAt ℂ (fun z ↦ φ (γ z)) w)

include hψ1 hψ hca in
/-- For maps `φ : A(ℂ) → V` and `ψ : V → A(ℂ)` with `ψ 0 = 1`, `ψ` a holomorphic family at `0`
and `φ` analytic along every holomorphic family through the unit, the product read in the chart,
`(p, q) ↦ φ (ψ p * ψ q)`, is analytic at `0`. -/
theorem analyticAt_mul_of_chart : AnalyticAt ℂ (fun x : V × V ↦ φ (ψ x.1 * ψ x.2)) 0 := by
  refine hca (V × V) _ 0 ?_ (by simp [hψ1])
  exact (hψ.comp_analyticAt (g := Prod.fst) (q := 0) analyticAt_fst).mul
    (hψ.comp_analyticAt (g := Prod.snd) (q := 0) analyticAt_snd)

include hψ1 hφψ hφ hψ hca in
/-- For maps `(φ, ψ)` as in `analyticAt_mul_of_chart` with moreover `φ ∘ ψ = id` near `0` and `φ`
continuous near `1`, on a locally compact `A(ℂ)`, the product read in the chart satisfies
`‖φ (ψ p * ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`, for some constant `C`. -/
theorem exists_norm_mul_sub_sub_le_of_chart [LocallyCompactSpace (Points (R := ℂ) A.hom)] :
    ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 * ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖ := by
  -- `V` is finite-dimensional, hence complete, so the analytic product is `C²`
  have : FiniteDimensional ℝ V :=
    finiteDimensional_of_eventually_leftInverse ℝ hψ.continuousAt (by rwa [hψ1]) hφψ
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact ContDiffAt.exists_norm_comp_add_sub_sub_le_mul_norm_mul_norm
    (G := Additive (Points (R := ℂ) A.hom)) (φ := fun x ↦ φ (Additive.toMul x))
    (ψ := fun v ↦ Additive.ofMul (ψ v))
    ((analyticAt_mul_of_chart hψ1 hψ hca).contDiffAt.restrict_scalars ℝ) hψ1 hφψ

end Monoid

section Group

/- A holomorphic chart `(φ, ψ)` at the unit of the complex points of a group scheme `A` over
`Spec ℂ`: `φ 1 = 0`, `ψ ∘ φ = id` near `1`, `φ ∘ ψ = id` near `0`, `φ` is continuous near `1`, `ψ`
is a holomorphic family at `0`, and along every family `γ` holomorphic at `w` with `γ w = 1`, the
map `φ ∘ γ` is analytic at `w` (`hca`), with derivative vanishing on the directions in which `γ`
is constant to first order (`hcd`). -/
variable [GrpObj A] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {φ : Points (R := ℂ) A.hom → V} {ψ : V → Points (R := ℂ) A.hom}
  (hφ1 : φ 1 = 0) (hψφ : ∀ᶠ x in 𝓝 1, ψ (φ x) = x) (hφψ : ∀ᶠ v in 𝓝 0, φ (ψ v) = v)
  (hφ : ∀ᶠ x in 𝓝 1, ContinuousAt φ x) (hψ : IsAnalyticFamilyAt ψ 0)
  (hca : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (γ : P → Points (R := ℂ) A.hom)
    (w : P), IsAnalyticFamilyAt γ w → γ w = 1 → AnalyticAt ℂ (fun z ↦ φ (γ z)) w)
  (hcd : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (γ : P → Points (R := ℂ) A.hom)
    (w : P), IsAnalyticFamilyAt γ w → γ w = 1 →
      ∀ v, IsFirstOrderConstAt γ w v → fderiv ℂ (fun z ↦ φ (γ z)) w v = 0)

include hφ1 hψφ hφψ hφ hψ hca hcd in
/-- For a holomorphic chart `(φ, ψ)` at the unit of a compact commutative `A(ℂ)`, the exponential
`chartExp` in the chart is a holomorphic immersion at every point. -/
theorem isAnalyticImmersionAt_chartExp [IsCommMonObj A] [CompactSpace (Points (R := ℂ) A.hom)]
    (z : V) :
    IsAnalyticImmersionAt (fun u ↦ (chartExp (fun v ↦ Additive.ofMul (ψ v)) u).toMul) z := by
  set ψ' : V → Additive (Points (R := ℂ) A.hom) := fun v ↦ Additive.ofMul (ψ v)
  set φ' : Additive (Points (R := ℂ) A.hom) → V := fun x ↦ φ x.toMul
  set e := chartExp ψ'
  have hψ1 : ψ 0 = 1 := by simpa [hφ1] using hψφ.self_of_nhds
  have hm := exists_norm_mul_sub_sub_le_of_chart hψ1 hφψ hφ hψ hca
  have hψ0 := hψ.continuousAt
  -- `φ ∘ e` has derivative the identity at `0`, over `ℂ`
  have hD : HasFDerivAt (fun u ↦ φ (e u).toMul) (ContinuousLinearMap.id ℂ V) 0 :=
    hasFDerivAt_φ_chartExp_of_hasFDerivAt (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm (u := 0)
      ((hasFDerivAt_id (𝕜 := ℂ) (0 : V)).congr_of_eventuallyEq
        (hφψ.mono fun q hq ↦ by simp [φ', ψ', hq]))
  -- near `0`, `e = ψ ∘ (φ ∘ e)` with `φ ∘ e` analytic, so `e` is holomorphic at `0`
  have han : IsAnalyticFamilyAt (fun u ↦ (e u).toMul) 0 := by
    have hg := analyticAt_φ_chartExp (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm
      (analyticAt_mul_of_chart hψ1 hψ hca)
    have hψe : IsAnalyticFamilyAt ψ (φ' (e 0)) := by simpa [φ', hφ1] using hψ
    refine (hψe.comp_analyticAt (g := fun u ↦ φ' (e u)) (q := 0) hg).congr ?_
    filter_upwards [eventually_ψ_φ_chartExp (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm] with u hu
    exact congrArg Additive.toMul hu
  -- `e` is constant to first order at `0` only in the direction `0`
  have him : IsAnalyticImmersionAt (fun u ↦ (e u).toMul) 0 :=
    isAnalyticImmersionAt_iff.2 ⟨han, fun v hv ↦ by
      simpa [hD.fderiv] using hcd V _ 0 han (by simp) v hv⟩
  -- translate by `e z`
  have hz : IsAnalyticImmersionAt (fun u ↦ (e z).toMul * (e u).toMul) (z - z) := by
    rw [sub_self]
    exact him.const_mul _
  have hF : (fun u ↦ (e u).toMul) = (fun u ↦ (e z).toMul * (e u).toMul) ∘ fun v ↦ v - z := by
    funext v
    simp only [Function.comp_apply]
    rw [← toMul_add, ← map_add, add_sub_cancel]
  rw [hF]
  exact hz.comp (c := fun v ↦ v - z) (by fun_prop) (by
    rw [fderiv_sub_const, fderiv_fun_id]
    exact fun _ _ h ↦ h)

include hφ1 hψφ hφψ hφ hψ hca hcd in
/-- **Uniformisation by a holomorphic chart.** Let `A` be a commutative group scheme over `Spec ℂ`
whose complex points are compact and divisible, and `(φ, ψ)` a holomorphic chart at the unit of
`A(ℂ)` with values in a complex normed space `V`: `φ 1 = 0`, `ψ ∘ φ = id` near `1`,
`φ ∘ ψ = id` near `0`, `φ` continuous near `1`, `ψ` a holomorphic family at `0`, and for every
family `γ` holomorphic at `w` with `γ w = 1`, `φ ∘ γ` analytic at `w` with derivative vanishing on
the directions in which `γ` is constant to first order. Then the exponential of `A(ℂ)` in the
chart, `chartExp ψ` with `ψ` read in the additive group `Additive A(ℂ)`, is a uniformisation of
`A` by `V`. -/
theorem isUniformization_chartExp [IsCommMonObj A] [CompactSpace (Points (R := ℂ) A.hom)]
    (hdiv : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun x : Points (R := ℂ) A.hom ↦ x ^ n) :
    IsUniformization (chartExp fun v ↦ Additive.ofMul (ψ v)) := by
  set ψ' : V → Additive (Points (R := ℂ) A.hom) := fun v ↦ Additive.ofMul (ψ v)
  set φ' : Additive (Points (R := ℂ) A.hom) → V := fun x ↦ φ x.toMul
  have hψ1 : ψ 0 = 1 := by simpa [hφ1] using hψφ.self_of_nhds
  have hm := exists_norm_mul_sub_sub_le_of_chart hψ1 hφψ hφ hψ hca
  have hψ0 := hψ.continuousAt
  refine isUniformization_complex_iff.2 ⟨fun x ↦ ?_,
    discreteTopology_ker_chartExp (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm,
    span_ker_chartExp_eq_top (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm,
    isAnalyticImmersionAt_chartExp hφ1 hψφ hφψ hφ hψ hca hcd, fun n γ hγ ↦ ?_⟩
  · -- the image has finite index `m`, so it contains the `m`-th powers, which are everything
    have := finiteIndex_range_chartExp (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm
    obtain ⟨y, hy : y ^ (chartExp ψ').range.index = x.toMul⟩ :=
      hdiv (chartExp ψ').range.index AddSubgroup.index_ne_zero x.toMul
    have hmem := (chartExp ψ').range.nsmul_index_mem (Additive.ofMul y)
    rw [← ofMul_pow, hy, ofMul_toMul] at hmem
    exact AddMonoidHom.mem_range.1 hmem
  · -- `φ ∘ γ` is complex differentiable at `0`, so `γ` factors through its derivative
    exact ⟨(fderiv ℂ (fun w ↦ φ (γ w).toMul) 0).toLinearMap,
      eq_chartExp_of_hasFDerivAt (𝕜 := ℂ) (φ := φ') (ψ := ψ') hφ1 hψφ hφ hψ0 hm
        (hca _ (fun w ↦ (γ w).toMul) 0 hγ (by simp)).differentiableAt.hasFDerivAt⟩

end Group

end Chart

end TauCeti.SchemePointTopology

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

/-- **Uniformisation of a complex abelian scheme by a chart.** Let `A` be an abelian scheme over
`Spec ℂ` and `c` an open partial homeomorphism of its complex points with a complex normed space
`V`, whose source contains the unit and whose inverse is a holomorphic family at `c 1`, such that
for every family `γ` holomorphic at `w` with `γ w = 1`, `c ∘ γ` is analytic at `w` (`hca`) with
derivative vanishing on the directions in which `γ` is constant to first order (`hcd`). Then `A`
is uniformised by `V`. -/
theorem exists_isUniformization_of_chart (A : AbelianScheme (Spec (.of ℂ))) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : OpenPartialHomeomorph (Points (R := ℂ) A.toOver.hom) V) (h1 : 1 ∈ c.source)
    (hsymm : IsAnalyticFamilyAt c.symm (c 1))
    (hca : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P]
      (γ : P → Points (R := ℂ) A.toOver.hom) (w : P), IsAnalyticFamilyAt γ w → γ w = 1 →
        AnalyticAt ℂ (fun z ↦ c (γ z)) w)
    (hcd : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P]
      (γ : P → Points (R := ℂ) A.toOver.hom) (w : P), IsAnalyticFamilyAt γ w → γ w = 1 →
        ∀ v, IsFirstOrderConstAt γ w v → fderiv ℂ (fun z ↦ c (γ z)) w v = 0) :
    ∃ e : V →+ Additive (Points (R := ℂ) A.toOver.hom), IsUniformization e := by
  have : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
  have hcont : Tendsto (fun v : V ↦ v + c 1) (𝓝 0) (𝓝 (c 1)) :=
    (continuous_id.add continuous_const).tendsto' 0 (c 1) (zero_add _)
  refine ⟨_, isUniformization_chartExp (φ := fun x ↦ c x - c 1) (ψ := fun v ↦ c.symm (v + c 1))
    (sub_self _) ?_ ?_ ?_ ?_ (fun P _ _ γ w hγ hγ1 ↦ (hca P γ w hγ hγ1).sub analyticAt_const)
    (fun P _ _ γ w hγ hγ1 v hv ↦ by rw [fderiv_sub_const]; exact hcd P γ w hγ hγ1 v hv)
    fun _ ↦ A.surjective_pow_points⟩
  · filter_upwards [c.open_source.mem_nhds h1] with x hx
    simp [c.left_inv hx]
  · filter_upwards [hcont.eventually (c.open_target.mem_nhds (c.map_source h1))] with v hv
    simp [c.right_inv hv]
  · filter_upwards [c.open_source.mem_nhds h1] with x hx
    exact (c.continuousAt hx).sub continuousAt_const
  · have h0 : IsAnalyticFamilyAt c.symm ((fun v : V ↦ v + c 1) 0) := by simpa using hsymm
    exact h0.comp_analyticAt (g := fun v ↦ v + c 1) (q := 0) (by fun_prop)

/-- **Uniformisation of a complex abelian scheme of relative dimension `g`.** An abelian scheme
over `Spec ℂ` that is smooth of relative dimension `g` is uniformised by `ℂᵍ`: the chart at the
unit given by étale coordinates
(`TauCeti.SchemePointTopology.exists_isEtaleCoordinates_openPartialHomeomorph`) satisfies the
hypotheses of `exists_isUniformization_of_chart`. -/
theorem exists_isUniformization_of_smoothOfRelativeDimension (A : AbelianScheme (Spec (.of ℂ)))
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    ∃ e : (Fin g → ℂ) →+ Additive (Points (R := ℂ) A.toOver.hom), IsUniformization e := by
  obtain ⟨U, z, c, -, h1, hc, hsymm⟩ :=
    exists_isEtaleCoordinates_openPartialHomeomorph (f := A.toOver.hom) g
      (1 : Points (R := ℂ) A.toOver.hom)
  have hU := (hc 1 h1).left
  have hcz : Set.EqOn c (fun p i ↦ p.val.sectionValue (z i)) c.source :=
    fun p hp ↦ funext (hc p hp).right
  obtain ⟨e, he⟩ := A.exists_isUniformization_of_chart c h1 (hsymm _ (c.map_source h1))
    (fun P _ _ γ w hγ hγ1 ↦
      hγ.analyticAt_comp_of_eqOn_sectionValue_pi c.open_source (hγ1 ▸ h1) (hγ1 ▸ hU) hcz)
    fun P _ _ γ w hγ hγ1 v hv ↦ by
      -- near `w`, the chart along `γ` is the tuple of values of the `z i`
      have hev : (fun p ↦ c (γ p)) =ᶠ[𝓝 w] fun p i ↦ (γ p).val.sectionValue (z i) :=
        (hcz.eventuallyEq_of_mem (c.open_source.mem_nhds (hγ1 ▸ h1))).comp_tendsto
          hγ.continuousAt
      rw [hev.fderiv_eq, fderiv_pi fun i ↦
        (isAnalyticFamilyAt_iff.mp hγ U (hγ1 ▸ hU) (z i)).differentiableAt]
      exact funext fun i ↦ isFirstOrderConstAt_iff.1 hv U (hγ1 ▸ hU) (z i)
  exact ⟨_, he.comp_continuousLinearEquiv
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) Equiv.ulift.symm)⟩

/-- **Uniformisation of complex abelian schemes.** Every abelian scheme `A` over `Spec ℂ` is
uniformised by `ℂᵍ`, for `g` the relative dimension of `A`. -/
theorem exists_isUniformization (A : AbelianScheme (Spec (.of ℂ))) :
    ∃ e : (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) →+
      Additive (Points (R := ℂ) A.toOver.hom), IsUniformization e :=
  A.exists_isUniformization_of_smoothOfRelativeDimension _

/-- **The dimension of a uniformising space.** A complex normed space that uniformises an abelian
scheme over `Spec ℂ`, smooth of relative dimension `g`, has complex dimension `g`. -/
theorem finrank_eq_of_isUniformization (A : AbelianScheme (Spec (.of ℂ))) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}
    (he : IsUniformization e) : Module.finrank ℂ V = g := by
  obtain ⟨u, hu⟩ := A.exists_isUniformization_of_smoothOfRelativeDimension g
  rw [hu.finrank_eq he, Module.finrank_fin_fun]


/-- A complex normed space that uniformises an abelian scheme over `Spec ℂ` is finite-dimensional:
it is isomorphic to the space `ℂᵍ` of
`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isUniformization`. -/
theorem finiteDimensional_of_isUniformization (A : AbelianScheme (Spec (.of ℂ))) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}
    (he : IsUniformization e) : FiniteDimensional ℂ V := by
  obtain ⟨e', he'⟩ := A.exists_isUniformization
  obtain ⟨F, -⟩ := he.exists_linearEquiv he'
  exact F.finiteDimensional

end TauCeti.AlgebraicGeometry.AbelianScheme
