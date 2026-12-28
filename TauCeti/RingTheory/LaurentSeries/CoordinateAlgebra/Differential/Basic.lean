/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
import TauCeti.Topology.Algebra.Nonarchimedean.SubmodulesBasis

/-!
# Continuous differentials of the coordinate algebra of Laurent tuples

Let `A = lim_N A_N`, `A_N = k[q_(i,j) : j ≥ -N]`, be the coordinate algebra of the `ι`-tuples of
Laurent series (`TauCeti.LaurentCoordinateAlgebra`). Its algebraic Kähler differentials do not take
the topology into account: a compatible sequence of polynomials is in general an infinite sum of
monomials, and its differential should be the corresponding infinite sum. This file constructs the
module of continuous differentials

`Ω_cont = lim_N Ω[A_N⁄k]`

(`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential`). Since `Ω[A_N⁄k]` is free on the
differentials `dq_(i,j)` with `j ≥ -N`, an element of the limit is a formal sum
`ξ = ∑ f_(i,j) dq_(i,j)` with coefficients in `A` such that, for every `N`, only finitely many
`f_(i,j)` with `j ≥ -N` are nonzero in the stage `N`. There is no condition on the coefficients with
`j → -∞`. We take these families of coefficients as the definition. The topology is the
inverse-limit topology: a neighbourhood basis of zero is given by the submodules of the `ξ` whose
coefficients `f_(i,j)` with `j ≥ -N` vanish in the stage `N`. For it `Ω_cont` is a complete
Hausdorff topological `A`-module, and `ξ` is the sum of the convergent series
`∑ f_(i,j) dq_(i,j)`.

**The differential.** The derivation of the polynomials in the coordinates extends to a continuous
derivation `d : A → Ω_cont` (`TauCeti.LaurentCoordinateAlgebra.d`). Its coefficients are the partial
derivatives, which are computed in the stages.

**Maps out of `Ω_cont`.** Let `σ` be a ring homomorphism from `A` to a ring `S`, and `M` a complete
Hausdorff linearly topologized `S`-module, on which `σ f` is uniformly small when `f` is. Then
elements `m (i,j)` of `M` which tend to zero as `j → -∞`, uniformly in `i`, define a continuous
semilinear map `∑ f_(i,j) dq_(i,j) ↦ ∑ σ (f_(i,j)) • m (i,j)`
(`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.lift`), the only continuous one with
`dq_(i,j) ↦ m (i,j)`. The ring `S` need not be commutative. The hypothesis on `σ` holds for a
continuous homomorphism from `A` to the center of an algebra `M = S` whose topology is defined by
left ideals (`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.centerLift`).

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential`: the module of continuous differentials,
  with its coefficients `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.coeff`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.lift`: the semilinear map with prescribed
  values on the differentials of the coordinates.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.centerLift`: the case of coefficients in
  the center of an algebra.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.mapCoeff`: the action of a continuous
  linear map on the coefficients.
* `TauCeti.LaurentCoordinateAlgebra.d`: the differential, a continuous derivation.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.ofKaehler`: the map from the algebraic to
  the continuous differentials.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.hasSum_coeff_smul_d_coord`: the expansion
  `ξ = ∑ f_(i,j) dq_(i,j)`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.linearMap_ext_of_continuous`: a
  continuous semilinear map is determined by its values on the `dq_(i,j)`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.inductionOn`: induction for closed
  conditions, starting with the `dq_(i,j)`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.denseRange_ofKaehler`: the algebraic
  differentials are dense in the continuous ones.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.tendsto_lift`,
  `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.continuous_lift_uncurry`: the lift depends
  continuously on parameters.
* `TauCeti.LaurentCoordinateAlgebra.proj_coeff_d`: the coefficients of `d x` in the stage `N` are
  the partial derivatives of the image of `x` in that stage.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.lift_d_coord`: the values of the lift on
  the `dq_(i,j)`.
* `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.lift_d`: a continuous derivation `D` of
  the coordinate algebra factors through `d`, as the lift with the values `D q_(i,j)` on the
  `dq_(i,j)`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, where the differentials of the center of the completed enveloping algebra at the
  critical level are mapped to outer derivations.
-/

public section

noncomputable section

open Filter MvPolynomial Topology Uniformity
open scoped KaehlerDifferential

namespace TauCeti.LaurentCoordinateAlgebra

variable {ι k : Type*} [CommRing k]

local notation "𝒜" => LaurentCoordinateAlgebra ι k

/-! ### The module of continuous differentials -/

variable (ι k) in
/-- The families of coefficients `f_(i,j)` in the coordinate algebra such that, for every `N`, only
finitely many `f_(i,j)` with `j ≥ -N` are nonzero in the stage `N`. -/
def completedDifferentialSubmodule : Submodule 𝒜 (ι × ℤ → 𝒜) where
  carrier := {f | ∀ N : ℕ, {p : ι × ℤ | -(N : ℤ) ≤ p.2 ∧ proj N (f p) ≠ 0}.Finite}
  zero_mem' N := by simp
  add_mem' {f g} hf hg N := ((hf N).union (hg N)).subset fun p ⟨hp, hfg⟩ ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
    exact hfg (by simp [h.1 hp, h.2 hp])
  smul_mem' a f hf N := (hf N).subset fun p ⟨hp, hfp⟩ ↦
    ⟨hp, fun h ↦ hfp (by simp [h])⟩

theorem mem_completedDifferentialSubmodule {f : ι × ℤ → 𝒜} :
    f ∈ completedDifferentialSubmodule ι k ↔
      ∀ N : ℕ, {p : ι × ℤ | -(N : ℤ) ≤ p.2 ∧ proj N (f p) ≠ 0}.Finite :=
  Iff.rfl

variable (ι k) in
/-- **The module of continuous differentials** `lim_N Ω[A_N⁄k]` of the coordinate algebra
`A = lim_N A_N` of the `ι`-tuples of Laurent series, as the module of the formal sums
`∑ f_(i,j) dq_(i,j)` with coefficients in `A` such that, for every `N`, only finitely many `f_(i,j)`
with `j ≥ -N` are nonzero in `A_N`. It is a type of its own, not a subtype, since its topology is
finer than that of the convergence of all coefficients. -/
def CompletedDifferential : Type _ :=
  completedDifferentialSubmodule ι k

namespace CompletedDifferential

local notation "Ω" => CompletedDifferential ι k

instance : AddCommGroup Ω :=
  inferInstanceAs (AddCommGroup (completedDifferentialSubmodule ι k))

instance : Module 𝒜 Ω :=
  inferInstanceAs (Module 𝒜 (completedDifferentialSubmodule ι k))

instance : Module k Ω :=
  inferInstanceAs (Module k (completedDifferentialSubmodule ι k))

instance : IsScalarTower k 𝒜 Ω :=
  inferInstanceAs (IsScalarTower k 𝒜 (completedDifferentialSubmodule ι k))

/-- The coefficient `f_(i,j)` of `ξ = ∑ f_(i,j) dq_(i,j)`. -/
def coeff (p : ι × ℤ) : Ω →ₗ[𝒜] 𝒜 :=
  LinearMap.proj p ∘ₗ (completedDifferentialSubmodule ι k).subtype

/-- The continuous differential with a given family of coefficients. -/
def ofCoeff (f : ι × ℤ → 𝒜) (hf : f ∈ completedDifferentialSubmodule ι k) : Ω :=
  ⟨f, hf⟩

@[simp]
theorem coeff_ofCoeff {f : ι × ℤ → 𝒜} (hf : f ∈ completedDifferentialSubmodule ι k)
    (p : ι × ℤ) : coeff p (ofCoeff f hf) = f p :=
  (rfl)

@[ext]
theorem ext {ξ η : Ω} (h : ∀ p, coeff p ξ = coeff p η) : ξ = η :=
  Subtype.ext (funext h)

/-- In the stage `N`, only finitely many coefficients `f_(i,j)` with `j ≥ -N` are nonzero. -/
theorem finite_setOf_proj_coeff_ne_zero (ξ : Ω) (N : ℕ) :
    {p : ι × ℤ | -(N : ℤ) ≤ p.2 ∧ proj N (coeff p ξ) ≠ 0}.Finite :=
  mem_completedDifferentialSubmodule.1 ξ.property N

/-! ### The topology -/

variable (ι k) in
/-- The submodule of the continuous differentials which vanish in the stage `N`: those whose
coefficients `f_(i,j)` with `j ≥ -N` vanish in the stage `N`. -/
def stageKer (N : ℕ) : Submodule 𝒜 Ω where
  carrier := {ξ | ∀ p : ι × ℤ, -(N : ℤ) ≤ p.2 → proj N (coeff p ξ) = 0}
  zero_mem' p _ := by simp
  add_mem' hξ hη p hp := by simp [hξ p hp, hη p hp]
  smul_mem' a ξ hξ p hp := by simp [hξ p hp]

@[simp]
theorem mem_stageKer {N : ℕ} {ξ : Ω} :
    ξ ∈ stageKer ι k N ↔ ∀ p : ι × ℤ, -(N : ℤ) ≤ p.2 → proj N (coeff p ξ) = 0 :=
  Iff.rfl

variable (ι k) in
/-- The submodules of the differentials which vanish in the stage `N` decrease with `N`. -/
theorem stageKer_antitone : Antitone (stageKer ι k) := fun N M h _ hξ ↦
  mem_stageKer.2 fun p hp ↦ proj_eq_zero_of_le h (mem_stageKer.1 hξ p (by omega))

/-- The multiples of a differential by the functions which vanish in the stage `N` vanish in the
stage `N`. -/
theorem smul_mem_stageKer {N : ℕ} {f : 𝒜} (hf : proj N f = 0) (ξ : Ω) :
    f • ξ ∈ stageKer ι k N :=
  mem_stageKer.2 fun p _ ↦ by simp [hf]

variable (ι k) in
/-- The submodules of the differentials which vanish in a stage define a module topology. -/
theorem submodulesBasis_stageKer : SubmodulesBasis (stageKer ι k) where
  inter N M := ⟨max N M, le_inf (stageKer_antitone ι k (le_max_left N M))
    (stageKer_antitone ι k (le_max_right N M))⟩
  smul ξ N := hasBasis_nhds_zero.mem_iff.2
    ⟨N, trivial, fun _ hf ↦ smul_mem_stageKer hf ξ⟩

/-- The inverse-limit topology on the continuous differentials. -/
instance : TopologicalSpace Ω :=
  (submodulesBasis_stageKer ι k).topology

instance : IsTopologicalAddGroup Ω :=
  (submodulesBasis_stageKer ι k).toModuleFilterBasis.toAddGroupFilterBasis.isTopologicalAddGroup

instance : ContinuousSMul 𝒜 Ω :=
  (submodulesBasis_stageKer ι k).toModuleFilterBasis.continuousSMul

/-- The differentials which vanish in the stage `N`, for varying `N`, form a basis of neighbourhoods
of zero. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : Ω)).HasBasis (fun _ : ℕ ↦ True) fun N ↦ (stageKer ι k N : Set Ω) :=
  (submodulesBasis_stageKer ι k).hasBasis_nhds_zero

instance : IsLinearTopology 𝒜 Ω :=
  .mk_of_hasBasis 𝒜 hasBasis_nhds_zero

instance : ContinuousConstSMul k Ω :=
  IsLinearTopology.continuousConstSMul_of_isScalarTower k 𝒜 Ω

instance : UniformSpace Ω :=
  IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup Ω :=
  isUniformAddGroup_of_addCommGroup

/-- The coefficients are continuous. -/
@[fun_prop]
theorem continuous_coeff (p : ι × ℤ) : Continuous (coeff (k := k) p) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero,
    hasBasis_nhds_zero.tendsto_iff LaurentCoordinateAlgebra.hasBasis_nhds_zero]
  refine fun N _ ↦ ⟨max N p.2.natAbs, trivial, fun ξ hξ ↦ ?_⟩
  exact proj_eq_zero_of_le (le_max_left _ _) (mem_stageKer.1 hξ p (by omega))

instance : T2Space Ω :=
  .of_injective_continuous (f := fun ξ p ↦ coeff p ξ) (fun _ _ h ↦ ext (congrFun h))
    (continuous_pi continuous_coeff)

/-- The module of continuous differentials is complete. -/
instance : CompleteSpace Ω := by
  have : (𝓤 Ω).IsCountablyGenerated :=
    have : (𝓝 (0 : Ω)).IsCountablyGenerated := hasBasis_nhds_zero.isCountablyGenerated
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- the coefficients converge
  have hcoeff (p : ι × ℤ) : UniformContinuous (coeff (k := k) p) :=
    uniformContinuous_addMonoidHom_of_continuous (continuous_coeff p)
  choose f hf using fun p ↦ cauchySeq_tendsto_of_complete ((hcoeff p).comp_cauchySeq hu)
  -- the limits of the coefficients agree in the stage `N` with those of a term of the sequence
  have key (N : ℕ) : ∃ n₀, ∀ n ≥ n₀, ∀ p : ι × ℤ, -(N : ℤ) ≤ p.2 →
      proj N (f p) = proj N (coeff p (u n)) := by
    obtain ⟨n₀, hn₀⟩ := hasBasis_nhds_zero.uniformity_of_nhds_zero.cauchySeq_iff.1 hu N trivial
    refine ⟨n₀, fun n hn p hp ↦ ?_⟩
    have hmem : ∀ᶠ m in atTop, coeff p (u m) - f p ∈ {x : 𝒜 | proj N x = 0} :=
      (tendsto_sub_nhds_zero_iff.2 (hf p)).eventually
        (LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_of_mem trivial)
    obtain ⟨m, hm, hmn⟩ := (hmem.and (eventually_ge_atTop n₀)).exists
    have h₁ : proj N (coeff p (u m)) = proj N (f p) := by simpa [sub_eq_zero] using hm
    have h₂ := mem_stageKer.1 (hn₀ n hn m hmn) p hp
    rw [map_sub, map_sub, sub_eq_zero] at h₂
    rw [← h₁, h₂]
  refine ⟨ofCoeff f (mem_completedDifferentialSubmodule.2 fun N ↦ ?_), ?_⟩
  · obtain ⟨n₀, hn₀⟩ := key N
    refine (finite_setOf_proj_coeff_ne_zero (u n₀) N).subset fun p ⟨hp, hfp⟩ ↦ ⟨hp, ?_⟩
    rwa [← hn₀ n₀ le_rfl p hp]
  · refine tendsto_sub_nhds_zero_iff.1 (hasBasis_nhds_zero.tendsto_right_iff.2 fun N _ ↦ ?_)
    obtain ⟨n₀, hn₀⟩ := key N
    exact eventually_atTop.2 ⟨n₀, fun n hn ↦ mem_stageKer.2 fun p hp ↦ by simp [hn₀ n hn p hp]⟩

/-- Multiplication of continuous differentials by `f` is uniformly small when `f` is small. -/
theorem exists_nat_forall_smul_mem_of_mem_nhds_zero {U : Set Ω} (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 → ∀ ξ : Ω, f • ξ ∈ U := by
  obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero.mem_iff.1 hU
  exact ⟨N, fun f hf ξ ↦ hN (smul_mem_stageKer hf ξ)⟩

/-! ### Maps acting on the coefficients -/

/-- The action `∑ f_(i,j) dq_(i,j) ↦ ∑ φ (f_(i,j)) dq_(i,j)` of a continuous linear map `φ` on the
coefficients of a continuous differential. -/
def mapCoeff (φ : 𝒜 →L[k] 𝒜) : Ω →ₗ[k] Ω where
  toFun ξ := ofCoeff (fun p ↦ φ (coeff p ξ)) <| mem_completedDifferentialSubmodule.2 fun N ↦ by
    obtain ⟨M, -, hM⟩ := (LaurentCoordinateAlgebra.hasBasis_nhds_zero.tendsto_iff
      LaurentCoordinateAlgebra.hasBasis_nhds_zero).1 (φ.continuous.tendsto' 0 0 (map_zero φ))
      N trivial
    refine (finite_setOf_proj_coeff_ne_zero ξ (max M N)).subset fun p ⟨hp, hφ⟩ ↦
      ⟨by omega, fun h ↦ hφ (hM _ (proj_eq_zero_of_le (le_max_left _ _) h))⟩
  map_add' ξ η := ext fun p ↦ by simp
  map_smul' r ξ := ext fun p ↦ by
    simp only [coeff_ofCoeff, RingHom.id_apply, ← algebraMap_smul 𝒜 r, map_smul]
    simp only [algebraMap_smul, map_smul]

@[simp]
theorem coeff_mapCoeff (φ : 𝒜 →L[k] 𝒜) (ξ : Ω) (p : ι × ℤ) :
    coeff p (mapCoeff φ ξ) = φ (coeff p ξ) :=
  coeff_ofCoeff _ p

/-- The action on the coefficients is jointly continuous in the differential and in a parameter, if
this holds for the linear maps. -/
theorem continuous_mapCoeff_uncurry {T : Type*} [TopologicalSpace T] {φ : T → 𝒜 →L[k] 𝒜}
    (hφ : Continuous fun y : T × 𝒜 ↦ φ y.1 y.2) :
    Continuous fun y : T × Ω ↦ mapCoeff (φ y.1) y.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, ξ₀⟩ ↦ tendsto_sub_nhds_zero_iff.1 <|
    hasBasis_nhds_zero.tendsto_right_iff.2 fun N _ ↦ ?_
  have h₀ := hφ.tendsto (t₀, 0)
  rw [nhds_prod_eq, map_zero] at h₀
  obtain ⟨V, hV, W, hW, hVW⟩ :=
    mem_prod_iff.1 (h₀ (LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_of_mem (i := N) trivial))
  obtain ⟨M, -, hM⟩ := LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_iff.1 hW
  have hsmall {t : T} (ht : t ∈ V) {f : 𝒜} (hf : proj (max M N) f = 0) : proj N (φ t f) = 0 :=
    hVW (Set.mk_mem_prod ht (hM (proj_eq_zero_of_le (le_max_left _ _) hf)))
  -- only finitely many coefficients of `ξ₀` do not vanish in the stage `max M N`
  have hfin : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ {p : ι × ℤ | -((max M N : ℕ) : ℤ) ≤ p.2 ∧
      proj (max M N) (coeff p ξ₀) ≠ 0}, proj N (φ t (coeff p ξ₀) - φ t₀ (coeff p ξ₀)) = 0 :=
    (eventually_all_finite (finite_setOf_proj_coeff_ne_zero ξ₀ _)).2 fun p _ ↦
      tendsto_sub_nhds_zero_iff.2 ((hφ.comp (.prodMk_left (coeff p ξ₀))).tendsto t₀)
        (LaurentCoordinateAlgebra.hasBasis_nhds_zero.mem_of_mem trivial)
  have hξ : ∀ᶠ ξ in 𝓝 ξ₀, ξ - ξ₀ ∈ stageKer ι k (max M N) :=
    tendsto_sub_nhds_zero_iff.2 tendsto_id (hasBasis_nhds_zero.mem_of_mem trivial)
  rw [nhds_prod_eq]
  filter_upwards [(hfin.and hV).prod_mk hξ] with ⟨t, ξ⟩ ⟨⟨ht, htV⟩, hξ⟩
  refine mem_stageKer.2 fun p hp ↦ ?_
  have hsub := hsmall htV (mem_stageKer.1 hξ p (by omega))
  have hdiff : proj N (φ t (coeff p ξ₀) - φ t₀ (coeff p ξ₀)) = 0 := by
    by_cases h : proj (max M N) (coeff p ξ₀) = 0
    · rw [map_sub, hsmall htV h, hsmall (mem_of_mem_nhds hV) h, sub_zero]
    · exact ht p ⟨by omega, h⟩
  simp only [map_sub, coeff_mapCoeff] at hsub hdiff ⊢
  rw [← sub_add_sub_cancel, hsub, hdiff, add_zero]

/-! ### Semilinear maps out of the continuous differentials -/

section Lift

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

/-- A term of the series defining the lift lies in `U` unless it is one of the finitely many with
index `j ≥ -N` and nonzero coefficient in the stage `N`. -/
private theorem smul_mem_of_not_mem {σ : 𝒜 →+* S} {U : Submodule S M} {N : ℕ}
    (hσ : ∀ f : 𝒜, proj N f = 0 → ∀ x : M, σ f • x ∈ U) {m : ι × ℤ → M}
    (hm : ∀ p : ι × ℤ, p.2 < -(N : ℤ) → m p ∈ U) {ξ : Ω} {p : ι × ℤ}
    (h : ¬(-(N : ℤ) ≤ p.2 ∧ proj N (coeff p ξ) ≠ 0)) : σ (coeff p ξ) • m p ∈ U := by
  by_cases hp : -(N : ℤ) ≤ p.2
  · exact hσ _ (by_contra fun h' ↦ h ⟨hp, h'⟩) _
  · exact U.smul_mem _ (hm p (not_le.1 hp))

variable [UniformSpace M]

/-- For a neighbourhood `U` of zero, there is an index `N` for which the functions vanishing in the
stage `N` map `M` into `U`, and the prescribed values of index `j < -N` lie in `U`. -/
private theorem exists_nat_forall_smul_mem {σ : 𝒜 →+* S}
    (hσ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 → ∀ x : M, σ f • x ∈ U)
    {m : ι × ℤ → M} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0)) {U : Set M} (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, (∀ f : 𝒜, proj N f = 0 → ∀ x : M, σ f • x ∈ U) ∧
      ∀ p : ι × ℤ, p.2 < -(N : ℤ) → m p ∈ U := by
  obtain ⟨N₁, h₁⟩ := hσ U hU
  obtain ⟨N₂, -, h₂⟩ := (atBot_basis_Iio_neg_natCast.comap _).tendsto_left_iff.1 hm U hU
  exact ⟨max N₁ N₂, fun f hf ↦ h₁ f (proj_eq_zero_of_le (le_max_left _ _) hf),
    fun p hp ↦ h₂ (by rw [Set.mem_preimage, Set.mem_Iio]; omega)⟩

variable [IsUniformAddGroup M] [IsLinearTopology S M] [CompleteSpace M]

/-- The series defining the semilinear map with the values `m (i,j)` on the `dq_(i,j)`
converges. -/
private theorem summable_smul (σ : 𝒜 →+* S)
    (hσ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 → ∀ x : M, σ f • x ∈ U)
    {m : ι × ℤ → M} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0)) (ξ : Ω) :
    Summable fun p ↦ σ (coeff p ξ) • m p := by
  have := IsLinearTopology.nonarchimedeanAddGroup S (M := M)
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  refine (IsLinearTopology.hasBasis_submodule S).tendsto_right_iff.2 fun U hU ↦ ?_
  obtain ⟨N, h₁, h₂⟩ := exists_nat_forall_smul_mem hσ hm hU
  exact (finite_setOf_proj_coeff_ne_zero ξ N).subset fun p hp ↦
    by_contra fun h ↦ hp (smul_mem_of_not_mem h₁ h₂ h)

variable [T2Space M]

/-- **Semilinear maps out of the continuous differentials.** Let `σ : A → S` be a ring homomorphism
and `M` a complete Hausdorff linearly topologized `S`-module, on which `σ f` is uniformly small when
`f` is small. Elements `m (i,j)` of `M` which tend to zero as `j → -∞`, uniformly in `i`, define the
semilinear map `∑ f_(i,j) dq_(i,j) ↦ ∑ σ (f_(i,j)) • m (i,j)`. -/
def lift (σ : 𝒜 →+* S)
    (hσ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 → ∀ x : M, σ f • x ∈ U)
    (m : ι × ℤ → M) (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0)) : Ω →ₛₗ[σ] M where
  toFun ξ := ∑' p, σ (coeff p ξ) • m p
  map_add' ξ η := by
    simpa only [map_add, add_smul] using
      (summable_smul σ hσ hm ξ).tsum_add (summable_smul σ hσ hm η)
  map_smul' f ξ := by
    have := IsLinearTopology.continuousConstSMul S M
    simpa only [map_smul, smul_eq_mul, map_mul, mul_smul] using
      (summable_smul σ hσ hm ξ).tsum_const_smul (σ f)

variable {σ : LaurentCoordinateAlgebra ι k →+* S}
  (hσ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f : LaurentCoordinateAlgebra ι k,
    proj N f = 0 → ∀ x : M, σ f • x ∈ U)
  {m : ι × ℤ → M} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0))

/-- The value of the lift is the sum of the series `∑ σ (f_(i,j)) • m (i,j)`. -/
theorem hasSum_lift (ξ : Ω) : HasSum (fun p ↦ σ (coeff p ξ) • m p) (lift σ hσ m hm ξ) :=
  (summable_smul σ hσ hm ξ).hasSum

variable {T : Type*} {l : Filter T} {m' : T → ι × ℤ → M}

/-- **The lift depends continuously on parameters.** Let the prescribed values `m' t (i,j)` depend
on a parameter `t`. If they tend to zero as `j → -∞` uniformly in `i` and in `t` along a filter `l`,
and tend to `m (i,j)` along `l` for each `(i,j)`, then the lift with the values `m' t` at `ξ` tends
to the lift with the values `m` at `ξ₀`, as `t` tends to `l` and `ξ` to `ξ₀`. -/
theorem tendsto_lift (hm' : ∀ t, Tendsto (m' t) (comap Prod.snd atBot) (𝓝 0))
    (hunif : Tendsto (fun y : (ι × ℤ) × T ↦ m' y.2 y.1) (comap Prod.snd atBot ×ˢ l) (𝓝 0))
    (hlim : ∀ p, Tendsto (m' · p) l (𝓝 (m p))) (ξ₀ : Ω) :
    Tendsto (fun y : T × Ω ↦ lift σ hσ (m' y.1) (hm' y.1) y.2) (l ×ˢ 𝓝 ξ₀)
      (𝓝 (lift σ hσ m hm ξ₀)) := by
  refine tendsto_sub_nhds_zero_iff.1 <|
    (IsLinearTopology.hasBasis_open_submodule S).tendsto_right_iff.2 fun U hU ↦ ?_
  have hU₀ : (U : Set M) ∈ 𝓝 0 := hU.mem_nhds U.zero_mem
  have hUc : IsClosed (U : Set M) := U.toAddSubgroup.isClosed_of_isOpen hU
  obtain ⟨N₁, h₁, h₂⟩ := exists_nat_forall_smul_mem hσ hm hU₀
  obtain ⟨P, hP, V, hV, hPV⟩ := mem_prod_iff.1 (hunif hU₀)
  obtain ⟨N₂, -, h₃⟩ := (atBot_basis_Iio_neg_natCast.comap Prod.snd).mem_iff.1 hP
  have hσN {N : ℕ} (hN : N₁ ≤ N) (f : 𝒜) (hf : proj N f = 0) (x : M) : σ f • x ∈ U :=
    h₁ f (proj_eq_zero_of_le hN hf) x
  -- only finitely many terms of `ξ₀` are not controlled by the coefficient or by the index
  have hfin : ∀ᶠ t in l, ∀ p ∈ {p : ι × ℤ | -((max N₁ N₂ : ℕ) : ℤ) ≤ p.2 ∧
      proj (max N₁ N₂) (coeff p ξ₀) ≠ 0}, m' t p - m p ∈ U :=
    (eventually_all_finite (finite_setOf_proj_coeff_ne_zero ξ₀ _)).2 fun p _ ↦
      tendsto_sub_nhds_zero_iff.2 (hlim p) hU₀
  have hξ : ∀ᶠ ξ in 𝓝 ξ₀, ξ - ξ₀ ∈ stageKer ι k (max N₁ N₂) :=
    tendsto_sub_nhds_zero_iff.2 tendsto_id (hasBasis_nhds_zero.mem_of_mem trivial)
  filter_upwards [(hfin.and hV).prod_mk hξ] with ⟨t, ξ⟩ ⟨⟨ht, htV⟩, hξ⟩
  have hm't (p : ι × ℤ) (hp : p.2 < -((max N₁ N₂ : ℕ) : ℤ)) : m' t p ∈ U :=
    hPV (Set.mk_mem_prod (h₃ (by rw [Set.mem_preimage, Set.mem_Iio]; omega)) htV)
  rw [← sub_add_sub_cancel _ (lift σ hσ (m' t) (hm' t) ξ₀), ← map_sub]
  refine U.add_mem ?_ ?_
  · exact (hasSum_lift hσ (hm' t) _).mem hUc fun p ↦
      smul_mem_of_not_mem (hσN (le_max_left _ _)) hm't fun h ↦ h.2 (mem_stageKer.1 hξ p h.1)
  · refine ((hasSum_lift hσ (hm' t) ξ₀).sub (hasSum_lift hσ hm ξ₀)).mem hUc fun p ↦ ?_
    rw [← smul_sub]
    by_cases hp : -((max N₁ N₂ : ℕ) : ℤ) ≤ p.2 ∧ proj (max N₁ N₂) (coeff p ξ₀) ≠ 0
    · exact U.smul_mem _ (ht p hp)
    · exact smul_mem_of_not_mem (m := fun p ↦ m' t p - m p) (hσN (le_max_left _ _))
        (fun p hp ↦ U.sub_mem (hm't p hp) (h₂ p (by omega))) hp

/-- **The lift is jointly continuous** in the differential and in a parameter `t`, if the prescribed
values `m' t (i,j)` are continuous in `t` and tend to zero as `j → -∞`, uniformly in `i` and locally
uniformly in `t`. -/
theorem continuous_lift_uncurry [TopologicalSpace T]
    (hm' : ∀ t, Tendsto (m' t) (comap Prod.snd atBot) (𝓝 0))
    (hunif : ∀ t, Tendsto (fun y : (ι × ℤ) × T ↦ m' y.2 y.1) (comap Prod.snd atBot ×ˢ 𝓝 t) (𝓝 0))
    (hcont : ∀ p, Continuous (m' · p)) :
    Continuous fun y : T × Ω ↦ lift σ hσ (m' y.1) (hm' y.1) y.2 :=
  continuous_iff_continuousAt.2 fun ⟨t, ξ⟩ ↦ by
    rw [ContinuousAt, nhds_prod_eq]
    exact tendsto_lift hσ (hm' t) hm' (hunif t) (fun p ↦ (hcont p).tendsto t) ξ

/-- The lift is continuous. -/
theorem continuous_lift : Continuous (lift σ hσ m hm) :=
  (continuous_lift_uncurry (T := Unit) hσ (fun _ ↦ hm) (fun _ ↦ hm.comp tendsto_fst)
    fun _ ↦ continuous_const).comp (.prodMk_right ())

end Lift

end CompletedDifferential

/-! ### The differential -/

local notation "Ω" => CompletedDifferential ι k

open CompletedDifferential

open Classical in
/-- The differential `dq_(i,j)`, given by its coefficients. -/
private def dCoord (p : ι × ℤ) : Ω :=
  ofCoeff (Pi.single p 1) <| mem_completedDifferentialSubmodule.2 fun N ↦
    (Set.finite_singleton p).subset fun q ⟨_, hq⟩ ↦ by
      by_contra h
      exact hq (by rw [Pi.single_eq_of_ne h, map_zero])

private theorem coeff_dCoord (p q : ι × ℤ) [Decidable (p = q)] :
    coeff p (dCoord (k := k) q) = if p = q then 1 else 0 := by
  classical
  rw [dCoord, coeff_ofCoeff]
  split_ifs with h
  · rw [h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]

section Polynomial

/-- The polynomials act on the continuous differentials through the coordinate algebra. -/
private abbrev mvPolynomialModule : Module (MvPolynomial (ι × ℤ) k) Ω :=
  .compHom _ (ofMvPolynomial ι k).toRingHom

attribute [local instance] mvPolynomialModule

private theorem mvPolynomial_smul (f : MvPolynomial (ι × ℤ) k) (ξ : Ω) :
    f • ξ = ofMvPolynomial ι k f • ξ :=
  rfl

private theorem isScalarTower_mvPolynomial : IsScalarTower k (MvPolynomial (ι × ℤ) k) Ω :=
  .of_algebraMap_smul fun c ξ ↦ by rw [mvPolynomial_smul, AlgHom.commutes, algebraMap_smul]

attribute [local instance] isScalarTower_mvPolynomial

/-- The derivation of the polynomial algebra with values in the continuous differentials, as a
linear map. -/
private def dPoly : MvPolynomial (ι × ℤ) k →ₗ[k] Ω :=
  (mkDerivation k dCoord).toLinearMap

private theorem coe_dPoly : ⇑(dPoly (ι := ι) (k := k)) = mkDerivation k dCoord :=
  rfl

private theorem dPoly_X (p : ι × ℤ) : dPoly (k := k) (X p) = dCoord p := by
  rw [coe_dPoly, mkDerivation_X]

private theorem dPoly_mul (f g : MvPolynomial (ι × ℤ) k) :
    dPoly (f * g) = ofMvPolynomial ι k f • dPoly g + ofMvPolynomial ι k g • dPoly f := by
  rw [coe_dPoly, Derivation.leibniz, mvPolynomial_smul, mvPolynomial_smul]

end Polynomial

private theorem dPoly_mem_stageKer {N : ℕ} {f : MvPolynomial (ι × ℤ) k}
    (hf : proj N (ofMvPolynomial ι k f) = 0) : dPoly f ∈ stageKer ι k N := by
  classical
  rw [proj_ofMvPolynomial_eq_zero_iff] at hf
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f g _ _ hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | smul g f hf' hf =>
    rw [smul_eq_mul, dPoly_mul]
    exact add_mem (Submodule.smul_mem _ _ hf)
      (smul_mem_stageKer (proj_ofMvPolynomial_eq_zero_iff.2 hf') _)
  | mem f hf' =>
    obtain ⟨p, hp, rfl⟩ := hf'
    rw [dPoly_X]
    refine mem_stageKer.2 fun q hq ↦ ?_
    have : q ≠ p := by
      rintro rfl
      exact absurd hq (not_le.2 hp)
    rw [coeff_dCoord, ite_eq_right this, map_zero]

private theorem exists_nat_forall_dPoly_mem {U : Set Ω} (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ f, proj N (ofMvPolynomial ι k f) = 0 → dPoly f ∈ U := by
  obtain ⟨N, -, hN⟩ := CompletedDifferential.hasBasis_nhds_zero.mem_iff.1 hU
  exact ⟨N, fun f hf ↦ hN (dPoly_mem_stageKer hf)⟩

/-- The differential as a continuous linear map. -/
private def dCLM : 𝒜 →L[k] Ω :=
  extendLinear dPoly fun _ ↦ exists_nat_forall_dPoly_mem

private theorem dCLM_ofMvPolynomial (f : MvPolynomial (ι × ℤ) k) :
    dCLM (ofMvPolynomial ι k f) = dPoly f :=
  extendLinear_ofMvPolynomial _ f

private theorem dCLM_mul (x y : 𝒜) : dCLM (x * y) = x • dCLM y + y • dCLM x := by
  refine denseRange_ofMvPolynomial.induction_on₂
    (p := fun x y ↦ dCLM (x * y) = x • dCLM y + y • dCLM x)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun f g ↦ ?_) x y
  rw [← map_mul]
  simp only [dCLM_ofMvPolynomial, dPoly_mul]

variable (ι k) in
/-- **The differential** `d : A → Ω_cont` of the coordinate algebra. It is a derivation, the
continuous extension of the derivation of the polynomials in the coordinates `q_(i,j)` which sends
`q_(i,j)` to the differential with the only nonzero coefficient `1` at `(i,j)`. -/
def d : Derivation k 𝒜 Ω :=
  .mk' dCLM.toLinearMap dCLM_mul

private theorem coe_d : ⇑(d ι k) = dCLM :=
  rfl

/-- The differential is continuous. -/
@[fun_prop]
theorem continuous_d : Continuous (d ι k) := by
  rw [coe_d]
  exact dCLM.continuous

private theorem d_ofMvPolynomial (f : MvPolynomial (ι × ℤ) k) :
    d ι k (ofMvPolynomial ι k f) = dPoly f := by
  rw [coe_d, dCLM_ofMvPolynomial]

private theorem d_coord (p : ι × ℤ) : d ι k (coord p.1 p.2) = dCoord p := by
  rw [← ofMvPolynomial_X, d_ofMvPolynomial, dPoly_X]

/-- The coefficients of the differentials of the coordinates. -/
@[simp]
theorem coeff_d_coord [DecidableEq ι] (p : ι × ℤ) (i : ι) (j : ℤ) :
    coeff p (d ι k (coord i j)) = if p = (i, j) then 1 else 0 := by
  rw [d_coord (i, j), coeff_dCoord]

/-- The coefficients of the differential of `x` are the partial derivatives of `x`, computed in the
stages. -/
theorem proj_coeff_d {N : ℕ} (p : StageIndex ι N) (x : 𝒜) :
    proj N (coeff p.val (d ι k x)) = pderiv p (proj N x) := by
  classical
  -- It suffices to compare the two sides on the dense polynomials, once the equation defines a
  -- closed set. The stage has no topology of its own. We give it the discrete one, for which
  -- `proj N` is continuous, since its kernel is open, and every map out of the stage is continuous.
  let : TopologicalSpace (Stage ι k N) := ⊥
  have : DiscreteTopology (Stage ι k N) := ⟨rfl⟩
  have hproj : Continuous (proj (ι := ι) (k := k) N) :=
    (continuous_iff_exists_proj_eq_zero _).2 ⟨N, fun _ ↦ id⟩
  refine denseRange_ofMvPolynomial.induction_on x
    (isClosed_eq (by fun_prop) (continuous_of_discreteTopology.comp hproj)) fun f ↦ ?_
  induction f using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq]; simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f q hf =>
    have hX : proj N (coeff p.val (dCoord (k := k) q)) =
        pderiv p (proj N (ofMvPolynomial ι k (X q))) := by
      by_cases hq : -(N : ℤ) ≤ q.2
      · rw [ofMvPolynomial_X, proj_coord_of_le q.1 hq, pderiv_X, Pi.single_apply, coeff_dCoord,
          apply_ite (proj N), map_one, map_zero]
        exact if_congr (by simp [Subtype.ext_iff, eq_comm]) rfl rfl
      · have : p.val ≠ q := by
          rintro rfl
          exact hq p.property
        simp [coeff_dCoord, proj_coord_of_lt q.1 (not_le.1 hq), this]
    simp only [d_ofMvPolynomial] at hf ⊢
    rw [dPoly_mul, dPoly_X]
    simp only [map_add, map_smul, smul_eq_mul, map_mul, Derivation.leibniz, hf, hX]

/-- A map on the coefficients which kills `0` and `1`, for instance a derivation, kills the
differentials of the coordinates. -/
theorem CompletedDifferential.mapCoeff_d_coord {φ : 𝒜 →L[k] 𝒜} (hφ : φ 1 = 0) (i : ι) (j : ℤ) :
    mapCoeff φ (d ι k (coord i j)) = 0 := by
  classical
  ext1 p
  rw [coeff_mapCoeff, coeff_d_coord, apply_ite φ, hφ, map_zero, ite_self, map_zero]

/-- The differential of a function which vanishes in the stage `N` vanishes in the stage `N`. -/
theorem d_mem_stageKer {N : ℕ} {x : 𝒜} (hx : proj N x = 0) : d ι k x ∈ stageKer ι k N :=
  mem_stageKer.2 fun p hp ↦ by rw [proj_coeff_d ⟨p, hp⟩, hx, map_zero]

namespace CompletedDifferential

/-- **The expansion of a continuous differential** in the differentials of the coordinates:
`ξ = ∑ f_(i,j) dq_(i,j)`. -/
theorem hasSum_coeff_smul_d_coord (ξ : Ω) :
    HasSum (fun p : ι × ℤ ↦ coeff p ξ • d ι k (coord p.1 p.2)) ξ := by
  classical
  refine hasBasis_nhds_zero.nhds_of_zero ξ |>.tendsto_right_iff.2 fun N _ ↦ ?_
  refine eventually_atTop.2 ⟨(finite_setOf_proj_coeff_ne_zero ξ N).toFinset, fun s hs ↦ ?_⟩
  refine mem_stageKer.2 fun p hp ↦ ?_
  have hsum : coeff p (∑ q ∈ s, coeff q ξ • d ι k (coord q.1 q.2)) =
      if p ∈ s then coeff p ξ else 0 := by
    simp [Finset.sum_ite_eq]
  rw [map_sub, hsum]
  split_ifs with hps
  · simp
  · have : proj N (coeff p ξ) = 0 := by_contra fun h ↦ hps (hs (by simpa using ⟨hp, h⟩))
    simp [this]

/-- **Induction for continuous differentials**: a closed condition which is stable under sums and
multiples holds for all continuous differentials if it holds for the differentials of the
coordinates. -/
@[elab_as_elim]
theorem inductionOn {motive : Ω → Prop} (ξ : Ω) (isClosed : IsClosed {ξ | motive ξ})
    (zero : motive 0) (d_coord : ∀ i j, motive (d ι k (coord i j)))
    (smul : ∀ (f : 𝒜) (ξ : Ω), motive ξ → motive (f • ξ))
    (add : ∀ ξ η : Ω, motive ξ → motive η → motive (ξ + η)) : motive ξ :=
  isClosed.mem_of_tendsto (hasSum_coeff_smul_d_coord ξ) <| .of_forall fun _ ↦
    Finset.sum_induction _ motive add zero fun p _ ↦ smul _ _ (d_coord p.1 p.2)

/-- A continuous semilinear map from the continuous differentials to a Hausdorff module is
determined by its values on the differentials of the coordinates. -/
theorem linearMap_ext_of_continuous {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
    [TopologicalSpace M] [T2Space M] {σ : 𝒜 →+* S} {φ ψ : Ω →ₛₗ[σ] M} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h : ∀ i j, φ (d ι k (coord i j)) = ψ (d ι k (coord i j))) : φ = ψ := by
  ext ξ
  refine ((hasSum_coeff_smul_d_coord ξ).map φ hφ).unique ?_
  convert (hasSum_coeff_smul_d_coord ξ).map ψ hψ using 1
  ext p
  simp [h]

variable (ι k) in
/-- The map from the algebraic to the continuous differentials of the coordinate algebra,
`f dg ↦ f dg`. -/
def ofKaehler : Ω[𝒜⁄k] →ₗ[𝒜] Ω :=
  (d ι k).liftKaehlerDifferential

/-- The map from the algebraic to the continuous differentials sends `df` to `df`. -/
@[simp]
theorem ofKaehler_D (f : 𝒜) : ofKaehler ι k (KaehlerDifferential.D k 𝒜 f) = d ι k f :=
  (d ι k).liftKaehlerDifferential_comp_D f

/-- The algebraic differentials are dense in the continuous ones: every continuous differential is
the sum of a series with terms `f dg`. -/
theorem denseRange_ofKaehler : DenseRange (ofKaehler ι k) := fun ξ ↦
  mem_closure_of_tendsto (hasSum_coeff_smul_d_coord ξ) <| .of_forall fun _ ↦
    (LinearMap.range (ofKaehler ι k)).sum_mem fun _ _ ↦ Submodule.smul_mem _ _
      ⟨KaehlerDifferential.D k 𝒜 _, ofKaehler_D _⟩

section Lift

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M] [UniformSpace M]
  [IsUniformAddGroup M] [IsLinearTopology S M] [CompleteSpace M] [T2Space M]
  {σ : LaurentCoordinateAlgebra ι k →+* S}
  (hσ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f : LaurentCoordinateAlgebra ι k,
    proj N f = 0 → ∀ x : M, σ f • x ∈ U)
  {m : ι × ℤ → M} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0))

/-- The lift takes the prescribed values on the differentials of the coordinates. -/
@[simp]
theorem lift_d_coord (i : ι) (j : ℤ) : lift σ hσ m hm (d ι k (coord i j)) = m (i, j) := by
  classical
  refine (hasSum_lift hσ hm _).unique ?_
  convert hasSum_single (i, j) fun p hp ↦ ?_ using 1
  · simp
  · simp [hp]

/-- **The universal property of the differential.** Let `M` be a complete Hausdorff linearly
topologized module over the coordinate algebra, on which `f` acts by uniformly small maps when `f`
is small. Then every continuous derivation `D` with values in `M` factors through `d`, as the
continuous linear map with the values `D q_(i,j)` on the `dq_(i,j)`. By
`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.linearMap_ext_of_continuous` this is the
only continuous linear map through which `D` factors. -/
theorem lift_d {M : Type*} [AddCommGroup M] [Module k M] [Module 𝒜 M] [UniformSpace M]
    [IsUniformAddGroup M] [IsLinearTopology 𝒜 M] [CompleteSpace M] [T2Space M]
    (hM : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 → ∀ x : M, f • x ∈ U)
    {D : Derivation k 𝒜 M} (hD : Continuous D) (x : 𝒜) :
    lift (RingHom.id 𝒜) (by simpa only [RingHom.id_apply] using hM)
      (fun p ↦ D (coord p.1 p.2)) ((hD.tendsto' 0 0 (map_zero D)).comp tendsto_coord)
      (d ι k x) = D x := by
  have hσ : ∀ U ∈ 𝓝 (0 : M), ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 → ∀ x : M, RingHom.id 𝒜 f • x ∈ U := by
    simpa only [RingHom.id_apply] using hM
  have hm : Tendsto (fun p : ι × ℤ ↦ D (coord p.1 p.2)) (comap Prod.snd atBot) (𝓝 0) :=
    (hD.tendsto' 0 0 (map_zero D)).comp tendsto_coord
  -- Both sides are continuous and additive, satisfy the Leibniz rule and vanish on constants. The
  -- left side is not bundled as a derivation over `k`, since `k` need not act on `M` through `𝒜`.
  refine congrFun (((continuous_lift hσ hm).comp continuous_d).ext_on dense_adjoin_range_coord hD
    fun y hy ↦ ?_) x
  rw [Function.comp_apply]
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    exact lift_d_coord hσ hm p.1 p.2
  | algebraMap r => rw [Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
  | mul y z _ _ hy hz =>
    rw [Derivation.leibniz, Derivation.leibniz, map_add, map_smulₛₗ, map_smulₛₗ, hy, hz,
      RingHom.id_apply, RingHom.id_apply]

end Lift

end CompletedDifferential

/-! ### Coefficients in the center of an algebra -/

section Center

variable {B : Type*} [Ring B] [Algebra k B]

/-- Let `c` be a continuous homomorphism from the coordinate algebra to the center of an algebra
whose topology is defined by left ideals. Then multiplication by `c f` is uniformly small when `f`
is small. -/
theorem exists_nat_forall_center_mul_mem [TopologicalSpace B] [IsLinearTopology B B]
    {c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B} (hc : Continuous c) {U : Set B}
    (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ f, proj N f = 0 → ∀ b : B, (c f : B) * b ∈ U := by
  obtain ⟨V, hV, hVU⟩ := (IsLinearTopology.hasBasis_submodule B).mem_iff.1 hU
  have hc₀ : Tendsto (fun f ↦ (c f : B)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtypeVal.comp hc).tendsto 0
  obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero.tendsto_left_iff.1 hc₀ V hV
  refine ⟨N, fun f hf b ↦ hVU ?_⟩
  rw [← Subalgebra.mem_center_iff.1 (c f).property b]
  exact V.smul_mem b (hN hf)

namespace CompletedDifferential

variable [UniformSpace B] [IsUniformAddGroup B] [IsLinearTopology B B] [CompleteSpace B]
  [T2Space B]
  (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)

/-- **Series with central coefficients.** Let `B` be a complete Hausdorff algebra whose topology is
defined by left ideals. For a continuous homomorphism `c` from the coordinate algebra to the center
of `B` and elements `m (i,j)` of `B` which tend to zero as `j → -∞`, uniformly in `i`, this is the
semilinear map `∑ f_(i,j) dq_(i,j) ↦ ∑ c (f_(i,j)) * m (i,j)`. -/
def centerLift (m : ι × ℤ → B) (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0)) :
    Ω →ₛₗ[((Subalgebra.center k B).val.comp c : LaurentCoordinateAlgebra ι k →+* B)] B :=
  lift _ (fun _ hU ↦ exists_nat_forall_center_mul_mem hc hU) m hm

variable {m : ι × ℤ → B} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0))

/-- The value of the lift is the sum of the series `∑ c (f_(i,j)) * m (i,j)`. -/
theorem hasSum_centerLift (ξ : Ω) :
    HasSum (fun p ↦ (c (coeff p ξ) : B) * m p) (centerLift c hc m hm ξ) := by
  unfold centerLift
  refine (hasSum_lift _ hm ξ).congr_fun fun p ↦ ?_
  rw [smul_eq_mul, RingHom.coe_coe, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The lift with central coefficients depends continuously on parameters: the case of
`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.tendsto_lift` for coefficients in the
center. -/
theorem tendsto_centerLift {T : Type*} {l : Filter T} {m' : T → ι × ℤ → B}
    (hm' : ∀ t, Tendsto (m' t) (comap Prod.snd atBot) (𝓝 0))
    (hunif : Tendsto (fun y : (ι × ℤ) × T ↦ m' y.2 y.1) (comap Prod.snd atBot ×ˢ l) (𝓝 0))
    (hlim : ∀ p, Tendsto (m' · p) l (𝓝 (m p))) (ξ₀ : Ω) :
    Tendsto (fun y : T × Ω ↦ centerLift c hc (m' y.1) (hm' y.1) y.2) (l ×ˢ 𝓝 ξ₀)
      (𝓝 (centerLift c hc m hm ξ₀)) :=
  tendsto_lift _ hm hm' hunif hlim ξ₀

/-- The lift with central coefficients is jointly continuous in the differential and in a parameter:
the case of `TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.continuous_lift_uncurry` for
coefficients in the center. -/
theorem continuous_centerLift_uncurry {T : Type*} [TopologicalSpace T] {m' : T → ι × ℤ → B}
    (hm' : ∀ t, Tendsto (m' t) (comap Prod.snd atBot) (𝓝 0))
    (hunif : ∀ t, Tendsto (fun y : (ι × ℤ) × T ↦ m' y.2 y.1) (comap Prod.snd atBot ×ˢ 𝓝 t) (𝓝 0))
    (hcont : ∀ p, Continuous (m' · p)) :
    Continuous fun y : T × Ω ↦ centerLift c hc (m' y.1) (hm' y.1) y.2 :=
  continuous_lift_uncurry _ hm' hunif hcont

/-- The lift with central coefficients is continuous. -/
theorem continuous_centerLift : Continuous (centerLift c hc m hm) :=
  continuous_lift _ hm

/-- The lift with central coefficients takes the prescribed values on the differentials of the
coordinates. -/
@[simp]
theorem centerLift_d_coord (i : ι) (j : ℤ) :
    centerLift c hc m hm (d ι k (coord i j)) = m (i, j) :=
  lift_d_coord _ hm i j

end CompletedDifferential

end Center

end TauCeti.LaurentCoordinateAlgebra
