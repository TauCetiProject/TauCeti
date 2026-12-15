/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import TauCeti.Data.Set.Function

/-!
# Extension by zero of functions vanishing at infinity along open embeddings

Given an open embedding `e : X → Y` into an `R₁` space `Y`, every continuous function vanishing at
infinity `f : C₀(X, R)` extends by `0` outside `Set.range e` to a continuous function vanishing at
infinity `ZeroAtInftyContinuousMap.extendZero he f : C₀(Y, R)`. In the opposite direction, for any
inducing map `e : X → Y` (with no separation or injectivity assumption), restricting a function
`g : C₀(Y, R)` that vanishes outside `Set.range e` along `e` produces a function
`ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange he g hg : C₀(X, R)`.

For an open embedding into an `R₁` space, together these operations give a bijection between
`C₀(X, R)` and the subset `{g : C₀(Y, R) | ∀ y ∉ Set.range e, g y = 0}` of functions vanishing
outside `Set.range e`; when `R` is a pointed pseudometric space, this identification is an isometry
(and preserves the supremum norm when `R` is a seminormed additive commutative group). For instance,
the open embeddings `(0, 1) ↪ (0, 1] ↪ [0, 1]` let one view `C₀((0, 1), A)` and `C₀((0, 1], A)` as
the functions in `C₀((0, 1], A)` and `C([0, 1], A)` that vanish at the omitted endpoints, as used
for cones and suspensions of C⋆-algebras.

## Main declarations

* `ZeroAtInftyContinuousMap.extendZero`, `ZeroAtInftyContinuousMap.extendZero_id`, and
  `ZeroAtInftyContinuousMap.extendZero_comp`: extend `f : C₀(X, R)` by `0` outside the range
  of an open embedding `e : X → Y` into an `R₁` space `Y`, compatibly with identity and
  composition.
* `ZeroAtInftyContinuousMap.isometry_extendZero` and `ZeroAtInftyContinuousMap.norm_extendZero`:
  extension by zero is an isometry for pointed pseudometric codomains and preserves the supremum
  norm for seminormed additive commutative group codomains.
* `ZeroAtInftyContinuousMap.extendZeroₗᵢ`: extension by zero along an open embedding
  as a linear isometry.
* `ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange`,
  `ZeroAtInftyContinuousMap.isometry_restrictOfZeroOnComplRange`,
  `ZeroAtInftyContinuousMap.continuous_restrictOfZeroOnComplRange`, and
  `ZeroAtInftyContinuousMap.norm_restrictOfZeroOnComplRange`: restrict `g : C₀(Y, R)` vanishing
  outside `Set.range e` along an inducing map `e : X → Y` to `C₀(X, R)`, isometrically (and
  continuously in families) for pointed pseudometric codomains and norm-preservingly for seminormed
  additive commutative group codomains.
* `ZeroAtInftyContinuousMap.range_extendZero`: the range of `extendZero he` is
  `{g : C₀(Y, R) | ∀ y ∉ Set.range e, g y = 0}`.
-/

public section

open Filter Set Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section Ext

/-- Two functions in `C₀(Y, R)` agreeing at every `e x` and vanishing outside `Set.range e` are
equal. -/
theorem eq_of_apply_eq_of_zero_on_compl_range {X : Sort*} {Y R : Type*} [TopologicalSpace Y]
    [TopologicalSpace R] [Zero R] (e : X → Y) {g₁ g₂ : C₀(Y, R)}
    (h₁ : ∀ x, g₁ (e x) = g₂ (e x)) (h₂ : ∀ y ∉ range e, g₁ y = 0)
    (h₃ : ∀ y ∉ range e, g₂ y = 0) : g₁ = g₂ :=
  DFunLike.coe_injective <| Function.eq_of_comp_eq_of_eqOn_compl e (funext h₁)
    fun y hy => (h₂ y hy).trans (h₃ y hy).symm

end Ext

section Topological

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace R]

section Extend

variable [R1Space Y] [Zero R] {e : X → Y}

/-- Extend `f : C₀(X, R)` by `0` outside `Set.range e` along an open embedding `e : X → Y` into an
`R₁` space `Y`. -/
noncomputable def extendZero (he : IsOpenEmbedding e) (f : C₀(X, R)) : C₀(Y, R) where
  toFun := Function.extend e f (0 : Y → R)
  continuous_toFun := continuous_iff_continuousAt.mpr fun y => by
    by_cases hy : y ∈ range e
    · obtain ⟨x, rfl⟩ := hy
      have hcomp : Function.extend e f (0 : Y → R) ∘ e = f :=
        funext (he.injective.extend_apply f (0 : Y → R))
      rw [ContinuousAt, he.injective.extend_apply, ← he.map_nhds_eq x, tendsto_map'_iff, hcomp]
      exact f.continuous.tendsto x
    · rw [ContinuousAt, Function.extend_apply' f (0 : Y → R) y hy, Pi.zero_apply, tendsto_def]
      intro V hV
      obtain ⟨K, hK, hKV⟩ := mem_cocompact.mp (zero_at_infty f hV)
      have hcl : closure (e '' K) ⊆ range e :=
        (hK.image he.continuous).closure_subset_of_isOpen he.isOpen_range (image_subset_range e K)
      refine mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds fun hyc => hy (hcl hyc))
        fun z hz => he.injective.extend_mem_of_notMem_image f (0 : Y → R) hKV
          (fun _ _ => mem_of_mem_nhds hV) fun hzk => hz (subset_closure hzk)
  zero_at_infty' := fun V hV => by
    obtain ⟨K, hK, hKV⟩ := mem_cocompact.mp (zero_at_infty f hV)
    exact mem_cocompact.mpr ⟨e '' K, hK.image he.continuous, fun z hz =>
      he.injective.extend_mem_of_notMem_image f (0 : Y → R) hKV
        (fun _ _ => mem_of_mem_nhds hV) hz⟩

theorem coe_extendZero (he : IsOpenEmbedding e) (f : C₀(X, R)) :
    ⇑(extendZero he f) = Function.extend e f (0 : Y → R) := (rfl)

@[simp] theorem extendZero_apply (he : IsOpenEmbedding e) (f : C₀(X, R)) (x : X) :
    extendZero he f (e x) = f x := he.injective.extend_apply f (0 : Y → R) x

@[simp] theorem extendZero_apply_of_notMem_range (he : IsOpenEmbedding e) (f : C₀(X, R)) {y : Y}
    (hy : y ∉ range e) : extendZero he f y = 0 := Function.extend_apply' f (0 : Y → R) y hy

/-- Extending by zero along the identity open embedding `id` is the identity on `C₀(X, R)`. -/
@[simp] theorem extendZero_id [R1Space X] (f : C₀(X, R)) :
    extendZero (Topology.IsOpenEmbedding.id (X := X)) f = f :=
  DFunLike.coe_injective (Function.extend_id f _)

/-- Extending by zero along a composite open embedding `e₂ ∘ e₁` agrees with successive zero
extensions along `e₁` and `e₂`. -/
theorem extendZero_comp {Z : Type*} [TopologicalSpace Z] [R1Space Z] {e₁ : X → Y} {e₂ : Y → Z}
    (he₂ : IsOpenEmbedding e₂) (he₁ : IsOpenEmbedding e₁) (f : C₀(X, R)) :
    extendZero (he₂.comp he₁) f = extendZero he₂ (extendZero he₁ f) :=
  DFunLike.coe_injective (he₁.injective.extend_comp he₂.injective f (0 : Z → R))

theorem extendZero_injective (he : IsOpenEmbedding e) :
    Function.Injective (extendZero (R := R) he) := fun f g h =>
  ext fun x => by rw [← extendZero_apply he f x, ← extendZero_apply he g x, h]

@[simp] theorem extendZero_inj (he : IsOpenEmbedding e) {f g : C₀(X, R)} :
    extendZero he f = extendZero he g ↔ f = g := (extendZero_injective he).eq_iff

@[simp] theorem extendZero_zero (he : IsOpenEmbedding e) :
    extendZero he (0 : C₀(X, R)) = 0 :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendZero_apply_of_notMem_range he _) fun _ _ => rfl

@[simp] theorem extendZero_eq_zero_iff (he : IsOpenEmbedding e) {f : C₀(X, R)} :
    extendZero he f = 0 ↔ f = 0 := by rw [← extendZero_zero he, extendZero_inj]

end Extend

section Restrict

variable [Zero R] {e : X → Y}

/-- Restrict `g : C₀(Y, R)` vanishing outside `Set.range e` along an inducing map `e : X → Y` to
`C₀(X, R)`. -/
def restrictOfZeroOnComplRange (he : IsInducing e) (g : C₀(Y, R))
    (hg : ∀ y ∉ range e, g y = 0) : C₀(X, R) where
  toFun x := g (e x)
  continuous_toFun := g.continuous.comp he.continuous
  zero_at_infty' := (nhds_basis_opens (0 : R)).tendsto_right_iff.mpr fun V ⟨hV0, hVopen⟩ => by
    obtain ⟨K, hK, hKV⟩ := mem_cocompact.mp (zero_at_infty g (hVopen.mem_nhds hV0))
    have hC_compact : IsCompact (g ⁻¹' V)ᶜ :=
      hK.of_isClosed_subset (hVopen.preimage g.continuous).isClosed_compl (compl_subset_comm.mp hKV)
    have hC_range : (g ⁻¹' V)ᶜ ⊆ range e := fun y hy => by
      by_contra hye
      exact hy (by simpa only [mem_preimage, hg y hye] using hV0)
    exact mem_cocompact.mpr ⟨e ⁻¹' (g ⁻¹' V)ᶜ,
      he.isCompact_preimage' hC_compact hC_range,
      fun _ hx => not_not.mp hx⟩

@[simp] theorem restrictOfZeroOnComplRange_apply (he : IsInducing e) (g : C₀(Y, R))
    (hg : ∀ y ∉ range e, g y = 0) (x : X) :
    restrictOfZeroOnComplRange he g hg x = g (e x) := (rfl)

@[simp] theorem restrictOfZeroOnComplRange_zero (he : IsInducing e) :
    restrictOfZeroOnComplRange he (0 : C₀(Y, R)) (fun _ _ => rfl) = 0 := ext fun _ => rfl

@[simp]
theorem restrictOfZeroOnComplRange_extendZero [R1Space Y] (he : IsOpenEmbedding e)
    (f : C₀(X, R)) :
    restrictOfZeroOnComplRange he.isInducing (extendZero he f)
      (fun _ hy => extendZero_apply_of_notMem_range he f hy) = f := ext (extendZero_apply he f)

@[simp] theorem extendZero_restrictOfZeroOnComplRange [R1Space Y] (he : IsOpenEmbedding e)
    (g : C₀(Y, R)) (hg : ∀ y ∉ range e, g y = 0) :
    extendZero he (restrictOfZeroOnComplRange he.isInducing g hg) = g :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendZero_apply_of_notMem_range he _) hg

/-- Along an open embedding `e : X → Y` into an `R₁` space, the range of `extendZero he` is
the set of functions in `C₀(Y, R)` vanishing outside `Set.range e` (whose inverses are given by
restriction along `he.isInducing`). -/
theorem range_extendZero [R1Space Y] (he : IsOpenEmbedding e) :
    range (extendZero (R := R) he) = {g : C₀(Y, R) | ∀ y ∉ range e, g y = 0} :=
  Set.ext fun g => ⟨fun ⟨f, hf⟩ _ hy => hf ▸ extendZero_apply_of_notMem_range he f hy,
    fun hg => ⟨restrictOfZeroOnComplRange he.isInducing g hg,
      extendZero_restrictOfZeroOnComplRange he g hg⟩⟩

end Restrict

section RestrictAlgebraic

variable {e : X → Y}

@[simp] theorem restrictOfZeroOnComplRange_add [AddZeroClass R] [ContinuousAdd R]
    (he : IsInducing e) (g₁ g₂ : C₀(Y, R)) (hg₁ : ∀ y ∉ range e, g₁ y = 0)
    (hg₂ : ∀ y ∉ range e, g₂ y = 0) :
    restrictOfZeroOnComplRange he (g₁ + g₂) (fun y hy => by simp [hg₁ y hy, hg₂ y hy]) =
      restrictOfZeroOnComplRange he g₁ hg₁ + restrictOfZeroOnComplRange he g₂ hg₂ :=
  ext fun _ => rfl

@[simp] theorem restrictOfZeroOnComplRange_neg [AddGroup R] [IsTopologicalAddGroup R]
    (he : IsInducing e) (g : C₀(Y, R)) (hg : ∀ y ∉ range e, g y = 0) :
    restrictOfZeroOnComplRange he (-g) (fun y hy => by simp [hg y hy]) =
      -restrictOfZeroOnComplRange he g hg :=
  ext fun _ => rfl

@[simp] theorem restrictOfZeroOnComplRange_sub [AddGroup R] [IsTopologicalAddGroup R]
    (he : IsInducing e) (g₁ g₂ : C₀(Y, R)) (hg₁ : ∀ y ∉ range e, g₁ y = 0)
    (hg₂ : ∀ y ∉ range e, g₂ y = 0) :
    restrictOfZeroOnComplRange he (g₁ - g₂) (fun y hy => by simp [hg₁ y hy, hg₂ y hy]) =
      restrictOfZeroOnComplRange he g₁ hg₁ - restrictOfZeroOnComplRange he g₂ hg₂ :=
  ext fun _ => rfl

@[simp] theorem restrictOfZeroOnComplRange_mul [MulZeroClass R] [ContinuousMul R]
    (he : IsInducing e) (g₁ g₂ : C₀(Y, R)) (hg₁ : ∀ y ∉ range e, g₁ y = 0)
    (hg₂ : ∀ y ∉ range e, g₂ y = 0) :
    restrictOfZeroOnComplRange he (g₁ * g₂) (fun y hy => by simp [hg₁ y hy, hg₂ y hy]) =
      restrictOfZeroOnComplRange he g₁ hg₁ * restrictOfZeroOnComplRange he g₂ hg₂ :=
  ext fun _ => rfl

@[simp]
theorem restrictOfZeroOnComplRange_smul {S : Type*} [Zero R] [SMulZeroClass S R]
    [ContinuousConstSMul S R] (he : IsInducing e) (c : S) (g : C₀(Y, R))
    (hg : ∀ y ∉ range e, g y = 0) :
    restrictOfZeroOnComplRange he (c • g) (fun y hy => by simp [hg y hy]) =
      c • restrictOfZeroOnComplRange he g hg :=
  ext fun _ => rfl

@[simp] theorem restrictOfZeroOnComplRange_star [AddMonoid R] [StarAddMonoid R] [ContinuousStar R]
    (he : IsInducing e) (g : C₀(Y, R)) (hg : ∀ y ∉ range e, g y = 0) :
    restrictOfZeroOnComplRange he (star g) (fun y hy => by simp [hg y hy]) =
      star (restrictOfZeroOnComplRange he g hg) :=
  ext fun _ => rfl

end RestrictAlgebraic

section Algebraic

variable [R1Space Y] {e : X → Y}

@[simp] theorem extendZero_add [AddZeroClass R] [ContinuousAdd R] (he : IsOpenEmbedding e)
    (f g : C₀(X, R)) : extendZero he (f + g) = extendZero he f + extendZero he g :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendZero_apply_of_notMem_range he _) fun _ hy => by simp [hy]

@[simp] theorem extendZero_neg [AddGroup R] [IsTopologicalAddGroup R] (he : IsOpenEmbedding e)
    (f : C₀(X, R)) : extendZero he (-f) = -extendZero he f :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendZero_apply_of_notMem_range he _) fun _ hy => by simp [hy]

@[simp] theorem extendZero_sub [AddGroup R] [IsTopologicalAddGroup R] (he : IsOpenEmbedding e)
    (f g : C₀(X, R)) : extendZero he (f - g) = extendZero he f - extendZero he g :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendZero_apply_of_notMem_range he _) fun _ hy => by simp [hy]

@[simp] theorem extendZero_mul [MulZeroClass R] [ContinuousMul R] (he : IsOpenEmbedding e)
    (f g : C₀(X, R)) : extendZero he (f * g) = extendZero he f * extendZero he g :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendZero_apply_of_notMem_range he _) fun _ hy => by simp [hy]

@[simp]
theorem extendZero_smul {S : Type*} [Zero R] [SMulZeroClass S R] [ContinuousConstSMul S R]
    (he : IsOpenEmbedding e) (c : S) (f : C₀(X, R)) :
    extendZero he (c • f) = c • extendZero he f :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendZero_apply_of_notMem_range he _) fun _ hy => by simp [hy]

@[simp] theorem extendZero_star [AddMonoid R] [StarAddMonoid R] [ContinuousStar R]
    (he : IsOpenEmbedding e) (f : C₀(X, R)) :
    extendZero he (star f) = star (extendZero he f) :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendZero_apply_of_notMem_range he _) fun _ hy => by simp [hy]

end Algebraic

end Topological

section PseudoMetric

variable {X Y β : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetricSpace β] [Zero β]
  {e : X → Y}

@[simp] theorem toBCF_restrictOfZeroOnComplRange (he : IsInducing e) (g : C₀(Y, β))
    (hg : ∀ y ∉ range e, g y = 0) :
    (restrictOfZeroOnComplRange he g hg).toBCF = g.toBCF.compContinuous ⟨e, he.continuous⟩ := (rfl)

/-- Restricting two functions in `C₀(Y, β)` vanishing outside `Set.range e` along an inducing map
`e` does not increase the supremum distance. -/
theorem dist_restrictOfZeroOnComplRange_le (he : IsInducing e) (g₁ g₂ : C₀(Y, β))
    (hg₁ : ∀ y ∉ range e, g₁ y = 0) (hg₂ : ∀ y ∉ range e, g₂ y = 0) :
    dist (restrictOfZeroOnComplRange he g₁ hg₁) (restrictOfZeroOnComplRange he g₂ hg₂) ≤
      dist g₁ g₂ := by
  rw [← dist_toBCF_eq_dist, ← dist_toBCF_eq_dist, toBCF_restrictOfZeroOnComplRange,
    toBCF_restrictOfZeroOnComplRange]
  simpa using (BoundedContinuousFunction.lipschitz_compContinuous ⟨e, he.continuous⟩).dist_le_mul
    g₁.toBCF g₂.toBCF

/-- The values of two functions in `C₀(Y, β)` vanishing outside `Set.range e` at a point `e x` are
at most the supremum distance of their restrictions along `e` apart. -/
theorem dist_apply_le_dist_restrictOfZeroOnComplRange (he : IsInducing e) (g₁ g₂ : C₀(Y, β))
    (hg₁ : ∀ y ∉ range e, g₁ y = 0) (hg₂ : ∀ y ∉ range e, g₂ y = 0) (x : X) :
    dist (g₁ (e x)) (g₂ (e x)) ≤
      dist (restrictOfZeroOnComplRange he g₁ hg₁) (restrictOfZeroOnComplRange he g₂ hg₂) := by
  rw [← dist_toBCF_eq_dist]
  simpa only [toBCF_apply, restrictOfZeroOnComplRange_apply] using
    BoundedContinuousFunction.dist_coe_le_dist
      (f := (restrictOfZeroOnComplRange he g₁ hg₁).toBCF)
      (g := (restrictOfZeroOnComplRange he g₂ hg₂).toBCF) x

/-- Restriction along an inducing map `e : X → Y` on the subtype of functions in `C₀(Y, β)`
vanishing outside `Set.range e` preserves the supremum distance and is therefore an isometry. -/
theorem isometry_restrictOfZeroOnComplRange (he : IsInducing e) :
    Isometry (fun g : {g : C₀(Y, β) | ∀ y ∉ range e, g y = 0} =>
      restrictOfZeroOnComplRange he g.val g.property) :=
  Isometry.of_dist_eq fun g₁ g₂ => le_antisymm
    (dist_restrictOfZeroOnComplRange_le he g₁.val g₂.val g₁.property g₂.property)
    (by
      rw [← dist_toBCF_eq_dist]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun y => ?_
      by_cases hy : y ∈ range e
      · obtain ⟨x, rfl⟩ := hy
        exact dist_apply_le_dist_restrictOfZeroOnComplRange he _ _ g₁.property g₂.property x
      · simp [g₁.property y hy, g₂.property y hy, dist_nonneg])

/-- Extension by zero along an open embedding `e : X → Y` into an `R₁` space preserves the sup
distance and is therefore an isometry `C₀(X, β) → C₀(Y, β)`. -/
theorem isometry_extendZero [R1Space Y] (he : IsOpenEmbedding e) :
    Isometry (extendZero (R := β) he) :=
  Isometry.of_dist_eq fun f g => by
    have h := (isometry_restrictOfZeroOnComplRange (β := β) he.isInducing).dist_eq
      ⟨extendZero he f, fun _ => extendZero_apply_of_notMem_range he f⟩
      ⟨extendZero he g, fun _ => extendZero_apply_of_notMem_range he g⟩
    simpa only [restrictOfZeroOnComplRange_extendZero, Subtype.dist_eq] using h.symm

/-- A continuous family `G : ι → C₀(Y, β)` vanishing outside `Set.range e` restricts continuously
to `C₀(X, β)` along an inducing map `e : X → Y`. -/
theorem continuous_restrictOfZeroOnComplRange {ι : Type*} [TopologicalSpace ι] (he : IsInducing e)
    {G : ι → C₀(Y, β)} (hG_cont : Continuous G) (hG : ∀ i y, y ∉ range e → G i y = 0) :
    Continuous fun i => restrictOfZeroOnComplRange he (G i) (hG i) :=
  (isometry_restrictOfZeroOnComplRange he).continuous.comp (hG_cont.subtype_mk hG)

end PseudoMetric

section Normed

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup E]
  {e : X → Y}

/-- Extension by zero along an open embedding `e : X → Y` into an `R₁` space preserves the
supremum norm. -/
@[simp] theorem norm_extendZero [R1Space Y] (he : IsOpenEmbedding e) (f : C₀(X, E)) :
    ‖extendZero he f‖ = ‖f‖ :=
  (isometry_extendZero he).norm_map_of_map_zero (extendZero_zero he) f

/-- Restriction along an inducing map `e : X → Y` of a function `g : C₀(Y, E)` vanishing outside
`Set.range e` preserves the supremum norm (without requiring `e` to be injective or open, or `Y`
to be `R₁`). -/
@[simp]
theorem norm_restrictOfZeroOnComplRange (he : IsInducing e) (g : C₀(Y, E))
    (hg : ∀ y ∉ range e, g y = 0) :
    ‖restrictOfZeroOnComplRange he g hg‖ = ‖g‖ := by
  rw [← dist_zero_right, ← restrictOfZeroOnComplRange_zero he]
  simpa [Subtype.dist_eq, dist_zero_right] using
    (isometry_restrictOfZeroOnComplRange (β := E) he).dist_eq ⟨g, hg⟩ ⟨0, fun _ _ => rfl⟩

end Normed

section NormedSpace

variable (𝕜 : Type*) {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [R1Space Y] [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [ContinuousConstSMul 𝕜 E] {e : X → Y}

/-- Extension by zero along an open embedding as a linear isometry. -/
noncomputable def extendZeroₗᵢ (he : IsOpenEmbedding e) : C₀(X, E) →ₗᵢ[𝕜] C₀(Y, E) where
  toFun := extendZero he
  map_add' := extendZero_add he
  map_smul' := extendZero_smul he
  norm_map' := norm_extendZero he

/-- The linear isometry for extension by zero agrees with `extendZero`. -/
@[simp] theorem extendZeroₗᵢ_apply (he : IsOpenEmbedding e) (f : C₀(X, E)) :
    extendZeroₗᵢ 𝕜 he f = extendZero he f := (rfl)

end NormedSpace

end ZeroAtInftyContinuousMap
