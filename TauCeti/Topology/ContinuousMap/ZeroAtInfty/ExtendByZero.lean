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
infinity `ZeroAtInftyContinuousMap.extendByZero he f : C₀(Y, R)`. In the opposite direction, for any
topological embedding `e : X → Y` (with no separation assumption on `Y`), restricting a function
`g : C₀(Y, R)` that vanishes outside `Set.range e` along `e` produces a function
`ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange he g hg : C₀(X, R)`.

For an open embedding into an `R₁` space, together these operations give a bijection between
`C₀(X, R)` and the subset `{g : C₀(Y, R) | ∀ y ∉ Set.range e, g y = 0}` of functions vanishing
outside `Set.range e`; when `R` is a pointed pseudometric space, this identification is an isometry
(and preserves the supremum norm when `R` is a seminormed additive commutative group). Key instances
are the inclusions of open intervals `(0, 1) ↪ (0, 1] ↪ [0, 1]`, which identify the suspension and
cone of a normed or C⋆-algebra with the endpoint-vanishing ideals of the cone and path algebras.

## Main declarations

* `ZeroAtInftyContinuousMap.extendByZero`, `ZeroAtInftyContinuousMap.extendByZero_id`, and
  `ZeroAtInftyContinuousMap.extendByZero_comp`: extend `f : C₀(X, R)` by `0` outside the range
  of an open embedding `e : X → Y` into an `R₁` space `Y`, compatibly with identity and
  composition.
* `ZeroAtInftyContinuousMap.isometry_extendByZero` and `ZeroAtInftyContinuousMap.norm_extendByZero`:
  extension by zero is an isometry for pointed pseudometric codomains and preserves the supremum
  norm for seminormed additive commutative group codomains.
* `ZeroAtInftyContinuousMap.restrictOfZeroOnComplRange`,
  `ZeroAtInftyContinuousMap.isometry_restrictOfZeroOnComplRange`,
  `ZeroAtInftyContinuousMap.continuous_restrictOfZeroOnComplRange`, and
  `ZeroAtInftyContinuousMap.norm_restrictOfZeroOnComplRange`: restrict `g : C₀(Y, R)` vanishing
  outside `Set.range e` along an embedding `e : X → Y` to `C₀(X, R)`, isometrically (and
  continuously in families) for pointed pseudometric codomains and norm-preservingly for seminormed
  additive commutative group codomains.
* `ZeroAtInftyContinuousMap.range_extendByZero`: the range of `extendByZero he` is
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
noncomputable def extendByZero (he : IsOpenEmbedding e) (f : C₀(X, R)) : C₀(Y, R) where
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

theorem coe_extendByZero (he : IsOpenEmbedding e) (f : C₀(X, R)) :
    ⇑(extendByZero he f) = Function.extend e f (0 : Y → R) := (rfl)

@[simp] theorem extendByZero_apply (he : IsOpenEmbedding e) (f : C₀(X, R)) (x : X) :
    extendByZero he f (e x) = f x := he.injective.extend_apply f (0 : Y → R) x

@[simp] theorem extendByZero_apply_of_notMem (he : IsOpenEmbedding e) (f : C₀(X, R)) {y : Y}
    (hy : y ∉ range e) : extendByZero he f y = 0 := Function.extend_apply' f (0 : Y → R) y hy

/-- Extending by zero along the identity open embedding `id` is the identity on `C₀(X, R)`. -/
@[simp] theorem extendByZero_id [R1Space X] (f : C₀(X, R)) :
    extendByZero (Topology.IsOpenEmbedding.id (X := X)) f = f :=
  DFunLike.coe_injective (Function.extend_id f _)

/-- Extending by zero along a composite open embedding `e₂ ∘ e₁` agrees with successive zero
extensions along `e₁` and `e₂`. -/
theorem extendByZero_comp {Z : Type*} [TopologicalSpace Z] [R1Space Z] {e₁ : X → Y} {e₂ : Y → Z}
    (he₂ : IsOpenEmbedding e₂) (he₁ : IsOpenEmbedding e₁) (f : C₀(X, R)) :
    extendByZero (he₂.comp he₁) f = extendByZero he₂ (extendByZero he₁ f) :=
  DFunLike.coe_injective (he₁.injective.extend_comp he₂.injective f (0 : Z → R))

theorem extendByZero_injective (he : IsOpenEmbedding e) :
    Function.Injective (extendByZero (R := R) he) := fun f g h =>
  ext fun x => by rw [← extendByZero_apply he f x, ← extendByZero_apply he g x, h]

@[simp] theorem extendByZero_inj (he : IsOpenEmbedding e) {f g : C₀(X, R)} :
    extendByZero he f = extendByZero he g ↔ f = g := (extendByZero_injective he).eq_iff

@[simp] theorem extendByZero_zero (he : IsOpenEmbedding e) :
    extendByZero he (0 : C₀(X, R)) = 0 :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendByZero_apply_of_notMem he _) fun _ _ => rfl

@[simp] theorem extendByZero_eq_zero_iff (he : IsOpenEmbedding e) {f : C₀(X, R)} :
    extendByZero he f = 0 ↔ f = 0 := by rw [← extendByZero_zero he, extendByZero_inj]

end Extend

section Restrict

variable [Zero R] {e : X → Y}

/-- Restrict `g : C₀(Y, R)` vanishing outside `Set.range e` along an embedding `e : X → Y` to
`C₀(X, R)`. -/
def restrictOfZeroOnComplRange (he : IsEmbedding e) (g : C₀(Y, R))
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
      he.isCompact_iff.mpr (by rwa [image_preimage_eq_of_subset hC_range]),
      fun _ hx => not_not.mp hx⟩

@[simp] theorem restrictOfZeroOnComplRange_apply (he : IsEmbedding e) (g : C₀(Y, R))
    (hg : ∀ y ∉ range e, g y = 0) (x : X) :
    restrictOfZeroOnComplRange he g hg x = g (e x) := (rfl)

@[simp] theorem restrictOfZeroOnComplRange_zero (he : IsEmbedding e) :
    restrictOfZeroOnComplRange he (0 : C₀(Y, R)) (fun _ _ => rfl) = 0 := ext fun _ => rfl

@[simp]
theorem restrictOfZeroOnComplRange_extendByZero [R1Space Y] (he : IsOpenEmbedding e)
    (f : C₀(X, R)) :
    restrictOfZeroOnComplRange he.isEmbedding (extendByZero he f)
      (fun _ hy => extendByZero_apply_of_notMem he f hy) = f := ext (extendByZero_apply he f)

@[simp] theorem extendByZero_restrictOfZeroOnComplRange [R1Space Y] (he : IsOpenEmbedding e)
    (g : C₀(Y, R)) (hg : ∀ y ∉ range e, g y = 0) :
    extendByZero he (restrictOfZeroOnComplRange he.isEmbedding g hg) = g :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendByZero_apply_of_notMem he _) hg

/-- Along an open embedding `e : X → Y` into an `R₁` space, the range of `extendByZero he` is
the set of functions in `C₀(Y, R)` vanishing outside `Set.range e` (whose inverses are given by
restriction along the embedding `he.isEmbedding`). -/
theorem range_extendByZero [R1Space Y] (he : IsOpenEmbedding e) :
    range (extendByZero (R := R) he) = {g : C₀(Y, R) | ∀ y ∉ range e, g y = 0} :=
  Set.ext fun g => ⟨fun ⟨f, hf⟩ _ hy => hf ▸ extendByZero_apply_of_notMem he f hy,
    fun hg => ⟨restrictOfZeroOnComplRange he.isEmbedding g hg,
      extendByZero_restrictOfZeroOnComplRange he g hg⟩⟩

end Restrict

section RestrictAlgebraic

variable {e : X → Y}

@[simp] theorem restrictOfZeroOnComplRange_add [AddZeroClass R] [ContinuousAdd R]
    (he : IsEmbedding e) (g₁ g₂ : C₀(Y, R)) (hg₁ : ∀ y ∉ range e, g₁ y = 0)
    (hg₂ : ∀ y ∉ range e, g₂ y = 0) :
    restrictOfZeroOnComplRange he (g₁ + g₂) (fun y hy => by simp [hg₁ y hy, hg₂ y hy]) =
      restrictOfZeroOnComplRange he g₁ hg₁ + restrictOfZeroOnComplRange he g₂ hg₂ :=
  ext fun _ => rfl

@[simp] theorem restrictOfZeroOnComplRange_neg [AddGroup R] [IsTopologicalAddGroup R]
    (he : IsEmbedding e) (g : C₀(Y, R)) (hg : ∀ y ∉ range e, g y = 0) :
    restrictOfZeroOnComplRange he (-g) (fun y hy => by simp [hg y hy]) =
      -restrictOfZeroOnComplRange he g hg :=
  ext fun _ => rfl

@[simp] theorem restrictOfZeroOnComplRange_sub [AddGroup R] [IsTopologicalAddGroup R]
    (he : IsEmbedding e) (g₁ g₂ : C₀(Y, R)) (hg₁ : ∀ y ∉ range e, g₁ y = 0)
    (hg₂ : ∀ y ∉ range e, g₂ y = 0) :
    restrictOfZeroOnComplRange he (g₁ - g₂) (fun y hy => by simp [hg₁ y hy, hg₂ y hy]) =
      restrictOfZeroOnComplRange he g₁ hg₁ - restrictOfZeroOnComplRange he g₂ hg₂ :=
  ext fun _ => rfl

@[simp] theorem restrictOfZeroOnComplRange_mul [MulZeroClass R] [ContinuousMul R]
    (he : IsEmbedding e) (g₁ g₂ : C₀(Y, R)) (hg₁ : ∀ y ∉ range e, g₁ y = 0)
    (hg₂ : ∀ y ∉ range e, g₂ y = 0) :
    restrictOfZeroOnComplRange he (g₁ * g₂) (fun y hy => by simp [hg₁ y hy, hg₂ y hy]) =
      restrictOfZeroOnComplRange he g₁ hg₁ * restrictOfZeroOnComplRange he g₂ hg₂ :=
  ext fun _ => rfl

@[simp]
theorem restrictOfZeroOnComplRange_smul {S : Type*} [Zero R] [SMulZeroClass S R]
    [ContinuousConstSMul S R] (he : IsEmbedding e) (c : S) (g : C₀(Y, R))
    (hg : ∀ y ∉ range e, g y = 0) :
    restrictOfZeroOnComplRange he (c • g) (fun y hy => by simp [hg y hy]) =
      c • restrictOfZeroOnComplRange he g hg :=
  ext fun _ => rfl

@[simp] theorem restrictOfZeroOnComplRange_star [AddMonoid R] [StarAddMonoid R] [ContinuousStar R]
    (he : IsEmbedding e) (g : C₀(Y, R)) (hg : ∀ y ∉ range e, g y = 0) :
    restrictOfZeroOnComplRange he (star g) (fun y hy => by simp [hg y hy]) =
      star (restrictOfZeroOnComplRange he g hg) :=
  ext fun _ => rfl

end RestrictAlgebraic

section Algebraic

variable [R1Space Y] {e : X → Y}

@[simp] theorem extendByZero_add [AddZeroClass R] [ContinuousAdd R] (he : IsOpenEmbedding e)
    (f g : C₀(X, R)) : extendByZero he (f + g) = extendByZero he f + extendByZero he g :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendByZero_apply_of_notMem he _) fun _ hy => by simp [hy]

@[simp] theorem extendByZero_neg [AddGroup R] [IsTopologicalAddGroup R] (he : IsOpenEmbedding e)
    (f : C₀(X, R)) : extendByZero he (-f) = -extendByZero he f :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendByZero_apply_of_notMem he _) fun _ hy => by simp [hy]

@[simp] theorem extendByZero_sub [AddGroup R] [IsTopologicalAddGroup R] (he : IsOpenEmbedding e)
    (f g : C₀(X, R)) : extendByZero he (f - g) = extendByZero he f - extendByZero he g :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendByZero_apply_of_notMem he _) fun _ hy => by simp [hy]

@[simp] theorem extendByZero_mul [MulZeroClass R] [ContinuousMul R] (he : IsOpenEmbedding e)
    (f g : C₀(X, R)) : extendByZero he (f * g) = extendByZero he f * extendByZero he g :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendByZero_apply_of_notMem he _) fun _ hy => by simp [hy]

@[simp]
theorem extendByZero_smul {S : Type*} [Zero R] [SMulZeroClass S R] [ContinuousConstSMul S R]
    (he : IsOpenEmbedding e) (c : S) (f : C₀(X, R)) :
    extendByZero he (c • f) = c • extendByZero he f :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendByZero_apply_of_notMem he _) fun _ hy => by simp [hy]

@[simp] theorem extendByZero_star [AddMonoid R] [StarAddMonoid R] [ContinuousStar R]
    (he : IsOpenEmbedding e) (f : C₀(X, R)) :
    extendByZero he (star f) = star (extendByZero he f) :=
  eq_of_apply_eq_of_zero_on_compl_range e (fun _ => by simp)
    (fun _ => extendByZero_apply_of_notMem he _) fun _ hy => by simp [hy]

end Algebraic

end Topological

section PseudoMetric

variable {X Y β : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetricSpace β] [Zero β]
  {e : X → Y}

@[simp] theorem toBCF_restrictOfZeroOnComplRange (he : IsEmbedding e) (g : C₀(Y, β))
    (hg : ∀ y ∉ range e, g y = 0) :
    (restrictOfZeroOnComplRange he g hg).toBCF = g.toBCF.compContinuous ⟨e, he.continuous⟩ := (rfl)

/-- Restricting two functions in `C₀(Y, β)` vanishing outside `Set.range e` along an embedding `e`
does not increase the supremum distance. -/
theorem dist_restrictOfZeroOnComplRange_le (he : IsEmbedding e) (g₁ g₂ : C₀(Y, β))
    (hg₁ : ∀ y ∉ range e, g₁ y = 0) (hg₂ : ∀ y ∉ range e, g₂ y = 0) :
    dist (restrictOfZeroOnComplRange he g₁ hg₁) (restrictOfZeroOnComplRange he g₂ hg₂) ≤
      dist g₁ g₂ := by
  rw [← dist_toBCF_eq_dist, ← dist_toBCF_eq_dist, toBCF_restrictOfZeroOnComplRange,
    toBCF_restrictOfZeroOnComplRange]
  simpa using (BoundedContinuousFunction.lipschitz_compContinuous ⟨e, he.continuous⟩).dist_le_mul
    g₁.toBCF g₂.toBCF

/-- Restriction along a topological embedding `e : X → Y` on the subtype of functions in `C₀(Y, β)`
vanishing outside `Set.range e` preserves the supremum distance and is therefore an isometry. -/
theorem isometry_restrictOfZeroOnComplRange (he : IsEmbedding e) :
    Isometry (fun g : {g : C₀(Y, β) | ∀ y ∉ range e, g y = 0} =>
      restrictOfZeroOnComplRange he g.val g.property) :=
  Isometry.of_dist_eq fun g₁ g₂ => le_antisymm
    (dist_restrictOfZeroOnComplRange_le he g₁.val g₂.val g₁.property g₂.property)
    (by
      rw [← dist_toBCF_eq_dist]
      refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun y => ?_
      by_cases hy : y ∈ range e
      · obtain ⟨x, rfl⟩ := hy
        simpa only [toBCF_apply, restrictOfZeroOnComplRange_apply, ← dist_toBCF_eq_dist] using
          BoundedContinuousFunction.dist_coe_le_dist
            (f := (restrictOfZeroOnComplRange he g₁.val g₁.property).toBCF)
            (g := (restrictOfZeroOnComplRange he g₂.val g₂.property).toBCF) x
      · simp [g₁.property y hy, g₂.property y hy, dist_nonneg])

/-- Extension by zero along an open embedding `e : X → Y` into an `R₁` space preserves the sup
distance and is therefore an isometry `C₀(X, β) → C₀(Y, β)`. -/
theorem isometry_extendByZero [R1Space Y] (he : IsOpenEmbedding e) :
    Isometry (extendByZero (R := β) he) :=
  Isometry.of_dist_eq fun f g => by
    have h := (isometry_restrictOfZeroOnComplRange (β := β) he.isEmbedding).dist_eq
      ⟨extendByZero he f, fun _ => extendByZero_apply_of_notMem he f⟩
      ⟨extendByZero he g, fun _ => extendByZero_apply_of_notMem he g⟩
    simpa only [restrictOfZeroOnComplRange_extendByZero, Subtype.dist_eq] using h.symm

/-- A continuous family `G : ι → C₀(Y, β)` vanishing outside `Set.range e` restricts continuously
to `C₀(X, β)` along an embedding `e : X → Y`. -/
theorem continuous_restrictOfZeroOnComplRange {ι : Type*} [TopologicalSpace ι] (he : IsEmbedding e)
    {G : ι → C₀(Y, β)} (hG_cont : Continuous G) (hG : ∀ i y, y ∉ range e → G i y = 0) :
    Continuous fun i => restrictOfZeroOnComplRange he (G i) (hG i) :=
  (isometry_restrictOfZeroOnComplRange he).continuous.comp (hG_cont.subtype_mk hG)

end PseudoMetric

section Normed

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SeminormedAddCommGroup E]
  {e : X → Y}

/-- Extension by zero along an open embedding `e : X → Y` into an `R₁` space preserves the
supremum norm. -/
@[simp] theorem norm_extendByZero [R1Space Y] (he : IsOpenEmbedding e) (f : C₀(X, E)) :
    ‖extendByZero he f‖ = ‖f‖ :=
  (isometry_extendByZero he).norm_map_of_map_zero (extendByZero_zero he) f

/-- Restriction along a topological embedding `e : X → Y` of a function `g : C₀(Y, E)` vanishing
outside `Set.range e` preserves the supremum norm (without requiring `e` to be open or `Y` to be
`R₁`). -/
@[simp]
theorem norm_restrictOfZeroOnComplRange (he : IsEmbedding e) (g : C₀(Y, E))
    (hg : ∀ y ∉ range e, g y = 0) :
    ‖restrictOfZeroOnComplRange he g hg‖ = ‖g‖ := by
  rw [← dist_zero_right, ← restrictOfZeroOnComplRange_zero he]
  simpa [Subtype.dist_eq, dist_zero_right] using
    (isometry_restrictOfZeroOnComplRange (β := E) he).dist_eq ⟨g, hg⟩ ⟨0, fun _ _ => rfl⟩

end Normed

end ZeroAtInftyContinuousMap
