/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.Topology.Algebra.Module.Submodule
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Dense spans

A generating family, regarded as a family in the closure of its span, has dense span there.
This lets constructions on densely spanning families apply to arbitrary closed spans.
Conversely, a densely spanning family stays densely spanning when pushed forward along a
continuous linear map with dense range, such as the projection onto a quotient module, so that a
quotient of a module spanned densely by a countable family is again spanned densely by one.
Restricting a point-continuous family of maps to a dense-range index map likewise preserves the
closed span of all their ranges (`DenseRange.topologicalClosure_span_iUnion_range_comp_eq`).
No norm, separation, or completeness assumptions are needed.

Likewise, a continuous semilinear map sending a generating set into a closed submodule sends the
closure of its span there (`Continuous.apply_mem_of_mem_topologicalClosure_span`), hence everything
there when the span is dense (`Continuous.apply_mem_of_dense_span`). For a map semilinear and
continuous in each variable, such as a sesquilinear map, the same holds for pairs from the closures
of two spans (`LinearMap.apply_apply_mem_of_mem_topologicalClosure_span`). Finite
linear combinations of a densely spanning family with coefficients from a dense-range scalar map
are dense (`DenseRange.finset_sum_smul`). Over a separable scalar ring, a module containing a
countable densely spanning family is separable (`TopologicalSpace.SeparableSpace.of_dense_span`),
and so is one containing a separable densely spanning set
(`TopologicalSpace.IsSeparable.separableSpace_of_dense_span`). A linear map has dense range when no
proper closed submodule contains its range (`DenseRange.of_forall_isClosed_submodule_eq_top`), or
when the images of some family have dense span (`DenseRange.of_dense_span`), and a dense range
together with any open submodule spans the target (`LinearMap.range_sup_eq_top_of_denseRange`). For
linear maps with open kernels from a module with separately continuous addition, agreement on a
densely spanning family implies equality (`LinearMap.eq_of_isOpen_ker_of_dense`). The target can be
purely algebraic.
-/

public section

namespace TauCeti

open Set Submodule

/-- A family of vectors in the closure of its span still has dense span there. -/
theorem dense_span_in_topologicalClosure {R ι M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul R M] (v : ι → M) :
    Dense (span R (range (fun i ↦
      (⟨v i, (span R (range v)).le_topologicalClosure (subset_span (mem_range_self i))⟩ :
        (span R (range v)).topologicalClosure))) :
      Set (span R (range v)).topologicalClosure) := by
  rw [Subtype.dense_iff]
  have hspan := congrArg (fun p : Submodule R M ↦ (p : Set M))
    (Submodule.map_span (span R (range v)).topologicalClosure.subtype
      (range (fun i ↦
        (⟨v i, (span R (range v)).le_topologicalClosure (subset_span (mem_range_self i))⟩ :
          (span R (range v)).topologicalClosure))))
  simp only [Submodule.map_coe, Submodule.coe_subtype, ← range_comp, Function.comp_def,
    Submodule.subtype_apply] at hspan
  exact closure_mono hspan.symm.subset

end TauCeti

/-- If a continuous semilinear map `f` sends a generating set `s` into a closed submodule `p` of
`N`, then it sends `(Submodule.span R s).topologicalClosure` into `p`. -/
theorem Continuous.apply_mem_of_mem_topologicalClosure_span {R S M N F : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousConstSMul R M] [AddCommMonoid N] [Module S N]
    [TopologicalSpace N] [FunLike F M N] [SemilinearMapClass F σ M N] {f : F} (hfc : Continuous f)
    {s : Set M} {p : Submodule S N} (hp : IsClosed (p : Set N)) (hs : ∀ x ∈ s, f x ∈ p) {x : M}
    (hx : x ∈ (Submodule.span R s).topologicalClosure) :
    f x ∈ p :=
  Submodule.topologicalClosure_minimal _ (t := p.comap (LinearMap.ofClass f))
    (Submodule.span_le.mpr hs) (hp.preimage hfc) hx

/-- If a continuous semilinear map `f` sends a set `s` with dense span into a closed submodule `p`
of `N`, then it sends every point into `p`. -/
theorem Continuous.apply_mem_of_dense_span {R S M N F : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [AddCommMonoid M] [Module R M] [TopologicalSpace M] [AddCommMonoid N]
    [Module S N] [TopologicalSpace N] [FunLike F M N] [SemilinearMapClass F σ M N] {f : F}
    (hfc : Continuous f) {s : Set M} (hs : Dense (Submodule.span R s : Set M))
    {p : Submodule S N} (hp : IsClosed (p : Set N)) (hsp : ∀ x ∈ s, f x ∈ p) (x : M) :
    f x ∈ p :=
  -- `f ⁻¹' p` is a closed submodule containing `s`, so it contains the closure of the span.
  (hp.preimage hfc).closure_subset_iff.2
    (Submodule.span_le (p := p.comap (LinearMap.ofClass f)) |>.2 hsp) (hs x)

/-- If a map `f`, semilinear and continuous in each variable, sends `s × t` into a closed
submodule `p`, then it sends `(span R s).topologicalClosure × (span S t).topologicalClosure`
into `p`. -/
theorem LinearMap.apply_apply_mem_of_mem_topologicalClosure_span {R S T M N P : Type*}
    [Semiring R] [Semiring S] [CommSemiring T] {ρ : R →+* T} {σ : S →+* T} [AddCommMonoid M]
    [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]
    [AddCommMonoid N] [Module S N] [TopologicalSpace N] [ContinuousAdd N]
    [ContinuousConstSMul S N] [AddCommMonoid P] [Module T P] [TopologicalSpace P]
    (f : M →ₛₗ[ρ] N →ₛₗ[σ] P) (hf : ∀ x, Continuous (f x)) (hf' : ∀ y, Continuous (f.flip y))
    {s : Set M} {t : Set N} {p : Submodule T P} (hp : IsClosed (p : Set P))
    (h : ∀ x ∈ s, ∀ y ∈ t, f x y ∈ p) {x : M} (hx : x ∈ (Submodule.span R s).topologicalClosure)
    {y : N} (hy : y ∈ (Submodule.span S t).topologicalClosure) : f x y ∈ p :=
  (hf x).apply_mem_of_mem_topologicalClosure_span hp
    (fun y hy ↦ (hf' y).apply_mem_of_mem_topologicalClosure_span hp (fun x hx ↦ h x hx y hy) hx) hy

/-- The image of a densely spanning family under a continuous linear map with dense range has
dense span. For instance, the image of a densely spanning family in a quotient module `M ⧸ p`
(take `f = p.mkQ`) has dense span. -/
theorem DenseRange.dense_span_range_comp {R M N ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [AddCommMonoid N] [Module R N]
    [TopologicalSpace N] {f : M →ₗ[R] N} (hf : DenseRange f) (hfc : Continuous f) {v : ι → M}
    (hv : Dense (Submodule.span R (Set.range v) : Set M)) :
    Dense (Submodule.span R (Set.range (f ∘ v)) : Set N) := by
  rw [Set.range_comp, ← Submodule.map_span, Submodule.map_coe]
  exact hf.dense_image hfc hv

/-- Restricting a point-continuous family of maps `L : α → X → Y` into a topological `R`-module `Y`
to a dense range `Set.range g` generates the same closed `R`-span in `Y`. -/
theorem DenseRange.topologicalClosure_span_iUnion_range_comp_eq {R α ι X Y : Type*} [Semiring R]
    [TopologicalSpace α] [AddCommMonoid Y] [TopologicalSpace Y] [Module R Y] [ContinuousAdd Y]
    [ContinuousConstSMul R Y] {g : ι → α} (hg : DenseRange g) {L : α → X → Y}
    (hL : ∀ x, Continuous fun a => L a x) :
    (Submodule.span R (⋃ i, Set.range (L (g i)))).topologicalClosure =
      (Submodule.span R (⋃ a, Set.range (L a))).topologicalClosure := by
  set S := Submodule.span R (⋃ i, Set.range (L (g i)))
  refine le_antisymm (Submodule.topologicalClosure_mono <| Submodule.span_mono <|
    Set.iUnion_subset fun i => Set.subset_iUnion (fun a => Set.range (L a)) (g i))
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) S.isClosed_topologicalClosure)
  rintro _ ⟨_, ⟨a, rfl⟩, x, rfl⟩
  refine (S.isClosed_topologicalClosure.preimage (hL x)).closure_subset_iff.2 ?_ (hg a)
  rintro _ ⟨i, rfl⟩
  exact Submodule.le_topologicalClosure S (Submodule.subset_span (Set.mem_iUnion.2 ⟨i, x, rfl⟩))

/-- Finite linear combinations of a densely spanning family with coefficients from a dense-range
scalar map are dense in the ambient topological module. -/
theorem DenseRange.finset_sum_smul {R M ι α : Type*} [Semiring R] [TopologicalSpace R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul R M]
    {g : α → R} (hg : DenseRange g) {v : ι → M}
    (hv : Dense (Submodule.span R (Set.range v) : Set M)) :
    DenseRange (fun t : Finset (ι × α) ↦ ∑ p ∈ t, g p.2 • v p.1) := by
  classical
  refine Dense.of_closure <| hv.mono fun y hy ↦ ?_
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy
  obtain ⟨c, rfl⟩ := hy
  let s := c.support
  have hsum : c.sum (fun i r ↦ r • v i) = ∑ i : s, c i.val • v i.val := by
    rw [Finsupp.sum, ← Finset.sum_coe_sort s]
  rw [hsum]
  let F : (s → R) → M := fun a ↦ ∑ i : s, a i • v i.val
  have hF : Continuous F := by fun_prop
  have hpi : DenseRange (Pi.map fun _ : s ↦ g) := DenseRange.piMap fun _ ↦ hg
  refine closure_mono ?_
    (hF.range_subset_closure_image_dense hpi ⟨fun i ↦ c i.val, rfl⟩)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  refine ⟨Finset.univ.image (fun i : s ↦ (i.val, a i)), ?_⟩
  dsimp only
  rw [Finset.sum_image (fun i _ j _ hij ↦ Subtype.ext (Prod.mk.inj hij).1)]
  simp [F]

/-- Over a separable scalar ring, a topological module containing a separable set with dense span
is separable. -/
theorem TopologicalSpace.IsSeparable.separableSpace_of_dense_span {R M : Type*} [Semiring R]
    [TopologicalSpace R] [SeparableSpace R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M] {s : Set M} (hs : IsSeparable s)
    (hd : Dense (Submodule.span R s : Set M)) : SeparableSpace M :=
  isSeparable_univ_iff.1 <| hs.span.closure.mono hd.closure_eq.ge

/-- Over a separable scalar ring, a topological module containing a countable family with dense
span is separable. -/
theorem TopologicalSpace.SeparableSpace.of_dense_span {R M ι : Type*} [Semiring R]
    [TopologicalSpace R] [SeparableSpace R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M] [Countable ι] {d : ι → M}
    (hd : Dense (Submodule.span R (Set.range d) : Set M)) : SeparableSpace M :=
  (Set.countable_range d).isSeparable.separableSpace_of_dense_span hd

/-- A linear map has dense range if the only closed submodule containing its range is the whole
space. -/
theorem DenseRange.of_forall_isClosed_submodule_eq_top {R M N F : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [TopologicalSpace N]
    [ContinuousAdd N] [ContinuousConstSMul R N] [FunLike F M N] [LinearMapClass F R M N] {f : F}
    (h : ∀ p : Submodule R N, IsClosed (p : Set N) → (∀ x, f x ∈ p) → p = ⊤) : DenseRange f := by
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr <|
    h (LinearMap.range (LinearMap.ofClass f)).topologicalClosure
      (Submodule.isClosed_topologicalClosure _)
      fun x ↦ Submodule.le_topologicalClosure _ (LinearMap.mem_range_self (LinearMap.ofClass f) x)
  rwa [LinearMap.coe_range, LinearMap.coe_ofClass] at hd

/-- A linear map has dense range if the images of some family of vectors have dense span. -/
theorem DenseRange.of_dense_span {R M N F ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N] [FunLike F M N] [LinearMapClass F R M N]
    {f : F} {g : ι → M} (h : Dense (Submodule.span R (Set.range fun i ↦ f (g i)) : Set N)) :
    DenseRange f := by
  rw [DenseRange, ← LinearMap.coe_ofClass (f := f), ← LinearMap.coe_range]
  refine h.mono (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨g i, congrFun (LinearMap.coe_ofClass (f := f)) _⟩

/-- The range of a linear map with dense range and an open submodule span the target. -/
theorem LinearMap.range_sup_eq_top_of_denseRange {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    (f : M →ₗ[R] N) (hf : DenseRange f) {P : Submodule R N} (hP : IsOpen (P : Set N)) :
    LinearMap.range f ⊔ P = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  -- Over a semiring `P` need not be a subgroup, so the additive form of the lemma
  -- `DenseRange.exists_mul_eq` on open subgroups does not apply.
  obtain ⟨x, hx⟩ := hf.exists_mem_open (hP.preimage (continuous_sub_left y)) ⟨y, by simp⟩
  exact Submodule.mem_sup.2 ⟨f x, f.mem_range_self x, y - f x, hx, by simp⟩

/-- Two linear maps with open kernels from a module with separately continuous addition are equal
if they agree on topological generators. -/
theorem LinearMap.eq_of_isOpen_ker_of_dense {R M P I : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [SeparatelyContinuousAdd M] [AddCommMonoid P] [Module R P]
    {s : I → M} (hs : Dense (Submodule.span R (Set.range s) : Set M)) {φ ψ : M →ₗ[R] P}
    (hφ : IsOpen (φ.ker : Set M)) (hψ : IsOpen (ψ.ker : Set M)) (h : ∀ i, φ (s i) = ψ (s i)) :
    φ = ψ := by
  -- Both maps are continuous for the discrete topology on the target.
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  let φ' : M →L[R] P := ⟨φ, (φ.toAddMonoidHom.isLocallyConstant_of_isOpen_ker hφ).continuous⟩
  let ψ' : M →L[R] P := ⟨ψ, (ψ.toAddMonoidHom.isLocallyConstant_of_isOpen_ker hψ).continuous⟩
  have : φ' = ψ' := ContinuousLinearMap.ext_on hs (Set.forall_mem_range.2 h)
  exact congrArg ContinuousLinearMap.toLinearMap this
