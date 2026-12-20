/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-5.6 Thinking
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining

/-!
# Sylvester equations for partial linear maps

The domain-aware Sylvester equation `A X - X B = C` for partially defined
operators `A` and `B` and continuous linear maps `X` and `C` between topological modules.

The equation requires `X` to carry the domain of `B` into that of `A`.
It specializes the ordinary Sylvester equation of continuous linear maps and is preserved by
addition, negation, subtraction, scalar multiplication and finite sums of solutions and
right-hand sides. The homogeneous equation `A X - X B = 0` says exactly that `X`
intertwines `B` with `A` in the domain-aware sense of `LinearPMap.Intertwines`.

Solutions compose by the Leibniz rule: from `A X - X B = C` and `B Y - Y B' = D` one gets
`A (X Y) - (X Y) B' = C Y + X D` (`LinearPMap.SylvesterEquation.comp`). The equation says that
`(X x, X (B x) + C x)` lies in the graph of `A` for every `x` in the domain of `B`
(`LinearPMap.sylvesterEquation_iff_forall_mem_graph`), so for a closed operator `A` the pairs
`(X, C)` solving it form a closed set (`LinearPMap.isClosed_setOf_sylvesterEquation`). Hence, for
closed `A`, a family of solutions whose operators and right-hand sides both sum gives a solution
for the sums (`LinearPMap.SylvesterEquation.of_hasSum`).

Adapted from the Kitware DKPS formalization,
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/Sylvester.lean`.
-/

public section

namespace LinearPMap

variable {𝕜 E F G : Type*} [Ring 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]

/-- A domain-aware Sylvester equation `A X - X B = C`: `X` maps the domain
of `B` into the domain of `A`, and the operator identity holds there. -/
structure SylvesterEquation
    (A : E →ₗ.[𝕜] E) (B : F →ₗ.[𝕜] F)
    (X C : F →L[𝕜] E) : Prop where
  /-- The continuous unknown carries the domain of `B` into that of `A`. -/
  mapsTo_domain : ∀ x : B.domain, X (x : F) ∈ A.domain
  /-- The Sylvester identity on vectors in the domain of `B`. -/
  equation : ∀ x : B.domain,
    A ⟨X (x : F), mapsTo_domain x⟩ - X (B x) = C (x : F)

/-- The homogeneous domain-aware Sylvester equation `A X - X B = 0` says exactly that `X`
intertwines `B` with `A`. -/
theorem sylvesterEquation_zero_iff_intertwines {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {X : F →L[𝕜] E} : SylvesterEquation A B X 0 ↔ B.Intertwines A X :=
  ⟨fun h => ⟨h.mapsTo_domain, fun x => (sub_eq_zero.mp (by simpa using h.equation x)).symm⟩,
    fun h => ⟨h.mem_domain, fun x => by simpa using sub_eq_zero.mpr (h.apply_eq x).symm⟩⟩

namespace SylvesterEquation

variable {X Y C D : F →L[𝕜] E}

/-- The domain-aware equation for full-domain partial operators is equivalent
to the ordinary Sylvester equation between everywhere-defined continuous linear maps. -/
@[simp] theorem toPMap_top_iff [IsTopologicalAddGroup E] {A : E →L[𝕜] E} {B : F →L[𝕜] F} :
    SylvesterEquation (A.toLinearMap.toPMap ⊤) (B.toLinearMap.toPMap ⊤) X C ↔
      A ∘L X - X ∘L B = C := by
  refine ⟨fun h => ?_, fun h => ⟨fun _ => Submodule.mem_top, fun x => ?_⟩⟩
  · ext x
    simpa [LinearMap.toPMap_apply] using h.equation ⟨x, Submodule.mem_top⟩
  · rcases x with ⟨x, hx⟩
    simpa [LinearMap.toPMap_apply] using DFunLike.congr_fun h x

/-- An ordinary Sylvester equation between everywhere-defined continuous linear maps induces
an equation between the corresponding full-domain partial operators. -/
theorem toPMap_top [IsTopologicalAddGroup E] {A : E →L[𝕜] E} {B : F →L[𝕜] F}
    (hEq : A ∘L X - X ∘L B = C) :
    SylvesterEquation (A.toLinearMap.toPMap ⊤) (B.toLinearMap.toPMap ⊤) X C :=
  toPMap_top_iff.mpr hEq

/-- The zero map solves the homogeneous domain-aware equation. -/
theorem zero (A : E →ₗ.[𝕜] E) (B : F →ₗ.[𝕜] F) : SylvesterEquation A B 0 0 where
  mapsTo_domain _ := A.domain.zero_mem
  equation _ := by simpa using congrArg A ((Submodule.mk_eq_zero _ A.domain.zero_mem).mpr rfl)

variable {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}

/-- Domain-aware Sylvester equations are preserved by addition. -/
theorem add [ContinuousAdd E] (hX : SylvesterEquation A B X C)
    (hY : SylvesterEquation A B Y D) : SylvesterEquation A B (X + Y) (C + D) where
  mapsTo_domain x := A.domain.add_mem (hX.mapsTo_domain x) (hY.mapsTo_domain x)
  equation x := by
    -- The domain vector `(X + Y) x` is the sum of the domain vectors `X x` and `Y x`.
    have hsum : (⟨(X + Y) x, A.domain.add_mem (hX.mapsTo_domain x) (hY.mapsTo_domain x)⟩ :
        A.domain) = ⟨X x, hX.mapsTo_domain x⟩ + ⟨Y x, hY.mapsTo_domain x⟩ := by ext; simp
    rw [hsum, A.map_add]
    simpa [add_sub_add_comm] using congr($(hX.equation x) + $(hY.equation x))

/-- Domain-aware Sylvester equations are preserved by negation. -/
theorem neg [IsTopologicalAddGroup E] (hX : SylvesterEquation A B X C) :
    SylvesterEquation A B (-X) (-C) where
  mapsTo_domain x := A.domain.neg_mem (hX.mapsTo_domain x)
  equation x := by
    -- The domain vector `(-X) x` is the negative of the domain vector `X x`.
    have hneg : (⟨(-X) x, A.domain.neg_mem (hX.mapsTo_domain x)⟩ : A.domain) =
        -⟨X x, hX.mapsTo_domain x⟩ := by ext; simp
    rw [hneg, A.map_neg]
    simpa [neg_add_eq_sub] using congr(-$(hX.equation x))

/-- Domain-aware Sylvester equations are preserved by subtraction. -/
theorem sub [IsTopologicalAddGroup E] (hX : SylvesterEquation A B X C)
    (hY : SylvesterEquation A B Y D) : SylvesterEquation A B (X - Y) (C - D) := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

/-- Domain-aware Sylvester equations are preserved by scalar multiplication. -/
theorem smul [SMulCommClass 𝕜 𝕜 E] [ContinuousConstSMul 𝕜 E]
    (hX : SylvesterEquation A B X C) (c : 𝕜) : SylvesterEquation A B (c • X) (c • C) where
  mapsTo_domain x := A.domain.smul_mem c (hX.mapsTo_domain x)
  equation x := by
    -- The domain vector `(c • X) x` is `c` times the domain vector `X x`.
    have hsmul : (⟨(c • X) x, A.domain.smul_mem c (hX.mapsTo_domain x)⟩ : A.domain) =
        c • ⟨X x, hX.mapsTo_domain x⟩ := by ext; simp
    rw [hsmul, A.map_smul]
    simpa [smul_sub] using congr(c • $(hX.equation x))

/-- Domain-aware Sylvester equations are preserved by finite sums. -/
theorem sum [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f g : ι → F →L[𝕜] E}
    (h : ∀ i ∈ s, SylvesterEquation A B (f i) (g i)) :
    SylvesterEquation A B (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero A B
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

/-- The identity solves the homogeneous domain-aware Sylvester equation `A 1 - 1 A = 0`. -/
theorem one (A : E →ₗ.[𝕜] E) : SylvesterEquation A A 1 0 :=
  sylvesterEquation_zero_iff_intertwines.2 (intertwines_id A)

/-- **Leibniz rule for Sylvester equations.** If `A X - X B = C` and `B Y - Y B' = D`, then
`A (X Y) - (X Y) B' = C Y + X D`. -/
theorem comp [ContinuousAdd E] {B' : G →ₗ.[𝕜] G} {Y D : G →L[𝕜] F}
    (hX : SylvesterEquation A B X C) (hY : SylvesterEquation B B' Y D) :
    SylvesterEquation A B' (X ∘L Y) (C ∘L Y + X ∘L D) where
  mapsTo_domain x := hX.mapsTo_domain ⟨Y x, hY.mapsTo_domain x⟩
  equation x := by
    have h₁ := hX.equation ⟨Y x, hY.mapsTo_domain x⟩
    have h₂ := hY.equation x
    dsimp only at h₁
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply]
    rw [← h₂, X.map_sub, ← h₁]
    abel

/-- **Leibniz rule for endomorphisms.** If `A X - X A = C` and `A Y - Y A = D`, then
`A (X Y) - (X Y) A = C Y + X D`. -/
theorem mul [ContinuousAdd E] {A : E →ₗ.[𝕜] E} {X Y C D : E →L[𝕜] E}
    (hX : SylvesterEquation A A X C) (hY : SylvesterEquation A A Y D) :
    SylvesterEquation A A (X * Y) (C * Y + X * D) :=
  hX.comp hY

/-- Two continuous right-hand sides of the same domain-aware Sylvester equation agree if the
source operator's domain is dense. -/
theorem eq_of_dense [T2Space E] {C₁ C₂ : F →L[𝕜] E}
    (h₁ : SylvesterEquation A B X C₁) (h₂ : SylvesterEquation A B X C₂)
    (hd : Dense (B.domain : Set F)) : C₁ = C₂ :=
  ContinuousLinearMap.ext <| congrFun <| Continuous.ext_on hd
    C₁.continuous C₂.continuous fun y hy ↦ (h₁.equation ⟨y, hy⟩).symm.trans (h₂.equation ⟨y, hy⟩)

end SylvesterEquation

/-- The domain-aware Sylvester equation `A X - X B = C` says that `(X x, X (B x) + C x)` lies in
the graph of `A` for every `x` in the domain of `B`. -/
theorem sylvesterEquation_iff_forall_mem_graph {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {X C : F →L[𝕜] E} :
    SylvesterEquation A B X C ↔ ∀ x : B.domain, (X x, X (B x) + C x) ∈ A.graph := by
  refine ⟨fun h x ↦ (mem_graph_iff A).2 ⟨⟨X x, h.mapsTo_domain x⟩, rfl,
    (sub_eq_iff_eq_add'.1 (h.equation x))⟩, fun h ↦ ?_⟩
  choose y hy₁ hy₂ using fun x : B.domain ↦ (mem_graph_iff A).1 (h x)
  dsimp only at hy₁ hy₂
  have hmem (x : B.domain) : X x ∈ A.domain := hy₁ x ▸ (y x).property
  refine ⟨hmem, fun x ↦ sub_eq_iff_eq_add'.2 ?_⟩
  rw [← hy₂ x]
  exact congrArg A (Subtype.ext (hy₁ x).symm)

section Closed

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [ContinuousSMul 𝕜 F]
  {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}

/-- For a closed operator `A`, the pairs `(X, C)` of bounded operators solving the domain-aware
Sylvester equation `A X - X B = C` form a closed set. -/
theorem isClosed_setOf_sylvesterEquation (hA : A.IsClosed) :
    _root_.IsClosed {p : (F →L[𝕜] E) × (F →L[𝕜] E) | SylvesterEquation A B p.1 p.2} := by
  simp only [sylvesterEquation_iff_forall_mem_graph, Set.ofPred_forall]
  exact isClosed_iInter fun x ↦ hA.preimage <|
    ((continuous_eval_const _).comp continuous_fst).prodMk
      (((continuous_eval_const _).comp continuous_fst).add
        ((continuous_eval_const _).comp continuous_snd))

/-- For a closed operator `A`, a summable family of solutions of the domain-aware Sylvester
equation `A X - X B = C`, with summable right-hand sides, sums to a solution. -/
theorem SylvesterEquation.of_hasSum (hA : A.IsClosed) {ι : Type*} {f g : ι → F →L[𝕜] E}
    {X C : F →L[𝕜] E} (h : ∀ i, SylvesterEquation A B (f i) (g i)) (hf : HasSum f X)
    (hg : HasSum g C) : SylvesterEquation A B X C :=
  (isClosed_setOf_sylvesterEquation hA).mem_of_tendsto (Filter.Tendsto.prodMk_nhds hf hg)
    (Filter.Eventually.of_forall fun s ↦ SylvesterEquation.sum s fun i _ ↦ h i)

end Closed

end LinearPMap
