/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Constructions.Pi

/-!
# Uniform local constancy on compact sets

A locally constant family `f : X × P → A` is locally constant in its parameter `p : P`,
uniformly over any compact set `K ⊆ X`. The neighbourhood of a parameter can therefore be
chosen independently of the point of `K`. This is the compactness input for uniform local
constancy of translations on compact groups.

Applied to `K` the whole of a compact space `X`, it shows that a family `f : P → X → A` of
functions on `X` is locally constant as soon as `Function.uncurry f` is
(`IsLocallyConstant.of_uncurry`); `IsLocallyConstant.of_uncurry_coe` is the same statement for a
family of bundled functions, valued in any `FunLike` type. For functions with values in a discrete
space, local constancy is continuity, so such a family `F : P → C` is continuous, for any topology
on `C`, as soon as `(p, x) ↦ F p x` is continuous (`Continuous.of_uncurry_coe`).

If `φ` is locally constant and constant off a compact set, then composing it with a jointly
continuous family of maps `f p` that have jointly continuous left inverses gives a locally constant
family `p ↦ φ ∘ f p` (`IsLocallyConstant.comp_of_leftInverse`). This is
`New.schwartzBruhat.isLocallyConstant_curry` of `lsernau/grh-lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`,
[grh/src/Lib/Adelic/Adeles/LocalFactors.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/LocalFactors.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from compactly supported complex functions to functions constant off a compact set.

In particular, such a `φ` on a topological additive group with a continuous scalar action is
invariant under translation by `r • t`, for all `t` in a compact set at once, when the scalar `r` is
close enough to `0` (`IsLocallyConstant.eventually_forall_smul_add_eq`). This is adapted from
`New.Exchange.exists_pow_smul_add_eq` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which treats matrices over a finite product of
local fields and the powers of a uniformizer.

A locally constant function takes only finitely many values on a compact set
(`IsLocallyConstant.finite_image_of_isCompact`), extending Mathlib's
`IsLocallyConstant.range_finite` for compact spaces. On a compact product, a locally constant
function depends on only finitely many coordinates (`IsLocallyConstant.exists_finset_dependsOn`).
-/

public section

open Filter Topology

namespace IsLocallyConstant

variable {X P A : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- A locally constant function takes finitely many values on a compact set. -/
theorem finite_image_of_isCompact {f : X → A} (hf : IsLocallyConstant f) {K : Set X}
    (hK : IsCompact K) : (f '' K).Finite := by
  have := isCompact_iff_compactSpace.1 hK
  rw [Set.image_eq_range]
  exact (hf.comp_continuous continuous_subtypeVal).range_finite

/-- A locally constant function on a compact product depends on only finitely many coordinates. -/
theorem exists_finset_dependsOn {ι : Type*} {π : ι → Type*} [∀ i, TopologicalSpace (π i)]
    [CompactSpace (Π i, π i)] {f : (Π i, π i) → A} (hf : IsLocallyConstant f) :
    ∃ s : Finset ι, DependsOn f s := by
  classical
  -- Each fibre of `f` is open, so it contains a basic cylinder around each of its points.
  choose I u hu hsub using fun x ↦ isOpen_pi_iff.1 (hf.isOpen_fiber (f x)) x rfl
  -- Finitely many of these cylinders cover the compact product.
  obtain ⟨t, ht⟩ := TauCeti.exists_finset_forall_exists_mem_set_pi I u hu
  refine ⟨t.biUnion I, fun y y' hyy' ↦ ?_⟩
  obtain ⟨x, hx, hy⟩ := ht y
  have hy' : y' ∈ (I x : Set ι).pi (u x) := fun i hi ↦
    hyy' i (Finset.mem_biUnion.2 ⟨x, hx, hi⟩) ▸ hy i hi
  exact (hsub x hy).trans (hsub x hy').symm

/-- A locally constant family is locally constant in its parameter, uniformly on a compact set. -/
theorem exists_isOpen_forall_mem_eq {f : X × P → A} (hf : IsLocallyConstant f)
    {K : Set X} (hK : IsCompact K) (p₀ : P) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ x ∈ K, f (x, p) = f (x, p₀) := by
  have hopen : IsOpen {q : X × P | f q = f (q.1, p₀)} :=
    (hf.prodMk (hf.comp_continuous (continuous_fst.prodMk continuous_const)))
      {a : A × A | a.1 = a.2}
  -- Mathlib's tube lemma applies to this open agreement locus containing `K × {p₀}`.
  obtain ⟨u, v, -, hvopen, hKu, hv, huv⟩ :=
    generalized_tube_lemma hK isCompact_singleton hopen fun q hq ↦ congrArg f (Prod.ext rfl hq.2)
  exact ⟨v, hvopen, hv rfl, fun p hp x hx ↦ huv (Set.mk_mem_prod (hKu hx) hp)⟩

/-- A family `f : P → X → A` of functions on a compact space `X` is locally constant if
`Function.uncurry f` is locally constant on `P × X`. -/
theorem of_uncurry [CompactSpace X] {f : P → X → A} (hf : IsLocallyConstant (Function.uncurry f)) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun p₀ ↦ ?_
  obtain ⟨V, hVopen, hp₀, hV⟩ :=
    (hf.comp_continuous continuous_swap).exists_isOpen_forall_mem_eq isCompact_univ p₀
  exact ⟨V, hVopen, hp₀, fun p hp ↦ funext fun x ↦ hV p hp x (Set.mem_univ x)⟩

/-- A family `F : P → C` of bundled functions on a compact space `X`, valued in any `FunLike` type
`C`, is locally constant if `(p, x) ↦ F p x` is locally constant on `P × X`. This is
`IsLocallyConstant.of_uncurry` for the family of coercions `p ↦ ⇑(F p)`. -/
theorem of_uncurry_coe [CompactSpace X] {C : Type*} [FunLike C X A] {F : P → C}
    (hF : IsLocallyConstant (Function.uncurry fun p x ↦ F p x)) : IsLocallyConstant F :=
  desc F DFunLike.coe (of_uncurry hF) DFunLike.coe_injective

/-- Let `f p : Y → X` be maps with left inverses `g p`, both jointly continuous in the parameter
`p` and the point. If `φ` is locally constant and equal to a constant `a` off a compact set, then
the family `p ↦ φ ∘ f p` is locally constant in `p`. -/
theorem comp_of_leftInverse {Y : Type*} [TopologicalSpace Y] {φ : X → A}
    (hφ : IsLocallyConstant φ) {K : Set X} (hK : IsCompact K) {a : A} (hφK : ∀ x ∉ K, φ x = a)
    {f : P → Y → X} {g : P → X → Y} (hgf : ∀ p, Function.LeftInverse (g p) (f p))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    IsLocallyConstant fun p y ↦ φ (f p y) := by
  refine (iff_exists_open _).2 fun k ↦ ?_
  -- The functions `x ↦ φ (f p (g q x))` agree on `K` for `(p, q)` near `(k, k)`.
  have hψ : IsLocallyConstant fun z : X × P × P ↦ φ (f z.2.1 (g z.2.2 z.1)) :=
    hφ.comp_continuous (hf.comp (continuous_snd.fst.prodMk
      (hg.comp (continuous_snd.snd.prodMk continuous_fst))))
  obtain ⟨V, hV, hkV, hVK⟩ := hψ.exists_isOpen_forall_mem_eq hK (k, k)
  obtain ⟨U, hU, hkU, hUV⟩ := exists_nhds_square (hV.mem_nhds hkV)
  -- If `φ (f q y) ≠ a`, compare `(p, q)` with `(q, q)` at the point `f q y` of `K`.
  have key {p q : P} (hp : p ∈ U) (hq : q ∈ U) {y : Y} (hy : φ (f q y) ≠ a) :
      φ (f p y) = φ (f q y) := by
    have hx : f q y ∈ K := by_contra fun h ↦ hy (hφK _ h)
    have h₁ := hVK (p, q) (hUV ⟨hp, hq⟩) _ hx
    have h₂ := hVK (q, q) (hUV ⟨hq, hq⟩) _ hx
    rw [hgf q y] at h₁ h₂
    exact h₁.trans h₂.symm
  refine ⟨U, hU, hkU, fun p hp ↦ funext fun y ↦ ?_⟩
  by_cases hk : φ (f k y) = a
  · by_cases hpa : φ (f p y) = a
    · rw [hk, hpa]
    · exact (key hkU hp hpa).symm
  · exact key hp hkU hk

/-- Let `φ` be locally constant and equal to a constant off a compact set, and let the scalars
`r i` tend to `0`. Then eventually `φ` is invariant under translation by `r i • t`, for all `t` in a
given compact set at once. -/
theorem eventually_forall_smul_add_eq {R E ι : Type*} [Zero R] [TopologicalSpace R] [AddGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [SMulWithZero R E] [ContinuousSMul R E]
    {φ : E → A} (hφ : IsLocallyConstant φ) {K L : Set E} (hK : IsCompact K) {a : A}
    (hφK : ∀ y ∉ K, φ y = a) (hL : IsCompact L) {l : Filter ι} {r : ι → R}
    (hr : Tendsto r l (𝓝 0)) : ∀ᶠ i in l, ∀ t ∈ L, ∀ y, φ (r i • t + y) = φ y := by
  -- The translations that fix `φ` form an open set, which contains `0`.
  have h_tr : IsLocallyConstant fun t y : E ↦ φ (t + y) :=
    hφ.comp_of_leftInverse hK hφK (g := fun t y ↦ -t + y) (fun t y ↦ by simp)
      (by fun_prop) (by fun_prop)
  have h_nhds : ∀ᶠ c in 𝓝 (0 : R), ∀ t ∈ L, (fun y ↦ φ (c • t + y)) = φ :=
    hL.eventually_forall_of_forall_eventually fun t _ ↦
      continuous_smul.continuousAt.eventually ((h_tr.isOpen_fiber φ).mem_nhds (by simp))
  exact (hr.eventually h_nhds).mono fun i hi t ht y ↦ congrFun (hi t ht) y

end IsLocallyConstant

namespace Continuous

variable {X P A C : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace A]
  [DiscreteTopology A] [TopologicalSpace C] [FunLike C X A]

/-- A family `F : P → C` of bundled functions on a compact space `X`, with values in a discrete
space `A`, is continuous for any topology on `C` if `(p, x) ↦ F p x` is continuous on `P × X`.
This is the continuity form of `IsLocallyConstant.of_uncurry_coe`. -/
theorem of_uncurry_coe [CompactSpace X] {F : P → C}
    (hF : Continuous (Function.uncurry fun p x ↦ F p x)) : Continuous F :=
  (IsLocallyConstant.of_uncurry_coe ((IsLocallyConstant.iff_continuous _).2 hF)).continuous

end Continuous
