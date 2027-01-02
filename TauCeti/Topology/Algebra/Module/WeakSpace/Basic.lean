/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.Separation.Hausdorff
import TauCeti.Topology.Sequences.Basic

/-!
# Convergence in the weak topology

A family converges in `WeakSpace 𝕜 E` exactly when its values under every continuous linear
functional converge (`TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto`); over `RCLike`
scalars the real parts of these values suffice
(`TauCeti.tendsto_toWeakSpace_iff_forall_re_eval_tendsto`). This lets
weak convergence be used without unfolding the definition of `WeakSpace` as a `WeakBilin` space;
for instance, continuous linear maps preserve weak convergence
(`ContinuousLinearMap.tendsto_toWeakSpace_comp`).
More generally, a linear map `u : E →ₗ[𝕜] F` is continuous from `WeakSpace 𝕜 E` to `WeakSpace 𝕜 F`
exactly when `f ∘ u` is continuous for every continuous linear functional `f` on `F`
(`LinearMap.continuous_weakSpace_iff`); Mathlib's `WeakSpace.map` is the case of a continuous
linear map.
Continuous linear maps also preserve relative weak compactness
(`IsCompact.closure_toWeakSpace_image`), and continuous linear equivalences also reflect it
(`ContinuousLinearEquiv.isCompact_closure_toWeakSpace_image_iff`).
No injectivity of the duality pairing is needed, since the weak topology is induced by the
evaluations. Sequential closedness of an image `toWeakSpace 𝕜 E '' s` likewise translates directly
to closure of `s` under limits of weakly convergent sequences
(`TauCeti.isSeqClosed_toWeakSpace_image_iff`), and a weakly Cauchy sequence converges weakly as
soon as one of its subsequences does
(`TauCeti.tendsto_toWeakSpace_of_forall_cauchySeq_of_tendsto_subseq`).

Weak convergence in an indexed product is equivalent to coordinatewise weak convergence
(`TauCeti.tendsto_toWeakSpace_pi_apply` and `TauCeti.tendsto_toWeakSpace_pi_iff`).

When the weak topology is Hausdorff, weak convergence implies convergence in the original topology
for families that eventually stay in a compact set
(`TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact`): on a compact set the two topologies agree.

In an infinite-dimensional space every weak neighbourhood of `0` contains a line through a nonzero
vector (`TauCeti.exists_ne_zero_forall_toWeakSpace_smul_mem_of_mem_nhds_zero`): it contains the
common kernel of finitely many continuous linear functionals, which is nonzero.
-/

public section

open Filter Topology

open RCLike Set in
/-- A continuous linear functional attains its real-part supremum on any nonempty weakly
compact set, without completeness or convexity. -/
theorem StrongDual.exists_isMaxOn_re_of_isCompact_toWeakSpace
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    (f : StrongDual 𝕜 E) {A : Set E} (hne : A.Nonempty) (hA : IsCompact (toWeakSpace 𝕜 E '' A)) :
    ∃ a ∈ A, IsMaxOn (fun b ↦ re (f b)) A a := by
  have hcont : Continuous fun z : WeakSpace 𝕜 E ↦ re (f ((toWeakSpace 𝕜 E).symm z)) :=
    continuous_re.comp (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) f)
  obtain ⟨_, ⟨a, ha, rfl⟩, hmax⟩ := hA.exists_isMaxOn (hne.image _) hcont.continuousOn
  exact ⟨a, ha, fun b hb ↦ by simpa using hmax (mem_image_of_mem _ hb)⟩

namespace TauCeti

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- A family converges weakly exactly when its values under every continuous linear functional
converge. -/
theorem tendsto_toWeakSpace_iff_forall_eval_tendsto {α : Type*} {l : Filter α} {u : α → E}
    {x : E} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x)) ↔
      ∀ f : StrongDual 𝕜 E, Tendsto (fun n ↦ f (u n)) l (𝓝 (f x)) :=
  (IsInducing.induced _).tendsto_nhds_iff.trans tendsto_pi_nhds

/-- A continuous linear map preserves weak convergence: if `u n → x` weakly, then
`L (u n) → L x` weakly. -/
theorem _root_.ContinuousLinearMap.tendsto_toWeakSpace_comp {F : Type*} [AddCommMonoid F]
    [Module 𝕜 F] [TopologicalSpace F] (L : E →L[𝕜] F) {α : Type*} {l : Filter α} {u : α → E}
    {x : E} (h : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 F (L (u n))) l (𝓝 (toWeakSpace 𝕜 F (L x))) :=
  tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun ℓ ↦
    tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h (ℓ.comp L)

/-- A linear map `u : E → F` between topological modules is continuous from `WeakSpace 𝕜 E` to
`WeakSpace 𝕜 F` if and only if `f ∘ u` is continuous for every continuous linear functional `f` on
`F`. -/
theorem _root_.LinearMap.continuous_weakSpace_iff {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace F] (u : E →ₗ[𝕜] F) :
    Continuous (fun x : WeakSpace 𝕜 E ↦ toWeakSpace 𝕜 F (u ((toWeakSpace 𝕜 E).symm x))) ↔
      ∀ f : StrongDual 𝕜 F, Continuous (f ∘ u) := by
  refine ⟨fun hu f ↦ ?_, fun hu ↦ WeakSpace.continuous_of_continuous_eval fun f ↦ ?_⟩
  · have := LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 F) f
    simpa [Function.comp_def] using (this.comp hu).comp WeakSpace.continuous_toWeakSpace
  · simpa [← WeakSpace.pairing_apply_apply] using
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) ⟨f ∘ₗ u, hu f⟩

/-- On the image of `x : E` in the weak space, the map of weak spaces induced by a continuous linear
map `L` is given by `L`. -/
@[simp]
theorem _root_.WeakSpace.map_toWeakSpace {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace F] (L : E →L[𝕜] F) (x : E) :
    WeakSpace.map L (toWeakSpace 𝕜 E x) = toWeakSpace 𝕜 F (L x) :=
  (WeakSpace.map_apply L _).trans (by rw [LinearEquiv.symm_apply_apply])

/-- A continuous linear map sends relatively weakly compact sets to relatively weakly compact
sets. -/
theorem _root_.IsCompact.closure_toWeakSpace_image {F : Type*} [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace F] [R1Space (WeakSpace 𝕜 F)] {S : Set E}
    (hS : IsCompact (closure (toWeakSpace 𝕜 E '' S))) (L : E →L[𝕜] F) :
    IsCompact (closure (toWeakSpace 𝕜 F '' (L '' S))) := by
  simpa only [Set.image_image, WeakSpace.map_toWeakSpace] using
    hS.closure_image (WeakSpace.map L).continuous.continuousOn

/-- The image of a set under a continuous linear equivalence is relatively weakly compact if and
only if the set is. Unlike `IsCompact.closure_toWeakSpace_image`, this needs no separation of the
weak topologies, because the equivalence is a homeomorphism between them. -/
theorem _root_.ContinuousLinearEquiv.isCompact_closure_toWeakSpace_image_iff {F : Type*}
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] (e : E ≃L[𝕜] F) {S : Set E} :
    IsCompact (closure (toWeakSpace 𝕜 F '' (e '' S))) ↔
      IsCompact (closure (toWeakSpace 𝕜 E '' S)) := by
  let Φ : WeakSpace 𝕜 E ≃ₜ WeakSpace 𝕜 F :=
    { toFun := WeakSpace.map (e : E →L[𝕜] F)
      invFun := WeakSpace.map (e.symm : F →L[𝕜] E)
      left_inv := (toWeakSpace 𝕜 E).surjective.forall.2 fun x ↦ by
        simp only [WeakSpace.map_toWeakSpace, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
      right_inv := (toWeakSpace 𝕜 F).surjective.forall.2 fun y ↦ by
        simp only [WeakSpace.map_toWeakSpace, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
      continuous_toFun := (WeakSpace.map (e : E →L[𝕜] F)).continuous
      continuous_invFun := (WeakSpace.map (e.symm : F →L[𝕜] E)).continuous }
  have hΦ (x : E) : Φ (toWeakSpace 𝕜 E x) = toWeakSpace 𝕜 F (e x) :=
    WeakSpace.map_toWeakSpace (e : E →L[𝕜] F) x
  have h : toWeakSpace 𝕜 F '' (e '' S) = Φ '' (toWeakSpace 𝕜 E '' S) := by
    simp only [Set.image_image, hΦ]
  rw [h, ← Φ.image_closure, Φ.isCompact_image]

/-- Weak convergence in a product of topological modules implies coordinatewise weak convergence. -/
theorem tendsto_toWeakSpace_pi_apply {ι α : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]
    {l : Filter α} {u : α → ∀ i, F i} {x : ∀ i, F i}
    (h : Tendsto (fun n ↦ toWeakSpace 𝕜 (∀ i, F i) (u n)) l (𝓝 (toWeakSpace 𝕜 (∀ i, F i) x)))
    (i : ι) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (F i) (u n i)) l (𝓝 (toWeakSpace 𝕜 (F i) (x i))) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at h ⊢
  intro f
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using
    h (f.comp (ContinuousLinearMap.proj (R := 𝕜) (φ := F) i))

/-- **Coordinatewise weak convergence gives weak convergence in an indexed product.** If each
coordinate `u n i` converges weakly to `x i`, then `u n` converges weakly to `x`. -/
theorem tendsto_toWeakSpace_pi_of_forall {ι α : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]
    {l : Filter α} {u : α → ∀ i, F i} {x : ∀ i, F i}
    (h : ∀ i : ι,
      Tendsto (fun n ↦ toWeakSpace 𝕜 (F i) (u n i)) l (𝓝 (toWeakSpace 𝕜 (F i) (x i)))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (∀ i, F i) (u n)) l (𝓝 (toWeakSpace 𝕜 (∀ i, F i) x)) := by
  classical
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
  -- A continuous linear functional on the product only sees finitely many coordinates up to a
  -- small error.
  intro Λ
  rw [Filter.tendsto_def]
  intro U hU
  -- Split `U ∈ 𝓝 (Λ x)` into `W₁ + B ⊆ U` with `W₁` open around `Λ x` and `B ∈ 𝓝 0`.
  have hmem : (fun p : 𝕜 × 𝕜 ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 (Λ x, (0 : 𝕜)) :=
    continuous_add.continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨A, hA, B, hB, hAB⟩ := hmem
  obtain ⟨W₁, hW₁A, hW₁_open, hxW₁⟩ := mem_nhds_iff.mp hA
  have hW₁₂ : ∀ a ∈ W₁, ∀ b ∈ B, a + b ∈ U := fun a ha b hb ↦ hAB (Set.mk_mem_prod (hW₁A ha) hb)
  -- Choose finite coordinate supports for `Λ ⁻¹' W₁ ∈ 𝓝 x` and `Λ ⁻¹' B ∈ 𝓝 0`.
  obtain ⟨s₁, hs₁⟩ := exists_finset_forall_mem_of_mem_nhds
    (Λ.continuous.continuousAt.preimage_mem_nhds (hW₁_open.mem_nhds hxW₁))
  obtain ⟨s₂, hs₂⟩ := exists_finset_forall_mem_of_mem_nhds (x := (0 : ∀ i, F i))
    (Λ.continuous.continuousAt.preimage_mem_nhds (by simpa using hB))
  let s : Finset ι := s₁ ∪ s₂
  let x₀ : ∀ i, F i := fun i ↦ if i ∈ s then x i else 0
  have hx₀_eq : x₀ = ∑ i ∈ s, Pi.single i (x i) := by
    ext j
    by_cases hj : j ∈ s <;> simp [x₀, hj, Finset.sum_apply]
  have hx₀_mem : Λ x₀ ∈ W₁ :=
    hs₁ x₀ fun i hi ↦ by simp [x₀, show i ∈ s from Finset.mem_union_left s₂ hi]
  have hsum : Tendsto (fun n ↦ ∑ i ∈ s, Λ (Pi.single i (u n i))) l (𝓝 (Λ x₀)) := by
    have hcoord : ∀ i : ι,
        Tendsto (fun n ↦ (Λ.comp (ContinuousLinearMap.single 𝕜 F i)) (u n i)) l
          (𝓝 ((Λ.comp (ContinuousLinearMap.single 𝕜 F i)) (x i))) := fun i ↦
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h i))
        (Λ.comp (ContinuousLinearMap.single 𝕜 F i))
    have hfin := tendsto_finsetSum s fun i _ ↦ hcoord i
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      ← map_sum, ← hx₀_eq] using hfin
  have hev : ∀ᶠ n in l, (∑ i ∈ s, Λ (Pi.single i (u n i))) ∈ W₁ :=
    hsum (hW₁_open.mem_nhds hx₀_mem)
  filter_upwards [hev] with n hn
  let y : ∀ i, F i := fun i ↦ if i ∈ s then 0 else u n i
  have hy_mem : Λ y ∈ B :=
    hs₂ y fun i hi ↦ by simp [y, show i ∈ s from Finset.mem_union_right s₁ hi]
  have hun : u n = (∑ i ∈ s, Pi.single i (u n i)) + y := by
    ext j
    by_cases hj : j ∈ s <;> simp [y, hj, Finset.sum_apply]
  have hΛ : Λ (u n) = (∑ i ∈ s, Λ (Pi.single i (u n i))) + Λ y := by
    conv_lhs => rw [hun, map_add, map_sum]
  simpa only [Set.mem_preimage, hΛ] using hW₁₂ _ hn _ hy_mem

/-- Weak convergence in an indexed product of topological modules is equivalent to coordinatewise
weak convergence. -/
theorem tendsto_toWeakSpace_pi_iff {ι α : Type*} {F : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]
    {l : Filter α} {u : α → ∀ i, F i} {x : ∀ i, F i} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (∀ i, F i) (u n)) l (𝓝 (toWeakSpace 𝕜 (∀ i, F i) x)) ↔
      ∀ i : ι, Tendsto (fun n ↦ toWeakSpace 𝕜 (F i) (u n i)) l (𝓝 (toWeakSpace 𝕜 (F i) (x i))) :=
  ⟨tendsto_toWeakSpace_pi_apply, tendsto_toWeakSpace_pi_of_forall⟩

/-- Sequential closedness of `toWeakSpace 𝕜 E '' s` in `WeakSpace 𝕜 E` is equivalent to closure of
`s` under limits of weakly convergent sequences in `E`. -/
theorem isSeqClosed_toWeakSpace_image_iff {s : Set E} :
    IsSeqClosed (toWeakSpace 𝕜 E '' s) ↔
      ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ s) →
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) → x ∈ s :=
  (toWeakSpace 𝕜 E).toEquiv.isSeqClosed_image_iff

/-- If the weak topology is Hausdorff, a family that eventually stays in a compact set and
converges weakly to `a` converges to `a` in the original topology. -/
theorem tendsto_of_tendsto_toWeakSpace_of_isCompact [T2Space (WeakSpace 𝕜 E)] {α : Type*}
    {l : Filter α} {K : Set E} (hK : IsCompact K) {u : α → E} (hu : ∀ᶠ n in l, u n ∈ K) {a : E}
    (h : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E a))) :
    Tendsto u l (𝓝 a) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt hu fun y _ hy ↦ (toWeakSpace 𝕜 E).injective ?_
  -- A cluster point in the original topology is a weak cluster point, and the weak topology is
  -- Hausdorff.
  have hy' : MapClusterPt (toWeakSpace 𝕜 E y) l (fun n ↦ toWeakSpace 𝕜 E (u n)) :=
    hy.tendsto_comp ((toWeakSpaceCLM 𝕜 E).continuous.tendsto y)
  exact eq_of_nhds_neBot (hy'.neBot.mono (inf_le_inf_left _ h))

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Over `RCLike` scalars, a family converges weakly exactly when the real parts of its values
under every continuous linear functional converge: the imaginary part of `f` is the negated real
part of `I • f`. -/
theorem tendsto_toWeakSpace_iff_forall_re_eval_tendsto {α : Type*} {l : Filter α} {u : α → E}
    {x : E} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x)) ↔
      ∀ f : StrongDual 𝕜 E, Tendsto (fun n ↦ RCLike.re (f (u n))) l (𝓝 (RCLike.re (f x))) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h f ↦ (RCLike.continuous_re.tendsto _).comp (h f), fun h f ↦ ?_⟩
  have him : Tendsto (fun n ↦ RCLike.im (f (u n))) l (𝓝 (RCLike.im (f x))) := by
    simpa [RCLike.I_mul_re] using (h ((RCLike.I : 𝕜) • f)).neg
  simpa [RCLike.re_add_im] using
    ((RCLike.continuous_ofReal.tendsto _).comp (h f)).add
      (((RCLike.continuous_ofReal.tendsto _).comp him).mul_const (RCLike.I : 𝕜))

end RCLike

section Uniform

variable {𝕜 E : Type*} [CommSemiring 𝕜] [UniformSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- A weakly Cauchy sequence, one whose values under every continuous linear functional form a
Cauchy sequence, converges weakly to the weak limit of any of its subsequences. -/
theorem tendsto_toWeakSpace_of_forall_cauchySeq_of_tendsto_subseq {u : ℕ → E}
    (hu : ∀ f : StrongDual 𝕜 E, CauchySeq fun n ↦ f (u n)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {x : E}
    (hlim : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (φ n))) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim ⊢
  exact fun f ↦ tendsto_nhds_of_cauchySeq_of_subseq (hu f) hφ (hlim f)

end Uniform

section Field

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- In an infinite-dimensional space, every weak neighbourhood of `0` contains the line through
some nonzero vector. -/
theorem exists_ne_zero_forall_toWeakSpace_smul_mem_of_mem_nhds_zero
    (hE : ¬ FiniteDimensional 𝕜 E) {U : Set (WeakSpace 𝕜 E)} (hU : U ∈ 𝓝 0) :
    ∃ x : E, x ≠ 0 ∧ ∀ c : 𝕜, toWeakSpace 𝕜 E (c • x) ∈ U := by
  -- The weak topology is induced by the evaluations at continuous linear functionals, so `U`
  -- contains the points where finitely many functionals `f ∈ I` are close to `0`.
  have hnhds : 𝓝 (0 : WeakSpace 𝕜 E) =
      comap (fun (x : WeakSpace 𝕜 E) (f : StrongDual 𝕜 E) ↦ f ((toWeakSpace 𝕜 E).symm x))
        (𝓝 fun f ↦ f ((toWeakSpace 𝕜 E).symm 0)) :=
    nhds_induced _ _
  rw [hnhds] at hU
  obtain ⟨t, ht, htU⟩ := mem_comap.1 hU
  obtain ⟨I, hI⟩ := exists_finset_forall_mem_of_mem_nhds ht
  -- The common kernel of the functionals in `I` has finite codimension, so it is nonzero.
  let Φ : E →ₗ[𝕜] (I → 𝕜) := LinearMap.pi fun f ↦ (f.val : E →L[𝕜] 𝕜).toLinearMap
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ LinearMap.ker Φ, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun hker ↦
      hE (FiniteDimensional.of_injective Φ (LinearMap.ker_eq_bot.1 hker))
  refine ⟨x, hx0, fun c ↦ htU (hI _ fun f hf ↦ ?_)⟩
  have hfx : (f : E →L[𝕜] 𝕜) x = 0 := congr_fun (LinearMap.mem_ker.1 hx) ⟨f, hf⟩
  simp [hfx]

end Field

end TauCeti
