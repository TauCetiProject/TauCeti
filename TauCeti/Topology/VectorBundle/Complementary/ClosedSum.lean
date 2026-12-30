/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# Sums and lines of closed families of fibre subspaces

Let `E` be a real or complex vector bundle over `B`, and let `V x` be a subspace of the fibre over
each point `x` of a subset `Λ ⊆ B`. The family is closed over `Λ` when its carrier, the set of
vectors `v` over `Λ` with `v ∈ V v.proj`, is closed in the part of the total space over `Λ`.

* If `V` and `W` are closed over `Λ` with `V x ∩ W x = 0` at every `x ∈ Λ`, and the model fibre is
  finite-dimensional, then `x ↦ V x ⊕ W x` is closed over `Λ`
  (`TauCeti.BundleSubspace.isClosed_sup`).
* If `σ` is a section which is continuous on `Λ` and has no zero there, then the lines spanned by
  `σ x` are closed over `Λ` (`TauCeti.BundleSubspace.isClosed_span_singleton`).

Disjointness cannot be omitted in the first statement: in the trivial bundle over `ℝ` with fibre
`ℝ²`, the lines spanned by `(1, 0)` and by `(1, x)` form closed families, and their sum is `ℝ²` for
`x ≠ 0` and a line for `x = 0`.

These statements supply the hypotheses of
`TauCeti.BundleSubspace.continuousOn_projectionInCoordinates` for splittings with more than two
summands.

For the sum, let `a + b` be the coordinates, in a trivialization at `x₀`, of a sum in `V x ⊕ W x`
approaching a vector `w` over `x₀`. The scaled summands `t a` and `t b`, where `t = (1 + ‖a‖)⁻¹`,
stay in a compact set and have limits `c ∈ V x₀` and `s w - c ∈ W x₀`, where `s = lim t` and
`‖c‖ = 1 - s`. If `s = 0` then `c` is a unit vector of `V x₀ ∩ W x₀`, which is impossible; so
`s ≠ 0`, and `w` lies in `V x₀ ⊕ W x₀`.
-/

public section

open Bundle Filter Set
open scoped Topology

namespace TauCeti.BundleSubspace

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [∀ b, AddCommGroup (E b)]
  [∀ b, Module 𝕜 (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] {Λ : Set B} {V W : ∀ x : Λ, Submodule 𝕜 (E (x : B))}

omit [NormedSpace 𝕜 F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] in
/-- Limits of vectors of a closed family, read in a trivialization: if the vectors with
coordinates `c z` over `b z` lie in the family, `b` tends to `x₀` and `c` tends to `c₀`, then the
vector with coordinate `c₀` over `x₀` lies in the family. -/
private theorem symm_mem_of_tendsto
    (hV : IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} |
      v.val.snd ∈ V ⟨v.val.proj, v.property⟩})
    (e : Trivialization F (π F E)) {x₀ : Λ} (hx₀ : (x₀ : B) ∈ e.baseSet) {X : Type*}
    {l : Filter X} [l.NeBot] {b : X → Λ} {c : X → F} {c₀ : F}
    (hb : Tendsto (fun z ↦ (b z : B)) l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀))
    (h : ∀ᶠ z in l, e.symm (b z) (c z) ∈ V (b z)) :
    e.symm x₀ c₀ ∈ V x₀ := by
  have hmem : e.baseSet ×ˢ (univ : Set F) ∈ 𝓝 ((x₀ : B), c₀) :=
    (e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hx₀, trivial⟩
  have hlim : Tendsto (fun z ↦ (⟨⟨b z, e.symm (b z) (c z)⟩, (b z).property⟩ :
      {v : TotalSpace F E // v.proj ∈ Λ})) l
      (𝓝 ⟨⟨x₀, e.symm x₀ c₀⟩, x₀.property⟩) :=
    tendsto_subtype_rng.2
      ((e.continuousOn_symm.continuousAt hmem).tendsto.comp (hb.prodMk_nhds hc))
  exact hV.mem_of_tendsto hlim h

omit [NormedSpace 𝕜 F] [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] in
/-- The base points and the coordinates in a trivialization of vectors over `Λ` converge to those of
the limit vector. -/
private theorem tendsto_proj_and_coord (e : Trivialization F (π F E))
    {v₀ : {v : TotalSpace F E // v.proj ∈ Λ}} (hx₀ : v₀.val.proj ∈ e.baseSet)
    {l : Filter {v : TotalSpace F E // v.proj ∈ Λ}} (hl : l ≤ 𝓝 v₀) :
    Tendsto (fun v ↦ v.val.proj) l (𝓝 v₀.val.proj) ∧
      Tendsto (fun v ↦ (e v.val).2) l (𝓝 (e v₀.val).2) := by
  have hval : Tendsto Subtype.val l (𝓝 v₀.val) := (continuous_subtypeVal.tendsto v₀).mono_left hl
  exact ⟨((FiberBundle.continuous_proj F E).tendsto _).comp hval,
    (e.continuousAt (e.mem_source.2 hx₀)).snd.tendsto.comp hval⟩

/-- The coordinates of a sum `v ∈ V x ⊕ W x` split as `a + b`, where the vectors with coordinates
`t a` and `t b` lie in `V x` and `W x` for every scalar `t`. -/
private theorem exists_coordinate_split (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {x : Λ}
    (hx : (x : B) ∈ e.baseSet) {v : E (x : B)} (hv : v ∈ V x ⊔ W x) :
    ∃ a : F, ∀ t : 𝕜, e.symm x (t • a) ∈ V x ∧
      e.symm x (t • (e ⟨x, v⟩).2 - t • a) ∈ W x := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
  set φ := e.continuousLinearEquivAt 𝕜 (x : B) hx
  have hφ (z : E (x : B)) : e.symm x (φ z) = z := e.symm_apply_apply_mk hx z
  have hφ' (z : E (x : B)) : (e ⟨x, z⟩).2 = φ z :=
    congr($(e.apply_eq_prod_continuousLinearEquivAt 𝕜 x hx z).2)
  refine ⟨φ p, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [← map_smul, hφ]
    exact (V x).smul_mem t hp
  · rw [hφ', ← smul_sub, ← map_sub, add_sub_cancel_left, ← map_smul, hφ]
    exact (W x).smul_mem t hq

/-- Along an ultrafilter, the scalars `t = (1 + ‖a‖)⁻¹` and the bounded vectors `t a` have limits
`s` and `c` with `‖c‖ = 1 - s`. -/
private theorem exists_tendsto_inv_one_add_norm_smul [ProperSpace F] {X : Type*}
    (u : Ultrafilter X) (a : X → F) :
    ∃ (s : ℝ) (c : F), ‖c‖ = 1 - s ∧
      Tendsto (fun x ↦ (((1 + ‖a x‖)⁻¹ : ℝ) : 𝕜)) u (𝓝 (s : 𝕜)) ∧
      Tendsto (fun x ↦ (((1 + ‖a x‖)⁻¹ : ℝ) : 𝕜) • a x) u (𝓝 c) := by
  have ht (x) : 0 < 1 + ‖a x‖ := by positivity
  have hnorm (x) : ‖(((1 + ‖a x‖)⁻¹ : ℝ) : 𝕜) • a x‖ = 1 - (1 + ‖a x‖)⁻¹ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (ht x))]
    have := (ht x).ne'
    field_simp
    ring
  obtain ⟨s, -, hs⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map fun x ↦ (1 + ‖a x‖)⁻¹)
    (le_principal_iff.2 (Eventually.of_forall (f := (u : Filter X)) fun x ↦
      (⟨(inv_pos.2 (ht x)).le, sub_nonneg.1 (hnorm x ▸ norm_nonneg _)⟩ :
        (1 + ‖a x‖)⁻¹ ∈ Icc (0 : ℝ) 1)))
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : F) 1).ultrafilter_le_nhds
    (u.map fun x ↦ (((1 + ‖a x‖)⁻¹ : ℝ) : 𝕜) • a x)
    (le_principal_iff.2 (Eventually.of_forall (f := (u : Filter X)) fun x ↦
      mem_closedBall_zero_iff.2 ((hnorm x).trans_le (sub_le_self _ (inv_pos.2 (ht x)).le))))
  rw [Ultrafilter.coe_map] at hs hc
  exact ⟨s, c,
    tendsto_nhds_unique (Tendsto.norm hc) (by simpa only [hnorm] using Tendsto.const_sub 1 hs),
    (RCLike.continuous_ofReal.tendsto s).comp hs, hc⟩

variable [VectorBundle 𝕜 F E]

/-- **Sums of disjoint closed families of fibre subspaces are closed.** If the model fibre is
finite-dimensional, `V` and `W` have closed carriers over `Λ` and `V x ∩ W x = 0` for every
`x ∈ Λ`, then `x ↦ V x ⊕ W x` has closed carrier over `Λ`. -/
theorem isClosed_sup [FiniteDimensional 𝕜 F]
    (hV : IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} |
      v.val.snd ∈ V ⟨v.val.proj, v.property⟩})
    (hW : IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} |
      v.val.snd ∈ W ⟨v.val.proj, v.property⟩})
    (hVW : ∀ x, Disjoint (V x) (W x)) :
    IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} |
      v.val.snd ∈ V ⟨v.val.proj, v.property⟩ ⊔ W ⟨v.val.proj, v.property⟩} := by
  have : ProperSpace F := FiniteDimensional.proper_rclike 𝕜 F
  refine isClosed_iff_ultrafilter.2 fun v₀ u hu hS ↦ ?_
  set e := trivializationAt F E v₀.val.proj
  have hx₀ : v₀.val.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  obtain ⟨hproj, hcoord⟩ := tendsto_proj_and_coord e hx₀ hu
  -- the coordinate `a v` of the component of `v` in `V`
  have hsplit : ∀ᶠ v : {v : TotalSpace F E // v.proj ∈ Λ} in u, ∃ a : F, ∀ t : 𝕜,
      e.symm v.val.proj (t • a) ∈ V ⟨v.val.proj, v.property⟩ ∧
      e.symm v.val.proj (t • (e v.val).2 - t • a) ∈ W ⟨v.val.proj, v.property⟩ := by
    filter_upwards [hproj.eventually (e.open_baseSet.mem_nhds hx₀), hS] with v hb hv
    exact exists_coordinate_split (x := ⟨v.val.proj, v.property⟩) e hb hv
  obtain ⟨a, ha⟩ := hsplit.choice
  obtain ⟨s, c, hcs, hs, hc⟩ := exists_tendsto_inv_one_add_norm_smul (𝕜 := 𝕜) u a
  have hcV := symm_mem_of_tendsto (x₀ := ⟨v₀.val.proj, v₀.property⟩)
    (b := fun v : {v : TotalSpace F E // v.proj ∈ Λ} ↦ ⟨v.val.proj, v.property⟩) hV e hx₀ hproj hc
    (ha.mono fun v hv ↦ (hv _).1)
  have hcW := symm_mem_of_tendsto (x₀ := ⟨v₀.val.proj, v₀.property⟩)
    (b := fun v : {v : TotalSpace F E // v.proj ∈ Λ} ↦ ⟨v.val.proj, v.property⟩) hW e hx₀ hproj
    ((hs.smul hcoord).sub hc) (ha.mono fun v hv ↦ (hv _).2)
  set φ := e.continuousLinearEquivAt 𝕜 v₀.val.proj hx₀
  have hφ (z : F) : e.symm v₀.val.proj z = φ.symm z := by
    rw [e.symm_continuousLinearEquivAt_eq hx₀, e.symmL_apply hx₀]
  rw [hφ] at hcV
  rw [hφ, ← e.continuousLinearEquivAt_apply' (R := 𝕜) v₀.val (e.mem_source.2 hx₀), map_sub,
    map_smul, φ.symm_apply_apply] at hcW
  have hs0 : (s : 𝕜) ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_sub, neg_mem_iff] at hcW
    have hc0 := (map_eq_zero_iff φ.symm φ.symm.injective).1
      (Submodule.disjoint_def.1 (hVW _) _ hcV hcW)
    rw [hc0, norm_zero, RCLike.ofReal_eq_zero.1 h0] at hcs
    norm_num at hcs
  have hsum := Submodule.add_mem_sup hcV hcW
  rw [add_sub_cancel] at hsum
  exact (Submodule.smul_mem_iff _ hs0).1 hsum

/-- **The lines spanned by a nonvanishing section form a closed family.** If a section `σ` of a
vector bundle is continuous on `Λ` and has no zero there, then `x ↦ 𝕜 σ(x)` has closed carrier
over `Λ`. -/
theorem isClosed_span_singleton {σ : ∀ x, E x}
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' F x (σ x)) Λ) (hσ₀ : ∀ x ∈ Λ, σ x ≠ 0) :
    IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} |
      v.val.snd ∈ Submodule.span 𝕜 {σ v.val.proj}} := by
  refine isClosed_iff_ultrafilter.2 fun v₀ u hu hS ↦ ?_
  set e := trivializationAt F E v₀.val.proj
  have hx₀ : v₀.val.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  set φ := e.continuousLinearEquivAt 𝕜 v₀.val.proj hx₀
  obtain ⟨hproj, hcoord⟩ := tendsto_proj_and_coord e hx₀ hu
  let s (x : B) : F := (e (TotalSpace.mk' F x (σ x))).2
  have hs {x : B} (hx : x ∈ e.baseSet) : s x = e.continuousLinearEquivAt 𝕜 x hx (σ x) :=
    congr($(e.apply_eq_prod_continuousLinearEquivAt 𝕜 x hx (σ x)).2)
  have hsec : Tendsto (fun v : {v : TotalSpace F E // v.proj ∈ Λ} ↦ s v.val.proj) u
      (𝓝 (s v₀.val.proj)) :=
    (e.continuousAt (x := TotalSpace.mk' F v₀.val.proj (σ v₀.val.proj))
      (e.mem_source.2 hx₀)).snd.tendsto.comp ((hσ _ v₀.property).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hproj, Eventually.of_forall fun v ↦ v.property⟩))
  -- a functional `f` equal to one on the section at `v₀.proj` recovers the scalar
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := 𝕜)
    ((map_ne_zero_iff φ φ.injective).2 (hσ₀ _ v₀.property))
  have heq : ∀ᶠ v in (u : Filter {v : TotalSpace F E // v.proj ∈ Λ}),
      f (s v.val.proj) • (e v.val).2 = f (e v.val).2 • s v.val.proj := by
    filter_upwards [hproj.eventually (e.open_baseSet.mem_nhds hx₀), hS] with v hve hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv
    have hv₂ : (e v.val).2 = c • s v.val.proj := by
      rw [← e.continuousLinearEquivAt_apply' (R := 𝕜) v.val (e.mem_source.2 hve), hs hve, ← hc,
        map_smul]
    rw [hv₂, map_smul, smul_smul, smul_eq_mul, mul_comm]
  have hlim := tendsto_nhds_unique_of_eventuallyEq
    (((f.continuous.tendsto _).comp hsec).smul hcoord)
    (((f.continuous.tendsto _).comp hcoord).smul hsec) heq
  rw [hs hx₀, hf, one_smul, ← map_smul,
    ← e.continuousLinearEquivAt_apply' (R := 𝕜) v₀.val (e.mem_source.2 hx₀)] at hlim
  exact Submodule.mem_span_singleton.2 ⟨_, (φ.injective hlim).symm⟩

end TauCeti.BundleSubspace
