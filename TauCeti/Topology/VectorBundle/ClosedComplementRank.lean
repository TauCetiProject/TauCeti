/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Closed complementary families of subspaces have locally constant rank

Let `V` be a real vector bundle with finite-dimensional model fibre `F` over a space `B`, and let
`P x`, `Q x` be subspaces of the fibres over the points `x` of a set `Λ ⊆ B`. Write
`{P} = {v ∈ TotalSpace F V | v.proj ∈ Λ, v ∈ P v.proj}` for the union of the `P x` in the total
space.

* If `{P}` is closed and `P x ∩ Q x = 0`, then near `x`, `dim P y + dim Q x ≤ dim F` for every
  `y ∈ Λ` (`TauCeti.eventually_finrank_add_finrank_le_of_isClosed`): `dim P` is upper
  semicontinuous relative to a complement at `x`.
* If `{P}` and `{Q}` are both closed and `P y`, `Q y` are complementary at every `y ∈ Λ`, then
  `y ↦ dim P y` and `y ↦ dim Q y` are locally constant on `Λ`
  (`TauCeti.eventually_finrank_eq_of_isClosed_of_isCompl`).

The proof works in a local trivialization `φ_y : V y ≃L F` at `x`. The image `W` of `Q x` meets
its unit sphere `K` in a compact set; no point `(x, w)` with `w ∈ K` comes from `{P}`, and since
`{P}` is closed, the tube lemma (`IsCompact.eventually_forall_of_forall_eventually`) gives a
neighbourhood of `x` over which `φ_y(P y)` misses `K`, hence meets `W` only in `0`.

This is the dimension clause of the continuity of the stable and unstable splitting of a
hyperbolic set (HyperbolicDynamicsAndThermodynamicFormalism roadmap, §7.5).
-/

public section

open Bundle Filter Set Module
open scoped Topology

namespace TauCeti

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] {Λ : Set B}

/-- The union in the total space of a family of subspaces of the fibres over the points of `Λ`. -/
def subspaceFamilySet (P : ∀ x : Λ, Submodule ℝ (V x)) : Set (TotalSpace F V) :=
  {v | ∃ hx : v.proj ∈ Λ, v.snd ∈ P ⟨v.proj, hx⟩}

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] in
theorem mem_subspaceFamilySet {P : ∀ x : Λ, Submodule ℝ (V x)} {v : TotalSpace F V} :
    v ∈ subspaceFamilySet (F := F) P ↔ ∃ hx : v.proj ∈ Λ, v.snd ∈ P ⟨v.proj, hx⟩ :=
  Iff.rfl

/-- **Upper semicontinuity of the rank against a complement.** If the union of the subspaces
`P y` is closed in the total space and `P x ∩ Q = 0` for a subspace `Q` of the fibre at `x`, then
`dim P y + dim Q ≤ dim F` for every `y ∈ Λ` near `x`. -/
theorem eventually_finrank_add_finrank_le_of_isClosed {P : ∀ x : Λ, Submodule ℝ (V x)}
    (hP : IsClosed (subspaceFamilySet (F := F) P)) (x : Λ) {Q : Submodule ℝ (V x)}
    (hPQ : Disjoint (P x) Q) :
    ∀ᶠ y in 𝓝 (x : B), ∀ hy : y ∈ Λ, finrank ℝ (P ⟨y, hy⟩) + finrank ℝ Q ≤ finrank ℝ F := by
  set e := trivializationAt F V (x : B)
  have hxe : (x : B) ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  set φx := e.continuousLinearEquivAt ℝ (x : B) hxe
  set W : Submodule ℝ F := Q.map (φx : V x →ₗ[ℝ] F)
  set K : Set F := (W : Set F) ∩ Metric.sphere 0 1
  have hK : IsCompact K :=
    (isCompact_sphere 0 1).inter_left (Submodule.isClosed_of_finiteDimensional W)
  set g : B × F → TotalSpace F V := fun z ↦ TotalSpace.mk' F z.1 (e.symm z.1 z.2)
  -- no point `(x, w)` with `w ∈ K` comes from the `P`-family, which is closed
  have hgood : ∀ w ∈ K, ∀ᶠ z : B × F in 𝓝 ((x : B), w),
      z.1 ∈ e.baseSet ∧ g z ∉ subspaceFamilySet (F := F) P := by
    rintro w ⟨hwW, hw1⟩
    have hopen : IsOpen (e.baseSet ×ˢ (univ : Set F)) := e.open_baseSet.prod isOpen_univ
    have hmem : ((x : B), w) ∈ e.baseSet ×ˢ (univ : Set F) := ⟨hxe, trivial⟩
    have hcont : ContinuousAt g ((x : B), w) :=
      (e.continuousOn_symm.continuousAt (hopen.mem_nhds hmem))
    refine (hopen.mem_nhds hmem |> eventually_of_mem <| fun z hz ↦ hz.1).and
      (hcont.preimage_mem_nhds (hP.isOpen_compl.mem_nhds ?_))
    rintro ⟨hx', hPx⟩
    obtain ⟨q, hq, rfl⟩ := hwW
    have hsymm : e.symm (x : B) (φx q) = q := e.symm_apply_apply_mk hxe q
    have hq0 : q = 0 := by
      refine (Submodule.disjoint_def.1 hPQ) q ?_ hq
      simpa [g, hsymm] using hPx
    simp [hq0] at hw1
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun y w ↦ y ∈ e.baseSet ∧ g (y, w) ∉ subspaceFamilySet (F := F) P) hgood,
    e.open_baseSet.mem_nhds hxe] with y hy hye hyΛ
  set φy := e.continuousLinearEquivAt ℝ y hye
  -- `φ_y(P y)` meets `W` only in `0`
  have hdisj : Disjoint ((P ⟨y, hyΛ⟩).map (φy : V y →ₗ[ℝ] F)) W := by
    refine Submodule.disjoint_def.2 fun u hu huW ↦ ?_
    by_contra hu0
    obtain ⟨p, hp, rfl⟩ := hu
    set w : F := ‖φy p‖⁻¹ • φy p
    have hwK : w ∈ K := ⟨W.smul_mem _ huW, by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hu0⟩
    refine (hy w hwK).2 ⟨hyΛ, ?_⟩
    have : e.symm y w = ‖φy p‖⁻¹ • p := by
      rw [show w = φy (‖φy p‖⁻¹ • p) by simp [w]]
      exact e.symm_apply_apply_mk hye _
    simpa [g, this] using (P ⟨y, hyΛ⟩).smul_mem _ hp
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    ((P ⟨y, hyΛ⟩).map (φy : V y →ₗ[ℝ] F)) W
  rw [hdisj.eq_bot, finrank_bot, add_zero, LinearEquiv.finrank_map_eq,
    LinearEquiv.finrank_map_eq] at h
  exact h ▸ Submodule.finrank_le _

variable (F) in
/-- Complementary subspaces of a fibre have dimensions adding up to that of the model fibre. -/
theorem finrank_add_finrank_eq_of_isCompl {y : B} {p q : Submodule ℝ (V y)} (h : IsCompl p q) :
    finrank ℝ p + finrank ℝ q = finrank ℝ F := by
  set φ := (trivializationAt F V y).continuousLinearEquivAt ℝ y
    (FiberBundle.mem_baseSet_trivializationAt' y)
  have : FiniteDimensional ℝ (V y) := φ.toLinearEquiv.symm.finiteDimensional
  rw [Submodule.finrank_add_eq_of_isCompl h, φ.toLinearEquiv.finrank_eq]

/-- **Locally constant rank.** If the unions of two families of subspaces `P y` and `Q y` are
closed in the total space and `P y`, `Q y` are complementary at every `y ∈ Λ`, then `dim P y` is
constant for `y ∈ Λ` near each point of `Λ`. -/
theorem eventually_finrank_eq_of_isClosed_of_isCompl {P Q : ∀ x : Λ, Submodule ℝ (V x)}
    (hP : IsClosed (subspaceFamilySet (F := F) P)) (hQ : IsClosed (subspaceFamilySet (F := F) Q))
    (hPQ : ∀ x, IsCompl (P x) (Q x)) (x : Λ) :
    ∀ᶠ y in 𝓝 (x : B), ∀ hy : y ∈ Λ, finrank ℝ (P ⟨y, hy⟩) = finrank ℝ (P x) := by
  filter_upwards [eventually_finrank_add_finrank_le_of_isClosed hP x (hPQ x).disjoint,
    eventually_finrank_add_finrank_le_of_isClosed hQ x (hPQ x).symm.disjoint] with y h₁ h₂ hy
  have a₁ : finrank ℝ (P ⟨y, hy⟩) + finrank ℝ (Q ⟨y, hy⟩) = finrank ℝ F :=
    finrank_add_finrank_eq_of_isCompl F (hPQ ⟨y, hy⟩)
  have a₂ : finrank ℝ (P x) + finrank ℝ (Q x) = finrank ℝ F :=
    finrank_add_finrank_eq_of_isCompl F (hPQ x)
  have a₃ : finrank ℝ (P ⟨y, hy⟩) + finrank ℝ (Q x) ≤ finrank ℝ F := h₁ hy
  have a₄ : finrank ℝ (Q ⟨y, hy⟩) + finrank ℝ (P x) ≤ finrank ℝ F := h₂ hy
  refine le_antisymm (Nat.le_of_add_le_add_right (a₃.trans_eq a₂.symm)) ?_
  exact Nat.le_of_add_le_add_left (a₄.trans_eq (a₁.symm.trans (add_comm _ _)))

end TauCeti
