/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Limit
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel.Quotient

/-!
# Continuous sections of extensions with a complete kernel

Let `1 → A → E → Γ → 1` be an extension of groups, where `E` is a topological group, `A` has the
induced topology, `Γ` is nonarchimedean and `E → Γ` is open. Suppose that a decreasing sequence of
subgroups of `A`, normal in `E`, is a basis of neighbourhoods of `1`, and that `A` is complete for
this sequence. Then `E → Γ` has a continuous section, so that the extension is described by a
continuous factor set.

The kernel can be neither compact nor discrete. An example is the limit of a sequence of discrete
groups.

## Main results

* `GroupExtension.exists_continuous_section_of_complete`: the continuous normalized section, under
  the hypotheses above.

## References

* J.-P. Serre, *Galois cohomology*, Chapter I, §1.2, Proposition 1, for profinite groups. The
  section is constructed here in the same way, by successive lifts to the quotients of `E`.
* `QuotientGroup.exists_forall_continuous_rightInverse_lift` gives the sections of these quotients.
-/

public section

open Filter Topology

namespace GroupExtension

variable {A E Γ : Type*} [Group A] [Group E] [Group Γ] {S : GroupExtension A E Γ}

/-- Completeness of the kernel gives limits of sequences in a fibre of `E → Γ`. -/
private theorem exists_forall_inv_mul_mem_map {N : ℕ → Subgroup A}
    (hcomplete : ∀ x : ℕ → A, (∀ i, (x i)⁻¹ * x (i + 1) ∈ N i) → ∃ y, ∀ i, (x i)⁻¹ * y ∈ N i)
    {e : ℕ → E} (hN : ∀ i, (e i)⁻¹ * e (i + 1) ∈ (N i).map S.inl) :
    ∃ e', ∀ i, (e i)⁻¹ * e' ∈ (N i).map S.inl := by
  have h (i : ℕ) : ∃ a, S.inl a = (e 0)⁻¹ * e i := by
    induction i with
    | zero => exact ⟨1, by rw [map_one, inv_mul_cancel]⟩
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, -, hb⟩ := hN i
      exact ⟨a * b, by rw [map_mul, ha, hb, mul_assoc, mul_inv_cancel_left]⟩
  choose x hx using h
  have hxe (i : ℕ) (a : A) : S.inl ((x i)⁻¹ * a) = (e i)⁻¹ * (e 0 * S.inl a) := by
    rw [map_mul, map_inv, hx]
    group
  obtain ⟨y, hy⟩ := hcomplete x fun i ↦ by
    rw [← Subgroup.mem_map_iff_mem S.inl_injective, hxe, hx, mul_inv_cancel_left]
    exact hN i
  exact ⟨e 0 * S.inl y, fun i ↦ ⟨(x i)⁻¹ * y, hy i, hxe i y⟩⟩

variable [TopologicalSpace A] [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace Γ]

/-- **Extensions with a complete kernel have continuous sections.** Let `S` be an extension of a
nonarchimedean group `Γ` by `A`, where `E` is a topological group, `A` has the induced topology and
`E → Γ` is open. Let `N i` be a decreasing sequence of subgroups of `A` whose images in `E` are
normal and which is a basis of neighbourhoods of `1`. Suppose that for each sequence `x` in `A` with
`(x i)⁻¹ * x (i + 1) ∈ N i` there is `y` with `(x i)⁻¹ * y ∈ N i` for all `i`. Then `E → Γ` has a
continuous section that maps `1` to `1`. -/
theorem exists_continuous_section_of_complete [NonarchimedeanGroup Γ] (hinl : IsInducing S.inl)
    (hr : IsOpenMap S.rightHom) {N : ℕ → Subgroup A}
    (hN : (𝓝 (1 : A)).HasAntitoneBasis fun i ↦ (N i : Set A))
    (hnormal : ∀ i, ((N i).map S.inl).Normal)
    (hcomplete : ∀ x : ℕ → A, (∀ i, (x i)⁻¹ * x (i + 1) ∈ N i) → ∃ y, ∀ i, (x i)⁻¹ * y ∈ N i) :
    ∃ σ : S.Section, Continuous σ ∧ σ 1 = 1 := by
  let M (i : ℕ) : Subgroup E := (N i).map S.inl
  have hM (i : ℕ) : M i ≤ S.rightHom.ker :=
    Subgroup.map_le_iff_le_comap.2 fun a _ ↦ S.rightHom_inl a
  have hmono (i : ℕ) : M (i + 1) ≤ M i := Subgroup.map_mono (hN.antitone i.le_succ)
  have hdisc (i : ℕ) : DiscreteTopology (QuotientGroup.lift (M i) S.rightHom (hM i)).ker := by
    have h := hN.mem i
    rw [hinl.nhds_eq_comap, map_one] at h
    obtain ⟨W, hW, hWN⟩ := mem_comap.1 h
    refine QuotientGroup.discreteTopology_ker_lift (hM i) <|
      Subgroup.isOpen_of_mem_nhds _ (g := 1) <| mem_of_superset
        (continuous_subtypeVal.continuousAt.preimage_mem_nhds (by rwa [OneMemClass.coe_one]))
        fun e he ↦ ?_
    obtain ⟨a, ha⟩ := S.rightHom_eq_one_iff.1 e.property
    exact Subgroup.mem_subgroupOf.2 ⟨a, hWN (by rwa [Set.mem_preimage, ha]), ha⟩
  obtain ⟨t, htc, htr, ht⟩ :=
    QuotientGroup.exists_forall_continuous_rightInverse_lift hr S.rightHom_surjective hM hmono
  -- The limit of these sections.
  have hlim (γ : Γ) : ∃ e : E, ∀ i, (e : E ⧸ M i) = t i γ := by
    choose e he using fun i ↦ QuotientGroup.mk_surjective (t i γ)
    obtain ⟨e', he'⟩ := exists_forall_inv_mul_mem_map hcomplete fun i ↦
      QuotientGroup.eq (s := M i).1 <| by
        rw [he, ← ht, ← he (i + 1), TauCeti.QuotientGroup.mapOfLE_mk]
    exact ⟨e', fun i ↦ (QuotientGroup.eq.2 (he' i)).symm.trans (he i)⟩
  choose s hs using hlim
  have hsr (γ : Γ) : S.rightHom (s γ) = γ := by
    rw [← QuotientGroup.lift_mk (M 0) (hM 0), hs, htr]
  have hbasis (U : Set E) (hU : U ∈ 𝓝 (1 : E)) : ∃ i, (M i : Set E) ⊆ U := by
    obtain ⟨i, hi⟩ := hN.mem_iff.1 (hinl.continuous.continuousAt.preimage_mem_nhds
      (by rwa [map_one]))
    exact ⟨i, by rintro _ ⟨a, ha, rfl⟩; exact hi ha⟩
  have hsc : Continuous s :=
    (TauCeti.isInducing_pi_quotientGroupMk (H := M) hbasis).continuous_iff.2 <|
      continuous_pi fun i ↦ by simpa only [Function.comp_apply, hs] using htc i
  refine ⟨⟨fun γ ↦ s γ * (s 1)⁻¹, fun γ ↦ ?_⟩, hsc.mul continuous_const, mul_inv_cancel _⟩
  rw [map_mul, map_inv, hsr, hsr, inv_one, mul_one]

end GroupExtension
