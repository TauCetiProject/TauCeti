/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel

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
* `TauCeti.GroupExtension.exists_continuous_section_of_isOpenMap` is the case of a discrete kernel,
  which is used for these quotients.
-/

public section

open Filter Topology

namespace GroupExtension

section Quotient

variable {E Γ : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group Γ]

/-- The kernel of `E ⧸ M → Γ` is discrete if `M` is a neighbourhood of `1` in the kernel of
`E → Γ`. -/
private theorem discreteTopology_ker_lift {f : E →* Γ} {M : Subgroup E} [M.Normal] (hM : M ≤ f.ker)
    (h : ∃ W ∈ 𝓝 (1 : E), ∀ e ∈ W, f e = 1 → e ∈ M) :
    DiscreteTopology (QuotientGroup.lift M f hM).ker := by
  obtain ⟨W, hW, hWM⟩ := h
  obtain ⟨V, hVW, hV, h1⟩ := mem_nhds_iff.1 hW
  refine discreteTopology_of_isOpen_singleton_one
    ⟨QuotientGroup.mk '' V, QuotientGroup.isOpenMap_coe _ hV, ?_⟩
  ext ⟨x, hx⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact (QuotientGroup.eq_one_iff e).2 (hWM e (hVW he) hx)
  · rintro rfl
    exact ⟨1, h1, QuotientGroup.mk_one M⟩

/-- If the kernel of `E ⧸ M → Γ` is discrete and `E → Γ` is open and surjective, then `E ⧸ M → Γ`
has a continuous section. -/
private theorem exists_continuous_rightInverse_lift [TopologicalSpace Γ] [NonarchimedeanGroup Γ]
    {f : E →* Γ} (hf : IsOpenMap f) (hfs : Function.Surjective f) {M : Subgroup E} [M.Normal]
    (hM : M ≤ f.ker) [DiscreteTopology (QuotientGroup.lift M f hM).ker] :
    ∃ t : Γ → E ⧸ M, Continuous t ∧ ∀ γ, QuotientGroup.lift M f hM (t γ) = γ := by
  have hs : Function.Surjective (QuotientGroup.lift M f hM) :=
    QuotientGroup.lift_surjective_of_surjective M f hfs hM
  obtain ⟨σ, hσ, -⟩ := TauCeti.GroupExtension.exists_continuous_section_of_isOpenMap
    (S := GroupExtension.ofSurjective hs)
    (by rw [GroupExtension.ofSurjective_inl]; exact IsEmbedding.subtypeVal)
    (by
      rw [GroupExtension.ofSurjective_rightHom]
      intro U hU
      rw [← Set.image_preimage_eq U (QuotientGroup.mk_surjective (s := M)), ← Set.image_comp]
      exact hf _ (hU.preimage QuotientGroup.continuous_mk))
  refine ⟨σ, hσ, fun γ ↦ ?_⟩
  simpa only [GroupExtension.ofSurjective_rightHom] using σ.rightHom_section γ

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The map `E ⧸ M' → E ⧸ M` is compatible with the maps to `Γ`. -/
private theorem lift_map {f : E →* Γ} {M M' : Subgroup E} [M.Normal] [M'.Normal] (hM : M ≤ f.ker)
    (hle : M' ≤ M) (x : E ⧸ M') :
    QuotientGroup.lift M f hM (QuotientGroup.map M' M (MonoidHom.id E) hle x) =
      QuotientGroup.lift M' f (hle.trans hM) x := by
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective x
  -- Both sides are `f e`, by the definition of the maps out of a quotient.
  rfl

/-- Let `M' ≤ M` and let the kernel of `E ⧸ M → Γ` be discrete. A continuous map to `E ⧸ M` lifts
to `E ⧸ M'` if its composite with `E ⧸ M → Γ` does. -/
private theorem exists_continuous_map_eq {X : Type*} [TopologicalSpace X] {f : E →* Γ}
    {M M' : Subgroup E} [M.Normal] [M'.Normal] (hM : M ≤ f.ker) (hle : M' ≤ M)
    [DiscreteTopology (QuotientGroup.lift M f hM).ker] {t : X → E ⧸ M} (ht : Continuous t)
    {u : X → E ⧸ M'} (hu : Continuous u)
    (h : ∀ x, QuotientGroup.lift M' f (hle.trans hM) (u x) = QuotientGroup.lift M f hM (t x)) :
    ∃ t' : X → E ⧸ M', Continuous t' ∧
      ∀ x, QuotientGroup.map M' M (MonoidHom.id E) hle (t' x) = t x := by
  let p : E ⧸ M' →* E ⧸ M := QuotientGroup.map M' M (MonoidHom.id E) hle
  have hp : Continuous p := continuous_quot_lift _ QuotientGroup.continuous_mk
  have hps : Function.Surjective p :=
    QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _
  let k (x : X) : (QuotientGroup.lift M f hM).ker := ⟨p (u x) * (t x)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, lift_map hM hle, h, mul_inv_cancel]⟩
  have hk : Continuous k := ((hp.comp hu).mul ht.inv).subtype_mk _
  refine ⟨fun x ↦ (Function.surjInv hps (k x))⁻¹ * u x,
    ((continuous_of_discreteTopology
      (f := fun z : (QuotientGroup.lift M f hM).ker ↦ Function.surjInv hps z)).comp hk).inv.mul hu,
    fun x ↦ ?_⟩
  -- Fold the local abbreviation `p`, so that `Function.surjInv_eq hps` applies.
  change p _ = _
  rw [map_mul, map_inv, Function.surjInv_eq hps, mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- Let `M i` be a decreasing sequence of normal subgroups of `E` in the kernel of `f : E → Γ` such
that the kernels of `E ⧸ M i → Γ` are discrete. If `f` is open and surjective, the maps
`E ⧸ M i → Γ` have compatible continuous sections. -/
private theorem exists_forall_continuous_rightInverse_lift [TopologicalSpace Γ]
    [NonarchimedeanGroup Γ] {f : E →* Γ} (hf : IsOpenMap f) (hfs : Function.Surjective f)
    {M : ℕ → Subgroup E} [∀ i, (M i).Normal] (hM : ∀ i, M i ≤ f.ker)
    (hmono : ∀ i, M (i + 1) ≤ M i)
    [∀ i, DiscreteTopology (QuotientGroup.lift (M i) f (hM i)).ker] :
    ∃ t : ∀ i, Γ → E ⧸ M i, (∀ i, Continuous (t i)) ∧
      (∀ i γ, QuotientGroup.lift (M i) f (hM i) (t i γ) = γ) ∧
      ∀ i γ, QuotientGroup.map _ _ (MonoidHom.id E) (hmono i) (t (i + 1) γ) = t i γ := by
  let T (i : ℕ) := {t : Γ → E ⧸ M i //
    Continuous t ∧ ∀ γ, QuotientGroup.lift (M i) f (hM i) (t γ) = γ}
  have hT (i : ℕ) : ∃ t : Γ → E ⧸ M i,
      Continuous t ∧ ∀ γ, QuotientGroup.lift (M i) f (hM i) (t γ) = γ :=
    exists_continuous_rightInverse_lift hf hfs (hM i)
  have hstep (i : ℕ) (t : T i) : ∃ t' : T (i + 1),
      ∀ γ, QuotientGroup.map _ _ (MonoidHom.id E) (hmono i) (t'.val γ) = t.val γ := by
    obtain ⟨u, hu, hur⟩ := hT (i + 1)
    obtain ⟨t', ht', h⟩ := exists_continuous_map_eq (hM i) (hmono i) t.property.1 hu fun γ ↦ by
      rw [hur, t.property.2]
    exact ⟨⟨t', ht', fun γ ↦ by rw [← lift_map (hM i) (hmono i), h, t.property.2]⟩, h⟩
  choose next hnext using hstep
  let t (i : ℕ) : T i := Nat.rec ⟨_, (hT 0).choose_spec⟩ next i
  exact ⟨fun i ↦ (t i).val, fun i ↦ (t i).property.1, fun i ↦ (t i).property.2,
    fun i ↦ hnext i (t i)⟩

/-- A map to `E` is continuous if its composites with the maps `E → E ⧸ M i` are continuous and the
subgroups `M i` are small. -/
private theorem continuous_of_forall_continuous_mk {ι X : Type*} [TopologicalSpace X]
    {M : ι → Subgroup E}
    (hM : ∀ U ∈ 𝓝 (1 : E), ∃ i, ∃ V ∈ 𝓝 (1 : E), ∀ v ∈ V, ∀ m ∈ M i, v * m ∈ U) {s : X → E}
    (hs : ∀ i, Continuous fun x ↦ (s x : E ⧸ M i)) : Continuous s := by
  refine continuous_iff_continuousAt.2 fun x₀ U hU ↦ ?_
  have hU1 : (s x₀ * ·) ⁻¹' U ∈ 𝓝 (1 : E) :=
    (continuous_const_mul (s x₀)).continuousAt.preimage_mem_nhds (by rwa [mul_one])
  obtain ⟨i, V, hV, hVU⟩ := hM _ hU1
  have hV' : (s x₀ * ·) '' V ∈ 𝓝 (s x₀) := by
    simpa only [mul_one] using (isOpenMap_mul_left (s x₀)).image_mem_nhds hV
  have hVs : ∀ᶠ x in 𝓝 x₀, (s x : E ⧸ M i) ∈ QuotientGroup.mk '' ((s x₀ * ·) '' V) :=
    (hs i).continuousAt (QuotientGroup.isOpenMap_coe.image_mem_nhds hV')
  refine hVs.mono fun x hx ↦ ?_
  obtain ⟨_, ⟨v, hv, rfl⟩, hvx⟩ := hx
  have hm := hVU v hv _ (QuotientGroup.eq.1 hvx)
  rwa [Set.mem_preimage, ← mul_assoc, mul_inv_cancel_left] at hm

end Quotient

variable {A E Γ : Type*} [Group A] [Group E] [Group Γ] {S : GroupExtension A E Γ}

/-- Completeness of the kernel gives limits of sequences in a fibre of `E → Γ`. -/
private theorem exists_forall_inv_mul_mem_map {N : ℕ → Subgroup A}
    (hcomplete : ∀ x : ℕ → A, (∀ i, (x i)⁻¹ * x (i + 1) ∈ N i) → ∃ y, ∀ i, (x i)⁻¹ * y ∈ N i)
    {e : ℕ → E} (he : ∀ i, S.rightHom (e i) = S.rightHom (e 0))
    (hN : ∀ i, (e i)⁻¹ * e (i + 1) ∈ (N i).map S.inl) :
    ∃ e', ∀ i, (e i)⁻¹ * e' ∈ (N i).map S.inl := by
  have h (i : ℕ) : ∃ a, S.inl a = (e 0)⁻¹ * e i :=
    S.rightHom_eq_one_iff.1 (by rw [map_mul, map_inv, he i, inv_mul_cancel])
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
    refine discreteTopology_ker_lift (hM i) ⟨W, hW, fun e he h1 ↦ ?_⟩
    obtain ⟨a, rfl⟩ := S.rightHom_eq_one_iff.1 h1
    exact ⟨a, hWN he, rfl⟩
  obtain ⟨t, htc, htr, ht⟩ :=
    exists_forall_continuous_rightInverse_lift hr S.rightHom_surjective hM hmono
  -- The limit of these sections.
  have hlim (γ : Γ) : ∃ e : E, ∀ i, (e : E ⧸ M i) = t i γ := by
    choose e he using fun i ↦ QuotientGroup.mk_surjective (t i γ)
    have hγ (i : ℕ) : S.rightHom (e i) = γ := by
      rw [← QuotientGroup.lift_mk (M i) (hM i), he, htr]
    obtain ⟨e', he'⟩ := exists_forall_inv_mul_mem_map hcomplete (fun i ↦ (hγ i).trans (hγ 0).symm)
      fun i ↦ QuotientGroup.eq.1 <| (he i).trans <| (ht i γ).symm.trans <|
        congrArg _ (he (i + 1)).symm
    exact ⟨e', fun i ↦ (QuotientGroup.eq.2 (he' i)).symm.trans (he i)⟩
  choose s hs using hlim
  have hsr (γ : Γ) : S.rightHom (s γ) = γ := by
    rw [← QuotientGroup.lift_mk (M 0) (hM 0), hs, htr]
  have hsc : Continuous s := by
    refine continuous_of_forall_continuous_mk (M := M) (fun U hU ↦ ?_) fun i ↦ by
      simpa only [hs] using htc i
    obtain ⟨V, hVo, hV1, hVU⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨i, hi⟩ := hN.mem_iff.1 (hinl.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_one]; exact hVo.mem_nhds hV1))
    refine ⟨i, V, hVo.mem_nhds hV1, ?_⟩
    rintro v hv _ ⟨a, ha, rfl⟩
    exact hVU (Set.mul_mem_mul hv (hi ha))
  refine ⟨⟨fun γ ↦ s γ * (s 1)⁻¹, fun γ ↦ ?_⟩, hsc.mul continuous_const, mul_inv_cancel _⟩
  rw [map_mul, map_inv, hsr, hsr, inv_one, mul_one]

end GroupExtension
