/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Basic
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.RepresentationTheory.Smooth.CompactSupport.Filtration
import TauCeti.RepresentationTheory.Smooth.CompactSupport.OpenClosed
import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Homogeneous
import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Localization

/-!
# Invariance of equivariant distributions under an involution

Let a nonarchimedean, σ-compact, locally compact group `H` act continuously on a locally compact,
totally disconnected Hausdorff space `X`, and let `χ : H →* kˣ` be a character with values in a
field of characteristic zero. Let `τ` be an involution of `X` which intertwines the action with its
twist by a self-map of `H` preserving `χ`. This file shows that every `χ`-equivariant distribution
on `X` is invariant under `τ` if two conditions hold.

* The orbits are separated by a bounded lower semicontinuous integer function `r`, invariant under
  `H` and `τ`, together with an `H`-invariant map `q` to a zero-dimensional Hausdorff space which is
  continuous on each level set of `r`.
* Each orbit contains a fixed point of `τ`, or a point at which `χ` is nontrivial on a compact
  element of the stabilizer.

An orbit of the second kind carries no equivariant distribution. Neither condition says that `τ`
preserves every orbit.

## Main results

* `TauCeti.sub_congrLeftₗ_mem_eigendistributionKer`: under these conditions `f - f ∘ τ` lies in
  `TauCeti.eigendistributionKer X χ` for every test function `f`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§1 and 6.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n,K)` where `K` is a local
  field*, in: Lie groups and their representations (Budapest, 1971), Halsted, 1975, 95–118.
-/

public section

open Function LocallyConstant MulAction Representation Set TopologicalSpace

namespace TauCeti

/-- A surjective intertwining map takes the coinvariant kernel of a twist onto that of the twisted
target. -/
private theorem exists_mem_ker_charTwist_of_surjective {k H V W : Type*} [CommRing k] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k H V}
    {σ : Representation k H W} (χ : H →* kˣ) (φ : IntertwiningMap ρ σ) (hφ : Surjective φ) {v : W}
    (hv : v ∈ Coinvariants.ker (charTwist χ σ)) :
    ∃ d ∈ Coinvariants.ker (charTwist χ ρ), φ d = v := by
  obtain ⟨d, hd, h⟩ := ((IntertwiningMap.charTwistLinearEquiv χ
    φ).map_coinvariantsKer_of_surjective (by simpa using hφ)).ge hv
  exact ⟨d, hd, by simpa using h⟩

section Stratum

variable {k H X : Type*} [Field k] [CharZero k] [Group H] [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [MulAction H X] [ContinuousConstSMul H X]
  {χ : H →* kˣ}

/-- **Passage from two strata to their union.** Let `V` and `W` be `H`-stable open sets, and let
the involution `τ` preserve `W` and the stratum `W ∩ Vᶜ`. If `f - f ∘ τ` lies in the
eigendistribution kernel for every `f` vanishing off `V`, and likewise on the stratum, then it does
so for every `f` vanishing off `W`. -/
private theorem sub_congrLeftₗ_mem_of_stratum {τ : X ≃ₜ X} {θ : H → H} (hττ : ∀ x, τ (τ x) = x)
    (hτ : ∀ h x, τ (h • x) = θ h • τ x) (hθ : ∀ h, χ (θ h) = χ h) {V W : SubMulAction H X}
    (hV : IsOpen (V : Set X)) (hW : IsOpen (W : Set X)) (hWτ : ∀ x, τ x ∈ W → x ∈ W)
    {τZ : (W ⊓ Vᶜ : SubMulAction H X) ≃ₜ (W ⊓ Vᶜ : SubMulAction H X)}
    (hτZ : ∀ z, (τZ z : X) = τ z)
    (hfV : ∀ f : compactlySupported k X k, (∀ x ∉ V, f.val x = 0) →
      f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ)
    (hfZ : ∀ f : compactlySupported k (W ⊓ Vᶜ : SubMulAction H X) k,
      f - compactlySupported.congrLeftₗ k k τZ f ∈ eigendistributionKer _ χ)
    {f : compactlySupported k X k} (hf : ∀ x ∉ W, f.val x = 0) :
    f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  let T := compactlySupported.congrLeftₗ (X := X) k k τ
  have hsymm (x : X) : τ.symm x = τ x := by rw [τ.symm_apply_eq, hττ]
  have hT (f : compactlySupported k X k) (x : X) : (T f).val x = f.val (τ x) := by simp [T, hsymm]
  have hTT : T (T f) = f := compactlySupported.ext fun x ↦ by simp [hT, hττ]
  let ι := compactlySupportedInIncl (R := k) (M := k) W
  let φ := compactlySupportedRestrictStratum (R := k) (M := k) V W hV
  let f' : compactlySupportedIn k k (W : Set X) :=
    ⟨f.val, mem_compactlySupportedIn.2 ⟨mem_compactlySupported.1 f.property, hf⟩⟩
  let g' : compactlySupportedIn k k (W : Set X) :=
    ⟨(f - T f).val, mem_compactlySupportedIn.2 ⟨mem_compactlySupported.1 (f - T f).property,
      fun x hx ↦ by simp [hf x hx, hT, hf _ fun h ↦ hx (hWτ x h)]⟩⟩
  have hg : g'.val = f.val - (T f).val := Submodule.coe_sub _ f (T f)
  have hφa (u) (a : (W ⊓ Vᶜ : SubMulAction H X)) : (φ u).val a = u.val a := by
    rw [coe_compactlySupportedRestrictStratum]
    exact restrictStratum_apply hV _ u a
  -- on the stratum `f - T f` agrees with an element `d'` of the kernel
  have hφ : φ g' = φ f' - compactlySupported.congrLeftₗ k k τZ (φ f') :=
    compactlySupported.ext fun a ↦ by
      have hτa : ((τZ.symm a : (W ⊓ Vᶜ : SubMulAction H X)) : X) = τ a := by
        rw [← hsymm, τ.eq_symm_apply, ← hτZ, τZ.apply_symm_apply]
      have hg' : (φ g').val a = f.val a - f.val (τ a) := by
        rw [hφa, hg, sub_apply, hT]
      rw [hg', Submodule.coe_sub, sub_apply, compactlySupported.congrLeftₗ_apply, hφa, hφa, hτa]
  obtain ⟨d', hd', hφd⟩ := exists_mem_ker_charTwist_of_surjective _ φ (by
    rw [coe_compactlySupportedRestrictStratum]
    exact restrictStratum_surjective hV hW _) (hφ ▸ hfZ (φ f'))
  have hd : ι d' ∈ eigendistributionKer X χ :=
    coinvariantsKer_map_le _ (ρ' := charTwist χ⁻¹ (compactlySupportedRep k H X k)) id ι.toLinearMap
      (fun h u ↦ by simp [ι.isIntertwining]) ⟨d', hd', rfl⟩
  have hker : g' - d' ∈ LinearMap.ker φ.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, IntertwiningMap.toLinearMap_apply,
      IntertwiningMap.toLinearMap_apply, hφd, sub_self]
  rw [toLinearMap_compactlySupportedRestrictStratum, ker_restrictStratum] at hker
  -- so `j = f - T f - d'` vanishes off `V`, while `j + T j` lies in the kernel
  obtain ⟨j, hj⟩ : ∃ j, j = f - T f - ι d' := ⟨_, rfl⟩
  have h₁ := hfV j fun x hx ↦ by
    rw [hj, Submodule.coe_sub, Submodule.coe_sub, coe_compactlySupportedInIncl_apply]
    have := (mem_compactlySupportedIn.1 (Submodule.mem_comap.1 hker)).2 x hx
    rwa [Submodule.subtype_apply, Submodule.coe_sub, hg] at this
  have h₂ : j + T j ∈ eigendistributionKer X χ := by
    have : j + T j = -(ι d' + T (ι d')) := by rw [hj, map_sub, map_sub, hTT]; abel
    exact this ▸ neg_mem (add_mem hd (congrLeftₗ_mem_eigendistributionKer hτ hθ hd))
  have h₃ : (2 : k) • j ∈ eigendistributionKer X χ := by
    convert add_mem h₁ h₂ using 1
    rw [two_smul]; abel
  simpa [hj] using add_mem ((Submodule.smul_mem_iff _ two_ne_zero).1 h₃) hd

end Stratum

variable {k H X : Type*} [Field k] [CharZero k] [Group H] [TopologicalSpace H]
  [NonarchimedeanGroup H] [WeaklyLocallyCompactSpace H]
  [SigmaCompactSpace H] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MulAction H X] [ContinuousSMul H X] {χ : H →* kˣ}

/-- The case in which the orbits are the nonempty fibres of a continuous map to a zero-dimensional
Hausdorff space. -/
private theorem sub_congrLeftₗ_mem_of_forall_orbit {τ : X ≃ₜ X} {θ : H → H}
    (hττ : ∀ x, τ (τ x) = x) (hτ : ∀ h x, τ (h • x) = θ h • τ x) (hθ : ∀ h, χ (θ h) = χ h)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ZeroDimensionalSpace Y] {q : X → Y}
    (hq : Continuous q) (hqH : ∀ (h : H) x, q (h • x) = q x)
    (horb : ∀ x y, q x = q y → y ∈ orbit H x)
    (h : ∀ x, (∃ y ∈ orbit H x, τ y = y) ∨
      ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ ∃ s ∈ L, s • x = x ∧ χ s ≠ 1)
    (f : compactlySupported k X k) :
    f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  refine mem_eigendistributionKer_of_forall_fiber hq hqH fun y ↦ ?_
  let F : SubMulAction H X := ⟨q ⁻¹' {y}, fun h x hx ↦ (hqH h x).trans hx⟩
  have hFm {x : X} : x ∈ F ↔ q x = y := Iff.rfl
  have hF : IsClosed (F : Set X) := isClosed_singleton.preimage hq
  let ρ := compactlySupportedRestrict (R := k) (M := k) F hF
  have hρ (f : compactlySupported k X k) (a : F) : (ρ f).val a = f.val a := by
    rw [coe_compactlySupportedRestrict]
    exact compactlySupported.restrict_apply hF f a
  suffices H' : ρ (f - compactlySupported.congrLeftₗ k k τ f) ∈
      eigendistributionKer F χ by
    obtain ⟨d, hd, h'⟩ := exists_mem_ker_charTwist_of_surjective _ ρ
      (compactlySupportedRestrict_surjective F hF) H'
    refine ⟨d, hd, fun x hx ↦ ?_⟩
    have := congrArg (fun g ↦ g.val (⟨x, hFm.2 hx⟩ : F)) h'
    exact (hρ _ _).symm.trans (this.symm.trans (hρ _ _))
  rcases (F : Set X).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · convert zero_mem (eigendistributionKer F χ)
    exact compactlySupported.ext fun z ↦ (he.subset z.property).elim
  have : LocallyCompactSpace F := hF.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : IsPretransitive H F := ⟨fun a b ↦ by
    obtain ⟨g, hg⟩ := horb a b ((hFm.1 a.property).trans (hFm.1 b.property).symm)
    exact ⟨g, Subtype.ext hg⟩⟩
  rcases h x with ⟨z, ⟨g, rfl⟩, hz⟩ | ⟨L, hL, s, hs, hsx, hχs⟩
  · have hzF : g • x ∈ F := F.smul_mem g hx
    have hτF (a : X) (ha : a ∈ F) : τ a ∈ F := by
      obtain ⟨b, rfl⟩ := horb _ a ((hFm.1 hzF).trans (hFm.1 ha).symm)
      exact (hτ b _).trans (congrArg _ hz) ▸ F.smul_mem (θ b) hzF
    let τF : F ≃ₜ F := τ.subtype fun a ↦ ⟨hτF a, fun ha ↦ hττ a ▸ hτF _ ha⟩
    have := sub_congrLeftₗ_mem_eigendistributionKer_of_isPretransitive (k := k) (τ := τF)
      (fun a ↦ Subtype.ext (hττ a)) (fun h a ↦ Subtype.ext (hτ h a)) hθ (x := ⟨g • x, hzF⟩)
      (Subtype.ext hz) (ρ f)
    convert this using 1
    rw [map_sub, sub_right_inj]
    exact compactlySupported.ext fun a ↦ by simp [hρ, τF]
  · rw [eigendistributionKer_eq_top_of_smul_eq_of_ne_one hL hs (x := (⟨x, hx⟩ : F))
      (Subtype.ext hsx) hχs]
    trivial

/-- **Equivariant distributions and involutions.** Let the nonarchimedean, σ-compact, locally
compact group `H` act continuously on `X`, let `χ` be a character of `H`, and let `τ` be an
involution of `X` with `τ (h • x) = θ h • τ x`, where `θ` preserves `χ`. Suppose that

* `r : X → ℕ` is bounded, lower semicontinuous, and invariant under `H` and `τ`;
* `q : X → Y` is `H`-invariant, and continuous on each level set of `r`;
* two points with the same values of `r` and `q` lie in one orbit;
* each `x` either has a fixed point of `τ` in its orbit, or is fixed by an element `s` of a compact
  open subgroup with `χ s ≠ 1`.

Then `f - f ∘ τ` lies in the eigendistribution kernel for every test function `f`, so that every
`χ`-equivariant distribution on `X` is invariant under `τ`. -/
theorem sub_congrLeftₗ_mem_eigendistributionKer {τ : X ≃ₜ X} {θ : H → H}
    (hττ : ∀ x, τ (τ x) = x) (hτ : ∀ h x, τ (h • x) = θ h • τ x) (hθ : ∀ h, χ (θ h) = χ h)
    {r : X → ℕ} (hr : LowerSemicontinuous r) {B : ℕ} (hrB : ∀ x, r x ≤ B)
    (hrH : ∀ (h : H) x, r (h • x) = r x) (hrτ : ∀ x, r (τ x) = r x)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ZeroDimensionalSpace Y] {q : X → Y}
    (hq : ∀ m, ContinuousOn q (r ⁻¹' {m})) (hqH : ∀ (h : H) x, q (h • x) = q x)
    (horb : ∀ x y, r x = r y → q x = q y → y ∈ orbit H x)
    (h : ∀ x, (∃ y ∈ orbit H x, τ y = y) ∨
      ∃ L : OpenSubgroup H, IsCompact (L : Set H) ∧ ∃ s ∈ L, s • x = x ∧ χ s ≠ 1)
    (f : compactlySupported k X k) :
    f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  let V (m : ℕ) : SubMulAction H X := ⟨{x | m ≤ r x}, fun h x hx ↦ hx.trans_eq (hrH h x).symm⟩
  have hVm {m : ℕ} {x : X} : x ∈ V m ↔ m ≤ r x := Iff.rfl
  have hV (m : ℕ) : IsOpen (V m : Set X) := by
    rcases m with _ | m
    · convert isOpen_univ
      exact eq_univ_of_forall fun x ↦ hVm.2 (Nat.zero_le _)
    · convert hr.isOpen_preimage m
      exact Set.ext fun x ↦ hVm.trans Nat.succ_le_iff
  -- descending induction on `m`, for the functions which vanish where `r < m`
  suffices H' : ∀ m ≤ B + 1, ∀ f : compactlySupported k X k, (∀ x ∉ V m, f.val x = 0) →
      f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ from
    H' 0 (Nat.zero_le _) f fun x hx ↦ (hx (hVm.2 (Nat.zero_le _))).elim
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    intro f hf
    have : f = 0 := compactlySupported.ext fun x ↦ hf x fun hx ↦
      (hrB x).not_gt (Nat.succ_le_iff.1 (hVm.1 hx))
    simp [this]
  | of_succ m _ ih =>
    intro f hf
    -- the stratum `r = m` is locally closed, and `τ` acts on it
    let Z : SubMulAction H X := V m ⊓ (V (m + 1))ᶜ
    have hZ {x : X} : x ∈ Z ↔ r x = m := by
      rw [SubMulAction.mem_inf, SubMulAction.mem_compl, hVm, hVm]
      omega
    have : LocallyCompactSpace Z :=
      ((hV m).isLocallyClosed.inter (hV (m + 1)).isClosed_compl.isLocallyClosed).locallyCompactSpace
    let τZ : Z ≃ₜ Z := τ.subtype fun a ↦ by rw [hZ, hZ, hrτ]
    refine sub_congrLeftₗ_mem_of_stratum (τZ := τZ) hττ hτ hθ (hV (m + 1)) (hV m)
      (fun x hx ↦ hVm.2 ((hVm.1 hx).trans_eq (hrτ x))) (fun _ ↦ rfl) ih (fun f ↦ ?_) hf
    refine sub_congrLeftₗ_mem_of_forall_orbit (k := k) (fun a ↦ Subtype.ext (hττ a))
      (fun h a ↦ Subtype.ext (hτ h a)) hθ (q := fun a : Z ↦ q a)
      ((hq m).comp_continuous continuous_subtypeVal fun a ↦ hZ.1 a.property)
      (fun h a ↦ hqH h a) (fun a b hab ↦ ?_) (fun a ↦ (h a).imp ?_ ?_) f
    · obtain ⟨g, hg⟩ := horb a b ((hZ.1 a.property).trans (hZ.1 b.property).symm) hab
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨_, ⟨g, rfl⟩, hy⟩
      exact ⟨g • a, ⟨g, rfl⟩, Subtype.ext hy⟩
    · rintro ⟨L, hL, s, hs, hsa, hχs⟩
      exact ⟨L, hL, s, hs, Subtype.ext hsa, hχs⟩

end TauCeti
