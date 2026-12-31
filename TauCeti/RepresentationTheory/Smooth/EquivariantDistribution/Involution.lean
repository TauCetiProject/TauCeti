/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Basic
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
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
* For each point `x`, either `τ` maps `x` to `s • x` with `χ s = 1`, or `χ` is nontrivial on a
  compact element of the stabilizer of `x`.

An orbit of the second kind carries no equivariant distribution. Neither condition says that `τ`
preserves every orbit.

## Main results

* `TauCeti.sub_congrLeftₗ_mem_eigendistributionKer`: under these conditions `f - f ∘ τ` lies in
  `TauCeti.eigendistributionKer X χ` for every test function `f`.
* `TauCeti.sub_congrLeftₗ_mem_eigendistributionKer_of_forall_fiber`: this may be checked on the
  fibres of a continuous map to a zero-dimensional Hausdorff space, invariant under `H` and `τ`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§1 and 6.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n,K)` where `K` is a local
  field*, in: Lie groups and their representations (Budapest, 1971), Halsted, 1975, 95–118.
-/

public section

open Function LocallyConstant MulAction Representation Set TopologicalSpace

namespace TauCeti

section Restrict

variable {k H X : Type*} [CommRing k] [Group H] [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X]

/-- Restriction to a closed `H`-stable subset `F` commutes with a homeomorphism `τ` of `X` which
restricts to the homeomorphism `τF` of `F`. -/
private theorem compactlySupportedRestrict_congrLeftₗ {F : SubMulAction H X}
    (hF : IsClosed (F : Set X)) {τ : X ≃ₜ X} {τF : F ≃ₜ F} (hτF : ∀ z, (τF z : X) = τ z)
    (f : compactlySupported k X k) :
    compactlySupportedRestrict F hF (compactlySupported.congrLeftₗ k k τ f) =
      compactlySupported.congrLeftₗ k k τF (compactlySupportedRestrict F hF f) := by
  refine compactlySupported.ext fun a ↦ ?_
  have ha : ((τF.symm a : F) : X) = τ.symm a := by
    rw [τ.eq_symm_apply, ← hτF, τF.apply_symm_apply]
  rw [coe_compactlySupportedRestrict, compactlySupported.restrict_apply hF,
    compactlySupported.congrLeftₗ_apply, compactlySupported.congrLeftₗ_apply,
    compactlySupported.restrict_apply hF, ha]

/-- **Localization for an involution.** Let `q : X → Y` be a continuous map from an l-space to a
zero-dimensional Hausdorff space, invariant under `H` and under a homeomorphism `τ` of `X`. If
`f - f ∘ τ` lies in the eigendistribution kernel of each fibre of `q`, for every test function `f`
on the fibre, then the same holds on `X`. The fibres are given as the `H`-stable subsets `F` with
`x ∈ F ↔ q x = y`, together with the restriction `τF` of `τ` to `F`. -/
theorem sub_congrLeftₗ_mem_eigendistributionKer_of_forall_fiber [T2Space X]
    [WeaklyLocallyCompactSpace X] [TotallyDisconnectedSpace X] {χ : H →* kˣ} {τ : X ≃ₜ X}
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ZeroDimensionalSpace Y] {q : X → Y}
    (hq : Continuous q) (hqH : ∀ (h : H) x, q (h • x) = q x) (hqτ : ∀ x, q (τ x) = q x)
    (h : ∀ (y : Y) (F : SubMulAction H X) (τF : F ≃ₜ F), IsClosed (F : Set X) →
      (∀ x, x ∈ F ↔ q x = y) → (∀ z, (τF z : X) = τ z) → ∀ f : compactlySupported k F k,
        f - compactlySupported.congrLeftₗ k k τF f ∈ eigendistributionKer F χ)
    (f : compactlySupported k X k) :
    f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  refine mem_eigendistributionKer_of_forall_restrict hq hqH fun y F hF hFm ↦ ?_
  let τF : F ≃ₜ F := τ.subtype fun x ↦ by rw [hFm, hFm, hqτ]
  rw [map_sub, compactlySupportedRestrict_congrLeftₗ hF (τF := τF) fun _ ↦ rfl]
  exact h y F τF hF hFm (fun _ ↦ rfl) _

end Restrict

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
  have hφs : Surjective φ := by
    rw [coe_compactlySupportedRestrictStratum]
    exact restrictStratum_surjective hV hW _
  obtain ⟨d', hd', hφd⟩ :=
    (map_coinvariantsKer_charTwist_inv_eq_eigendistributionKer hφs).ge (hφ ▸ hfZ (φ f'))
  rw [IntertwiningMap.toLinearMap_apply] at hφd
  have hd : ι d' ∈ eigendistributionKer X χ := by
    rw [eigendistributionKer_def]
    exact coinvariantsKer_map_le _ (ρ' := charTwist χ⁻¹ (compactlySupportedRep k H X k)) id
      ι.toLinearMap (fun h u ↦ by simp [ι.isIntertwining]) ⟨d', hd', rfl⟩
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
    (h : ∀ x, (∃ s, χ s = 1 ∧ s • x = τ x) ∨
      ∃ L : CompactOpenSubgroup H, ∃ s ∈ L, s • x = x ∧ χ s ≠ 1)
    (f : compactlySupported k X k) :
    f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  refine mem_eigendistributionKer_of_forall_restrict hq hqH fun y F hF hFm ↦ ?_
  rcases (F : Set X).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · convert zero_mem (eigendistributionKer F χ)
    exact compactlySupported.ext fun z ↦ (he.subset z.property).elim
  have : LocallyCompactSpace F := hF.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hxy : q x = y := (hFm x).1 hx
  have horbF {a : X} (ha : a ∈ F) : a ∈ orbit H x := horb x a (hxy.trans ((hFm a).1 ha).symm)
  have : IsPretransitive H F := ⟨fun a b ↦ by
    obtain ⟨g, hg⟩ := horb a b (((hFm _).1 a.property).trans ((hFm _).1 b.property).symm)
    exact ⟨g, Subtype.ext hg⟩⟩
  rcases h x with ⟨s, hs, hsx⟩ | ⟨L, s, hs, hsx, hχs⟩
  · have hτF (a : X) (ha : a ∈ F) : τ a ∈ F := by
      obtain ⟨b, rfl⟩ := horbF ha
      exact (hτ b x).trans (congrArg _ hsx.symm) ▸ F.smul_mem (θ b) (F.smul_mem s hx)
    let τF : F ≃ₜ F := τ.subtype fun a ↦ ⟨hτF a, fun ha ↦ hττ a ▸ hτF _ ha⟩
    rw [map_sub, compactlySupportedRestrict_congrLeftₗ hF (τF := τF) fun _ ↦ rfl]
    exact sub_congrLeftₗ_mem_eigendistributionKer_of_isPretransitive (k := k) (τ := τF)
      (fun a ↦ Subtype.ext (hττ a)) (fun h a ↦ Subtype.ext (hτ h a)) hθ hs (x := ⟨x, hx⟩)
      (Subtype.ext hsx) _
  · rw [eigendistributionKer_eq_top_of_smul_eq_of_ne_one hs (x := (⟨x, hx⟩ : F))
      (Subtype.ext hsx) hχs]
    trivial

/-- **Equivariant distributions and involutions.** Let the nonarchimedean, σ-compact, locally
compact group `H` act continuously on `X`, let `χ` be a character of `H`, and let `τ` be an
involution of `X` with `τ (h • x) = θ h • τ x`, where `θ` preserves `χ`. Suppose that

* `r : X → ℕ` is bounded, lower semicontinuous, and invariant under `H` and `τ`;
* `q : X → Y` is `H`-invariant, and continuous on each level set of `r`;
* two points with the same values of `r` and `q` lie in one orbit;
* for each `x`, either `τ x = s • x` for an element `s` with `χ s = 1`, or `x` is fixed by an
  element `s` of a compact open subgroup with `χ s ≠ 1`.

The first alternative holds if the orbit of `x` contains a fixed point `g • x` of `τ`, with
`s = (θ g)⁻¹ * g`.

Then `f - f ∘ τ` lies in the eigendistribution kernel for every test function `f`, so that every
`χ`-equivariant distribution on `X` is invariant under `τ`. -/
theorem sub_congrLeftₗ_mem_eigendistributionKer {τ : X ≃ₜ X} {θ : H → H}
    (hττ : ∀ x, τ (τ x) = x) (hτ : ∀ h x, τ (h • x) = θ h • τ x) (hθ : ∀ h, χ (θ h) = χ h)
    {r : X → ℕ} (hr : LowerSemicontinuous r) {B : ℕ} (hrB : ∀ x, r x ≤ B)
    (hrH : ∀ (h : H) x, r (h • x) = r x) (hrτ : ∀ x, r (τ x) = r x)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ZeroDimensionalSpace Y] {q : X → Y}
    (hq : ∀ m, ContinuousOn q (r ⁻¹' {m})) (hqH : ∀ (h : H) x, q (h • x) = q x)
    (horb : ∀ x y, r x = r y → q x = q y → y ∈ orbit H x)
    (h : ∀ x, (∃ s, χ s = 1 ∧ s • x = τ x) ∨
      ∃ L : CompactOpenSubgroup H, ∃ s ∈ L, s • x = x ∧ χ s ≠ 1)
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
    · exact fun ⟨s, hs, hsa⟩ ↦ ⟨s, hs, Subtype.ext hsa⟩
    · rintro ⟨L, s, hs, hsa, hχs⟩
      exact ⟨L, s, hs, Subtype.ext hsa, hχs⟩

end TauCeti
