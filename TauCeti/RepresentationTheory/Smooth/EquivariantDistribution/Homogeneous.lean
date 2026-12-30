/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Localization
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
public import Mathlib.Topology.Algebra.Group.OpenMapping
import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Equivariant distributions on a homogeneous space

Let `H` be a nonarchimedean, σ-compact, locally compact group which acts transitively and
continuously on a Hausdorff Baire space `X`, let `k` be a field of characteristic zero, and let
`χ : H →* kˣ` be a character with open kernel. Modulo the subspace
`TauCeti.eigendistributionKer X χ` spanned by the functions `h • f - χ h • f`, every test function
on `X` is a multiple of the indicator function of `K • x`, for a point `x` and a compact open
subgroup `K` on which `χ` is trivial. So a `χ`-equivariant distribution on `X` is determined by its
value at one test function.

If the kernel of `χ` is not open, there are no nonzero equivariant distributions at all, on any
space with a continuous action. So this statement and its two consequences recorded here need no
hypothesis on `χ`. There are no nonzero equivariant distributions if `χ` is nontrivial
on a compact element of the stabilizer of a point. And if an involution `τ` of `X`, compatible with
a self-map of `H` which preserves `χ`, fixes a point, then every equivariant distribution is
invariant under `τ`.

## Main results

* `TauCeti.congrLeftₗ_mem_eigendistributionKer`: a homeomorphism which intertwines the action with
  a twist of it preserving `χ` maps the eigendistribution kernel to itself.
* `TauCeti.eigendistributionKer_eq_top_of_not_isSmoothCharacter`: the eigendistribution kernel is
  everything if the kernel of `χ` is not open.
* `TauCeti.exists_span_singleton_sup_eigendistributionKer_eq_top`: modulo the eigendistribution
  kernel, every test function on a homogeneous space is a multiple of one fixed test function.
* `TauCeti.eigendistributionKer_eq_top_of_stabilizer`: the eigendistribution kernel is everything
  if `χ` is nontrivial on a compact element of a stabilizer.
* `TauCeti.sub_congrLeftₗ_mem_eigendistributionKer_of_isPretransitive`: `f - f ∘ τ` lies in the
  eigendistribution kernel if `τ` has a fixed point.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§1 and 6.
-/

public section

open Function LocallyConstant MulAction Representation Set TopologicalSpace
open scoped Pointwise

namespace TauCeti

section Transport

variable {k H X : Type*} [CommRing k] [Group H] [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X] {χ : H →* kˣ}

/-- Let `τ` be a homeomorphism of `X` with `τ (h • x) = θ h • τ x`, where `θ` preserves `χ`. Then
transport along `τ` maps the eigendistribution kernel to itself. -/
theorem congrLeftₗ_mem_eigendistributionKer {τ : X ≃ₜ X} {θ : H → H}
    (hτ : ∀ h x, τ (h • x) = θ h • τ x) (hθ : ∀ h, χ (θ h) = χ h) {f : compactlySupported k X k}
    (hf : f ∈ eigendistributionKer X χ) :
    compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  refine coinvariantsKer_map_le _ (ρ' := charTwist χ⁻¹ (compactlySupportedRep k H X k)) θ
    (compactlySupported.congrLeftₗ k k τ).toLinearMap
    (fun h f ↦ compactlySupported.ext fun x ↦ ?_) ⟨f, hf, rfl⟩
  have : h⁻¹ • τ.symm x = τ.symm ((θ h)⁻¹ • x) := by
    rw [inv_smul_eq_iff, τ.symm_apply_eq, hτ, τ.apply_symm_apply, smul_inv_smul]
  simp [this, hθ]

/-- Let `K` be a subgroup in the kernel of `χ`. Modulo the eigendistribution kernel, the sum of the
translates of `f` by representatives of `K ⧸ L` is `[K : L]` times `f`. -/
private theorem relNorm_sub_smul_mem {K : Subgroup H} (hχ : ∀ h ∈ K, χ h = 1) (L : Subgroup K)
    [Fintype (K ⧸ L)] (f : compactlySupported k X k) :
    relNorm ((compactlySupportedRep k H X k).comp K.subtype) L f -
      (Fintype.card (K ⧸ L) : k) • f ∈ eigendistributionKer X χ := by
  have : relNorm ((compactlySupportedRep k H X k).comp K.subtype) L f -
      (Fintype.card (K ⧸ L) : k) • f =
        ∑ q : K ⧸ L, (compactlySupportedRep k H X k (q.out : H) f - f) := by
    simp [relNorm_apply, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
  rw [this]
  refine sum_mem fun q _ ↦ ?_
  have := apply_sub_smul_mem_eigendistributionKer χ (q.out : H) f
  rwa [hχ _ q.out.property, Units.val_one, one_smul] at this

end Transport

/-- If the kernel of `χ` is not open, then the eigendistribution kernel is the space of all test
functions, so that zero is the only `χ`-equivariant distribution on `X`. -/
theorem eigendistributionKer_eq_top_of_not_isSmoothCharacter {k H X : Type*} [Field k] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace X] [MulAction H X]
    [ContinuousSMul H X] {χ : H →* kˣ} (hχ : ¬ IsSmoothCharacter χ) :
    eigendistributionKer X χ = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  -- some `h` with `χ h ≠ 1` fixes `f`
  obtain ⟨h, hhf, hh⟩ : ∃ h ∈ (compactlySupportedRep k H X k).stabilizer f, χ h ≠ 1 := by
    by_contra! h
    exact hχ (isSmoothCharacter_iff.2 (Subgroup.isOpen_mono h (IsSmooth.isOpen_stabilizer f)))
  exact mem_coinvariantsKer_charTwist_inv_of_apply_eq (mem_stabilizer.1 hhf) hh

section Indicator

variable (k : Type*) {X : Type*} [CommRing k] [TopologicalSpace X] [T2Space X]

/-- The indicator function of a compact open set, as a test function. -/
private noncomputable def openIndicator (C : CompactOpens X) : compactlySupported k X k :=
  ⟨compactOpenIndicator C 1, compactOpenIndicator_mem_compactlySupported C 1⟩

open scoped Classical in
private theorem openIndicator_apply (C : CompactOpens X) (y : X) :
    (openIndicator k C).val y = if y ∈ C then 1 else 0 := by
  simp [openIndicator, Set.indicator_apply]

end Indicator

section Homogeneous

variable {k H X : Type*} [Field k] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SigmaCompactSpace H] [TopologicalSpace X] [T2Space X] [BaireSpace X] [MulAction H X]
  [ContinuousSMul H X] [IsPretransitive H X] {χ : H →* kˣ}

section Indicator

/-- The compact open set `K • x`, for a compact open subgroup `K`. -/
private def orbitOpens (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (x : X) :
    CompactOpens X where
  carrier := (· • x) '' (K : Set H)
  isCompact' := hK.image (continuous_id.smul continuous_const)
  isOpen' := isOpenMap_smul_of_sigmaCompact x _ K.isOpen

private theorem mem_orbitOpens {K : OpenSubgroup H} {hK : IsCompact (K : Set H)} {x y : X} :
    y ∈ orbitOpens K hK x ↔ ∃ h ∈ K, h • x = y :=
  Iff.rfl

private theorem self_mem_orbitOpens (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (x : X) :
    x ∈ orbitOpens K hK x :=
  mem_orbitOpens.2 ⟨1, one_mem _, one_smul _ _⟩

variable (k) in
/-- The indicator function of `K • x`. -/
private noncomputable def orbitIndicator (K : OpenSubgroup H) (hK : IsCompact (K : Set H))
    (x : X) : compactlySupported k X k :=
  openIndicator k (orbitOpens K hK x)

open scoped Classical in
/-- The indicator function of `K • x` is one at `h • x` for `h ∈ K` and zero elsewhere. -/
private theorem orbitIndicator_apply (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (x y : X) :
    (orbitIndicator k K hK x).val y = if ∃ h ∈ K, h • x = y then 1 else 0 := by
  simp only [orbitIndicator, openIndicator_apply, mem_orbitOpens]

/-- Translation by `h` maps the indicator of `K • x` to the indicator of `h • K • x`. -/
private theorem compactlySupportedRep_orbitIndicator {K K' : OpenSubgroup H}
    {hK : IsCompact (K : Set H)} {hK' : IsCompact (K' : Set H)} {x y : X} (h : H)
    (H' : ∀ z, (∃ g ∈ K, g • x = h⁻¹ • z) ↔ ∃ g ∈ K', g • y = z) :
    compactlySupportedRep k H X k h (orbitIndicator k K hK x) = orbitIndicator k K' hK' y :=
  compactlySupported.ext fun z ↦ by
    classical
    rw [compactlySupportedRep_apply_coe, orbitIndicator_apply, orbitIndicator_apply]
    exact if_congr (H' z) rfl rfl

/-- Let `K` be a compact open subgroup in the kernel of `χ`, and let `C` be a compact open set with
`x ∈ C ⊆ K • x`. Modulo the eigendistribution kernel, the indicators of `K • x` and `C` are nonzero
multiples of each other. -/
private theorem exists_smul_orbitIndicator_sub_mem [CharZero k] {K : OpenSubgroup H}
    (hK : IsCompact (K : Set H)) (hχ : ∀ h ∈ K, χ h = 1) {x : X} {C : CompactOpens X}
    (hx : x ∈ C) (hC : ∀ y ∈ C, ∃ g ∈ K, g • x = y) :
    ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ b • orbitIndicator k K hK x -
      a • openIndicator k C ∈ eigendistributionKer X χ := by
  classical
  let e' := openIndicator k C
  have he (y : X) : e'.val y = if y ∈ C then 1 else 0 := openIndicator_apply k C y
  let σ := (compactlySupportedRep k H X k).comp (K : Subgroup H).subtype
  let L : Subgroup (K : Subgroup H) :=
    ((compactlySupportedRep k H X k).stabilizer e').subgroupOf K
  have : CompactSpace (K : Subgroup H) := isCompact_iff_compactSpace.1 hK
  have : Finite ((K : Subgroup H) ⧸ L) := Subgroup.quotient_finite_of_isOpen L
    ((IsSmooth.isOpen_stabilizer e').preimage continuous_subtypeVal)
  have := Fintype.ofFinite ((K : Subgroup H) ⧸ L)
  let s := relNorm σ L e'
  have hsK (h : (K : Subgroup H)) (y : X) : s.val ((h : H) • y) = s.val y := by
    have := congrArg (fun f ↦ f.val ((h : H) • y))
      (relNorm_apply_eq_self (ρ := σ) (H := L) (x := e') (fun h ↦ mem_stabilizer.1 h.property) h)
    exact this.symm.trans (compactlySupportedRep_apply_smul _ _ _)
  have hs (y : X) : s.val y =
      (Finset.univ.filter fun q : (K : Subgroup H) ⧸ L ↦ (q.out : H)⁻¹ • y ∈ C).card := by
    have : s.val y = ∑ q : (K : Subgroup H) ⧸ L, e'.val ((q.out : H)⁻¹ • y) := by
      simp [s, σ, relNorm_apply, sum_apply]
    simp [this, he]
  refine ⟨Fintype.card ((K : Subgroup H) ⧸ L), s.val x, Nat.cast_ne_zero.2 Fintype.card_ne_zero,
    ?_, ?_⟩
  · rw [hs, Nat.cast_ne_zero, Finset.card_ne_zero]
    let q : (K : Subgroup H) ⧸ L := ((1 : (K : Subgroup H)) : (K : Subgroup H) ⧸ L)
    refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have h₁ : (1 : (K : Subgroup H))⁻¹ * q.out ∈ L :=
      QuotientGroup.eq.1 (Quotient.out_eq' q).symm
    rw [inv_one, one_mul] at h₁
    -- `q.out` fixes the indicator of `C`, and `x ∈ C`
    have h₂ := congrArg (fun f ↦ f.val x) (mem_stabilizer.1 h₁)
    simp only [Subgroup.subtype_apply, compactlySupportedRep_apply_coe, he, ite_eq_left hx] at h₂
    by_contra h
    simp [h] at h₂
  · have h₁ : s.val x • orbitIndicator k K hK x = s := compactlySupported.ext fun y ↦ by
      rw [Submodule.coe_smul, _root_.smul_apply, orbitIndicator_apply]
      split_ifs with h
      · obtain ⟨g, hg, rfl⟩ := h
        simpa using (hsK ⟨g, hg⟩ x).symm
      · rw [smul_zero, hs, eq_comm, Nat.cast_eq_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro q _ hq
        obtain ⟨g, hg, h'⟩ := hC _ hq
        exact h ⟨(q.out : H) * g, mul_mem q.out.property hg, by rw [mul_smul, h', smul_inv_smul]⟩
    rw [h₁]
    exact relNorm_sub_smul_mem hχ L e'

/-- Modulo the eigendistribution kernel, the indicator of `K₁ • y` is a multiple of the indicator
of `K₂ • x`, for any two points and any compact open subgroups in the kernel of `χ`. -/
private theorem orbitIndicator_mem_span_sup [CharZero k] {K₁ K₂ : OpenSubgroup H}
    (hK₁ : IsCompact (K₁ : Set H)) (hK₂ : IsCompact (K₂ : Set H))
    (hχ₁ : ∀ h ∈ K₁, χ h = 1) (hχ₂ : ∀ h ∈ K₂, χ h = 1) (x y : X) :
    orbitIndicator k K₁ hK₁ y ∈
      Submodule.span k {orbitIndicator k K₂ hK₂ x} ⊔ eigendistributionKer X χ := by
  obtain ⟨h, rfl⟩ := exists_smul_eq H x y
  -- `K₃ = h⁻¹ K₁ h`, so that `K₁ • h • x` is the translate by `h` of `K₃ • x`
  let K₃ : OpenSubgroup H :=
    K₁.comap (MulAut.conj h).toMonoidHom (IsTopologicalGroup.continuous_conj h)
  have hmem {g : H} : g ∈ K₃ ↔ h * g * h⁻¹ ∈ K₁ := by
    simp [K₃, OpenSubgroup.mem_comap]
  have hK₃ : IsCompact (K₃ : Set H) := by
    convert ((Homeomorph.mulLeft h).trans (Homeomorph.mulRight h⁻¹)).isCompact_preimage.2 hK₁
      using 1
    ext g
    simp [hmem]
  have hχ₃ : ∀ g ∈ K₃, χ g = 1 := fun g hg ↦ by
    simpa [mul_comm (χ h)] using hχ₁ _ (hmem.1 hg)
  have hK : IsCompact ((K₂ ⊓ K₃ : OpenSubgroup H) : Set H) := hK₂.inter_right K₃.isClosed
  set M := Submodule.span k {orbitIndicator k K₂ hK₂ x} ⊔ eigendistributionKer X χ
  have hD : eigendistributionKer X χ ≤ M := le_sup_right
  have h₁ : orbitIndicator k (K₂ ⊓ K₃) hK x ∈ M := by
    obtain ⟨a, b, ha, -, h'⟩ := exists_smul_orbitIndicator_sub_mem hK₂ hχ₂
      (C := orbitOpens _ hK x) (self_mem_orbitOpens _ hK x) fun y ⟨g, hg, h'⟩ ↦ ⟨g, hg.1, h'⟩
    refine (M.smul_mem_iff ha).1 ((M.sub_mem_iff_right (M.smul_mem b ?_)).1 (hD h'))
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have h₂ : orbitIndicator k K₃ hK₃ x ∈ M := by
    obtain ⟨a, b, -, hb, h'⟩ := exists_smul_orbitIndicator_sub_mem hK₃ hχ₃
      (C := orbitOpens _ hK x) (self_mem_orbitOpens _ hK x) fun y ⟨g, hg, h'⟩ ↦ ⟨g, hg.2, h'⟩
    exact (M.smul_mem_iff hb).1 ((M.sub_mem_iff_left (M.smul_mem a h₁)).1 (hD h'))
  have h₃ : compactlySupportedRep k H X k h (orbitIndicator k K₃ hK₃ x) =
      orbitIndicator k K₁ hK₁ (h • x) :=
    compactlySupportedRep_orbitIndicator h fun z ↦ ⟨fun ⟨g, hg, h'⟩ ↦
      ⟨h * g * h⁻¹, hmem.1 hg, by simp [mul_smul, h']⟩, fun ⟨g, hg, h'⟩ ↦
      ⟨h⁻¹ * g * h, by simpa [hmem, mul_assoc] using hg, by simp [mul_smul, h']⟩⟩
  rw [← h₃]
  exact (M.sub_mem_iff_left (M.smul_mem ((χ h : kˣ) : k) h₂)).1
    (hD (apply_sub_smul_mem_eigendistributionKer χ h _))

end Indicator

end Homogeneous

variable {k H X : Type*} [Field k] [CharZero k] [Group H] [TopologicalSpace H]
  [NonarchimedeanGroup H] [WeaklyLocallyCompactSpace H] [SigmaCompactSpace H] [TopologicalSpace X]
  [T2Space X] [BaireSpace X] [MulAction H X] [ContinuousSMul H X] [IsPretransitive H X]
  {χ : H →* kˣ}

/-- Modulo the eigendistribution kernel, every test function is a multiple of the indicator
function of `K • x`. -/
private theorem mem_span_orbitIndicator_sup (hχ : IsSmoothCharacter χ) {K : OpenSubgroup H}
    (hK : IsCompact (K : Set H)) (hKχ : ∀ h ∈ K, χ h = 1) (x : X)
    (f : compactlySupported k X k) :
    f ∈ Submodule.span k {orbitIndicator k K hK x} ⊔ eigendistributionKer X χ := by
  classical
  obtain ⟨L, hL, hLs⟩ := NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup.mem_iff.1
    (((IsSmooth.isOpen_stabilizer (ρ := compactlySupportedRep k H X k) f).inter
      (isSmoothCharacter_iff.1 hχ)).mem_nhds ⟨one_mem _, one_mem _⟩)
  have hLf {h : H} (hh : h ∈ L) (y : X) : f.val (h • y) = f.val y := by
    conv_lhs => rw [← mem_stabilizer.1 (hLs hh).1]
    exact compactlySupportedRep_apply_smul _ _ _
  -- finitely many `L`-orbits cover the support of `f`
  let O := orbitRel.Quotient L X
  let o : X → O := Quotient.mk _
  have ho {y z : X} : o y = o z ↔ ∃ h ∈ L, h • z = y :=
    Quotient.eq.trans ⟨fun ⟨h, h'⟩ ↦ ⟨h, h.property, h'⟩, fun ⟨h, hh, h'⟩ ↦ ⟨⟨h, hh⟩, h'⟩⟩
  have hfin : (o '' tsupport f.val).Finite := by
    refine (mem_compactlySupported.1 f.property).isCompact.induction_on
      (p := fun s ↦ (o '' s).Finite) (by simp) (fun s t hst ht ↦ ht.subset (image_mono hst))
      (fun s t hs ht ↦ by rw [image_union]; exact hs.union ht) fun y _ ↦ ?_
    refine ⟨orbitOpens L hL y, mem_nhdsWithin_of_mem_nhds
      ((orbitOpens L hL y).isOpen.mem_nhds (self_mem_orbitOpens L hL y)), ?_⟩
    refine (finite_singleton (o y)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ho.2 hz
  have hf : f = ∑ q ∈ hfin.toFinset, f.val q.out • orbitIndicator k L hL q.out := by
    refine compactlySupported.ext fun y ↦ ?_
    have hy (q : O) : (∃ h ∈ L, h • q.out = y) ↔ o y = q := by
      rw [← ho, show o q.out = q from Quotient.out_eq q]
    have : (∑ q ∈ hfin.toFinset, f.val q.out • orbitIndicator k L hL q.out).val y =
        ∑ q ∈ hfin.toFinset, if o y = q then f.val q.out else 0 := by
      simp [sum_apply, orbitIndicator_apply, hy]
    rw [this, Finset.sum_ite_eq]
    split_ifs with h
    · obtain ⟨h, hh, h'⟩ := (hy (o y)).2 rfl
      exact (congrArg _ h').symm.trans (hLf hh _)
    · exact image_eq_zero_of_notMem_tsupport fun h' ↦ h (hfin.mem_toFinset.2 ⟨y, h', rfl⟩)
  rw [hf]
  exact sum_mem fun q _ ↦ Submodule.smul_mem _ _
    (orbitIndicator_mem_span_sup hL hK (fun h hh ↦ (hLs hh).2) hKχ x _)

/-- **Equivariant distributions on a homogeneous space.** Let `H` act transitively on `X`. Modulo the
eigendistribution kernel, every test function on `X` is a multiple of one fixed test function `e`,
so that a `χ`-equivariant distribution on `X` is determined by its value at `e`. -/
theorem exists_span_singleton_sup_eigendistributionKer_eq_top :
    ∃ e : compactlySupported k X k, Submodule.span k {e} ⊔ eigendistributionKer X χ = ⊤ := by
  by_cases hχ : IsSmoothCharacter χ
  swap
  · exact ⟨0, by rw [eigendistributionKer_eq_top_of_not_isSmoothCharacter hχ, sup_top_eq]⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · refine ⟨0, eq_top_iff.2 fun f _ ↦ ?_⟩
    rw [show f = 0 from compactlySupported.ext fun x ↦ hX.elim x]
    exact zero_mem _
  obtain ⟨K, hK, hKχ⟩ := NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup.mem_iff.1
    ((isSmoothCharacter_iff.1 hχ).mem_nhds (one_mem _))
  exact ⟨orbitIndicator k K hK x,
    eq_top_iff.2 fun f _ ↦ mem_span_orbitIndicator_sup hχ hK (fun h hh ↦ hKχ hh) x f⟩

/-- Let `H` act transitively on `X`. If `χ s ≠ 1` for an element `s` of a compact open subgroup
which fixes a point of `X`, then the eigendistribution kernel is the space of all test functions, so
that zero is the only `χ`-equivariant distribution on `X`. -/
theorem eigendistributionKer_eq_top_of_stabilizer [TotallyDisconnectedSpace H] {L : OpenSubgroup H}
    (hL : IsCompact (L : Set H)) {s : H} (hs : s ∈ L) {x : X} (hsx : s • x = x) (hχs : χ s ≠ 1) :
    eigendistributionKer X χ = ⊤ := by
  by_cases hχ : IsSmoothCharacter χ
  swap
  · exact eigendistributionKer_eq_top_of_not_isSmoothCharacter hχ
  obtain ⟨K, hK, hKL, hn, hKχ⟩ := OpenSubgroup.exists_isCompact_le_normal_of_mem_nhds_one hL
    ((isSmoothCharacter_iff.1 hχ).mem_nhds (one_mem _))
  have hconj {t : H} (ht : t ∈ L) {g : H} (hg : g ∈ K) : t * g * t⁻¹ ∈ K :=
    hn.conj_mem ⟨g, hKL hg⟩ hg ⟨t, ht⟩
  have h₁ : compactlySupportedRep k H X k s (orbitIndicator k K hK x) = orbitIndicator k K hK x :=
    compactlySupportedRep_orbitIndicator s fun z ↦ by
      constructor
      · rintro ⟨g, hg, h'⟩
        refine ⟨s * g * s⁻¹, hconj hs hg, ?_⟩
        rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hsx.symm, h', smul_inv_smul]
      · rintro ⟨g, hg, rfl⟩
        refine ⟨s⁻¹ * g * s, by simpa using hconj (inv_mem hs) hg, ?_⟩
        rw [mul_smul, mul_smul, hsx]
  have h₂ : orbitIndicator k K hK x ∈ eigendistributionKer X χ :=
    mem_coinvariantsKer_charTwist_inv_of_apply_eq h₁ hχs
  refine eq_top_iff.2 fun f _ ↦ ?_
  have := mem_span_orbitIndicator_sup hχ hK (fun h hh ↦ hKχ hh) x f
  rwa [sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h₂)] at this

/-- Let `H` act transitively on `X`, and let `τ` be an involution of `X` with
`τ (h • x) = θ h • τ x`, where `θ` preserves `χ`. If `τ` has a fixed point, then `f - f ∘ τ` lies in
the eigendistribution kernel for every test function `f`, so that every `χ`-equivariant distribution
on `X` is invariant under `τ`. -/
theorem sub_congrLeftₗ_mem_eigendistributionKer_of_isPretransitive {τ : X ≃ₜ X} {θ : H → H}
    (hττ : ∀ x, τ (τ x) = x) (hτ : ∀ h x, τ (h • x) = θ h • τ x) (hθ : ∀ h, χ (θ h) = χ h) {x : X}
    (hx : τ x = x) (f : compactlySupported k X k) :
    f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  classical
  by_cases hχ : IsSmoothCharacter χ
  swap
  · rw [eigendistributionKer_eq_top_of_not_isSmoothCharacter hχ]
    exact Submodule.mem_top
  obtain ⟨K, hK, hKχ⟩ := NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup.mem_iff.1
    ((isSmoothCharacter_iff.1 hχ).mem_nhds (one_mem _))
  -- `C = K • x ∩ τ (K • x)` is stable under `τ`, and its indicator spans the quotient
  let O := orbitOpens K hK x
  let C : CompactOpens X :=
    { carrier := O ∩ τ ⁻¹' O
      isCompact' := O.isCompact.inter_right (O.isCompact.isClosed.preimage τ.continuous)
      isOpen' := O.isOpen.inter (O.isOpen.preimage τ.continuous) }
  have hC (y : X) : y ∈ C ↔ y ∈ O ∧ τ y ∈ O := Iff.rfl
  have hxO : x ∈ O := self_mem_orbitOpens K hK x
  let e := openIndicator k C
  have he : compactlySupported.congrLeftₗ k k τ e = e := compactlySupported.ext fun z ↦ by
    have hz : τ.symm z = τ z := by rw [τ.symm_apply_eq, hττ]
    have hzC : τ z ∈ C ↔ z ∈ C := by
      rw [hC, hC, hττ, and_comm]
    simp only [compactlySupported.congrLeftₗ_apply, hz, e, openIndicator_apply, hzC]
  obtain ⟨a, b, -, hb, h⟩ := exists_smul_orbitIndicator_sub_mem hK (fun h hh ↦ hKχ hh) (C := C)
    ((hC x).2 ⟨hxO, by rwa [hx]⟩) fun y hy ↦ hy.1
  -- the functions `f` with `f - f ∘ τ` in the kernel form a subspace containing `e` and the kernel
  let S : Submodule k (compactlySupported k X k) := (eigendistributionKer X χ).comap
    (LinearMap.id - (compactlySupported.congrLeftₗ k k τ).toLinearMap)
  have hS : eigendistributionKer X χ ≤ S := fun d hd ↦
    sub_mem hd (congrLeftₗ_mem_eigendistributionKer hτ hθ hd)
  have heS : e ∈ S := by simp [S, he]
  have hOS : orbitIndicator k K hK x ∈ S :=
    (S.smul_mem_iff hb).1 ((S.sub_mem_iff_left (S.smul_mem a heS)).1 (hS h))
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hOS) hS
    (mem_span_orbitIndicator_sup hχ hK (fun h hh ↦ hKχ hh) x f)

end TauCeti
