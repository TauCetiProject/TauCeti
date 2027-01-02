/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Basic
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import Mathlib.Topology.Algebra.Group.OpenMapping
import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Equivariant distributions on a homogeneous space

Let `H` be a nonarchimedean, σ-compact, locally compact group which acts transitively and
continuously on a Hausdorff Baire space `X`, let `k` be a field of characteristic zero, and let
`χ : H →* kˣ` be a character with open kernel. Modulo the subspace
`TauCeti.eigendistributionKer X χ` spanned by the functions `h • f - χ h • f`, every test function
on `X` is a multiple of the indicator function of `K • x`, for a point `x` and a compact open
subgroup `K` on which `χ` is trivial. So a `χ`-equivariant distribution on `X` is determined by its
value at one test function.

If the kernel of `χ` is not open, there are no nonzero equivariant distributions at all
(`TauCeti.eigendistributionKer_eq_top_of_not_isSmoothCharacter`). So this statement and its two
consequences recorded here need no hypothesis on `χ`. There are no nonzero equivariant
distributions if `χ` is nontrivial on a compact element of the stabilizer of a point. And if an
involution `τ` of `X`, compatible with a self-map of `H` which preserves `χ`, maps a point `x` to
`s • x` with `χ s = 1`, then every equivariant distribution is invariant under `τ`.

## Main results

* `TauCeti.exists_span_singleton_sup_eigendistributionKer_eq_top`: modulo the eigendistribution
  kernel, every test function on a homogeneous space is a multiple of one fixed test function.
* `TauCeti.eigendistributionKer_eq_top_of_smul_eq_of_ne_one`: the eigendistribution kernel is
  everything if `χ` is nontrivial on a compact element of a stabilizer.
* `TauCeti.sub_congrLeftₗ_mem_eigendistributionKer_of_isPretransitive`: `f - f ∘ τ` lies in the
  eigendistribution kernel if `τ x = s • x` for a point `x` and an element `s` with `χ s = 1`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §§1 and 6.
-/

public section

open Function LocallyConstant MulAction Representation Set TopologicalSpace
open scoped Pointwise

namespace TauCeti

section Commensurate

variable {k H X : Type*} [CommRing k] [Group H] [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X]

/-- Two test functions are *commensurate* if, modulo the eigendistribution kernel, they are positive
rational multiples of each other. -/
private def Commensurate (χ : H →* kˣ) (e₁ e₂ : compactlySupported k X k) : Prop :=
  ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ (b : k) • e₁ - (a : k) • e₂ ∈ eigendistributionKer X χ

variable {χ : H →* kˣ} {e₁ e₂ e₃ : compactlySupported k X k}

private theorem Commensurate.symm (h : Commensurate χ e₁ e₂) : Commensurate χ e₂ e₁ := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨b, a, hb, ha, by simpa using neg_mem h⟩

private theorem Commensurate.trans (h₁ : Commensurate χ e₁ e₂) (h₂ : Commensurate χ e₂ e₃) :
    Commensurate χ e₁ e₃ := by
  obtain ⟨a, b, ha, hb, h₁⟩ := h₁
  obtain ⟨c, d, hc, hd, h₂⟩ := h₂
  refine ⟨a * c, d * b, mul_ne_zero ha hc, mul_ne_zero hd hb, ?_⟩
  convert add_mem (Submodule.smul_mem _ (d : k) h₁) (Submodule.smul_mem _ (a : k) h₂) using 1
  push_cast
  module

/-- A function is commensurate to its translate by an element of the kernel of `χ`. -/
private theorem commensurate_compactlySupportedRep {h : H} (hχ : χ h = 1)
    (e : compactlySupported k X k) : Commensurate χ (compactlySupportedRep k H X k h e) e :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by
    simpa [hχ] using apply_sub_smul_mem_eigendistributionKer (χ := χ) h e⟩

/-- If a linear involution `T` preserves the eigendistribution kernel and `T e` is commensurate to
`e`, then `T` fixes `e` modulo the eigendistribution kernel: the positive rational factor squares
to one. -/
private theorem Commensurate.sub_mem {k : Type*} [Field k] [CharZero k] {χ : H →* kˣ}
    {T : compactlySupported k X k →ₗ[k] compactlySupported k X k} (hTT : ∀ f, T (T f) = f)
    (hT : ∀ f ∈ eigendistributionKer X χ, T f ∈ eigendistributionKer X χ)
    {e : compactlySupported k X k} (h : Commensurate χ (T e) e) :
    e - T e ∈ eigendistributionKer X χ := by
  obtain ⟨a, b, ha, -, h⟩ := h
  have hab : ((b : k) ^ 2 - (a : k) ^ 2) • e ∈ eigendistributionKer X χ := by
    convert add_mem (Submodule.smul_mem _ (b : k) (hT _ h)) (Submodule.smul_mem _ (a : k) h) using 1
    rw [map_sub, map_smul, map_smul, hTT]
    module
  rcases eq_or_ne a b with rfl | hne
  · have ha' : (a : k) ≠ 0 := Nat.cast_ne_zero.2 ha
    refine (Submodule.smul_mem_iff _ ha').1 ?_
    convert neg_mem h using 1
    module
  · have hab' : (b : k) ^ 2 - (a : k) ^ 2 ≠ 0 := sub_ne_zero.2 fun h' ↦ hne <|
      Nat.pow_left_injective two_ne_zero (by exact_mod_cast h'.symm)
    have he := (Submodule.smul_mem_iff _ hab').1 hab
    exact _root_.sub_mem he (hT e he)

end Commensurate

section RelativeNorm

variable {k H X : Type*} [CommRing k] [Group H] [TopologicalSpace X] [MulAction H X]
  [ContinuousConstSMul H X] {χ : H →* kˣ}

/-- Let `K` be a subgroup in the kernel of `χ`. Modulo the eigendistribution kernel, the sum of the
translates of `f` by representatives of `K ⧸ L` is `[K : L]` times `f`. -/
private theorem relNorm_sub_smul_mem {K : Subgroup H} (hχ : ∀ h ∈ K, χ h = 1) (L : Subgroup K)
    [Fintype (K ⧸ L)] (f : compactlySupported k X k) :
    relNorm ((compactlySupportedRep k H X k).comp K.subtype) L f -
      (Fintype.card (K ⧸ L) : k) • f ∈ eigendistributionKer X χ := by
  rw [Nat.cast_smul_eq_nsmul, ← Nat.card_eq_fintype_card, ← L.index_eq_card,
    eigendistributionKer_def]
  exact coinvariantsKer_map_le _ (ρ' := charTwist χ⁻¹ (compactlySupportedRep k H X k)) K.subtype
    LinearMap.id (fun h f ↦ by simp [hχ _ h.property])
    ⟨_, relNorm_sub_index_nsmul_mem f, rfl⟩

end RelativeNorm

section Indicator

variable (k : Type*) {X : Type*} [CommRing k] [TopologicalSpace X] [T2Space X]

/-- Shorthand for `LocallyConstant.compactOpenIndicator C 1` as a test function, in the form used by
`TauCeti.compactlySupportedRep_apply_compactOpenIndicator`. -/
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
private def orbitOpens (K : CompactOpenSubgroup H) (x : X) : CompactOpens X :=
  (K.toOpenSubgroup.toCompactOpens K.isCompact).map (· • x)
    (continuous_id.smul continuous_const) (isOpenMap_smul_of_sigmaCompact x)

private theorem mem_orbitOpens {K : CompactOpenSubgroup H} {x y : X} :
    y ∈ orbitOpens K x ↔ ∃ h ∈ K, h • x = y := by
  rw [orbitOpens, ← SetLike.mem_coe, CompactOpens.coe_map, OpenSubgroup.coe_toCompactOpens,
    CompactOpenSubgroup.coe_toOpenSubgroup]
  exact mem_image _ _ _

private theorem self_mem_orbitOpens (K : CompactOpenSubgroup H) (x : X) :
    x ∈ orbitOpens K x :=
  mem_orbitOpens.2 ⟨1, one_mem _, one_smul _ _⟩

variable (k) in
/-- The indicator function of `K • x`. -/
private noncomputable abbrev orbitIndicator (K : CompactOpenSubgroup H) (x : X) :
    compactlySupported k X k :=
  openIndicator k (orbitOpens K x)

open scoped Classical in
/-- The indicator function of `K • x` is one at `h • x` for `h ∈ K` and zero elsewhere. -/
private theorem orbitIndicator_apply (K : CompactOpenSubgroup H) (x y : X) :
    (orbitIndicator k K x).val y = if ∃ h ∈ K, h • x = y then 1 else 0 := by
  simp only [orbitIndicator, openIndicator_apply, mem_orbitOpens]

/-- Translation by `h` maps the indicator of `K • x` to the indicator of `(h K h⁻¹) • h • x`. -/
private theorem compactlySupportedRep_orbitIndicator (K : CompactOpenSubgroup H) (x : X) (h : H) :
    compactlySupportedRep k H X k h (orbitIndicator k K x) =
      orbitIndicator k (ContinuousAut.conj h • K) (h • x) :=
  (compactlySupportedRep_apply_compactOpenIndicator h _ 1).trans <| congrArg (openIndicator k) <|
    SetLike.ext fun z ↦ by
      simp only [CompactOpens.mem_smul_iff_inv_smul_mem, mem_orbitOpens,
        ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff]
      exact ⟨fun ⟨g, hg, h'⟩ ↦ ⟨h * g * h⁻¹, by simpa [mul_assoc] using hg, by simp [mul_smul, h']⟩,
        fun ⟨g, hg, h'⟩ ↦ ⟨h⁻¹ * g * h, hg, by simp [mul_smul, h']⟩⟩

/-- Let `K` be a compact open subgroup in the kernel of `χ`, and let `C` be a compact open set with
`x ∈ C ⊆ K • x`. Modulo the eigendistribution kernel, the indicators of `K • x` and `C` are positive
rational multiples of each other. -/
private theorem commensurate_orbitIndicator [CharZero k] {K : CompactOpenSubgroup H}
    (hχ : ∀ h ∈ K, χ h = 1) {x : X} {C : CompactOpens X}
    (hx : x ∈ C) (hC : ∀ y ∈ C, ∃ g ∈ K, g • x = y) :
    Commensurate χ (orbitIndicator k K x) (openIndicator k C) := by
  classical
  let e' := openIndicator k C
  have he (y : X) : e'.val y = if y ∈ C then 1 else 0 := openIndicator_apply k C y
  let σ := (compactlySupportedRep k H X k).comp K.toSubgroup.subtype
  let L : Subgroup K.toSubgroup :=
    ((compactlySupportedRep k H X k).stabilizer e').subgroupOf K.toSubgroup
  have : Finite (K.toSubgroup ⧸ L) := Subgroup.quotient_finite_of_isOpen L
    ((IsSmooth.isOpen_stabilizer e').preimage continuous_subtypeVal)
  have := Fintype.ofFinite (K.toSubgroup ⧸ L)
  let s := relNorm σ L e'
  have hsK (h : K.toSubgroup) (y : X) : s.val ((h : H) • y) = s.val y := by
    have hL (l : L) : σ l e' = e' := by
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply]
      exact mem_stabilizer.1 (Subgroup.mem_subgroupOf.1 l.property)
    have := congrArg (fun f ↦ f.val ((h : H) • y)) (relNorm_apply_eq_self σ hL h)
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, compactlySupportedRep_apply_smul] at this
    exact this.symm
  let c (y : X) : Finset (K.toSubgroup ⧸ L) := {q | (q.out : H)⁻¹ • y ∈ C}
  have hs (y : X) : s.val y = (c y).card := by
    have : s.val y = ∑ q : K.toSubgroup ⧸ L, e'.val ((q.out : H)⁻¹ • y) := by
      simp [s, σ, relNorm_apply, sum_apply]
    simp [this, he, c]
  refine ⟨Fintype.card (K.toSubgroup ⧸ L), (c x).card, Fintype.card_ne_zero, ?_, ?_⟩
  · rw [Finset.card_ne_zero]
    let q : K.toSubgroup ⧸ L := ((1 : K.toSubgroup) : K.toSubgroup ⧸ L)
    refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have h₁ : (1 : K.toSubgroup)⁻¹ * q.out ∈ L :=
      QuotientGroup.eq.1 (Quotient.out_eq' q).symm
    rw [inv_one, one_mul] at h₁
    -- `q.out` fixes the indicator of `C`, and `x ∈ C`
    have h₂ := congrArg (fun f ↦ f.val x) (mem_stabilizer.1 (Subgroup.mem_subgroupOf.1 h₁))
    simp only [compactlySupportedRep_apply_coe, he, ite_eq_left hx] at h₂
    by_contra h
    simp [h] at h₂
  · rw [← hs]
    have h₁ : s.val x • orbitIndicator k K x = s := compactlySupported.ext fun y ↦ by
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

/-- In the situation of the previous lemma, a subspace which contains the eigendistribution kernel
contains the indicator of `K • x` if and only if it contains that of `C`. -/
private theorem orbitIndicator_mem_iff [CharZero k] {K : CompactOpenSubgroup H}
    (hχ : ∀ h ∈ K, χ h = 1) {x : X} {C : CompactOpens X} (hx : x ∈ C)
    (hC : ∀ y ∈ C, ∃ g ∈ K, g • x = y) {M : Submodule k (compactlySupported k X k)}
    (hM : eigendistributionKer X χ ≤ M) : orbitIndicator k K x ∈ M ↔ openIndicator k C ∈ M := by
  obtain ⟨a, b, ha, hb, h⟩ := commensurate_orbitIndicator hχ hx hC
  have ha' : (a : k) ≠ 0 := Nat.cast_ne_zero.2 ha
  have hb' : (b : k) ≠ 0 := Nat.cast_ne_zero.2 hb
  rw [← M.smul_mem_iff hb', ← M.smul_mem_iff (x := openIndicator k C) ha']
  exact ⟨fun h' ↦ (M.sub_mem_iff_right h').1 (hM h), fun h' ↦ (M.sub_mem_iff_left h').1 (hM h)⟩

/-- Modulo the eigendistribution kernel, the indicator of `K₁ • y` is a multiple of the indicator
of `K₂ • x`, for any two points and any compact open subgroups in the kernel of `χ`. -/
private theorem orbitIndicator_mem_span_sup [CharZero k] {K₁ K₂ : CompactOpenSubgroup H}
    (hχ₁ : ∀ h ∈ K₁, χ h = 1) (hχ₂ : ∀ h ∈ K₂, χ h = 1) (x y : X) :
    orbitIndicator k K₁ y ∈
      Submodule.span k {orbitIndicator k K₂ x} ⊔ eigendistributionKer X χ := by
  obtain ⟨h, rfl⟩ := exists_smul_eq H x y
  -- `K₃ = h⁻¹ K₁ h`, so that `K₁ • h • x` is the translate by `h` of `K₃ • x`
  let K₃ : CompactOpenSubgroup H := ContinuousAut.conj h⁻¹ • K₁
  have hχ₃ : ∀ g ∈ K₃, χ g = 1 := fun g hg ↦ by
    simpa [mul_comm (χ h)] using
      hχ₁ _ (ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff.1 hg)
  set M := Submodule.span k {orbitIndicator k K₂ x} ⊔ eigendistributionKer X χ
  have hD : eigendistributionKer X χ ≤ M := le_sup_right
  have h₁ : orbitIndicator k (K₂ ⊓ K₃) x ∈ M :=
    (orbitIndicator_mem_iff hχ₂ (self_mem_orbitOpens _ x) (fun y hy ↦ (mem_orbitOpens.1 hy).imp
      fun g ⟨hg, h'⟩ ↦ ⟨((CompactOpenSubgroup.mem_inf _ _).1 hg).1, h'⟩) hD).1
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h₂ : orbitIndicator k K₃ x ∈ M :=
    (orbitIndicator_mem_iff hχ₃ (self_mem_orbitOpens _ x) (fun y hy ↦ (mem_orbitOpens.1 hy).imp
      fun g ⟨hg, h'⟩ ↦ ⟨((CompactOpenSubgroup.mem_inf _ _).1 hg).2, h'⟩) hD).2 h₁
  have h₃ : compactlySupportedRep k H X k h (orbitIndicator k K₃ x) =
      orbitIndicator k K₁ (h • x) := by
    rw [compactlySupportedRep_orbitIndicator, smul_smul, ← map_mul, mul_inv_cancel, map_one,
      one_smul]
  rw [← h₃]
  exact (M.sub_mem_iff_left (M.smul_mem ((χ h : kˣ) : k) h₂)).1
    (hD (apply_sub_smul_mem_eigendistributionKer h _))

end Indicator

end Homogeneous

variable {k H X : Type*} [Field k] [CharZero k] [Group H] [TopologicalSpace H]
  [NonarchimedeanGroup H] [WeaklyLocallyCompactSpace H] [SigmaCompactSpace H] [TopologicalSpace X]
  [T2Space X] [BaireSpace X] [MulAction H X] [ContinuousSMul H X] [IsPretransitive H X]
  {χ : H →* kˣ}

/-- Modulo the eigendistribution kernel, every test function is a multiple of the indicator
function of `K • x`. -/
private theorem mem_span_orbitIndicator_sup (hχ : IsSmoothCharacter χ)
    {K : CompactOpenSubgroup H} (hKχ : ∀ h ∈ K, χ h = 1) (x : X)
    (f : compactlySupported k X k) :
    f ∈ Submodule.span k {orbitIndicator k K x} ⊔ eigendistributionKer X χ := by
  classical
  obtain ⟨L, -, hLs⟩ := CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.1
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
  have hoc : IsLocallyConstant o := (IsLocallyConstant.iff_exists_open o).2 fun y ↦
    ⟨orbitOpens L y, (orbitOpens L y).isOpen, self_mem_orbitOpens L y,
      fun _ hz ↦ ho.2 (mem_orbitOpens.1 hz)⟩
  have hfin : (o '' tsupport f.val).Finite :=
    hoc.finite_image_of_isCompact (mem_compactlySupported.1 f.property).isCompact
  have hf : f = ∑ q ∈ hfin.toFinset, f.val q.out • orbitIndicator k L q.out := by
    refine compactlySupported.ext fun y ↦ ?_
    have hy (q : O) : (∃ h ∈ L, h • q.out = y) ↔ o y = q := by
      rw [← ho, show o q.out = q from Quotient.out_eq q]
    have : (∑ q ∈ hfin.toFinset, f.val q.out • orbitIndicator k L q.out).val y =
        ∑ q ∈ hfin.toFinset, if o y = q then f.val q.out else 0 := by
      simp [sum_apply, orbitIndicator_apply, hy]
    rw [this, Finset.sum_ite_eq]
    split_ifs with h
    · obtain ⟨h, hh, h'⟩ := (hy (o y)).2 rfl
      exact (congrArg _ h').symm.trans (hLf hh _)
    · exact image_eq_zero_of_notMem_tsupport fun h' ↦ h (hfin.mem_toFinset.2 ⟨y, h', rfl⟩)
  rw [hf]
  exact sum_mem fun q _ ↦ Submodule.smul_mem _ _
    (orbitIndicator_mem_span_sup (fun h hh ↦ (hLs hh).2) hKχ x _)

/-- **Equivariant distributions on a homogeneous space.** Let `H` act transitively on `X`. Modulo
the eigendistribution kernel, every test function on `X` is a multiple of one fixed test function
`e`, so that a `χ`-equivariant distribution on `X` is determined by its value at `e`. -/
theorem exists_span_singleton_sup_eigendistributionKer_eq_top :
    ∃ e : compactlySupported k X k, Submodule.span k {e} ⊔ eigendistributionKer X χ = ⊤ := by
  by_cases hχ : IsSmoothCharacter χ
  swap
  · exact ⟨0, by rw [eigendistributionKer_eq_top_of_not_isSmoothCharacter hχ, sup_top_eq]⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · refine ⟨0, eq_top_iff.2 fun f _ ↦ ?_⟩
    rw [show f = 0 from compactlySupported.ext fun x ↦ hX.elim x]
    exact zero_mem _
  obtain ⟨K, -, hKχ⟩ := CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.1
    ((isSmoothCharacter_iff.1 hχ).mem_nhds (one_mem _))
  exact ⟨orbitIndicator k K x,
    eq_top_iff.2 fun f _ ↦ mem_span_orbitIndicator_sup hχ (fun h hh ↦ hKχ hh) x f⟩

/-- Let `H` act transitively on `X`. If `χ s ≠ 1` for an element `s` of a compact open subgroup
which fixes a point of `X`, then the eigendistribution kernel is the space of all test functions, so
that zero is the only `χ`-equivariant distribution on `X`. -/
theorem eigendistributionKer_eq_top_of_smul_eq_of_ne_one {L : CompactOpenSubgroup H} {s : H}
    (hs : s ∈ L) {x : X} (hsx : s • x = x) (hχs : χ s ≠ 1) :
    eigendistributionKer X χ = ⊤ := by
  by_cases hχ : IsSmoothCharacter χ
  swap
  · exact eigendistributionKer_eq_top_of_not_isSmoothCharacter hχ
  -- a compact open subgroup in the kernel of `χ` which is normalized by `L`
  obtain ⟨K, hKχ, -, hK⟩ := L.exists_le_conj_smul_eq ⟨χ.ker, isSmoothCharacter_iff.1 hχ⟩
  have h₁ : compactlySupportedRep k H X k s (orbitIndicator k K x) = orbitIndicator k K x := by
    rw [compactlySupportedRep_orbitIndicator, hK s hs, hsx]
  have h₂ : orbitIndicator k K x ∈ eigendistributionKer X χ :=
    mem_eigendistributionKer_of_apply_eq h₁ hχs
  refine eq_top_iff.2 fun f _ ↦ ?_
  have := mem_span_orbitIndicator_sup hχ (fun h hh ↦ hKχ hh) x f
  rwa [sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h₂)] at this

/-- Let `H` act transitively on `X`, and let `τ` be an involution of `X` with
`τ (h • x) = θ h • τ x`, where `θ` preserves `χ`. If `τ x = s • x` for a point `x` and an element
`s` of the kernel of `χ`, for instance if `τ` has a fixed point or if `χ` is trivial, then
`f - f ∘ τ` lies in the eigendistribution kernel for every test function `f`, so that every
`χ`-equivariant distribution on `X` is invariant under `τ`. -/
theorem sub_congrLeftₗ_mem_eigendistributionKer_of_isPretransitive {τ : X ≃ₜ X} {θ : H → H}
    (hττ : ∀ x, τ (τ x) = x) (hτ : ∀ h x, τ (h • x) = θ h • τ x) (hθ : ∀ h, χ (θ h) = χ h) {x : X}
    {s : H} (hs : χ s = 1) (hx : s • x = τ x) (f : compactlySupported k X k) :
    f - compactlySupported.congrLeftₗ k k τ f ∈ eigendistributionKer X χ := by
  classical
  by_cases hχ : IsSmoothCharacter χ
  swap
  · rw [eigendistributionKer_eq_top_of_not_isSmoothCharacter hχ]
    exact Submodule.mem_top
  obtain ⟨K, -, hKχ⟩ := CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.1
    ((isSmoothCharacter_iff.1 hχ).mem_nhds (one_mem _))
  have hsymm (z : X) : τ.symm z = τ z := by rw [τ.symm_apply_eq, hττ]
  let T := compactlySupported.congrLeftₗ (X := X) k k τ
  have hTT (f : compactlySupported k X k) : T (T f) = f :=
    compactlySupported.ext fun z ↦ by simp [T, hsymm, hττ]
  have hT : ∀ f ∈ eigendistributionKer X χ, T f ∈ eigendistributionKer X χ :=
    fun d hd ↦ congrLeftₗ_mem_eigendistributionKer hτ hθ hd
  -- compare `K • x` and `K' • τ x` with `C = K • x ∩ τ (K' • τ x)` and `τ C`, for `K' = s K s⁻¹`
  let K' : CompactOpenSubgroup H := ContinuousAut.conj s • K
  have hK'χ : ∀ h ∈ K', χ h = 1 := fun h hh ↦ by
    simpa [hs] using hKχ (ContinuousAut.mem_conj_smul_compactOpenSubgroup_iff.1 hh)
  let C : CompactOpens X := orbitOpens K x ⊓ (orbitOpens K' (τ x)).map τ τ.continuous τ.isOpenMap
  let C' : CompactOpens X := C.map τ τ.continuous τ.isOpenMap
  have hC' (y : X) : y ∈ C' ↔ τ y ∈ C := by
    simp only [C', ← SetLike.mem_coe, CompactOpens.coe_map, ← τ.preimage_symm, mem_preimage, hsymm]
  have hC (y : X) : y ∈ C ↔ y ∈ orbitOpens K x ∧ τ y ∈ orbitOpens K' (τ x) := by
    simp only [C, ← SetLike.mem_coe, CompactOpens.coe_inf, CompactOpens.coe_map,
      ← τ.preimage_symm, mem_inter_iff, mem_preimage, hsymm]
  have hxC : x ∈ C := (hC x).2 ⟨self_mem_orbitOpens K x, self_mem_orbitOpens K' (τ x)⟩
  have hTC : T (openIndicator k C) = openIndicator k C' := compactlySupported.ext fun z ↦ by
    simp only [T, compactlySupported.congrLeftₗ_apply, hsymm, openIndicator_apply, hC']
  have h₁ : Commensurate χ (T (orbitIndicator k K x)) (openIndicator k C') := by
    obtain ⟨a, b, ha, hb, h⟩ := commensurate_orbitIndicator (k := k) (fun h hh ↦ hKχ hh) hxC
      fun y hy ↦ mem_orbitOpens.1 ((hC y).1 hy).1
    exact ⟨a, b, ha, hb, by simpa [hTC] using hT _ h⟩
  have h₂ : Commensurate χ (orbitIndicator k K' (τ x)) (openIndicator k C') :=
    commensurate_orbitIndicator hK'χ ((hC' _).2 (by rwa [hττ])) fun y hy ↦
      mem_orbitOpens.1 <| by simpa [hττ] using ((hC _).1 ((hC' y).1 hy)).2
  have h₃ : Commensurate χ (orbitIndicator k K' (τ x)) (orbitIndicator k K x) := by
    simpa only [compactlySupportedRep_orbitIndicator, hx] using
      commensurate_compactlySupportedRep hs (orbitIndicator k K x)
  -- the functions `f` with `f - f ∘ τ` in the kernel form a subspace containing that of `K • x`
  let S : Submodule k (compactlySupported k X k) :=
    (eigendistributionKer X χ).comap (LinearMap.id - T.toLinearMap)
  have hOS : orbitIndicator k K x ∈ S := (h₁.trans (h₂.symm.trans h₃)).sub_mem hTT hT
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hOS)
    (fun d hd ↦ sub_mem hd (hT d hd)) (mem_span_orbitIndicator_sup hχ (fun h hh ↦ hKχ hh) x f)

end TauCeti
