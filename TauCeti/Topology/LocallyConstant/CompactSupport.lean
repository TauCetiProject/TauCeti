/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Topology.LocallyConstant.Compact
public import TauCeti.Topology.LocallyConstant.Fiber
public import TauCeti.Topology.Sets.CompactOpens
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Range

/-!
# Locally constant functions with compact support

For a topological space `X` and an additive monoid `M` (an `R`-module), this file defines the
`R`-module `C_c^∞(X, M)` of locally constant functions `X → M` with compact support,
`LocallyConstant.compactlySupported R X M`, as a submodule of `LocallyConstant X M`. No topology on
`M` is used. When `X` is an *l-space* (Hausdorff, locally compact and totally disconnected), and
in particular when `X` is a locally profinite group, these are the test functions of the smooth
representation theory of `X`: the Hecke algebra of a locally profinite group is `C_c^∞(G, A)`
under convolution, and integration against an `A`-valued Haar measure is a finite sum over a
compact-open expansion of a test function.

The expansions come from the fibres. The support of a locally constant function is clopen, so it
equals the topological support, and a compactly supported locally constant function takes finitely
many values. Its nonzero fibres are therefore finitely many pairwise disjoint compact open sets, and
`f = ∑ m • 1_{f⁻¹(m)}` over the nonzero range
(`LocallyConstant.eq_sum_indicator_fiberClopens_of_finite_range`). In a Hausdorff space compact
open sets are clopen, so their indicators `1_K • m` are locally constant, every test function is a
finite sum of them (`LocallyConstant.exists_eq_sum_compactOpenIndicator`), and they
span `C_c^∞(X, M)` (`LocallyConstant.compactlySupported_eq_span`). Two such expansions have a common
refinement by `Finpartition.exists_forall_le_or_disjoint`, applied in the generalized Boolean
algebra `CompactOpens X` of compact open sets of a Hausdorff space `X`.

The test functions on a topological group, and their invariance under compact open subgroups,
are treated in `TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport`.

## Main definitions

* `LocallyConstant.compactlySupported R X M`: the `R`-module `C_c^∞(X, M)`.
* `LocallyConstant.compactOpenIndicator K m`: in a Hausdorff space, the indicator `1_K • m` of a
  compact open set `K`, a locally constant function with compact support.
* `LocallyConstant.compactlySupported.smulLocallyConstant F w`: the test function `x ↦ F(x) • w(x)`
  of a scalar test function `F` and a locally constant function `w`.
* `LocallyConstant.compactlySupported.smulLocallyConstantₗ R w`: the same product, as an `R`-linear
  map in `F`.
* `LocallyConstant.compactlySupported.congrLeftₗ h`: composition with the inverse of a
  homeomorphism `h`, as a linear equivalence of spaces of test functions.

## Main results

* `LocallyConstant.exists_pairwiseDisjoint_sum_indicator`: a test function is a finite sum of
  indicators of pairwise disjoint compact open sets.
* `LocallyConstant.exists_pairwiseDisjoint_compactOpens_cover`: a test function takes the value
  `m` on the compact open set `K m`, for finitely many pairwise disjoint `K m` covering its support.
* `LocallyConstant.exists_eq_sum_compactOpenIndicator`: in a Hausdorff space, a test function is a
  finite sum of indicators `1_K • m` of compact open sets.
* `LocallyConstant.compactlySupported_eq_span`: in a Hausdorff space, `C_c^∞(X, M)` is spanned by
  the indicators `1_K • m` of compact open sets.
* `LocallyConstant.compactlySupported.surjective_of_forall_compactOpenIndicator`: consequently, a
  linear map into `C_c^∞(X, M)` whose range contains every `1_K • m` is surjective.
* `LocallyConstant.comap_subtypeVal_compactOpenIndicator`: restricting `1_W • m` to a subspace
  gives the indicator of the compact open set that `W` cuts out of it.
* `LocallyConstant.map_compactOpenIndicator`: composing `1_K • m` with a map preserving `0` gives
  the indicator `1_K • f m`.
* `LocallyConstant.compactlySupported_eq_top`, `LocallyConstant.compactlySupported_eq_bot`: every
  locally constant function on a compact space is a test function, and on a preconnected
  noncompact space, such as `ℝ`, the only test function is `0`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.1, Lemma 1, and §1.2, pp. 7–8.
* C. J. Bushnell, G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.1, p. 25.
-/

public section

open Function Set TopologicalSpace

namespace LocallyConstant

variable {R X M : Type*}

section Space

variable [TopologicalSpace X]

section Zero

variable [Zero M]

/-- The support of a locally constant function is clopen. -/
theorem isClopen_support (f : LocallyConstant X M) : IsClopen (support f) :=
  (f.isLocallyConstant.isClopen_fiber 0).compl

/-- The topological support of a locally constant function is its support. -/
@[simp]
theorem tsupport_eq_support (f : LocallyConstant X M) : tsupport f = support f :=
  f.isClopen_support.isClosed.closure_eq

/-- A locally constant function has compact support exactly when its support is compact. -/
theorem hasCompactSupport_iff_isCompact_support {f : LocallyConstant X M} :
    HasCompactSupport f ↔ IsCompact (support f) := by
  rw [HasCompactSupport, tsupport_eq_support]

/-- The projection to the first factor of the support of a compactly supported locally constant
function on a product is compact. -/
theorem isCompact_image_fst_support {Y : Type*} [TopologicalSpace Y]
    {f : LocallyConstant (X × Y) M} (hf : HasCompactSupport f) :
    IsCompact (Prod.fst '' support f) :=
  (hasCompactSupport_iff_isCompact_support.1 hf).image continuous_fst

/-- A locally constant function with compact support takes only finitely many values. -/
theorem finite_range_of_hasCompactSupport {f : LocallyConstant X M} (hf : HasCompactSupport f) :
    (range f).Finite := by
  -- Off the compact support `f` vanishes, and on it `f` takes finitely many values.
  refine ((f.isLocallyConstant.finite_image_of_isCompact hf.isCompact).insert 0).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ tsupport f
  · exact mem_insert_of_mem _ ⟨x, hx, rfl⟩
  · exact .inl (image_eq_zero_of_notMem_tsupport hx)

/-- A compactly supported locally constant function on `X` whose support lies in a set `U`
restricts to a compactly supported function on `U`. -/
theorem hasCompactSupport_comap_subtypeVal_of_support_subset {U : Set X}
    {f : LocallyConstant X M} (hf : HasCompactSupport f) (hsupp : support f ⊆ U) :
    HasCompactSupport (f.comap ⟨Subtype.val, continuous_subtypeVal⟩ : LocallyConstant U M) := by
  rw [hasCompactSupport_iff_isCompact_support, coe_comap, ContinuousMap.coe_mk,
    support_comp_eq_preimage]
  refine Topology.IsInducing.subtypeVal.isCompact_preimage' ?_ (by rwa [Subtype.range_coe])
  rw [← tsupport_eq_support]
  exact hf.isCompact

/-- A locally constant function supported in a compact set has compact support: its support is
clopen, so it is its own closure. -/
theorem _root_.IsLocallyConstant.hasCompactSupport_of_support_subset {g : X → M}
    (hg : IsLocallyConstant g) {S : Set X} (hS : IsCompact S) (hgS : support g ⊆ S) :
    HasCompactSupport g :=
  hS.of_isClosed_subset (isClosed_tsupport g) <| by
    rwa [← coe_mk g hg, tsupport_eq_support, coe_mk]

section Indicator

variable [T2Space X]

/-- The indicator `1_K • m` of a compact open set `K` of a Hausdorff space, which is clopen: the
locally constant function taking the value `m` on `K` and `0` off `K`. -/
noncomputable def compactOpenIndicator (K : CompactOpens X) (m : M) : LocallyConstant X M :=
  (const X m).indicator K.toClopens.isClopen

/-- The underlying function of `compactOpenIndicator K m` is the set indicator of `K` with value
`m`. -/
@[simp]
theorem coe_compactOpenIndicator (K : CompactOpens X) (m : M) :
    ⇑(compactOpenIndicator K m) = (K : Set X).indicator fun _ => m :=
  funext fun x => indicator_apply _ _ x

@[simp]
theorem compactOpenIndicator_of_mem {K : CompactOpens X} {x : X} (hx : x ∈ K) (m : M) :
    compactOpenIndicator K m x = m :=
  indicator_of_mem _ _ hx

@[simp]
theorem compactOpenIndicator_of_notMem {K : CompactOpens X} {x : X} (hx : x ∉ K) (m : M) :
    compactOpenIndicator K m x = 0 :=
  indicator_of_notMem _ _ hx

@[simp]
theorem compactOpenIndicator_zero (K : CompactOpens X) :
    compactOpenIndicator K (0 : M) = 0 :=
  ext fun x => by by_cases hx : x ∈ K <;> simp [hx]

@[simp]
theorem compactOpenIndicator_bot (m : M) : compactOpenIndicator (⊥ : CompactOpens X) m = 0 :=
  ext fun x => compactOpenIndicator_of_notMem (by simp [← SetLike.mem_coe]) m

/-- The restriction of the indicator `1_W • m` to a subspace `Z` is the indicator `1_K • m` of the
compact open subset `K` of `Z` that `W` cuts out of `Z`. -/
theorem comap_subtypeVal_compactOpenIndicator {Z : Set X} {W : CompactOpens X}
    {K : CompactOpens Z} (h : Subtype.val ⁻¹' (W : Set X) = (K : Set Z)) (m : M) :
    (compactOpenIndicator W m).comap ⟨Subtype.val, continuous_subtypeVal⟩ =
      compactOpenIndicator K m := by
  ext z
  have hzK : (z : X) ∈ (W : Set X) ↔ z ∈ (K : Set Z) := by rw [← h, mem_preimage]
  by_cases hz : z ∈ (K : Set Z) <;> simp [hz, hzK]

/-- Composing the indicator `1_K • m` of a compact open set with a map `f` preserving `0` gives the
indicator `1_K • f m`. -/
@[simp]
theorem map_compactOpenIndicator {N : Type*} [Zero N] {f : M → N} (hf : f 0 = 0)
    (K : CompactOpens X) (m : M) :
    (compactOpenIndicator K m).map f = compactOpenIndicator K (f m) :=
  ext fun x => by by_cases hx : x ∈ K <;> simp [hx, hf]

end Indicator

end Zero

section Indicator

variable [T2Space X]

/-- The indicator `1_K • m` is additive in the coefficient `m`. -/
theorem compactOpenIndicator_add [AddZeroClass M] (K : CompactOpens X) (m n : M) :
    compactOpenIndicator K (m + n) = compactOpenIndicator K m + compactOpenIndicator K n :=
  ext fun x => by by_cases hx : x ∈ K <;> simp [hx]

/-- The indicator `1_K • m` commutes with scalar multiplication of the coefficient `m`. -/
theorem compactOpenIndicator_smul [Zero M] [SMulZeroClass R M] (K : CompactOpens X) (c : R)
    (m : M) : compactOpenIndicator K (c • m) = c • compactOpenIndicator K m :=
  ext fun x => by by_cases hx : x ∈ K <;> simp [hx]

/-- The indicator of the union of two disjoint compact open sets is the sum of their
indicators. -/
theorem compactOpenIndicator_sup_of_disjoint [AddZeroClass M] {K L : CompactOpens X}
    (hKL : Disjoint K L) (m : M) :
    compactOpenIndicator (K ⊔ L) m = compactOpenIndicator K m + compactOpenIndicator L m := by
  have h : Disjoint (K : Set X) L := (CompactOpens.disjoint_coe_iff K L).2 hKL
  refine ext fun x => ?_
  by_cases hK : x ∈ (K : Set X)
  · simp [Set.indicator_of_mem, hK, Set.disjoint_left.1 h hK]
  · by_cases hL : x ∈ (L : Set X) <;> simp [hK, hL]

end Indicator

open scoped Classical in
/-- A locally constant function of finite range is the sum of the indicators of its nonzero
fibers, weighted by their values. -/
theorem eq_sum_indicator_fiberClopens_of_finite_range [AddCommMonoid M]
    (f : LocallyConstant X M) (hr : (range f).Finite) :
    f = ∑ m ∈ hr.toFinset.erase 0, (const X m).indicator (f.fiberClopens m).isClopen := by
  ext x
  conv_rhs => rw [← FunLike.evalAddMonoidHom_apply (LocallyConstant X M) x, map_sum]
  simp only [FunLike.evalAddMonoidHom_apply]
  by_cases hx : f x = 0
  · rw [hx]
    symm
    exact Finset.sum_eq_zero fun m hm => indicator_of_notMem _ _ fun h =>
      Finset.ne_of_mem_erase hm ((mem_fiberClopens.mp h).symm.trans hx)
  · rw [Finset.sum_eq_single_of_mem (f x) (by simp [hx])]
    · exact (indicator_of_mem (const X (f x)) (f.fiberClopens (f x)).isClopen
        (mem_fiberClopens.mpr rfl)).symm
    · intro m _ hm
      exact indicator_of_notMem _ _ fun h => hm (mem_fiberClopens.mp h).symm

section Module

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R X M) in
/-- The `R`-module `C_c^∞(X, M)` of locally constant functions `X → M` with compact support, as a
submodule of `LocallyConstant X M`. No topology on `M` is involved. -/
def compactlySupported : Submodule R (LocallyConstant X M) where
  carrier := {f | HasCompactSupport f}
  add_mem' hf hg := hf.add hg
  zero_mem' := HasCompactSupport.zero
  smul_mem' c f hf := hf.mono (support_const_smul_subset c f)

@[simp]
theorem mem_compactlySupported {f : LocallyConstant X M} :
    f ∈ compactlySupported R X M ↔ HasCompactSupport f :=
  Iff.rfl

/-- Elements of `C_c^∞(X, M)` are determined by their values. -/
theorem compactlySupported.coeFn_injective :
    Injective fun f : compactlySupported R X M => ((f : LocallyConstant X M) : X → M) :=
  coe_injective.comp Subtype.val_injective

/-- Two elements of `C_c^∞(X, M)` are equal when they agree at every point. -/
@[ext]
theorem compactlySupported.ext {f g : compactlySupported R X M}
    (h : ∀ x, (f : LocallyConstant X M) x = (g : LocallyConstant X M) x) : f = g :=
  compactlySupported.coeFn_injective (funext h)

/-- Composing a test function with a map `g` preserving `0` gives a test function, with values
in any module over any semiring. -/
theorem map_mem_compactlySupported {S N : Type*} [Semiring S] [AddCommMonoid N] [Module S N]
    {f : LocallyConstant X M} (hf : f ∈ compactlySupported R X M) {g : M → N} (hg : g 0 = 0) :
    f.map g ∈ compactlySupported S X N :=
  mem_compactlySupported.2 ((mem_compactlySupported.1 hf).comp_left hg)

/-- The product `x ↦ F(x) • w(x)` of a scalar test function and a locally constant function is a
test function. -/
def compactlySupported.smulLocallyConstant (F : compactlySupported R X R)
    (w : LocallyConstant X M) : compactlySupported R X M :=
  ⟨⟨fun x => (F : LocallyConstant X R) x • w x,
    (F : LocallyConstant X R).isLocallyConstant.comp₂ w.isLocallyConstant (· • ·)⟩,
    mem_compactlySupported.2 ((mem_compactlySupported.1 F.property).smul_right (f' := ⇑w))⟩

@[simp]
theorem compactlySupported.smulLocallyConstant_apply (F : compactlySupported R X R)
    (w : LocallyConstant X M) (x : X) :
    (compactlySupported.smulLocallyConstant F w : LocallyConstant X M) x =
      (F : LocallyConstant X R) x • w x :=
  (rfl)

variable (R) in
/-- The product `F ↦ (x ↦ F(x) • w(x))` with a fixed locally constant function `w`, as an
`R`-linear map from scalar test functions to `M`-valued ones. -/
def compactlySupported.smulLocallyConstantₗ (w : LocallyConstant X M) :
    compactlySupported R X R →ₗ[R] compactlySupported R X M where
  toFun F := compactlySupported.smulLocallyConstant F w
  map_add' F F' := compactlySupported.ext fun x => by simp [add_smul]
  map_smul' c F := compactlySupported.ext fun x => by simp [mul_smul]

@[simp]
theorem compactlySupported.smulLocallyConstantₗ_apply (w : LocallyConstant X M)
    (F : compactlySupported R X R) :
    compactlySupported.smulLocallyConstantₗ R w F = compactlySupported.smulLocallyConstant F w :=
  (rfl)

variable (R M) in
/-- A homeomorphism `h : X ≃ₜ Y` identifies `C_c^∞(X, M)` with `C_c^∞(Y, M)`, by `f ↦ f ∘ h⁻¹`:
`LocallyConstant.congrLeftₗ` restricted to compactly supported functions. -/
def compactlySupported.congrLeftₗ {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y) :
    compactlySupported R X M ≃ₗ[R] compactlySupported R Y M where
  toFun f := ⟨(f : LocallyConstant X M).comap h.symm.toContinuousMap,
    mem_compactlySupported.2 ((mem_compactlySupported.1 f.property).comp_homeomorph h.symm)⟩
  invFun f := ⟨(f : LocallyConstant Y M).comap h.toContinuousMap,
    mem_compactlySupported.2 ((mem_compactlySupported.1 f.property).comp_homeomorph h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := compactlySupported.ext fun x ↦ by simp
  right_inv f := compactlySupported.ext fun y ↦ by simp

@[simp]
theorem compactlySupported.congrLeftₗ_apply {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y)
    (f : compactlySupported R X M) (y : Y) :
    (compactlySupported.congrLeftₗ R M h f : LocallyConstant Y M) y =
      (f : LocallyConstant X M) (h.symm y) :=
  (rfl)

@[simp]
theorem compactlySupported.congrLeftₗ_symm {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y) :
    (compactlySupported.congrLeftₗ R M h).symm = compactlySupported.congrLeftₗ R M h.symm :=
  (rfl)

/-- The indicator of a compact clopen set `K`, for instance `1_K • m` when `f = const X m`, has
compact support. -/
theorem indicator_mem_compactlySupported (f : LocallyConstant X M) {K : Set X} (hK : IsClopen K)
    (hKc : IsCompact K) : f.indicator hK ∈ compactlySupported R X M :=
  HasCompactSupport.intro' hKc hK.isClosed fun _ hx => indicator_of_notMem f hK hx

/-- Cutting a test function off along any clopen set `K`, compact or not, gives a test
function. -/
theorem indicator_mem_compactlySupported_of_mem {f : LocallyConstant X M}
    (hf : f ∈ compactlySupported R X M) {K : Set X} (hK : IsClopen K) :
    f.indicator hK ∈ compactlySupported R X M :=
  (mem_compactlySupported.1 hf).mono fun x hx => by
    rw [mem_support, indicator_apply] at hx
    exact (Set.indicator_apply_ne_zero.1 hx).2

/-- The indicator `1_K • m` of a compact open set has compact support. -/
theorem compactOpenIndicator_mem_compactlySupported [T2Space X] (K : CompactOpens X) (m : M) :
    compactOpenIndicator K m ∈ compactlySupported R X M :=
  indicator_mem_compactlySupported _ _ K.isCompact

/-- **Disjoint compact-open expansion.** A locally constant function `f` with compact support is
the finite sum `∑ m ∈ s, 1_{K m} • m` over finitely many nonzero values `m`, where the sets
`K m = f⁻¹(m)` are pairwise disjoint compact open sets. -/
theorem exists_pairwiseDisjoint_sum_indicator {f : LocallyConstant X M}
    (hf : HasCompactSupport f) :
    ∃ (s : Finset M) (K : M → CompactOpens X), 0 ∉ s ∧ (∀ m ∈ s, (K m : Set X) = f ⁻¹' {m}) ∧
      (s : Set M).PairwiseDisjoint (fun m => (K m : Set X)) ∧
      ⇑f = ∑ m ∈ s, (K m : Set X).indicator fun _ => m := by
  classical
  -- The fibres over nonzero values are compact open, as `f` vanishes off its compact support.
  have hf0 : ∀ x ∉ tsupport f, f x = 0 := fun _ hx => image_eq_zero_of_notMem_tsupport hx
  let K := f.isLocallyConstant.fiberCompactOpens hf.isCompact hf0
  have hr := finite_range_of_hasCompactSupport hf
  have hK (m : M) (hm : m ∈ hr.toFinset.erase 0) : (K m : Set X) = f ⁻¹' {m} :=
    f.isLocallyConstant.coe_fiberCompactOpens hf.isCompact hf0 (Finset.ne_of_mem_erase hm)
  refine ⟨hr.toFinset.erase 0, K, Finset.notMem_erase 0 _, hK,
    f.isLocallyConstant.pairwiseDisjoint_fiberCompactOpens hf.isCompact hf0 _, funext fun x => ?_⟩
  rw [Finset.sum_apply]
  have hsum := congrArg (FunLike.evalAddMonoidHom (LocallyConstant X M) x)
    (f.eq_sum_indicator_fiberClopens_of_finite_range hr)
  rw [map_sum] at hsum
  simp only [FunLike.evalAddMonoidHom_apply] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun m hm => ?_)
  rw [indicator_apply, coe_fiberClopens, hK m hm, coe_const, ← Function.const_def]

/-- The nonzero fibres in an expansion `f = ∑ 1_{K m} • m` of a locally constant function are
adapted to `f`: `f` takes the value `m` on `K m`, and every point where `f` is nonzero lies in some
`K m`. -/
private theorem adapted_of_sum_indicator {f : LocallyConstant X M} {s : Finset M}
    {K : M → CompactOpens X} (hfib : ∀ m ∈ s, (K m : Set X) = f ⁻¹' {m})
    (hsum : ⇑f = ∑ m ∈ s, (K m : Set X).indicator fun _ ↦ m) :
    (∀ m ∈ s, ∀ x ∈ K m, f x = m) ∧ ∀ x, f x ≠ 0 → ∃ m ∈ s, x ∈ K m := by
  refine ⟨fun m hm x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rwa [← SetLike.mem_coe, hfib m hm] at hx
  · -- A point outside every fibre contributes nothing to the expansion of `f`.
    by_contra! h
    refine hx ?_
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem (h m hm) _

/-- **Disjoint compact-open cover by fibres.** A locally constant function `f` with compact support
has finitely many pairwise disjoint compact open sets `K m`, its nonzero fibres, such that `f` takes
the value `m` on `K m` and every point where `f` is nonzero lies in some `K m`. -/
theorem exists_pairwiseDisjoint_compactOpens_cover {f : LocallyConstant X M}
    (hf : HasCompactSupport f) :
    ∃ (s : Finset M) (K : M → CompactOpens X),
      (s : Set M).PairwiseDisjoint (fun m ↦ (K m : Set X)) ∧ (∀ m ∈ s, ∀ x ∈ K m, f x = m) ∧
      ∀ x, f x ≠ 0 → ∃ m ∈ s, x ∈ K m := by
  obtain ⟨s, K, -, hfib, hd, hsum⟩ := exists_pairwiseDisjoint_sum_indicator hf
  exact ⟨s, K, hd, adapted_of_sum_indicator hfib hsum⟩

/-- **Compact-open expansion.** In a Hausdorff space, a locally constant function `f` with
compact support is a finite sum `∑ m ∈ s, 1_{K m} • m` of indicators of compact open sets. -/
theorem exists_eq_sum_compactOpenIndicator [T2Space X] {f : LocallyConstant X M}
    (hf : HasCompactSupport f) :
    ∃ (s : Finset M) (K : M → CompactOpens X), f = ∑ m ∈ s, compactOpenIndicator (K m) m := by
  obtain ⟨s, K, -, -, -, hfs⟩ := exists_pairwiseDisjoint_sum_indicator hf
  refine ⟨s, K, coe_injective ?_⟩
  simp_rw [hfs, ← coe_compactOpenIndicator]
  -- `coeAddMonoidHom` is the coercion to functions, as an additive monoid hom.
  exact (map_sum (FunLike.coeAddMonoidHom (LocallyConstant X M))
    (fun m => compactOpenIndicator (K m) m) s).symm

/-- In a Hausdorff space, `C_c^∞(X, M)` is spanned by the indicators `1_K • m` of compact open
sets `K`, which are clopen. -/
theorem compactlySupported_eq_span [T2Space X] :
    compactlySupported R X M = Submodule.span R
      (range fun p : CompactOpens X × M => compactOpenIndicator p.1 p.2) := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨s, K, rfl⟩ := exists_eq_sum_compactOpenIndicator hf
    exact Submodule.sum_mem _ fun m _ => Submodule.subset_span ⟨(K m, m), rfl⟩
  · rintro _ ⟨⟨K, m⟩, rfl⟩
    exact compactOpenIndicator_mem_compactlySupported K m

/-- In a Hausdorff space, a linear map into `C_c^∞(X, M)` is surjective as soon as every indicator
`1_K • m` of a compact open set lies in its range, since these indicators span `C_c^∞(X, M)`. -/
theorem compactlySupported.surjective_of_forall_compactOpenIndicator [T2Space X] {N : Type*}
    [AddCommMonoid N] [Module R N] (L : N →ₗ[R] compactlySupported R X M)
    (h : ∀ (K : CompactOpens X) (m : M),
      ∃ n, (L n : LocallyConstant X M) = compactOpenIndicator K m) :
    Surjective L := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro f -
  -- The range contains the span of the indicators, as a submodule of `LocallyConstant X M`.
  suffices hspan : compactlySupported R X M ≤
      (LinearMap.range L).map (compactlySupported R X M).subtype by
    obtain ⟨g, hg, hgf⟩ := hspan f.property
    exact Submodule.subtype_injective _ hgf ▸ hg
  refine compactlySupported_eq_span.le.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨K, m⟩, rfl⟩
  obtain ⟨n, hn⟩ := h K m
  exact ⟨L n, LinearMap.mem_range_self _ _, hn⟩

variable (R X M) in
/-- On a compact space every locally constant function has compact support. -/
theorem compactlySupported_eq_top [CompactSpace X] : compactlySupported R X M = ⊤ :=
  eq_top_iff.2 fun f _ => HasCompactSupport.of_compactSpace f

variable (R X M) in
/-- On a preconnected noncompact space, such as `ℝ`, the only locally constant function with
compact support is `0`: it is constant, and a nonzero constant has noncompact support. -/
theorem compactlySupported_eq_bot [PreconnectedSpace X] [NoncompactSpace X] :
    compactlySupported R X M = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot R).2 (ext fun x => ?_)
  by_contra hx
  have hsupp : support f = univ := eq_univ_of_forall fun y => by
    rwa [mem_support, f.apply_eq_of_preconnectedSpace y x]
  exact noncompact_univ X (hsupp ▸ hasCompactSupport_iff_isCompact_support.1 hf)

end Module

end Space

end LocallyConstant
