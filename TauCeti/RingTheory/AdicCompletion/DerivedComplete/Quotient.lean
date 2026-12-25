/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.LinearAlgebra.Quotient.Map
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion
import TauCeti.RingTheory.QuotSMulTop

/-!
# Classical completeness of cokernels at a regular scalar

* `TauCeti.IsDerivedComplete.isHausdorff_span_singleton_of_isSMulRegular`: a derived
  `(f)`-complete module is `(f)`-adically separated if `f` acts injectively. This is the
  torsion-free case of
  `TauCeti.IsDerivedComplete.isHausdorff_span_singleton_of_bounded_torsion`.
* `TauCeti.IsDerivedComplete.isAdicComplete_span_singleton_of_isSMulRegular`: such a module is
  classically `(f)`-adically complete.
* `TauCeti.IsDerivedComplete.isAdicComplete_quotient_range_of_isSMulRegular`: the cokernel
  of a map of derived `(f)`-complete modules is classically `(f)`-adically complete if `f`
  acts injectively on it. The derived completeness input is
  `TauCeti.IsDerivedComplete.quotient_range`.
* `TauCeti.IsDerivedComplete.quotient_of_fg`: the quotient of a derived `I`-complete module by
  a finitely generated submodule is derived `I`-complete when the ring is, as the cokernel of a
  map from a finite free module.
* `TauCeti.IsDerivedComplete.quotient_smul_top`: the quotient `M ⧸ J M` of a derived `I`-complete
  module by a finitely generated ideal `J` is derived `I`-complete, over any ring.
* `TauCeti.IsDerivedComplete.mem_of_forall_mem_sup_span_pow`: a finitely generated ideal `F` of
  a derived `(g)`-complete ring is `g`-adically closed if `g` is a nonzerodivisor on `R ⧸ F`.
* `TauCeti.IsDerivedComplete.bijective_of_bijective_quotSMulTop_map`: a map `M → N` of derived
  `(f)`-complete modules which is bijective modulo `f` is bijective if `f` acts injectively on `N`.
* `TauCeti.IsDerivedComplete.quotSMulTop` and
  `TauCeti.IsDerivedComplete.isAdicComplete_quotSMulTop_of_isSMulRegular` give the
  derived and classical completeness results for `N / gN` in Mathlib's `QuotSMulTop` API.
  The derived result identifies the scalar multiple of the whole module with the range of
  scalar multiplication using `Submodule.pointwise_smul_def` and `LinearMap.range_eq_map`.

See Bhatt, Ma, Patakfalvi, Schwede, Tucker, Waldron and Witaszek,
*Globally +-regular varieties and the minimal model program for threefolds in mixed
characteristic*, Lemma 2.8.
-/

public section

open AdicCompletion Pointwise

namespace TauCeti.IsDerivedComplete

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {f : R}

/-- A derived `(f)`-complete module on which `f` acts injectively is `(f)`-adically Hausdorff. -/
theorem isHausdorff_span_singleton_of_isSMulRegular
    (hM : IsDerivedComplete (Ideal.span {f}) M) (hf : IsSMulRegular M f) :
    IsHausdorff (Ideal.span {f}) M :=
  hM.isHausdorff_span_singleton_of_bounded_torsion (k := 0) fun x hx ↦ by
    simpa using hf.right_eq_zero_of_smul (by simpa using hx)

/-- A derived `(f)`-complete module on which `f` acts injectively is classically `(f)`-adically
complete. -/
theorem isAdicComplete_span_singleton_of_isSMulRegular
    (hM : IsDerivedComplete (Ideal.span {f}) M) (hf : IsSMulRegular M f) :
    IsAdicComplete (Ideal.span {f}) M :=
  (isAdicComplete_iff_isDerivedComplete_and_isHausdorff (Submodule.fg_span_singleton f)).2
    ⟨hM, hM.isHausdorff_span_singleton_of_isSMulRegular hf⟩

/-- The cokernel of a map between derived `(f)`-complete modules is classically
`(f)`-adically complete if `f` acts injectively on it. For `N / gN`, see
`isAdicComplete_quotSMulTop_of_isSMulRegular`. -/
theorem isAdicComplete_quotient_range_of_isSMulRegular
    (hM : IsDerivedComplete (Ideal.span {f}) M) (hN : IsDerivedComplete (Ideal.span {f}) N)
    (g : M →ₗ[R] N) (hf : IsSMulRegular (N ⧸ LinearMap.range g) f) :
    IsAdicComplete (Ideal.span {f}) (N ⧸ LinearMap.range g) :=
  (hM.quotient_range hN g).isAdicComplete_span_singleton_of_isSMulRegular hf

/-- **Derived Nakayama for isomorphisms.** Let `u : M → N` be a linear map between derived
`I`-complete modules and `f ∈ I` an element acting injectively on `N`. If `u` is bijective modulo
`f`, then it is bijective. Regularity on `N` cannot be dropped: `ℤ₂ → 𝔽₂` is bijective modulo
`2`. -/
theorem bijective_of_bijective_quotSMulTop_map {I : Ideal R} (hM : IsDerivedComplete I M)
    (hN : IsDerivedComplete I N) (hfI : f ∈ I) (hf : IsSMulRegular N f) {u : M →ₗ[R] N}
    (hu : Function.Bijective (QuotSMulTop.map f u)) : Function.Bijective u := by
  refine ⟨LinearMap.ker_eq_bot.1 (hM.eq_bot_of_le_pointwise_smul hfI fun x hx ↦ ?_),
    hM.surjective_of_le_range_sup_smul hN hfI u
      (QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.1 hu.2).ge⟩
  -- an element of the kernel is `f • y`, and `y` is in the kernel by regularity
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
    (QuotSMulTop.map_injective_iff_comap_smul_top_le.1 hu.1
      (Submodule.mem_comap.2 (by rw [LinearMap.mem_ker.1 hx]; exact zero_mem _)))
  rw [LinearMap.mem_ker, map_smul] at hx
  exact Submodule.smul_mem_pointwise_smul _ _ _ (hf.right_eq_zero_of_smul hx)

/-- If `N` is derived `I`-complete, so is the scalar quotient `N / gN`.
See [Stacks Project, Lemma 15.93.6 (Tag 091U)](https://stacks.math.columbia.edu/tag/091U)
for closure under cokernels. -/
theorem quotSMulTop {I : Ideal R} (hN : IsDerivedComplete I N) (g : R) :
    IsDerivedComplete I (QuotSMulTop g N) := by
  suffices h : IsDerivedComplete I (N ⧸ g • (⊤ : Submodule R N)) from h
  rw [Submodule.pointwise_smul_def, ← LinearMap.range_eq_map]
  exact hN.quotient_range hN (DistribSMul.toLinearMap R N g)

/-- If `R` and `M` are derived `I`-complete, so is the quotient of `M` by a finitely generated
submodule, the cokernel of a map from a finite free module. -/
theorem quotient_of_fg {I : Ideal R} (hR : IsDerivedComplete I R) (hM : IsDerivedComplete I M)
    {L : Submodule R M} (hL : L.FG) : IsDerivedComplete I (M ⧸ L) := by
  obtain ⟨n, f, rfl⟩ := (Submodule.fg_iff_exists_fin_linearMap R M).mp hL
  exact (IsDerivedComplete.pi fun _ : Fin n ↦ hR).quotient_range hM f

/-- The quotient `M ⧸ J M` of a derived `I`-complete module by a finitely generated ideal `J` is
derived `I`-complete, as the cokernel of a map `Mⁿ → M`. The ring need not be derived complete. -/
theorem quotient_smul_top {I J : Ideal R} (hM : IsDerivedComplete I M) (hJ : J.FG) :
    IsDerivedComplete I (M ⧸ J • (⊤ : Submodule R M)) := by
  obtain ⟨s, rfl⟩ := hJ
  let g : (s → M) →ₗ[R] M := ∑ a : s, (a : R) • LinearMap.proj a
  have hg : LinearMap.range g = Ideal.span (s : Set R) • (⊤ : Submodule R M) := by
    refine le_antisymm ?_ (Submodule.smul_le.2 fun a ha x _ ↦ ?_)
    · rintro _ ⟨y, rfl⟩
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem_smul (Ideal.subset_span a.property) Submodule.mem_top
    · induction ha using Submodule.span_induction with
      | mem a ha =>
        classical
        exact ⟨Pi.single ⟨a, ha⟩ x, by simp [g, Pi.single_apply, Finset.sum_ite_eq']⟩
      | zero => simp
      | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
      | smul c a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ c ha
  rw [← hg]
  exact (IsDerivedComplete.pi fun _ ↦ hM).quotient_range hM g

/-- A finitely generated ideal `F` of a derived `(g)`-complete ring `R` is closed for the
`g`-adic topology if `g` is a nonzerodivisor on `R ⧸ F`: `⋂_n (F + (g ^ n)) = F`. -/
theorem mem_of_forall_mem_sup_span_pow {g : R} (hR : IsDerivedComplete (Ideal.span {g}) R)
    {F : Ideal R} (hF : F.FG) (hg : IsSMulRegular (R ⧸ F) g) {x : R}
    (hx : ∀ n, x ∈ F ⊔ Ideal.span {g ^ n}) : x ∈ F := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine ((hR.quotient_of_fg hR hF).isHausdorff_span_singleton_of_isSMulRegular hg).haus _
    fun n ↦ ?_
  rw [SModEq.zero, Ideal.span_singleton_pow]
  exact Submodule.Quotient.mk_mem_smul_top_iff.mpr (by rw [smul_eq_mul, Ideal.mul_top]; exact hx n)

/-- The scalar quotient `N / gN` of a derived `(f)`-complete module is classically
`(f)`-adically complete if `f` acts injectively on the quotient. See
Bhatt–Ma–Patakfalvi–Schwede–Tucker–Waldron–Witaszek, Lemma 2.8. -/
theorem isAdicComplete_quotSMulTop_of_isSMulRegular
    (hN : IsDerivedComplete (Ideal.span {f}) N) {g : R} (hf : IsSMulRegular (QuotSMulTop g N) f) :
    IsAdicComplete (Ideal.span {f}) (QuotSMulTop g N) :=
  (hN.quotSMulTop g).isAdicComplete_span_singleton_of_isSMulRegular hf

end TauCeti.IsDerivedComplete
