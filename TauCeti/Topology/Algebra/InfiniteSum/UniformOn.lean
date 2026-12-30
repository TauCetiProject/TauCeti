/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Order.Filter.AtTopBot.Finset
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Empty-domain, finite-support, Cauchy-vanishing, and regrouping lemmas for `HasProdUniformlyOn`

This file supplements `Mathlib.Topology.Algebra.InfiniteSum.UniformOn` with infrastructure for
uniform and locally uniform infinite products and sums on a set `s`:

1. **Empty set**: `HasProdUniformlyOn`, `MultipliableUniformlyOn` and
   `HasProdLocallyUniformlyOn` hold vacuously on `∅`.
2. **Finite support**: finite index types (`[Fintype ι]`) and families whose factors equal `1` on
   `s` outside a finite set converge uniformly on `s` without any boundedness or completeness
   assumptions on the remaining factors.
3. **Uniform Cauchy vanishing**: `MultipliableUniformlyOn.vanishing` (and its additive counterpart
   `SummableUniformlyOn.vanishing`) lifts `Multipliable.vanishing` to uniform convergence on `s`.
4. **Finite-fibre regrouping and reindexing**: `sigma_of_finite` and `Equiv` invariance for uniform
   and locally uniform convergence.

## Main declarations

* `TauCeti.hasProdUniformlyOn_empty`, `TauCeti.multipliableUniformlyOn_empty`: vacuous uniform
  convergence on `∅` (with `@[to_additive]` `hasSumUniformlyOn_empty` and
  `summableUniformlyOn_empty`), and `TauCeti.hasProdLocallyUniformlyOn_empty`
  (`hasSumLocallyUniformlyOn_empty`) for locally uniform convergence.
* `TauCeti.hasProdUniformlyOn_fintype`, `TauCeti.hasProdUniformlyOn_prod_of_ne_finset_one`,
  `TauCeti.hasProdUniformlyOn_of_cofinite_eq_one`,
  `TauCeti.multipliableUniformlyOn_of_cofinite_eq_one`: uniform convergence when all but finitely
  many factors are `1` on `s` (and additive `0` counterparts).
* `MultipliableUniformlyOn.vanishing`, `SummableUniformlyOn.vanishing`: uniform disjoint-finset
  tail vanishing into any neighborhood of `1` (resp. `0`).
* `HasProdUniformlyOn.sigma_of_finite` / `HasSumUniformlyOn.sigma_of_finite`: regrouping along
  finite fibres preserves uniform convergence to the same limit function.
* `HasProdLocallyUniformlyOn.sigma_of_finite` / `HasSumLocallyUniformlyOn.sigma_of_finite`:
  regrouping along finite fibres preserves locally uniform convergence to the same limit function.
* `Equiv.hasProdUniformlyOn_iff` / `Equiv.hasSumUniformlyOn_iff` and
  `Equiv.hasProdLocallyUniformlyOn_iff` / `Equiv.hasSumLocallyUniformlyOn_iff`: reindexing by an
  equivalence preserves uniform and locally uniform convergence to the same limit function.
* `HasProdLocallyUniformlyOn.congr_of_eqOn` / `HasSumLocallyUniformlyOn.congr_of_eqOn`: locally
  uniform convergence passes to factors (terms) and limits that agree on `s`.
* `HasSumUniformlyOn.clm_apply_of_isCompact`: applying a jointly continuous family of continuous
  linear maps termwise preserves uniform convergence of a series on a compact set where its sum is
  continuous.
* `HasSumUniformlyOn.prodMk_same`: two series converging uniformly on `s` over the same index type
  converge jointly, as a series of pairs, to the pair of their sums.
-/

public section

open Filter Finset Function Set Topology
open scoped BigOperators UniformConvergence

namespace TauCeti

section CommMonoid

variable {ι β α : Type*} [CommMonoid α] [UniformSpace α]

/-- Uniform infinite-product convergence on the empty set holds vacuously. -/
@[to_additive (attr := simp) /-- Uniform infinite-sum convergence on the empty set holds
vacuously. -/]
theorem hasProdUniformlyOn_empty (f : ι → β → α) (g : β → α) :
    HasProdUniformlyOn f g ∅ :=
  hasProdUniformlyOn_iff_tendstoUniformlyOn.mpr tendstoUniformlyOn_empty

/-- Every family is uniformly multipliable on the empty set. -/
@[to_additive (attr := simp) /-- Every family is uniformly summable on the empty set. -/]
theorem multipliableUniformlyOn_empty (f : ι → β → α) :
    MultipliableUniformlyOn f ∅ :=
  ⟨1, hasProdUniformlyOn_empty f 1⟩

/-- Locally uniform infinite-product convergence on the empty set holds vacuously. -/
@[to_additive (attr := simp) /-- Locally uniform infinite-sum convergence on the empty set holds
vacuously. -/]
theorem hasProdLocallyUniformlyOn_empty [TopologicalSpace β] (f : ι → β → α) (g : β → α) :
    HasProdLocallyUniformlyOn f g ∅ :=
  (hasProdUniformlyOn_empty f g).hasProdLocallyUniformlyOn

/-- If every factor outside a finite set `t` equals `1` on `s`, then the partial products converge
uniformly on `s` to `fun x ↦ ∏ i ∈ t, f i x`, even if the factors in `t` are unbounded on `s`. -/
@[to_additive /-- If every term outside a finite set `t` vanishes on `s`, then the partial sums
converge uniformly on `s` to `fun x ↦ ∑ i ∈ t, f i x`, even if the terms in `t` are unbounded on
`s`. -/]
theorem hasProdUniformlyOn_prod_of_ne_finset_one {f : ι → β → α} {s : Set β} {t : Finset ι}
    (hf : ∀ i ∉ t, ∀ x ∈ s, f i x = 1) :
    HasProdUniformlyOn f (fun x ↦ ∏ i ∈ t, f i x) s := by
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
  intro u hu
  refine eventually_atTop.mpr ⟨t, fun b htb x hx ↦ ?_⟩
  dsimp only
  rw [Finset.prod_subset htb fun i _ hit ↦ hf i hit x hx]
  exact refl_mem_uniformity hu

/-- Over a finite index type, finite partial products converge uniformly on any set `s` to the full
product, with no topological separation or boundedness hypotheses. -/
@[to_additive /-- Over a finite index type, finite partial sums converge uniformly on any set `s`
to the full sum, with no topological separation or boundedness hypotheses. -/]
theorem hasProdUniformlyOn_fintype [Fintype ι] (f : ι → β → α) (s : Set β) :
    HasProdUniformlyOn f (fun x ↦ ∏ i, f i x) s :=
  hasProdUniformlyOn_prod_of_ne_finset_one (t := Finset.univ)
    fun i hi ↦ (hi (Finset.mem_univ i)).elim

/-- If cofinitely many factors equal `1` on `s`, then `f` is uniformly multipliable on `s`. -/
@[to_additive /-- If cofinitely many terms vanish on `s`, then `f` is uniformly summable on `s`. -/]
theorem multipliableUniformlyOn_of_cofinite_eq_one {f : ι → β → α} {s : Set β}
    (hf : ∀ᶠ i in cofinite, ∀ x ∈ s, f i x = 1) :
    MultipliableUniformlyOn f s := by
  classical
  have hfin : {i | ¬ ∀ x ∈ s, f i x = 1}.Finite := eventually_cofinite.mp hf
  refine (hasProdUniformlyOn_prod_of_ne_finset_one (t := hfin.toFinset)
    fun i hi ↦ ?_).multipliableUniformlyOn
  by_contra h
  exact hi (hfin.mem_toFinset.mpr h)

/-- If cofinitely many factors equal `1` on `s`, then `∏ i ∈ b, f i x` converges uniformly on `s`
to `∏' i, f i x`. -/
@[to_additive /-- If cofinitely many terms vanish on `s`, then `∑ i ∈ b, f i x` converges uniformly
on `s` to `∑' i, f i x`. -/]
theorem hasProdUniformlyOn_of_cofinite_eq_one {f : ι → β → α} {s : Set β}
    (hf : ∀ᶠ i in cofinite, ∀ x ∈ s, f i x = 1) :
    HasProdUniformlyOn f (fun x ↦ ∏' i, f i x) s :=
  (multipliableUniformlyOn_of_cofinite_eq_one hf).hasProdUniformlyOn

end CommMonoid

end TauCeti

namespace MultipliableUniformlyOn

/-- **Uniform Cauchy vanishing.** If `f : ι → β → G` is uniformly multipliable on `s` into a
uniform commutative group `G`, then for every neighborhood `e ∈ 𝓝 1` there is a finite set `t`
such that every finite product disjoint from `t` lands in `e` uniformly across `x ∈ s`. -/
@[to_additive /-- **Uniform Cauchy vanishing.** If `f : ι → β → G` is uniformly summable on `s`
into a uniform additive commutative group `G`, then for every neighborhood `e ∈ 𝓝 0` there is a
finite set `t` such that every finite sum disjoint from `t` lands in `e` uniformly across
`x ∈ s`. -/]
theorem vanishing {ι β G : Type*} [CommGroup G] [UniformSpace G] [IsUniformGroup G]
    {f : ι → β → G} {s : Set β} (hf : MultipliableUniformlyOn f s) {e : Set G}
    (he : e ∈ 𝓝 (1 : G)) :
    ∃ t : Finset ι, ∀ r : Finset ι, Disjoint r t → ∀ x ∈ s, (∏ i ∈ r, f i x) ∈ e := by
  have hdir : DirectedOn (· ⊆ ·) ({s} : Set (Set β)) := by simp [DirectedOn]
  have he' : {g : β →ᵤ[{s}] G | ∀ x ∈ s, UniformOnFun.toFun {s} g x ∈ e} ∈ 𝓝 (1 : β →ᵤ[{s}] G) :=
    (UniformOnFun.hasBasis_nhds_one_of_basis {s} (singleton_nonempty s) hdir
      (basis_sets _)).mem_iff.mpr ⟨(s, e), ⟨rfl, he⟩, fun _ hg ↦ hg⟩
  obtain ⟨t, ht⟩ := Multipliable.vanishing hf he'
  refine ⟨t, fun r hrt x hx ↦ ?_⟩
  simpa [← UniformOnFun.ofFun_prod, Finset.prod_apply] using ht r hrt x hx

end MultipliableUniformlyOn

/-- **Regrouping a uniformly convergent product along finite fibres.** If a family over a sigma
type with finite fibres has product `g` uniformly on `s`, then so does the family of its fibre
products. -/
@[to_additive /-- **Regrouping a uniformly convergent series along finite fibres.** If a family
over a sigma type with finite fibres sums to `g` uniformly on `s`, then so does the family of its
fibre sums. -/]
theorem HasProdUniformlyOn.sigma_of_finite {ι β α : Type*} {γ : ι → Type*}
    [CommMonoid α] [UniformSpace α] [∀ i, Fintype (γ i)]
    {f : (Σ i, γ i) → β → α} {g : β → α} {s : Set β}
    (h : HasProdUniformlyOn f g s) :
    HasProdUniformlyOn (fun i x ↦ ∏ c, f ⟨i, c⟩ x) g s := by
  classical
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at h ⊢
  simpa only [Function.comp_def, Finset.prod_sigma] using
    h.comp_tendsto TauCeti.tendsto_finset_sigma_univ_atTop

/-- **Regrouping a locally uniformly convergent product along finite fibres.** If a family over a
sigma type with finite fibres has product `g` locally uniformly on `s`, then so does the family of
its fibre products. -/
@[to_additive /-- **Regrouping a locally uniformly convergent series along finite fibres.** If a
family over a sigma type with finite fibres sums to `g` locally uniformly on `s`, then so does the
family of its fibre sums. -/]
theorem HasProdLocallyUniformlyOn.sigma_of_finite {ι β α : Type*} {γ : ι → Type*}
    [CommMonoid α] [UniformSpace α] [TopologicalSpace β] [∀ i, Fintype (γ i)]
    {f : (Σ i, γ i) → β → α} {g : β → α} {s : Set β}
    (h : HasProdLocallyUniformlyOn f g s) :
    HasProdLocallyUniformlyOn (fun i x ↦ ∏ c, f ⟨i, c⟩ x) g s := by
  classical
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h ⊢
  simpa only [Function.comp_def, Finset.prod_sigma] using
    h.comp_tendsto TauCeti.tendsto_finset_sigma_univ_atTop

/-- Reindexing a family by an equivalence preserves uniform convergence of its infinite product to
the same limit function. -/
@[to_additive /-- Reindexing a family by an equivalence preserves uniform convergence of its
infinite sum to the same limit function. -/]
theorem Equiv.hasProdUniformlyOn_iff {ι κ β α : Type*} [CommMonoid α] [UniformSpace α]
    (e : κ ≃ ι) {f : ι → β → α} {g : β → α} {s : Set β} :
    HasProdUniformlyOn (f ∘ e) g s ↔ HasProdUniformlyOn f g s := by
  classical
  simp only [hasProdUniformlyOn_iff_tendstoUniformlyOn]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def, Finset.prod_image] using
      h.comp_tendsto (tendsto_finset_image_atTop_atTop e.symm_apply_apply)
  · simpa [Function.comp_def, Finset.prod_image] using
      h.comp_tendsto (tendsto_finset_image_atTop_atTop e.apply_symm_apply)

/-- Reindexing a family by an equivalence preserves locally uniform convergence of its infinite
product to the same limit function. -/
@[to_additive /-- Reindexing a family by an equivalence preserves locally uniform convergence of its
infinite sum to the same limit function. -/]
theorem Equiv.hasProdLocallyUniformlyOn_iff {ι κ β α : Type*} [CommMonoid α] [UniformSpace α]
    [TopologicalSpace β] (e : κ ≃ ι) {f : ι → β → α} {g : β → α} {s : Set β} :
    HasProdLocallyUniformlyOn (f ∘ e) g s ↔ HasProdLocallyUniformlyOn f g s := by
  classical
  simp only [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def, Finset.prod_image] using
      h.comp_tendsto (tendsto_finset_image_atTop_atTop e.symm_apply_apply)
  · simpa [Function.comp_def, Finset.prod_image] using
      h.comp_tendsto (tendsto_finset_image_atTop_atTop e.apply_symm_apply)

/-- Locally uniform convergence of an infinite product is preserved when the factors and the limit
are replaced by functions that agree with them on `s`. -/
@[to_additive /-- Locally uniform convergence of an infinite sum is preserved when the terms and
the limit are replaced by functions that agree with them on `s`. -/]
theorem HasProdLocallyUniformlyOn.congr_of_eqOn {ι β α : Type*} [CommMonoid α] [UniformSpace α]
    [TopologicalSpace β] {f f' : ι → β → α} {g g' : β → α} {s : Set β}
    (h : HasProdLocallyUniformlyOn f g s) (hf : ∀ i, EqOn (f i) (f' i) s) (hg : EqOn g g' s) :
    HasProdLocallyUniformlyOn f' g' s :=
  (TendstoLocallyUniformlyOn.congr h (eqOn_fun_finsetProd hf)).congr_right hg

/-- Applying a jointly continuous family of continuous linear maps to a series converging uniformly
on a compact set, where its sum is continuous, preserves uniform convergence there. -/
theorem HasSumUniformlyOn.clm_apply_of_isCompact {ι α R E H : Type*} [UniformSpace α]
    [Semiring R] [AddCommMonoid E] [UniformSpace E] [Module R E]
    [AddCommMonoid H] [UniformSpace H] [Module R H]
    {u : ι → α → E} {v : α → E} {L : α → E →L[R] H} {s : Set α}
    (h : HasSumUniformlyOn u v s) (hs : IsCompact s)
    (hL : Continuous (fun q : α × E ↦ L q.1 q.2)) (hv : ContinuousOn v s) :
    HasSumUniformlyOn (fun n x ↦ L x (u n x)) (fun x ↦ L x (v x)) s := by
  apply hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
  simpa only [map_sum] using
    hs.tendstoUniformlyOn_comp_prodMk_of_continuous hL hv h.tendstoUniformlyOn

/-- Two series converging uniformly on `s` over the same index type converge jointly on `s`, as a
series of pairs, to the pair of their sums. -/
theorem HasSumUniformlyOn.prodMk_same {ι α E H : Type*} [AddCommMonoid E] [UniformSpace E]
    [AddCommMonoid H] [UniformSpace H] {u : ι → α → E} {v : α → E}
    {u' : ι → α → H} {v' : α → H} {s : Set α} (h : HasSumUniformlyOn u v s)
    (h' : HasSumUniformlyOn u' v' s) :
    HasSumUniformlyOn (fun n x ↦ (u n x, u' n x)) (fun x ↦ (v x, v' x)) s := by
  apply hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
  simpa only [← prod_mk_sum] using h.tendstoUniformlyOn.prodMk_same h'.tendstoUniformlyOn
