/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TrivialKernelExtension.Continuous.Universal
public import TauCeti.RepresentationTheory.TrivialKernelExtension.Reduction
import Mathlib.RingTheory.Nakayama

/-!
# Universal continuous extensions and their finite reductions

Let `R` be a noetherian ring, complete for the `I`-adic topology of an ideal `I`, let `Γ` be a
topological group with a subgroup `H`, and let `M` be a continuous representation of `Γ` on a
finitely generated `R`-module. Let `E` be a continuous extension `V ⟶ M` with trivial action on the
kernel `T` and a section over `H`. Modulo `Iⁿ` the action on `V` factors through a quotient of `Γ`
by an open normal subgroup, so `E` has reductions `V ⧸ Iⁿ V ⟶ M ⧸ Iⁿ M` over the discrete quotients
of `Γ` (`TauCeti.SectionedExtension.IsReduction`, `TauCeti.SectionedExtension.level`). Following
Feng, Galatius and Venkatesh, this file shows that, if `Γ` is compact, `E` is universal, that is,
initial among the continuous extensions of `M`, if and only if its reductions are universal. For
arbitrary `Γ` it shows that the classifying map `H₁(Γ, H; M)^ → T` of `E` is bijective if and only
if the classifying maps of the reductions are. Bijectivity of the classifying map always implies
universality, and is equivalent to it for the reductions, and for `E` if `Γ` is compact
(`TauCeti.ContinuousSectionedExtension.nonempty_isInitial_iff`).

For `R = ℤ_p` and `Γ` profinite this passes from universal extensions of finite modules over finite
groups to universal continuous extensions of `ℤ_p`-modules, and back. The extension `E` is given,
and with it a finitely generated kernel `T`. It is not assumed that the completed relative homology
`H₁(Γ, H; M)^` is finitely generated: this is a consequence, because it is isomorphic to `T`
(`TauCeti.ContinuousSectionedExtension.finite_completedRelativeBarH1`).

A family of reductions suffices to detect universality if it is cofinal: for every open normal
subgroup `U` and every `m` it contains a reduction modulo `Iⁿ` with `m ≤ n`, over a quotient of `Γ`
by a subgroup of `U`.

## Main results

* `TauCeti.SectionedExtension.isContinuous.reduction`: the reductions of a continuous extension are
  continuous.
* `TauCeti.ContinuousSectionedExtension.cocycleLift_bijective_of_isReduction`: if the classifying
  map of a continuous extension is bijective, its reductions over quotients by open normal subgroups
  are universal.
* `TauCeti.ContinuousSectionedExtension.isInitialOfIsReduction`: a continuous extension with a
  cofinal family of universal reductions is universal.
* `TauCeti.ContinuousSectionedExtension.nonempty_isInitial_iff_of_isReduction`,
  `TauCeti.ContinuousSectionedExtension.nonempty_isInitial_iff_forall_level`: for compact `Γ`, a
  continuous extension is universal if and only if its reductions are, for a cofinal family of
  reductions and for all of them.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.4, Theorem 7.8.
-/

public noncomputable section

universe u v w t

open CategoryTheory Limits

namespace TauCeti

open TrivialKernelExtension SectionedExtension

/-- The reductions of a continuous extension are continuous. -/
lemma SectionedExtension.isContinuous.reduction {R : Type u} {Γ : Type v} [CommRing R] [Group Γ]
    [TopologicalSpace Γ] {I : Ideal R} {H : Subgroup Γ} {M : Rep.{w} R Γ}
    {E : SectionedExtension R H M} (hE : isContinuous I E) (J : Ideal R) :
    isContinuous I (E.reduction J) :=
  -- The linear map underlying `Rep.mkQ` is by definition `Submodule.mkQ`.
  isContinuous_iff.2 <| (isContinuous_iff.1 hE).of_surjective
    (Rep.mkQ E.left (J • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top J (E.left.ρ g))
    (Submodule.mkQ_surjective _)

namespace ContinuousSectionedExtension

section Bijective

variable {R : Type u} {Γ : Type v} [CommRing R] [Group Γ] [TopologicalSpace Γ] {I : Ideal R}
  {H : Subgroup Γ} {M : Rep.{w} R Γ} [IsNoetherianRing R] [IsAdicComplete I R]

/-- Every element of the completed homology is approximated by an element `y` of `H₁(Γ, H; M)`, at
a given level and with respect to the values of the classifying map modulo `Iⁿ T`. -/
lemma exists_cocycleLift_sub_mem (E : ContinuousSectionedExtension I H M)
    (x : CompletedRelativeBarH1 I H M) (U : OpenNormalSubgroup Γ) (n : ℕ) :
    ∃ y : RelativeBarH1 H M,
      RelativeBarH1.toLevel (I ^ n) U.toSubgroup H M y = CompletedRelativeBarH1.proj I H M U n x ∧
      E.obj.cocycleLift y - E.classifyingMap x ∈
        (I ^ n • ⊤ : Submodule R (ker E.obj.toTrivialKernelExtension)) := by
  let := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
  have h₁ := (CompletedRelativeBarH1.hasBasis_nhds x).mem_of_mem (i := (U, n)) trivial
  have h₂ := E.continuous_classifyingMap.continuousAt.preimage_mem_nhds
    ((I.hasBasis_nhds_adicModule (E.classifyingMap x)).mem_of_mem (i := n) trivial)
  obtain ⟨_, ⟨hy₁, t, ht, hy₂⟩, y, rfl⟩ :=
    mem_closure_iff_nhds.1 (CompletedRelativeBarH1.denseRange_of x) _ (Filter.inter_mem h₁ h₂)
  refine ⟨y, (CompletedRelativeBarH1.proj_of U n y).symm.trans hy₁, ?_⟩
  rw [← classifyingMap_of, ← hy₂]
  simpa using ht

/-- **Reductions of a continuous extension with bijective classifying map**: if the classifying map
`H₁(Γ, H; M)^ → T` of a continuous extension is bijective, then so is the classifying map of its
reduction modulo `Iⁿ` over every quotient of `Γ` by an open normal subgroup. -/
theorem cocycleLift_bijective_of_isReduction {E : ContinuousSectionedExtension I H M}
    {G : Type*} [Group G] {H' : Subgroup G} {M' : Rep.{w} R G} {E' : SectionedExtension R H' M'}
    {n : ℕ} {f : Γ →* G} {u : M ⟶ Rep.res f M'} {v : E.obj.left ⟶ Rep.res f E'.left}
    (h : IsReduction (I ^ n) E.obj E' f u v) (hf : IsOpen (f.ker : Set Γ))
    (hE : Function.Bijective E.classifyingMap) : Function.Bijective E'.cocycleLift := by
  let U : OpenNormalSubgroup Γ := { toSubgroup := f.ker, isOpen' := hf }
  refine h.cocycleLift_bijective_iff.2 ⟨eq_top_iff.2 fun t _ ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hE.2 t
    obtain ⟨y, -, hy⟩ := E.exists_cocycleLift_sub_mem x U n
    rw [← sub_sub_cancel (E.obj.cocycleLift y) (E.classifyingMap x)]
    exact sub_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ y))
      (Submodule.mem_sup_right hy)
  · rw [← classifyingMap_of, ← Submodule.mem_comap,
      Submodule.comap_smul'' hE.1 (LinearMap.range_eq_top.2 hE.2).ge, Submodule.comap_top] at hy
    have := CompletedRelativeBarH1.pow_smul_top_le_ker_proj U n hy
    rwa [LinearMap.mem_ker, CompletedRelativeBarH1.proj_of] at this

/-- **A cofinal family of universal reductions**: suppose that a continuous extension `E` has a
family of reductions modulo powers `I ^ n i`, over quotients of `Γ` by normal subgroups `ker (f i)`,
which is cofinal among the pairs of an open normal subgroup and a power of `I`. If the classifying
maps of these reductions are bijective, then so is the classifying map `H₁(Γ, H; M)^ → T` of
`E`. -/
theorem classifyingMap_bijective_of_isReduction {E : ContinuousSectionedExtension I H M}
    {ι : Type*} {G : ι → Type t} [∀ i, Group (G i)] {H' : ∀ i, Subgroup (G i)}
    {M' : ∀ i, Rep.{w} R (G i)} {E' : ∀ i, SectionedExtension R (H' i) (M' i)} {n : ι → ℕ}
    {f : ∀ i, Γ →* G i} {u : ∀ i, M ⟶ Rep.res (f i) (M' i)}
    {v : ∀ i, E.obj.left ⟶ Rep.res (f i) (E' i).left}
    (h : ∀ i, IsReduction (I ^ n i) E.obj (E' i) (f i) (u i) (v i))
    (hcof : ∀ (U : OpenNormalSubgroup Γ) (m : ℕ), ∃ i, m ≤ n i ∧ (f i).ker ≤ U.toSubgroup)
    (hE' : ∀ i, Function.Bijective (E' i).cocycleLift) :
    Function.Bijective E.classifyingMap := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ CompletedRelativeBarH1.ext fun U m ↦ ?_
    obtain ⟨i, hi, hU⟩ := hcof U m
    -- Approximate `x` by `y ∈ H₁(Γ, H; M)`. Then `y` vanishes at the level of the `i`-th reduction.
    obtain ⟨y, hy, hxy⟩ := E.exists_cocycleLift_sub_mem x U (n i)
    rw [hx, sub_zero] at hxy
    have hy' := ((h i).cocycleLift_bijective_iff.1 (hE' i)).2 y hxy
    rw [← CompletedRelativeBarH1.transitionMap_proj le_rfl hi, ← hy,
      ← RelativeBarH1.transitionMap_toLevel le_rfl hU, hy']
    simp
  · obtain ⟨i, hi, -⟩ := hcof ⊤ 1
    have := isContinuous.finite_ker E.property
    -- By Nakayama's lemma, already the image of `H₁(Γ, H; M)` is all of `T`.
    have hT : E.obj.cocycleLift.range = ⊤ :=
      top_le_iff.1 <| Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
        ((Ideal.pow_le_self (Nat.one_le_iff_ne_zero.1 hi)).trans (IsAdicComplete.le_jacobson I))
        ((h i).cocycleLift_bijective_iff.1 (hE' i)).1.ge
    intro t
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 hT t
    exact ⟨_, classifyingMap_of E y⟩

/-- **Compatible universal extensions of finite level give a universal continuous extension**: a
continuous extension `E` is initial among the continuous extensions of `M` with trivial action on
the kernel and a section over `H` if it has a cofinal family of reductions with bijective
classifying maps, that is, of universal reductions
(`TauCeti.SectionedExtension.nonempty_isInitial_iff`). -/
def isInitialOfIsReduction {E : ContinuousSectionedExtension I H M}
    {ι : Type*} {G : ι → Type t} [∀ i, Group (G i)] {H' : ∀ i, Subgroup (G i)}
    {M' : ∀ i, Rep.{w} R (G i)} {E' : ∀ i, SectionedExtension R (H' i) (M' i)} {n : ι → ℕ}
    {f : ∀ i, Γ →* G i} {u : ∀ i, M ⟶ Rep.res (f i) (M' i)}
    {v : ∀ i, E.obj.left ⟶ Rep.res (f i) (E' i).left}
    (h : ∀ i, IsReduction (I ^ n i) E.obj (E' i) (f i) (u i) (v i))
    (hcof : ∀ (U : OpenNormalSubgroup Γ) (m : ℕ), ∃ i, m ≤ n i ∧ (f i).ker ≤ U.toSubgroup)
    (hE' : ∀ i, Function.Bijective (E' i).cocycleLift) : IsInitial E :=
  isInitialOfBijective (classifyingMap_bijective_of_isReduction h hcof hE')

end Bijective

section Initial

variable {R : Type u} {Γ : Type w} [CommRing R] [Group Γ] [TopologicalSpace Γ] {I : Ideal R}
  {H : Subgroup Γ} {M : Rep.{w} R Γ} [IsNoetherianRing R] [IsAdicComplete I R] [CompactSpace Γ]
  [SeparatelyContinuousMul Γ]

/-- **Universality of a continuous extension is universality of its reductions.** Let `Γ` be
compact, and let `E` be a continuous extension with a cofinal family of reductions `E' i` modulo
powers of `I`, over quotients of `Γ` by open normal subgroups. Then `E` is initial among the
continuous extensions of `M` if and only if every `E' i` is initial among the extensions of its
base over the quotient group. -/
theorem nonempty_isInitial_iff_of_isReduction {E : ContinuousSectionedExtension I H M}
    {ι : Type*} {G : ι → Type w} [∀ i, Group (G i)] {H' : ∀ i, Subgroup (G i)}
    {M' : ∀ i, Rep.{w} R (G i)} {E' : ∀ i, SectionedExtension R (H' i) (M' i)} {n : ι → ℕ}
    {f : ∀ i, Γ →* G i} {u : ∀ i, M ⟶ Rep.res (f i) (M' i)}
    {v : ∀ i, E.obj.left ⟶ Rep.res (f i) (E' i).left}
    (h : ∀ i, IsReduction (I ^ n i) E.obj (E' i) (f i) (u i) (v i))
    (hopen : ∀ i, IsOpen ((f i).ker : Set Γ))
    (hcof : ∀ (U : OpenNormalSubgroup Γ) (m : ℕ), ∃ i, m ≤ n i ∧ (f i).ker ≤ U.toSubgroup) :
    Nonempty (IsInitial E) ↔ ∀ i, Nonempty (IsInitial (E' i)) := by
  simp_rw [nonempty_isInitial_iff, SectionedExtension.nonempty_isInitial_iff]
  exact ⟨fun hE i ↦ cocycleLift_bijective_of_isReduction (h i) (hopen i) hE,
    classifyingMap_bijective_of_isReduction h hcof⟩

/-- **Universality of a continuous extension is universality at all levels.** Over a compact group
`Γ`, a continuous extension `V ⟶ M` is initial among the continuous extensions of `M` if and only
if, for every `n` and every open normal subgroup `U` which acts trivially on `V ⧸ Iⁿ V`, the
extension `V ⧸ Iⁿ V ⟶ M ⧸ Iⁿ M` is initial among the extensions of `M ⧸ Iⁿ M` over `Γ ⧸ U`. -/
theorem nonempty_isInitial_iff_forall_level {E : ContinuousSectionedExtension I H M} :
    Nonempty (IsInitial E) ↔ ∀ (n : ℕ) (U : OpenNormalSubgroup Γ)
      (hU : ∀ g ∈ U.toSubgroup, ∀ x, E.obj.left.ρ g x - x ∈
        (I ^ n • ⊤ : Submodule R E.obj.left.V)),
      Nonempty (IsInitial (E.obj.level (I ^ n) U.toSubgroup hU)) := by
  let ι := {p : ℕ × OpenNormalSubgroup Γ // ∀ g ∈ p.2.toSubgroup, ∀ x, E.obj.left.ρ g x - x ∈
    (I ^ p.1 • ⊤ : Submodule R E.obj.left.V)}
  refine (nonempty_isInitial_iff_of_isReduction (ι := ι)
    (fun i ↦ E.obj.isReduction_level (I ^ i.val.1) i.val.2.toSubgroup i.property)
    (fun i ↦ ?_) fun U m ↦ ?_).trans ⟨fun h n U hU ↦ h ⟨(n, U), hU⟩, fun h i ↦ h _ _ _⟩
  · rw [QuotientGroup.ker_mk']
    exact i.val.2.isOpen
  · obtain ⟨U', hU'⟩ := (isContinuous_iff.1 E.property).exists_openNormalSubgroup_sub_mem m
    refine ⟨⟨(m, U ⊓ U'), fun g hg ↦ hU' g hg.2⟩, le_rfl, ?_⟩
    rw [QuotientGroup.ker_mk']
    exact fun g hg ↦ hg.1

end Initial

end ContinuousSectionedExtension

end TauCeti
