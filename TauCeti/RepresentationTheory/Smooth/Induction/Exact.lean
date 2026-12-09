/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import TauCeti.RepresentationTheory.Smooth.Exact
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.RepresentationTheory.Coinduced.Invariants
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Basic
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants

/-!
# Exactness of smooth and compact induction

Let `G` be a locally profinite group (a nonarchimedean, weakly locally compact topological group),
`H` a subgroup of `G` and `A` a commutative ring. This file proves that the induction functors on
smooth representations are exact under the standard hypotheses:

* compact induction `c-Ind_H^G` is exact, for every subgroup `H`;
* smooth induction `Ind_H^G` is exact when `G ⧸ H` is compact, since it then agrees with compact
  induction;
* smooth induction `Ind_H^G` is exact when `H` is closed and every compact open subgroup of `H`
  has invertible pro-order in `A` (for instance over a field of characteristic zero).

Smooth induction is moreover always left exact, being right adjoint to restriction.

Each statement comes from a lifting property. Let `φ : σ → τ` be a map of representations of `H`
and `F : G → τ` an induced function whose values lie in the range of `φ`. Choose a compact open
subgroup `K` of `G` fixing `F`, and representatives `c` of the double cosets `H c K`. The value
`F c` is fixed by `H ∩ c K c⁻¹`, and any function `F' : G → σ` invariant under an open subgroup
`K'` is determined by its values at representatives of `H \ G / K'`, which only need to be fixed
by the subgroups `H ∩ c' K' c'⁻¹`.

* Under the pro-order hypothesis, `H ∩ c K c⁻¹` is compact open in `H`: averaging a lift of `F c`
  over it gives a lift fixed by it, since `φ` commutes with the averaging projector
  (`Representation.exists_mem_smoothVectors_coind_forall_apply_eq_of_hasUnitProOrder`).
* For compact induction, only finitely many double cosets meet the support of `F`. A lift `x` of
  `F c` is fixed by `H ∩ c K' c⁻¹` for some open subgroup `K' ≤ K`, which may be chosen normalized
  by `K` and to work for these finitely many `c` at once. Every representative `c'` of
  `H \ G / K'` lies in some `h c K` with `h ∈ H`, and the translate `h • x` is a lift of `F c'`
  fixed by `H ∩ c' K' c'⁻¹`. The support of the resulting function lies in that of `F`, so it is
  compact modulo `H` (`Representation.exists_mem_compactInduction_forall_apply_eq`).

Exactness of a complex of smooth representations is computed on the underlying modules
(`TauCeti.SmoothRep.exact_iff_function_exact`), so these lifting properties give exactness.

## Main results

* `TauCeti.SmoothRep.preservesFiniteLimits_indFunctor`: smooth induction is left exact.
* `TauCeti.SmoothRep.exact_map_cIndFunctor`, `TauCeti.SmoothRep.preservesHomology_cIndFunctor`:
  compact induction is exact.
* `TauCeti.SmoothRep.exact_map_indFunctor_of_compactSpace`,
  `TauCeti.SmoothRep.preservesHomology_indFunctor_of_compactSpace`: smooth induction is exact
  when `G ⧸ H` is compact.
* `TauCeti.SmoothRep.exact_map_indFunctor_of_hasUnitProOrder`,
  `TauCeti.SmoothRep.preservesHomology_indFunctor_of_hasUnitProOrder`: smooth induction from a
  closed subgroup whose compact open subgroups have invertible pro-order is exact.

## References

* J. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups. I*,
  Ann. Sci. ÉNS 10 (1977), §1.9 (a), (e), p. 445.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.4, Proposition,
  pp. 18–19, and §2.5, Exercise 1.
-/

public section

open CategoryTheory Limits Topology

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] (U V : Subgroup G)

/-- For a compact subgroup `U` and a closed subgroup `V` of a topological group, every Mackey
subgroup `V ⊓ sUs⁻¹` is compact. -/
theorem isCompact_mackeySubgroup_subgroupOf [SeparatelyContinuousMul G]
    (hV : IsClosed (V : Set G)) (hU : IsCompact (U : Set G)) (s : G) :
    IsCompact (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  have e : (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      Subtype.val ⁻¹' ((fun k ↦ s * k * s⁻¹) '' (U : Set G)) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff,
      Set.mem_preimage, Set.mem_image]
    refine ⟨fun hx ↦ ⟨_, hx.2, by group⟩, ?_⟩
    rintro ⟨k, hk, e⟩
    refine ⟨x.property, ?_⟩
    rw [← e]
    simpa [mul_assoc] using hk
  rw [e]
  exact hV.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hU.image ((continuous_mul_const _).comp (continuous_const_mul s)))

end Subgroup

namespace Representation

open TauCeti

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {H : Subgroup G}
  {σ : Representation A H V} {τ : Representation A H W}

omit [TopologicalSpace G] in
/-- A `K`-invariant coinduced function takes the value `τ a (F (c q))` at every point of the coset
`a * c q * K`. -/
private theorem val_eq_of_mem_invariants {K : Subgroup G}
    {c : DoubleCoset.Quotient (H : Set G) K → G} (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    {F : τ.coindV H.subtype} (hF : F ∈ invariants ((τ.coind H.subtype).comp K.subtype))
    {g : G} {a : H} {q : DoubleCoset.Quotient (H : Set G) K} (hg : ((a * c q : G) : G ⧸ K) = g) :
    F.val g = τ a (F.val (c q)) := by
  rw [← congrArg (fun f ↦ f.val.val g) ((τ.invariantsCoindEquiv K hc).symm_apply_apply ⟨F, hF⟩),
    τ.invariantsCoindEquiv_symm_apply hc _ hg, coe_invariantsCoindEquiv_apply]

section Induction

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **Lifting through smooth induction.** Let `H` be a closed subgroup of a locally profinite
group `G` whose compact open subgroups have invertible pro-order in `A`, and `φ : σ → τ` a map of
smooth representations of `H`. A smooth coinduced function `F : G → τ` with values in the range
of `φ` is `φ ∘ F'` for a smooth coinduced function `F' : G → σ`. -/
theorem exists_mem_smoothVectors_coind_forall_apply_eq_of_hasUnitProOrder [IsSmooth σ]
    [IsSmooth τ] (hH : IsClosed (H : Set G))
    (hA : ∀ U : OpenSubgroup H, IsCompact (U : Set H) → HasUnitProOrder A U)
    (φ : σ.IntertwiningMap τ) {F : τ.coindV H.subtype}
    (hF : F ∈ (τ.coind H.subtype).smoothVectors)
    (hφF : ∀ g, F.val g ∈ LinearMap.range φ.toLinearMap) :
    ∃ F' ∈ (σ.coind H.subtype).smoothVectors, ∀ g, φ (F'.val g) = F.val g := by
  obtain ⟨K, hKc, hKF⟩ :=
    (τ.coind H.subtype).mem_smoothVectors_iff_exists_isCompact_openSubgroup.1 hF
  let c : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → G := fun q ↦ q.out
  have hc : ∀ q, DoubleCoset.mk H K (c q) = q := DoubleCoset.out_eq'
  have hFK : F ∈ invariants ((τ.coind H.subtype).comp (K : Subgroup G).subtype) :=
    mem_invariants_comp_subtype_iff.2 hKF
  -- The groups `H ∩ c q K (c q)⁻¹` are compact open in `H`, of invertible pro-order.
  let M q := (mackeySubgroup (c q) K H).subgroupOf H
  have hMo q : IsOpen (M q : Set H) := Subgroup.isOpen_mackeySubgroup_subgroupOf K H K.isOpen (c q)
  have hMc q : IsCompact (M q : Set H) :=
    Subgroup.isCompact_mackeySubgroup_subgroupOf K H hH hKc (c q)
  have _ q : CompactSpace (M q) := isCompact_iff_compactSpace.1 (hMc q)
  have hMA q : HasUnitProOrder A (M q) := hA ⟨M q, hMo q⟩ (hMc q)
  -- Average a lift of each value `F (c q)` over `H ∩ c q K (c q)⁻¹`.
  choose x hx using fun q ↦ hφF (c q)
  let v q : invariants (σ.comp (M q).subtype) :=
    ⟨smoothAverage (σ.comp (M q).subtype) (hMA q) (x q),
      smoothAverage_apply_mem_invariants (σ.comp (M q).subtype) (hMA q) (x q)⟩
  have hv q : φ (v q) = F.val (c q) := by
    have h := IntertwiningMap.map_smoothAverage (σ.comp (M q).subtype) (hMA q)
      (φ.res (M q).subtype) (x q)
    rw [IntertwiningMap.coe_res, show φ (x q) = F.val (c q) from hx q] at h
    rw [← smoothAverage_apply_of_mem_invariants (τ.comp (M q).subtype) (hMA q)
      (τ.coindV_val_mem_invariants_mackeySubgroup hFK (c q)), ← h]
  let F' := (σ.invariantsCoindEquiv K hc).symm v
  refine ⟨F'.val, invariants_le_toSubmodule_smoothVectors K.isOpen F'.property, fun g ↦ ?_⟩
  obtain ⟨h, hg⟩ := exists_mk_mul_eq_of_doubleCosetMk_eq (hc (DoubleCoset.mk H K g))
  rw [σ.invariantsCoindEquiv_symm_apply hc v hg, φ.isIntertwining, hv,
    val_eq_of_mem_invariants hc hFK hg]

end Induction

section CompactInduction

/-- The stabilizer of a smooth vector: for `c ∈ G`, there is an identity neighbourhood `W` of `G`
such that every `h ∈ H` with `c⁻¹ h c ∈ W` fixes `v`. -/
private theorem exists_mem_nhds_one_forall_apply_eq [SeparatelyContinuousMul G] [IsSmooth σ]
    (v : V) (c : G) : ∃ W ∈ 𝓝 (1 : G), ∀ h : H, c⁻¹ * h * c ∈ W → σ h v = v := by
  obtain ⟨U, hU, hUv⟩ := isOpen_induced_iff.1 (IsSmooth.isOpen_stabilizer (ρ := σ) v)
  have hU1 : (1 : H) ∈ (Subtype.val ⁻¹' U : Set H) := by
    rw [hUv]
    exact (σ.stabilizer v).one_mem
  refine ⟨(fun y ↦ c * y * c⁻¹) ⁻¹' U, (hU.preimage ((continuous_mul_const _).comp
    (continuous_const_mul _))).mem_nhds (by simpa using hU1), fun h hh ↦ ?_⟩
  have : h ∈ (Subtype.val ⁻¹' U : Set H) := by
    simpa [mul_assoc] using hh
  rw [hUv] at this
  exact this

omit [TopologicalSpace G] in
/-- **Extension of values along a normal refinement.** Let `K' ≤ K` be subgroups of `G` with `K'`
normal in `K`, and `c q` representatives of the double cosets `q ∈ H \ G / K`. A family of
vectors `x q` fixed by the groups `H ∩ c q K' (c q)⁻¹` extends to a `K'`-invariant coinduced
function whose value at each `g ∈ G` is a translate `σ a (x q)`, where `q` is the double coset of
`g` and `g ∈ a * c q * K`. -/
private theorem exists_mem_invariants_coind_forall_apply_eq {K K' : Subgroup G} (hK' : K' ≤ K)
    (hK'n : (K'.subgroupOf K).Normal)
    {c : DoubleCoset.Quotient (H : Set G) K → G} (hc : ∀ q, DoubleCoset.mk H K (c q) = q)
    (x : DoubleCoset.Quotient (H : Set G) K → V)
    (hx : ∀ q, ∀ h : H, (c q)⁻¹ * h * c q ∈ K' → σ h (x q) = x q) :
    ∃ F' ∈ invariants ((σ.coind H.subtype).comp K'.subtype), ∀ g, ∃ a : H,
      ((a * c (DoubleCoset.mk H K g) : G) : G ⧸ K) = g ∧
        F'.val g = σ a (x (DoubleCoset.mk H K g)) := by
  have hconj : ∀ k ∈ K, ∀ y ∈ K', k * y * k⁻¹ ∈ K' := fun k hk y hy ↦ by
    simpa [Subgroup.mem_subgroupOf] using
      hK'n.conj_mem ⟨y, hK' hy⟩ (Subgroup.mem_subgroupOf.2 hy) ⟨k, hk⟩
  let c' : DoubleCoset.Quotient (H : Set G) K' → G := fun q ↦ q.out
  have hc' : ∀ q, DoubleCoset.mk H K' (c' q) = q := DoubleCoset.out_eq'
  -- Each representative `c' q'` lies in `h q' * c (π q') * K`.
  let π q' := DoubleCoset.mk H K (c' q')
  choose h hh using fun q' ↦ exists_mk_mul_eq_of_doubleCosetMk_eq (hc (π q'))
  have hk q' : ((h q' : G) * c (π q'))⁻¹ * c' q' ∈ K := QuotientGroup.eq.1 (hh q')
  -- The value at `c' q'` is the translate `σ (h q') (x (π q'))`.
  let v q' : invariants (σ.comp ((mackeySubgroup (c' q') K' H).subgroupOf H).subtype) :=
    ⟨σ (h q') (x (π q')), by
      rw [mem_invariants]
      rintro ⟨m, hm⟩
      rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff] at hm
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      let n : H := (h q')⁻¹ * m * h q'
      have hn : (c (π q'))⁻¹ * n * c (π q') =
          (((h q' : G) * c (π q'))⁻¹ * c' q') * ((c' q')⁻¹ * m * c' q') *
            (((h q' : G) * c (π q'))⁻¹ * c' q')⁻¹ := by
        simp only [n, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      have e : m * h q' = h q' * n := by simp [n, mul_assoc]
      rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp,
        hx _ n (hn ▸ hconj _ (hk q') _ hm.2)]⟩
  refine ⟨_, ((σ.invariantsCoindEquiv K' hc').symm v).property, fun g ↦ ?_⟩
  obtain ⟨h', hg⟩ := exists_mk_mul_eq_of_doubleCosetMk_eq (hc' (DoubleCoset.mk H K' g))
  set q' := DoubleCoset.mk H K' g
  -- `g` lies in `h' * c' q' * K'`, hence in `h' * h q' * c (π q') * K`.
  have hgK : ((((h' * h q' : H) : G) * c (π q') : G) : G ⧸ K) = g := by
    refine QuotientGroup.eq.2 ?_
    have e : (((h' * h q' : H) : G) * c (π q'))⁻¹ * g =
        (((h q' : G) * c (π q'))⁻¹ * c' q') * (((h' : G) * c' q')⁻¹ * g) := by
      simp only [Subgroup.coe_mul]
      group
    rw [e]
    exact K.mul_mem (hk q') (hK' (QuotientGroup.eq.1 hg))
  have hπ : π q' = DoubleCoset.mk H K g :=
    DoubleCoset.eq.2 ⟨h', h'.property, (h' * c' q')⁻¹ * g, hK' (QuotientGroup.eq.1 hg), by group⟩
  refine ⟨h' * h q', hπ ▸ hgK, ?_⟩
  rw [← hπ, σ.invariantsCoindEquiv_symm_apply hc' v hg, map_mul, mul_apply_eq_comp]

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **Lifting through compact induction.** Let `G` be a locally profinite group, `H` a subgroup
and `φ : σ → τ` a map of representations of `H` with `σ` smooth. A compactly supported smooth
coinduced function `F : G → τ` with values in the range of `φ` is `φ ∘ F'` for a compactly
supported smooth coinduced function `F' : G → σ`. -/
theorem exists_mem_compactInduction_forall_apply_eq [IsSmooth σ] (φ : σ.IntertwiningMap τ)
    {F : τ.coindV H.subtype} (hF : F ∈ τ.compactInduction)
    (hφF : ∀ g, F.val g ∈ LinearMap.range φ.toLinearMap) :
    ∃ F' ∈ σ.compactInduction, ∀ g, φ (F'.val g) = F.val g := by
  classical
  obtain ⟨hFs, hFc⟩ := mem_compactInduction_iff.1 hF
  obtain ⟨K, hKc, hKF⟩ :=
    (τ.coind H.subtype).mem_smoothVectors_iff_exists_isCompact_openSubgroup.1 hFs
  have hFK : F ∈ invariants ((τ.coind H.subtype).comp (K : Subgroup G).subtype) :=
    mem_invariants_comp_subtype_iff.2 hKF
  let c : DoubleCoset.Quotient (H : Set G) (K : Subgroup G) → G := fun q ↦ q.out
  have hc : ∀ q, DoubleCoset.mk H K (c q) = q := DoubleCoset.out_eq'
  -- Lift the values `F (c q)` through `φ`, by `0` where they vanish; only finitely many of them
  -- are nonzero.
  choose y hy using fun q ↦ hφF (c q)
  let x q := if F.val (c q) = 0 then 0 else y q
  have hx q : φ (x q) = F.val (c q) := by
    by_cases h : F.val (c q) = 0
    · simp [x, h]
    · simpa [x, h] using hy q
  have hx0 q (h : x q ≠ 0) : F.val (c q) ≠ 0 := fun h0 ↦ h (by simp [x, h0])
  have hS := τ.finite_of_isCompact_coindSupport K.isOpen hc hFK hFc
  -- An open subgroup `K' ≤ K`, normal in `K`, whose conjugates `c q K' (c q)⁻¹` meet
  -- `H` in the stabilizers of the lifts `x q`.
  choose W hW1 hWx using fun q ↦ exists_mem_nhds_one_forall_apply_eq (σ := σ) (x q) (c q)
  obtain ⟨K', -, hK'K, hK'n, hK'W⟩ :=
    OpenSubgroup.exists_isCompact_le_normal_of_mem_nhds_one_of_nonarchimedeanGroup hKc
      ((Filter.biInter_mem hS).2 fun q _ ↦ hW1 q)
  obtain ⟨F', hF'K', hF'⟩ := exists_mem_invariants_coind_forall_apply_eq (σ := σ) hK'K hK'n hc x
    fun q h hh ↦ by
      by_cases hq : x q = 0
      · simp [hq]
      exact hWx q h (Set.mem_iInter₂.1 (hK'W hh) q (hx0 q hq))
  have hF's : F' ∈ (σ.coind H.subtype).smoothVectors :=
    invariants_le_toSubmodule_smoothVectors K'.isOpen hF'K'
  refine ⟨F', mem_compactInduction_iff.2 ⟨hF's, ?_⟩, fun g ↦ ?_⟩
  · -- The support of `F'` lies in the support of `F`, which is compact modulo `H`.
    refine hFc.of_isClosed_subset (isClosed_coindSupport_of_mem_smoothVectors hF's) ?_
    rw [coindSupport_def, coindSupport_def]
    refine Set.image_mono fun g hg ↦ ?_
    obtain ⟨a, hg', e⟩ := hF' g
    rw [Function.mem_support, e] at hg
    rw [Function.mem_support, val_eq_of_mem_invariants hc hFK hg']
    exact fun h0 ↦ hx0 _ (fun h ↦ hg (by rw [h, map_zero])) (by simpa using congrArg (τ a⁻¹) h0)
  · obtain ⟨a, hg', e⟩ := hF' g
    rw [e, φ.isIntertwining, hx, val_eq_of_mem_invariants hc hFK hg']

/-- **Lifting through smooth induction from a cocompact subgroup.** Let `H` be a subgroup of a
locally profinite group `G` with `G ⧸ H` compact, and `φ : σ → τ` a map of representations of `H`
with `σ` smooth. A smooth coinduced function `F : G → τ` with values in the range of `φ` is
`φ ∘ F'` for a smooth coinduced function `F' : G → σ`. -/
theorem exists_mem_smoothVectors_coind_forall_apply_eq_of_compactSpace [IsSmooth σ]
    [CompactSpace (G ⧸ H)] (φ : σ.IntertwiningMap τ) {F : τ.coindV H.subtype}
    (hF : F ∈ (τ.coind H.subtype).smoothVectors)
    (hφF : ∀ g, F.val g ∈ LinearMap.range φ.toLinearMap) :
    ∃ F' ∈ (σ.coind H.subtype).smoothVectors, ∀ g, φ (F'.val g) = F.val g := by
  rw [← τ.compactInduction_eq_smoothVectors] at hF
  rw [← σ.compactInduction_eq_smoothVectors]
  exact exists_mem_compactInduction_forall_apply_eq φ hF hφF

end CompactInduction

end Representation

namespace TauCeti.SmoothRep

universe u v w

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

section Induction

variable [SeparatelyContinuousMul G] (A) (H : Subgroup G)

/-- **Smooth induction is left exact**, being right adjoint to restriction. -/
instance preservesFiniteLimits_indFunctor : PreservesFiniteLimits (indFunctor.{u, v, w} A H) :=
  have := (resIndAdjunction A H).rightAdjoint_preservesLimits.{0, 0}
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

variable {A H}

/-- Smooth induction sends an exact sequence `X₁ → X₂ → X₃` to an exact sequence as soon as every
smooth coinduced function with values in the image of `X₁ → X₂` lifts to `X₁`. -/
private theorem exact_map_indFunctor_of_lift {S : ShortComplex (SmoothRep.{max v w} A H)}
    (hS : S.Exact)
    (hlift : ∀ F ∈ (S.X₂.obj.ρ.coind H.subtype).smoothVectors,
      (∀ g, F.val g ∈ LinearMap.range S.f.hom.hom.toLinearMap) →
        ∃ F' ∈ (S.X₁.obj.ρ.coind H.subtype).smoothVectors,
          ∀ g, S.f.hom.hom (F'.val g) = F.val g) :
    (S.map (indFunctor A H)).Exact := by
  rw [exact_iff_function_exact] at hS ⊢
  intro F
  constructor
  · intro hF
    obtain ⟨F', hF', e⟩ := hlift F.val F.property fun g ↦ by
      refine (hS (F.val.val g)).1 ?_
      have := congrArg (fun f : ((indFunctor A H).obj S.X₃).obj ↦ f.val.val g) hF
      simpa [indFunctor_map_hom_hom_apply_val_val] using this
    exact ⟨⟨F', hF'⟩, indFunctor_obj_ext fun g ↦ by
      simpa [indFunctor_map_hom_hom_apply_val_val] using e g⟩
  · rintro ⟨F', rfl⟩
    refine indFunctor_obj_ext fun g ↦ ?_
    simp only [ShortComplex.map_f, ShortComplex.map_g]
    rw [indFunctor_map_hom_hom_apply_val_val, indFunctor_map_hom_hom_apply_val_val]
    exact (hS _).2 ⟨_, rfl⟩

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **Smooth induction is exact** from a closed subgroup `H` of a locally profinite group whose
compact open subgroups have invertible pro-order in `A`: it sends exact sequences of smooth
representations of `H` to exact sequences. -/
theorem exact_map_indFunctor_of_hasUnitProOrder (hH : IsClosed (H : Set G))
    (hA : ∀ U : OpenSubgroup H, IsCompact (U : Set H) → HasUnitProOrder A U)
    {S : ShortComplex (SmoothRep.{max v w} A H)} (hS : S.Exact) :
    (S.map (indFunctor A H)).Exact :=
  exact_map_indFunctor_of_lift hS fun _ hF hφF ↦
    Representation.exists_mem_smoothVectors_coind_forall_apply_eq_of_hasUnitProOrder hH hA _ hF
      hφF

/-- **Smooth induction preserves homology** from a closed subgroup `H` of a locally profinite group
whose compact open subgroups have invertible pro-order in `A`. -/
theorem preservesHomology_indFunctor_of_hasUnitProOrder (hH : IsClosed (H : Set G))
    (hA : ∀ U : OpenSubgroup H, IsCompact (U : Set H) → HasUnitProOrder A U) :
    (indFunctor.{u, v, w} A H).PreservesHomology := by
  refine ((Functor.exact_tfae (indFunctor.{u, v, w} A H)).out 2 3).1 ?_
  exact fun _ hS ↦ exact_map_indFunctor_of_hasUnitProOrder hH hA hS

/-- **Smooth induction from a cocompact subgroup is exact**: if `G ⧸ H` is compact, smooth
induction sends exact sequences of smooth representations of `H` to exact sequences. -/
theorem exact_map_indFunctor_of_compactSpace [CompactSpace (G ⧸ H)]
    {S : ShortComplex (SmoothRep.{max v w} A H)} (hS : S.Exact) :
    (S.map (indFunctor A H)).Exact :=
  exact_map_indFunctor_of_lift hS fun _ hF hφF ↦
    Representation.exists_mem_smoothVectors_coind_forall_apply_eq_of_compactSpace _ hF hφF

/-- **Smooth induction from a cocompact subgroup preserves homology.** -/
instance preservesHomology_indFunctor_of_compactSpace [CompactSpace (G ⧸ H)] :
    (indFunctor.{u, v, w} A H).PreservesHomology := by
  refine ((Functor.exact_tfae (indFunctor.{u, v, w} A H)).out 2 3).1 ?_
  exact fun _ hS ↦ exact_map_indFunctor_of_compactSpace hS

end Induction

section CompactInduction

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {H : Subgroup G}

/-- **Compact induction is exact**: for any subgroup `H` of a locally profinite group, compact
induction sends exact sequences of smooth representations of `H` to exact sequences. -/
theorem exact_map_cIndFunctor {S : ShortComplex (SmoothRep.{max v w} A H)} (hS : S.Exact) :
    (S.map (cIndFunctor A H)).Exact := by
  rw [exact_iff_function_exact] at hS ⊢
  intro F
  simp only [ShortComplex.map_f, ShortComplex.map_g]
  constructor
  · intro hF
    obtain ⟨F', hF', e⟩ := Representation.exists_mem_compactInduction_forall_apply_eq
      S.f.hom.hom F.property fun g ↦
        (hS _).1 (by simpa using congrArg (fun f ↦ f.val.val g) hF)
    exact ⟨⟨F', hF'⟩, Subtype.ext (Subtype.ext (funext fun g ↦ by simpa using e g))⟩
  · rintro ⟨F', rfl⟩
    exact Subtype.ext (Subtype.ext (funext fun g ↦ by simpa using (hS _).2 ⟨_, rfl⟩))

/-- **Compact induction preserves homology** from any subgroup of a locally profinite group. -/
instance preservesHomology_cIndFunctor : (cIndFunctor.{u, v, w} A H).PreservesHomology := by
  refine ((Functor.exact_tfae (cIndFunctor.{u, v, w} A H)).out 2 3).1 ?_
  exact fun _ hS ↦ exact_map_cIndFunctor hS

end CompactInduction

end TauCeti.SmoothRep
