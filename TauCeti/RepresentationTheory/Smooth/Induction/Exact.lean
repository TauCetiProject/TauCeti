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
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.RepresentationTheory.Coinduced.Invariants
import TauCeti.RepresentationTheory.Induction.Mackey.Topology
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Comparison
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup

/-!
# Exactness of smooth and compact induction

Let `G` be a locally profinite group (a nonarchimedean, weakly locally compact topological group),
`H` a subgroup of `G` and `A` a commutative ring. This file proves that the induction functors on
smooth representations are exact under the standard hypotheses. The statements for an open subgroup
and for the trivial subgroup hold over every ring `A`:

* compact induction `c-Ind_H^G` is exact, for every subgroup `H`; if `H` is open, it is exact for
  every topological group `G` with separately continuous multiplication, since it is then left
  adjoint to restriction, hence right exact, and it always preserves monomorphisms;
* smooth induction `Ind_H^G` is exact when `G ⧸ H` is compact, since it then agrees with compact
  induction; if `H` is moreover open, this holds for every topological group `G` with separately
  continuous multiplication;
* smooth induction from the trivial subgroup is exact for every topological group `G` with
  separately continuous multiplication, since a function on `G` lifts value by value;
* smooth induction `Ind_H^G` is exact when `H` is closed and every compact open subgroup of `H`
  has invertible pro-order in `A` (for instance over a field of characteristic zero).

Smooth induction is moreover always left exact, being right adjoint to restriction.

Apart from the case of an open subgroup, each statement comes from a lifting property. Let
`φ : σ → τ` be a map of representations of `H` and `F : G → τ` an induced function whose values lie
in the range of `φ`. Choose a compact open subgroup `K` of `G` fixing `F`, and representatives `c`
of the double cosets `H c K`. The value `F c` is fixed by `H ∩ c K c⁻¹`, and any function
`F' : G → σ` invariant under an open subgroup `K'` is determined by its values at representatives
of `H \ G / K'`, which only need to be fixed by the subgroups `H ∩ c' K' c'⁻¹`.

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
* `TauCeti.SmoothRep.mono_resIndAdjunction_unit_app`: a smooth representation `V` of `G` embeds into
  `Ind_H^G V`.
* `TauCeti.SmoothRep.preservesFiniteColimits_indFunctor_of_isOpen`: smooth induction from an open
  cocompact subgroup is right exact, without a hypothesis of local profiniteness.
* `TauCeti.SmoothRep.exact_map_cIndFunctor`, `TauCeti.SmoothRep.preservesHomology_cIndFunctor`:
  compact induction is exact.
* `TauCeti.SmoothRep.preservesHomology_cIndFunctor_of_isOpen`: compact induction from an open
  subgroup is exact, without a hypothesis of local profiniteness.
* `OpenSubgroup.preservesFiniteLimits_cIndFunctor_openSubgroup`,
  `OpenSubgroup.preservesFiniteColimits_cIndFunctor_openSubgroup`: the same exactness, as
  preservation of finite limits and of finite colimits.
* `TauCeti.SmoothRep.exact_map_indFunctor_of_compactSpace`,
  `TauCeti.SmoothRep.preservesHomology_indFunctor_of_compactSpace`: smooth induction is exact
  when `G ⧸ H` is compact.
* `CategoryTheory.ShortComplex.Exact.map_indFunctor_bot`,
  `TauCeti.SmoothRep.preservesHomology_indFunctor_bot`: smooth induction from the trivial subgroup
  is exact, without a hypothesis of local profiniteness.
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

namespace Representation

open TauCeti

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {H : Subgroup G}
  {σ : Representation A H V} {τ : Representation A H W}

section Induction

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **Lifting through smooth induction.** Let `H` be a closed subgroup of a locally profinite
group `G` whose compact open subgroups have invertible pro-order in `A`, and `φ : σ → τ` a map of
representations of `H` with `σ` smooth. A smooth coinduced function `F : G → τ` with values in the
range of `φ` is `φ ∘ F'` for a smooth coinduced function `F' : G → σ`. -/
theorem exists_mem_smoothVectors_coind_forall_apply_eq_of_hasUnitProOrder [IsSmooth σ]
    (hH : IsClosed (H : Set G))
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
  have hx' q : φ (x q) = F.val (c q) := by simpa using hx q
  -- `φ` is constant on the orbit of `x q`, since `F (c q)` is fixed by `H ∩ c q K (c q)⁻¹`.
  have hv q : φ (v q) = F.val (c q) := by
    refine (map_smoothAverage_of_forall_apply_eq (σ.comp (M q).subtype) (hMA q) φ.toLinearMap
      fun m ↦ ?_).trans (by simpa using hx' q)
    simp only [IntertwiningMap.toLinearMap_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      φ.isIntertwining, hx']
    exact τ.coindV_val_mem_invariants_mackeySubgroup hFK (c q) m
  let F' := (σ.invariantsCoindEquiv K hc).symm v
  refine ⟨F'.val, invariants_le_toSubmodule_smoothVectors K.isOpen F'.property, fun g ↦ ?_⟩
  obtain ⟨h, hg⟩ := exists_mk_mul_eq_of_doubleCosetMk_eq (hc (DoubleCoset.mk H K g))
  rw [σ.invariantsCoindEquiv_symm_apply hc v hg, φ.isIntertwining, hv,
    τ.coindV_val_eq_of_mem_invariants hFK _ _ hg]

end Induction

section CompactInduction

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- **Lifting through compact induction.** Let `G` be a locally profinite group, `H` a subgroup
and `φ : σ → τ` a map of representations of `H` with `σ` smooth. A smooth coinduced function
`F : G → τ` whose support is compact modulo `H` and whose values lie in the range of `φ` is
`φ ∘ F'` for a smooth coinduced function `F' : G → σ` whose support is compact modulo `H`. -/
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
  -- A compact open subgroup `K' ≤ K`, normalized by `K`, whose conjugates `c q K' (c q)⁻¹` meet
  -- `H` in the stabilizers of the lifts `x q`.
  choose W hW1 hWx using fun q ↦
    exists_mem_nhds_one_forall_apply_eq (IsSmooth.isOpen_stabilizer (ρ := σ) (x q)) (c q)
  obtain ⟨L, hLW⟩ := NonarchimedeanGroup.is_nonarchimedean _
    ((Filter.biInter_mem hS).2 fun q _ ↦ hW1 q)
  obtain ⟨K', hK'L, hK'K, hK'c⟩ := (⟨K, hKc⟩ : CompactOpenSubgroup G).exists_le_conj_smul_eq L
  have hK'K' : K'.toSubgroup ≤ K := (CompactOpenSubgroup.toSubgroup_le _ _).2 hK'K
  have hK'n : (K'.toSubgroup.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hK'K').2 fun k hk ↦
      ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_iff_mem_normalizer.1 (hK'c k hk)
  obtain ⟨F', hF'K', hF'⟩ := σ.exists_mem_invariants_coind_forall_apply_eq hK'K' hK'n hc x
    fun q h hh ↦ by
      by_cases hq : x q = 0
      · simp [hq]
      exact hWx q h (Set.mem_iInter₂.1 (hLW (hK'L hh)) q (hx0 q hq))
  have hF's : F' ∈ (σ.coind H.subtype).smoothVectors :=
    invariants_le_toSubmodule_smoothVectors K'.toOpenSubgroup.isOpen hF'K'
  refine ⟨F', mem_compactInduction_iff.2 ⟨hF's, ?_⟩, fun g ↦ ?_⟩
  · -- The support of `F'` lies in the support of `F`, which is compact modulo `H`.
    refine hFc.of_isClosed_subset (isClosed_coindSupport_of_mem_smoothVectors hF's) ?_
    rw [coindSupport_def, coindSupport_def]
    refine Set.image_mono fun g hg ↦ ?_
    obtain ⟨a, hg', e⟩ := hF' g
    rw [Function.mem_support, e] at hg
    rw [Function.mem_support, τ.coindV_val_eq_of_mem_invariants hFK _ _ hg']
    exact fun h0 ↦ hx0 _ (fun h ↦ hg (by rw [h, map_zero])) (by simpa using congrArg (τ a⁻¹) h0)
  · obtain ⟨a, hg', e⟩ := hF' g
    rw [e, φ.isIntertwining, hx, τ.coindV_val_eq_of_mem_invariants hFK _ _ hg']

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

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]

/-- Let `Φ` be a functor on smooth representations of a subgroup `H` whose values are spaces of
coinduced functions on `G`, embedded by `ι` and acted on by postcomposition. Then `Φ` sends an
exact sequence `X₁ → X₂ → X₃` to an exact sequence as soon as every function in `Φ X₂` with values
in the image of `X₁ → X₂` is the postcomposition of a function in `Φ X₁`. -/
private theorem exact_map_of_lift [SeparatelyContinuousMul G] {H : Subgroup G}
    {Φ : SmoothRep.{max v w} A H ⥤ SmoothRep.{max v w} A G} [Φ.PreservesZeroMorphisms]
    (ι : ∀ X, (Φ.obj X).obj →ₗ[A] X.obj.ρ.coindV H.subtype) (hι : ∀ X, Function.Injective (ι X))
    (hΦ : ∀ {X Y} (f : X ⟶ Y) F g, (ι Y ((Φ.map f).hom.hom F)).val g = f.hom.hom ((ι X F).val g))
    {S : ShortComplex (SmoothRep.{max v w} A H)} (hS : S.Exact)
    (hlift : ∀ F, (∀ g, (ι S.X₂ F).val g ∈ LinearMap.range S.f.hom.hom.toLinearMap) →
      ∃ F', ∀ g, S.f.hom.hom ((ι S.X₁ F').val g) = (ι S.X₂ F).val g) :
    (S.map Φ).Exact := by
  rw [exact_iff_function_exact] at hS ⊢
  intro F
  constructor
  · intro hF
    obtain ⟨F', e⟩ := hlift F fun g ↦ by
      refine (hS _).1 ?_
      have := congrArg (fun f ↦ (ι S.X₃ f).val g) hF
      simpa [hΦ] using this
    exact ⟨F', hι _ <| Subtype.ext <| funext fun g ↦ by simpa [hΦ] using e g⟩
  · rintro ⟨F', rfl⟩
    refine hι _ <| Subtype.ext <| funext fun g ↦ ?_
    simp only [ShortComplex.map_f, ShortComplex.map_g, map_zero]
    rw [hΦ, hΦ]
    exact (hS _).2 ⟨_, rfl⟩

section Induction

variable [SeparatelyContinuousMul G] {H : Subgroup G}

/-- Smooth induction sends an exact sequence `X₁ → X₂ → X₃` to an exact sequence as soon as every
smooth coinduced function with values in the image of `X₁ → X₂` lifts to `X₁`. -/
private theorem exact_map_indFunctor_of_lift {S : ShortComplex (SmoothRep.{max v w} A H)}
    (hS : S.Exact)
    (hlift : ∀ F ∈ (S.X₂.obj.ρ.coind H.subtype).smoothVectors,
      (∀ g, F.val g ∈ LinearMap.range S.f.hom.hom.toLinearMap) →
        ∃ F' ∈ (S.X₁.obj.ρ.coind H.subtype).smoothVectors,
          ∀ g, S.f.hom.hom (F'.val g) = F.val g) :
    (S.map (indFunctor A H)).Exact :=
  exact_map_of_lift (Φ := indFunctor A H) (fun _ ↦ Submodule.subtype _)
    (fun _ ↦ Subtype.val_injective) indFunctor_map_hom_hom_apply_val_val hS fun F hF ↦
      let ⟨F', hF', e⟩ := hlift F.val F.property hF
      ⟨⟨F', hF'⟩, e⟩

/-- **Smooth induction from the trivial subgroup is exact**: it sends exact sequences of smooth
representations of the trivial subgroup to exact sequences. The group `G` need not be locally
profinite, and no compactness is assumed. -/
theorem _root_.CategoryTheory.ShortComplex.Exact.map_indFunctor_bot
    {S : ShortComplex (SmoothRep.{max v w} A (⊥ : Subgroup G))}
    (hS : S.Exact) : (S.map (indFunctor A (⊥ : Subgroup G))).Exact :=
  exact_map_indFunctor_of_lift hS fun F hF hφF ↦ by
    -- a preimage that depends only on the value, so that `s ∘ F` has the stabilizer of `F`
    let s : S.X₂.obj → S.X₁.obj := Function.invFun S.f.hom.hom
    obtain ⟨K, hK⟩ := Representation.mem_smoothVectors_iff_exists_openSubgroup.1 hF
    refine ⟨⟨fun g ↦ s (F.val g), fun h g ↦ ?_⟩,
      Representation.mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, fun k hk ↦ ?_⟩,
      fun g ↦ Function.invFun_eq (hφF g)⟩
    · rw [Subsingleton.elim h 1, map_one, map_one, one_mul, one_apply_eq_self]
    · have e : S.X₂.obj.ρ.coind (⊥ : Subgroup G).subtype k F = F := hK hk
      exact Subtype.ext (funext fun g ↦ congrArg s (congrFun (congrArg Subtype.val e) g))

/-- **Smooth induction from the trivial subgroup preserves homology.** Unlike in
`preservesHomology_indFunctor_of_compactSpace`, the topological group `G` need not be locally
profinite. -/
instance preservesHomology_indFunctor_bot :
    (indFunctor.{u, v, w} A (⊥ : Subgroup G)).PreservesHomology := by
  refine ((Functor.exact_tfae (indFunctor.{u, v, w} A (⊥ : Subgroup G))).out 2 3).1 ?_
  exact fun _ hS ↦ hS.map_indFunctor_bot

end Induction

section Induction

variable {A : Type u} [CommRing A] [SeparatelyContinuousMul G]

variable (A) (H : Subgroup G) in
/-- **Smooth induction is left exact**, being right adjoint to restriction. -/
instance preservesFiniteLimits_indFunctor : PreservesFiniteLimits (indFunctor.{u, v, w} A H) :=
  have := (resIndAdjunction A H).rightAdjoint_preservesLimits.{0, 0}
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _

/-- The unit `V → Ind_H^G V` of Frobenius reciprocity is a monomorphism, since the function
attached to a vector `v` has the value `v` at `1`. -/
instance mono_resIndAdjunction_unit_app {H : Subgroup G} (V : SmoothRep.{max v w} A G) :
    Mono ((resIndAdjunction A H).unit.app V) := by
  refine (mono_iff_injective _).2 fun x y hxy ↦ ?_
  have h (z : V.obj) : (((resIndAdjunction A H).unit.app V).hom.hom z).val.val 1 = z :=
    (resIndAdjunction_unit_app_hom_hom_apply_val_val V z 1).trans congr($(map_one V.obj.ρ) z)
  rw [← h x, ← h y, hxy]

variable {H : Subgroup G} [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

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

variable {A : Type u} [CommRing A] [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
  {H : Subgroup G}

/-- **Compact induction is exact**: for any subgroup `H` of a locally profinite group, compact
induction sends exact sequences of smooth representations of `H` to exact sequences. -/
theorem exact_map_cIndFunctor {S : ShortComplex (SmoothRep.{max v w} A H)} (hS : S.Exact) :
    (S.map (cIndFunctor A H)).Exact :=
  exact_map_of_lift (Φ := cIndFunctor A H) (fun _ ↦ Submodule.subtype _)
    (fun _ ↦ Subtype.val_injective) cIndFunctor_map_hom_hom_apply_val_val hS fun F hF ↦
      let ⟨F', hF', e⟩ := Representation.exists_mem_compactInduction_forall_apply_eq
        S.f.hom.hom F.property hF
      ⟨⟨F', hF'⟩, e⟩

/-- **Compact induction preserves homology** from any subgroup of a locally profinite group. -/
instance preservesHomology_cIndFunctor : (cIndFunctor.{u, v, w} A H).PreservesHomology := by
  refine ((Functor.exact_tfae (cIndFunctor.{u, v, w} A H)).out 2 3).1 ?_
  exact fun _ hS ↦ exact_map_cIndFunctor hS

end CompactInduction

/-- **Compact induction from an open subgroup preserves homology.** Unlike in
`preservesHomology_cIndFunctor`, the topological group `G` need not be locally profinite. -/
theorem preservesHomology_cIndFunctor_of_isOpen [SeparatelyContinuousMul G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) : (cIndFunctor.{u, v, w} A H).PreservesHomology :=
  have := (cIndResAdjunction.{u, v, w} (A := A) hH).leftAdjoint_preservesColimits
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- **Smooth induction from an open cocompact subgroup is right exact.** Unlike in
`preservesHomology_indFunctor_of_compactSpace`, the topological group `G` need not be locally
profinite. -/
theorem preservesFiniteColimits_indFunctor_of_isOpen [SeparatelyContinuousMul G] {H : Subgroup G}
    [CompactSpace (G ⧸ H)] (hH : IsOpen (H : Set G)) :
    PreservesFiniteColimits (indFunctor.{u, v, w} A H) :=
  have := preservesHomology_cIndFunctor_of_isOpen.{u, v, w} (A := A) hH
  have := (cIndFunctor.{u, v, w} A H).preservesFiniteColimits_of_preservesHomology
  preservesFiniteColimits_of_natIso cIndFunctorIsoIndFunctor

section OpenSubgroup

variable [SeparatelyContinuousMul G] (U : OpenSubgroup G)

/-- Compact induction from an open subgroup preserves finite limits. -/
theorem _root_.OpenSubgroup.preservesFiniteLimits_cIndFunctor_openSubgroup :
    PreservesFiniteLimits (cIndFunctor.{u, v, w} A (U : Subgroup G)) :=
  have := preservesHomology_cIndFunctor_of_isOpen.{u, v, w} (A := A) U.isOpen
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- Compact induction from an open subgroup preserves finite colimits. -/
theorem _root_.OpenSubgroup.preservesFiniteColimits_cIndFunctor_openSubgroup :
    PreservesFiniteColimits (cIndFunctor.{u, v, w} A (U : Subgroup G)) :=
  have := preservesHomology_cIndFunctor_of_isOpen.{u, v, w} (A := A) U.isOpen
  Functor.preservesFiniteColimits_of_preservesHomology _

end OpenSubgroup

end TauCeti.SmoothRep
