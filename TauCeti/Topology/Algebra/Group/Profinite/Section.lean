/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Section

import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Connected
import TauCeti.GroupTheory.GroupAction.Quotient.Hom
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.GroupAction.Orbit.ProfiniteSection
import TauCeti.Topology.Algebra.GroupAction.Transitive
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Continuous sections of profinite quotients

Let `G` be a profinite group — compact, totally disconnected, and topological, in the unbundled
classes — and let `H` be a *closed* subgroup. This module proves that the quotient map
`G → G ⧸ H` admits a continuous section normalized at the identity coset, and deduces the same
for the projection `G ⧸ K → G ⧸ H` attached to a pair of subgroups `K ≤ H`. It also extends the
first statement to closed subgroups of locally profinite groups.

The section comes from a closed left transversal: a closed set meeting every left coset of `H`
exactly once. The left cosets of `H` are the orbits of the free action of `H` on `G` by right
translation, so the transversal is a closed fundamental domain of a free profinite action
(`TauCeti.MulAction.exists_isClosed_forall_existsUnique_smul_mem`). For a locally profinite group
`G`, the orbits in `G ⧸ H` of a compact open subgroup `K` are open and disjoint, and the profinite
case for `K` gives a section over each of them.

## Main results

* `Subgroup.exists_isClosed_isComplement_left`: a closed subgroup of a profinite group has
  a closed left transversal, in Mathlib's sense `Subgroup.IsComplement`.
* `TauCeti.exists_continuous_section`: the normalized continuous section `G ⧸ H → G`.
* `Subgroup.exists_continuous_section_of_weaklyLocallyCompactSpace`: the normalized continuous
  section `G ⧸ H → G` for a closed subgroup of a locally profinite group.
* `TauCeti.exists_continuous_section_of_le`: the continuous section of `G ⧸ K → G ⧸ H` for `K ≤ H`.
* `MonoidHom.exists_continuous_section_of_surjective` and its additive form
  `AddMonoidHom.exists_continuous_section_of_surjective`: a continuous surjective homomorphism
  from a profinite group onto a Hausdorff group has a normalized continuous section.
* `TauCeti.exists_continuous_leftCosetFactorization`: the left-coset form, `g = r g * w g` with
  `w g ∈ H` and `r g` depending only on the left coset `g * H`.
* `TauCeti.exists_continuous_rightCosetFactorization`: the right-coset form, `g = w g * r g` with
  `w g ∈ H` and `r g` depending only on the right coset `H * g`, both continuous, and normalized
  by `w 1 = 1`.

## Implementation notes

The nearby false statement is that `G ⧸ H` is a projective object, so that *every* continuous
surjection onto it splits: profinite spaces are projective only when they are extremally
disconnected, and the section below genuinely uses the group structure of the fibres. None of this
is needed when `H` is *open*: then `G ⧸ H` is discrete and `Quotient.out` is already continuous,
which is how `Subgroup.exists_continuous_rightCosetFactorization_of_isOpen` is proved in the
general quotient section module.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Proposition 2.2.2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §1, Exercise 4 (continuous sections of continuous surjections of profinite groups).
-/

public section

open Topology MulAction

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A closed subgroup of a profinite group has a closed left transversal.** The set `C` produced
here meets every left coset of `H` in exactly one point and is closed, hence compact; that is what
makes the induced bijection `C ≃ G ⧸ H` a homeomorphism in
`TauCeti.exists_continuous_section`. -/
theorem _root_.Subgroup.exists_isClosed_isComplement_left
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ C : Set G, IsClosed C ∧ Subgroup.IsComplement C (H : Set G) := by
  have : CompactSpace H.op :=
    isCompact_iff_compactSpace.mp (hH.preimage MulOpposite.continuous_unop).isCompact
  have : TotallyDisconnectedSpace H.op :=
    ⟨(MulOpposite.opHomeomorph.symm.isEmbedding.comp .subtypeVal).isTotallyDisconnected
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : IsCancelSMul H.op G := ⟨fun a b g hab => Subtype.ext <| MulOpposite.unop_injective <|
    mul_left_cancel (a := g) hab⟩
  obtain ⟨C, hC, hCG⟩ := MulAction.exists_isClosed_forall_existsUnique_smul_mem H.op G
  refine ⟨C, hC, Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mpr fun g => ?_⟩
  obtain ⟨h, hh, huniq⟩ := hCG g
  -- `h • g` is the product `g * h` in `G`
  refine ⟨⟨h • g, hh⟩, ?_, fun ⟨y, hy⟩ hyg => Subtype.ext ?_⟩
  · have hH : MulOpposite.unop (h : Gᵐᵒᵖ) ∈ H := h.property
    simp [Subgroup.smul_def, hH]
  · have hk : MulOpposite.op (g⁻¹ * y) ∈ H.op := by simpa using H.inv_mem hyg
    have hky : (⟨_, hk⟩ : H.op) • g = y := by simp [Subgroup.smul_def]
    exact hky.symm.trans (congrArg (· • g) (huniq _ (by simpa only [hky] using hy)))

/-- **Continuous sections of profinite quotients** (Ribes-Zalesskii, Proposition 2.2.2). For a
closed subgroup `H` of a profinite group `G` the quotient map `G → G ⧸ H` has a continuous section
sending the identity coset to `1`. This is the statement that the transgression of a five-term
exact sequence, the exactness of coinduction and the inverse in Shapiro's lemma all lift through;
for an *open* subgroup the finite transversal `Quotient.out` already suffices, and this statement
is not needed. -/
theorem exists_continuous_section [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ s : G ⧸ H → G, Continuous s ∧ (∀ x : G ⧸ H, (QuotientGroup.mk (s x) : G ⧸ H) = x) ∧
      s (QuotientGroup.mk 1) = 1 := by
  obtain ⟨C, hCclosed, hC⟩ := Subgroup.exists_isClosed_isComplement_left H hH
  have : IsClosed (H : Set G) := hH
  have : CompactSpace C := isCompact_iff_compactSpace.mp hCclosed.isCompact
  have hcont : Continuous fun x : C => (QuotientGroup.mk (x : G) : G ⧸ H) :=
    QuotientGroup.continuous_mk.comp continuous_subtypeVal
  let e : C ≃ₜ G ⧸ H :=
    Continuous.homeoOfEquivCompactToT2 (f := hC.leftQuotientEquiv.symm) hcont
  exact H.exists_continuous_section_one_eq_one_of_section (fun q => ((e.symm q : C) : G))
    (continuous_subtypeVal.comp e.symm.continuous) hC.quotientGroupMk_leftQuotientEquiv

/-- For a compact, totally disconnected subgroup `K` of `G`, the map `G → G ⧸ H` has a continuous
section over each orbit of `K`, by the profinite case applied to the stabilizer in `K` of a point of
the orbit. -/
private theorem exists_continuousOn_section_orbit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} [IsClosed (H : Set G)] {K : Subgroup G}
    [CompactSpace K] [TotallyDisconnectedSpace K] (x : G) :
    ∃ s : G ⧸ H → G, ContinuousOn s (orbit K (x : G ⧸ H)) ∧
      ∀ q ∈ orbit K (x : G ⧸ H), (s q : G ⧸ H) = q := by
  let b : orbit K (x : G ⧸ H) := ⟨x, mem_orbit_self _⟩
  have hb : Continuous fun k : K ↦ k • b :=
    (show Continuous fun k : K ↦ k • (x : G ⧸ H) by fun_prop).subtype_mk _
  obtain ⟨t, ht, hts, -⟩ := exists_continuous_section (stabilizer K b)
    (isClosed_singleton.preimage hb)
  let e := quotientStabilizerHomeomorph K b hb
  have he (y : K ⧸ stabilizer K b) : ((t y * x : G) : G ⧸ H) = e y := by
    conv_rhs => rw [← hts y, quotientStabilizerHomeomorph_mk]
    rw [orbit.coe_smul, Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul]
  classical
  refine ⟨fun q ↦ if hq : q ∈ orbit K (x : G ⧸ H) then t (e.symm ⟨q, hq⟩) * x else 1,
    continuousOn_iff_continuous_domRestrict.2 ?_, fun q hq ↦ ?_⟩
  · refine ((continuous_subtypeVal.comp (ht.comp e.symm.continuous)).mul
      (continuous_const (y := x))).congr fun q ↦ ?_
    simp
  · dsimp only
    rw [dite_eq_left hq, he, e.apply_symm_apply]

/-- The Hausdorff case of `Subgroup.exists_continuous_section_of_weaklyLocallyCompactSpace`: the
sections over the orbits of a compact open subgroup, which are open and disjoint, are glued. -/
private theorem exists_continuous_section_of_t2Space {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [T2Space G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ s : G ⧸ H → G, Continuous s ∧ ∀ x : G ⧸ H, (s x : G ⧸ H) = x := by
  obtain ⟨K, hK, -⟩ := NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup
    (G := G) |>.mem_iff.1 Filter.univ_mem
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  choose s hs hsec using exists_continuousOn_section_orbit (H := H) (K := (K : Subgroup G))
  let o (c : orbitRel.Quotient (K : Subgroup G) (G ⧸ H)) : G := c.out.out
  have ho (q : G ⧸ H) : q ∈ orbit (K : Subgroup G) (o (Quotient.mk'' q) : G ⧸ H) := by
    rw [QuotientGroup.out_eq', ← orbitRel_apply]
    exact Quotient.exact' (Quotient.out_eq' _).symm
  refine ⟨fun q ↦ s (o (Quotient.mk'' q)) q, continuous_iff_continuousAt.2 fun q ↦ ?_,
    fun q ↦ hsec _ q (ho q)⟩
  -- The orbit of a point `q'` near `q` is that of `q`.
  have hq := (QuotientGroup.isLocallyConstant_orbitRel_mk H K).eventually_eq q
  exact ((hs (o (Quotient.mk'' q))).continuousAt (hq.mono fun q' h ↦ h ▸ ho q')).congr
    (hq.mono fun q' h ↦ congrArg (fun c ↦ s (o c) q') h.symm)

/-- **Continuous sections of quotients of locally profinite groups.** For a closed subgroup `H` of a
weakly locally compact nonarchimedean group `G` the quotient map `G → G ⧸ H` has a continuous
section sending the identity coset to `1`. The group `G` need not be Hausdorff. -/
theorem _root_.Subgroup.exists_continuous_section_of_weaklyLocallyCompactSpace {G : Type*} [Group G]
    [TopologicalSpace G] [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ s : G ⧸ H → G, Continuous s ∧ (∀ x : G ⧸ H, (QuotientGroup.mk (s x) : G ⧸ H) = x) ∧
      s (QuotientGroup.mk 1) = 1 := by
  -- Pass to the Hausdorff quotient `G'` of `G`. The closed subgroup `H` is the preimage of its
  -- image `H'` in `G'`.
  let π : G →* SeparationQuotient G := SeparationQuotient.mkMonoidHom
  have : NonarchimedeanGroup (SeparationQuotient G) := .nonarchimedean_of_isOpenMap π
    SeparationQuotient.continuous_mk.continuousAt SeparationQuotient.isOpenMap_mk
  have : WeaklyLocallyCompactSpace (SeparationQuotient G) :=
    SeparationQuotient.isOpenQuotientMap_mk.weaklyLocallyCompactSpace
  have hcomap : (H.map π).comap π = H :=
    SetLike.coe_injective (SeparationQuotient.preimage_image_mk_closed hH)
  obtain ⟨t, ht, hts⟩ :=
    exists_continuous_section_of_t2Space (H.map π) (SeparationQuotient.isClosedMap_mk _ hH)
  let ψ : G ⧸ H → SeparationQuotient G ⧸ H.map π := Subgroup.quotientMapₑ π hcomap.ge
  have hψ : Continuous ψ := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2
    ((QuotientGroup.continuous_mk.comp SeparationQuotient.continuous_mk).congr fun g ↦
      (Subgroup.quotientMapₑ_mk π hcomap.ge g).symm)
  -- The topology of `G` is induced from `G'`, so every lift of `t ∘ ψ` to `G` is continuous.
  choose s hs using fun q ↦ SeparationQuotient.surjective_mk (t (ψ q))
  refine H.exists_continuous_section_one_eq_one_of_section s
    (SeparationQuotient.isInducing_mk.continuous_iff.2 ((ht.comp hψ).congr fun q ↦ (hs q).symm))
    fun q ↦ Subgroup.quotientMapₑ_injective hcomap.ge hcomap.le ?_
  rw [Subgroup.quotientMapₑ_mk]
  exact (congrArg _ (hs q)).trans (hts (ψ q))

/-- **The continuous section of a projection between quotients of a profinite group.** For subgroups
`K ≤ H` of a profinite group with `H` closed, the projection `G ⧸ K → G ⧸ H` has a continuous
section normalized at the identity coset. -/
theorem exists_continuous_section_of_le [CompactSpace G] [TotallyDisconnectedSpace G]
    {K H : Subgroup G} (hKH : K ≤ H) (hH : IsClosed (H : Set G)) :
    ∃ s : G ⧸ H → G ⧸ K, Continuous s ∧
      (∀ x : G ⧸ H, Subgroup.quotientMapOfLE hKH (s x) = x) ∧
      s (QuotientGroup.mk 1) = QuotientGroup.mk 1 := by
  obtain ⟨t, hcont, hsec, h1⟩ := exists_continuous_section H hH
  exact ⟨fun x => QuotientGroup.mk (t x), QuotientGroup.continuous_mk.comp hcont,
    fun x => by rw [Subgroup.quotientMapOfLE_apply_mk]; exact hsec x, by simp [h1]⟩

/-- **The right-coset form of the continuous section.** For a closed subgroup `H` of a profinite
group `G`, every `g : G` factors as `g = w g * r g` with `w g ∈ H`, where `r g` is a representative
of the *right* coset `H * g` depending only on that coset and `w` is the resulting `H`-valued
cocycle; both are continuous.  The factorization is normalized: `w 1 = 1`.

Mathlib's quotient `G ⧸ H` is the space of *left* cosets, so `TauCeti.exists_continuous_section`
produces a continuous choice of representatives of `g H`. Inverting exchanges the two sides:
`r g = (s ⟦g⁻¹⟧)⁻¹` lies in `H * g` and depends only on `H * g`. This is the shape the coinduced
module consumes, since its defining equivariance `f (h * g) = h • f g` is along right
cosets. -/
theorem exists_continuous_rightCosetFactorization [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ (w : G → H) (r : G → G), Continuous w ∧ Continuous r ∧
      (∀ g : G, (w g : G) * r g = g) ∧
      (∀ (h : H) (g : G), w ((h : G) * g) = h * w g) ∧
      (∀ (h : H) (g : G), r ((h : G) * g) = r g) ∧ w 1 = 1 := by
  obtain ⟨s, hs_cont, hs_sec, -⟩ := exists_continuous_section H hH
  exact H.exists_continuous_rightCosetFactorization_of_section s hs_cont hs_sec

/-- **The left-coset factorization** of a profinite group along a closed subgroup `H`: there are
continuous maps `w : G → H` and `r : G → G` with `g = r g * w g`, where `r g` depends only on the
left coset `g * H`, `w` is right `H`-equivariant, and `w 1 = 1`. -/
theorem exists_continuous_leftCosetFactorization [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ (w : G → H) (r : G → G), Continuous w ∧ Continuous r ∧
      (∀ g : G, r g * (w g : G) = g) ∧
      (∀ (g : G) (h : H), w (g * (h : G)) = w g * h) ∧
      (∀ (g : G) (h : H), r (g * (h : G)) = r g) ∧ w 1 = 1 := by
  obtain ⟨w, r, hwc, hrc, hmul, hw, hr, hw1⟩ := exists_continuous_rightCosetFactorization H hH
  refine ⟨fun g ↦ (w g⁻¹)⁻¹, fun g ↦ (r g⁻¹)⁻¹, (hwc.comp continuous_inv).inv,
    (hrc.comp continuous_inv).inv, fun g ↦ ?_, fun g h ↦ ?_, fun g h ↦ ?_, by simp [hw1]⟩
  · rw [Subgroup.coe_inv, ← mul_inv_rev, hmul, inv_inv]
  · dsimp only
    rw [mul_inv_rev, ← Subgroup.coe_inv, hw, mul_inv_rev, inv_inv]
  · dsimp only
    rw [mul_inv_rev, ← Subgroup.coe_inv, hr]

/-- **Continuous sections of surjections of profinite groups** (Neukirch-Schmidt-Wingberg,
Chapter I, §1, Exercise 4). A continuous surjective homomorphism `f` from a profinite group onto a
Hausdorff topological group has a continuous set-theoretic section `s` with `s 1 = 1`. The section
is in general not a homomorphism: the reduction `ℤ/4 → ℤ/2` has no additive section. -/
theorem _root_.MonoidHom.exists_continuous_section_of_surjective [CompactSpace G]
    [TotallyDisconnectedSpace G] {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    (f : G →* H) (hf : Continuous f) (hsurj : Function.Surjective f) :
    ∃ s : H → G, Continuous s ∧ (∀ h, f (s h) = h) ∧ s 1 = 1 := by
  -- Transport the section of `G → G ⧸ ker f` along the topological first isomorphism theorem
  -- `G ⧸ ker f ≃ₜ* H`.
  let f' : G →ₜ* H := ⟨f, hf⟩
  let e := f'.quotientKerEquivOfSurjective hsurj
  obtain ⟨t, ht, hts, ht1⟩ := exists_continuous_section f.ker f'.isClosed_ker
  -- The bundled `f'` is `f` on elements, by definition of its coercion.
  have hf' : ∀ x, f x = f' x := fun _ => rfl
  refine ⟨t ∘ e.symm, ht.comp e.symm.continuous, fun h => ?_, ?_⟩
  · rw [Function.comp_apply, hf', ← f'.quotientKerEquivOfSurjective_apply_mk hsurj, hts,
      e.apply_symm_apply]
  · rw [Function.comp_apply, ← map_one f', f'.quotientKerEquivOfSurjective_symm_apply]
    exact ht1

/-- **Continuous sections of surjections of profinite additive groups.** A continuous surjective
additive homomorphism `f` from a profinite additive group onto a Hausdorff topological additive
group has a continuous set-theoretic section `s` with `s 0 = 0`. This is the form in which
coefficient surjections of compact modules are split continuously, for example `ℤ_p → ℤ/pⁿ`. -/
theorem _root_.AddMonoidHom.exists_continuous_section_of_surjective {A B : Type*} [AddGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    [AddGroup B] [TopologicalSpace B] [T2Space B] (f : A →+ B) (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    ∃ s : B → A, Continuous s ∧ (∀ b, f (s b) = b) ∧ s 0 = 0 :=
  -- `Multiplicative A` carries the topology of `A`, so the profinite hypotheses transfer as is.
  have : TotallyDisconnectedSpace (Multiplicative A) := ‹TotallyDisconnectedSpace A›
  have : T2Space (Multiplicative B) := ‹T2Space B›
  MonoidHom.exists_continuous_section_of_surjective (AddMonoidHom.toMultiplicative f) hf hsurj

end TauCeti
