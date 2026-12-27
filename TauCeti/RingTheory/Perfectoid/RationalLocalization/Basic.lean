/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Completion
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate
import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.OverTilt
import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
import TauCeti.RingTheory.Perfectoid.RationalLocalization.TiltComparison
import TauCeti.RingTheory.Perfectoid.UniformTilt.Equiv
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
import TauCeti.Topology.UniformSpace.Completion.Basic

/-!
# Rational localizations at sharps of perfectoid Tate rings and their tilts

Let `B` be a perfectoid Tate ring with tilt `B♭`, let `T ⊆ B♭` be a finite set, and let `g ∈ B♭`.
The completed localization `B⟨T♯ / g♯⟩` is a perfectoid Tate ring,
and its tilt is `B♭⟨T / g⟩`. There is no perfectoid base field, and `p` may be zero, invertible or
neither in `B`.

We assume the denominator-power hypothesis for each localization in the statement. A sufficiently
small unit can be adjoined to the numerators without changing either ring of definition.

Multiplying `T` and `g` by a unit of `B♭` changes neither localization, so `T` and `g` may be
assumed power-bounded in the proofs.

The ring `B♭⟨T / g⟩` is perfect, so it is the tilt of a perfectoid Tate ring `D` over `B`, obtained
from Witt vectors. The localization `B[1 / g♯]` has the topology induced from `D` and dense image in
it, by the comparison of the two localizations in
`TauCeti.RingTheory.Perfectoid.RationalLocalization.TiltComparison`. Hence `D` is `B⟨T♯ / g♯⟩`.

## Main results

Under the hypotheses above on `B`, `T` and `g`:

* `TauCeti.Huber.PairOfDefinition.isPerfectoidTateRing_completion_locTopology_image_coeff_zero`:
  `B⟨T♯ / g♯⟩` is a perfectoid Tate ring.
* `TauCeti.Huber.PairOfDefinition.existsUnique_ringEquiv_uniformTilt_completion_locTopology`: there
  is a unique topological ring isomorphism from the tilt of `B⟨T♯ / g♯⟩` to `B♭⟨T / g⟩` over `B♭`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Theorem 3.18.
* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*, Theorem 3.3.18.
* P. Scholze, *Perfectoid spaces*, Theorem 6.3 and Lemma 6.4.
-/

public section

open TauCeti.Huber TauCeti.Localization TauCeti.Perfectoid Topology UniformSpace

namespace TauCeti.Huber.PairOfDefinition

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))]

universe u

section Untilt

variable {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D] [IsUniform D]
  [Fact (IsTopologicallyNilpotent (p : D))] [IsPerfectoidTateRing p B] [IsPerfectoidTateRing p D]
  [IsTateRing (uniformTilt p B)] [IsTateRing (uniformTilt p D)]

omit [IsPerfectoidTateRing p B] [IsPerfectoidTateRing p D] [IsTateRing (uniformTilt p B)]
  [IsTateRing (uniformTilt p D)] in
/-- If `g` becomes a unit in the tilt of `D`, then `g♯` becomes a unit in `D`. -/
private theorem isUnit_map_coeff_zero {g : uniformTilt p B} {S' : Type*} [CommRing S']
    [Algebra (uniformTilt p B) S'] [IsLocalization.Away g S'] {φ : B →+* D} (hφ : Continuous φ)
    {ψ' : S' →+* uniformTilt p D}
    (hψ' : ∀ x, ψ' (algebraMap (uniformTilt p B) S' x) = uniformTilt.map φ hφ x) :
    IsUnit (φ (uniformTilt.coeff p B 0 g)) := by
  rw [← uniformTilt.coeff_map φ hφ, ← uniformTilt.isUnit_iff_coeff_zero]
  exact isUnit_of_comp_algebraMap g hψ'

omit [IsPerfectoidTateRing p B] [IsPerfectoidTateRing p D] [IsTateRing (uniformTilt p B)]
  [IsTateRing (uniformTilt p D)] in
/-- The sharp of the image of `f / g` in the tilt of `D` is `f♯ / g♯`. -/
private theorem coeff_zero_map_divBy {g : uniformTilt p B} {S' : Type*} [CommRing S']
    [Algebra (uniformTilt p B) S'] [IsLocalization.Away g S'] {φ : B →+* D} (hφ : Continuous φ)
    {ψ' : S' →+* uniformTilt p D}
    (hψ' : ∀ x, ψ' (algebraMap (uniformTilt p B) S' x) = uniformTilt.map φ hφ x)
    (hg : IsUnit (φ (uniformTilt.coeff p B 0 g))) (f : uniformTilt p B) :
    uniformTilt.coeff p D 0 (ψ' (divBy f g)) =
      φ (uniformTilt.coeff p B 0 f) * ↑(hg.unit⁻¹) := by
  refine hg.mul_right_cancel ?_
  rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  nth_rw 1 [← uniformTilt.coeff_map φ hφ]
  rw [← hψ', ← map_mul, ← map_mul, divBy_mul_algebraMap, hψ', uniformTilt.coeff_map]

open scoped Classical in
/-- If the tilt of `D` over `B♭` is the completed localization `B♭⟨T / g⟩`, then `D` is
`B⟨T♯ / g♯⟩` over `B`. -/
private theorem exists_ringEquiv_of_tilt_equiv (P : PairOfDefinition B)
    (P' : PairOfDefinition (uniformTilt p B)) {T : Finset (uniformTilt p B)} {g : uniformTilt p B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away (uniformTilt.coeff p B 0 g) S]
    (hden : HasDenominatorPower P (T.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S)
    (S' : Type*) [CommRing S'] [Algebra (uniformTilt p B) S'] [IsLocalization.Away g S']
    (hden' : HasDenominatorPower P' T g S')
    (hg : IsPowerBounded g) (hT : ∀ f ∈ T, IsPowerBounded f)
    (hTspan : Ideal.span (T : Set (uniformTilt p B)) = ⊤) {φ : B →+* D} (hφ : Continuous φ) :
    letI := P.locUniformSpace _ _ S hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ S hden
    letI := P.isTopologicalRing_locUniformSpace _ _ S hden
    letI := P'.locUniformSpace T g S' hden'
    letI := P'.isUniformAddGroup_locUniformSpace T g S' hden'
    letI := P'.isTopologicalRing_locUniformSpace T g S' hden'
    ∀ e : uniformTilt p D ≃+* Completion S', IsHomeomorph e →
      (∀ x, e (uniformTilt.map φ hφ x) = P'.toCompletionLoc T g S' hden' x) →
      ∃ E : Completion S ≃+* D, IsHomeomorph E ∧
        ∀ b, E (P.toCompletionLoc _ _ S hden b) = φ b := by
  let _ := P.locUniformSpace _ _ S hden
  have _ := P.isUniformAddGroup_locUniformSpace _ _ S hden
  have _ := P.isTopologicalRing_locUniformSpace _ _ S hden
  let _ := P'.locUniformSpace T g S' hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T g S' hden'
  have _ := P'.isTopologicalRing_locUniformSpace T g S' hden'
  have _ := P.isHuberRing_locUniformSpace _ _ S hden
  have _ := P'.isTateRing_completion_locTopology_of_isTateRing T g S' hden'
  intro e he heφ
  have hes : Continuous e.symm := e.toEquiv.continuous_symm_iff.mpr he.isOpenMap
  let ψ' : S' →+* uniformTilt p D := (e.symm : _ →+* _).comp Completion.coeRingHom
  have hψ' (x : uniformTilt p B) :
      ψ' (algebraMap (uniformTilt p B) S' x) = uniformTilt.map φ hφ x := by
    refine e.symm_apply_eq.mpr ((heφ x).trans ?_).symm
    exact P'.toCompletionLoc_apply T g S' hden' x
  have hψ'pb (s : S') : IsPowerBounded (ψ' s) ↔ IsPowerBounded s :=
    (isPowerBounded_ringEquiv_iff e.symm hes he.continuous).trans isPowerBounded_completion_coe_iff
  have hgu : IsUnit (φ (uniformTilt.coeff p B 0 g)) := isUnit_map_coeff_zero hφ hψ'
  -- the universal property gives the homomorphism `B⟨T♯ / g♯⟩ → D`
  obtain ⟨G, ⟨hG, hGφ⟩, -⟩ := P.existsUnique_continuous_ringHom_completion_locTopology
    (T.image (uniformTilt.coeff p B 0)) (uniformTilt.coeff p B 0 g) S hden hφ.continuousAt hgu
    fun t ht ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ht
      have h := uniformTilt.isPowerBounded_iff_coeff_zero.mp ((hψ'pb (divBy f g)).mpr
        (P'.isPowerBounded_divBy_locUniformSpace T g S' hden' hf))
      rwa [coeff_zero_map_divBy hφ hψ' hgu] at h
  let ψ : S →+* D := G.comp Completion.coeRingHom
  have hψ (b : B) : ψ (algebraMap B S b) = φ b := by
    have h := DFunLike.congr_fun hGφ b
    rwa [RingHom.comp_apply, P.toCompletionLoc_apply] at h
  have hind : IsInducing ψ := by
    refine isInducing_of_forall_isPowerBounded_uniformTilt hφ hψ hψ' hg hT hTspan ?_
      (fun f hf ↦ P.isPowerBounded_divBy_locUniformSpace _ _ S hden
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hf))) (fun A hA hfA ↦ ?_) ?_
      (fun A hA hfA ↦ ?_) (hG.comp (Completion.continuous_coe S)) fun s ↦ (hψ'pb s).mp
    · have := P.continuousSMul_locUniformSpace _ _ S hden
      exact continuous_algebraMap B S
    · refine P.subring_mem_nhds_zero_locUniformSpace _ _ S hden
        (fun a ha ↦ hA a (mem_powerBoundedSubring.mp (P.le_powerBoundedSubring ha))) fun t ht ↦ ?_
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact hfA f hf
    · have := P'.continuousSMul_locUniformSpace T g S' hden'
      exact continuous_algebraMap (uniformTilt p B) S'
    · exact P'.subring_mem_nhds_zero_locUniformSpace T g S' hden'
        (fun a ha ↦ hA a (mem_powerBoundedSubring.mp (P'.le_powerBoundedSubring ha))) hfA
  have hdense : DenseRange ψ := denseRange_of_denseRange_uniformTilt g hφ hψ hψ' <|
    e.symm.surjective.denseRange.comp Completion.denseRange_coe hes
  have hhom : IsHomeomorph G := Completion.isHomeomorph_of_isUniformInducing_comp_coe hG
    (AddMonoidHom.isUniformInducing_of_isInducing hind) hdense
  exact ⟨RingEquiv.ofBijective G hhom.bijective, hhom, DFunLike.congr_fun hGφ⟩

end Untilt

section Sharp

variable [IsPerfectoidTateRing p B]

open scoped Classical in
/-- The case of `exists_perfectoid_ringEquiv` in which `T` and `g` are power-bounded. The
uniformities are variables, so that they can be given by another presentation. -/
private theorem exists_perfectoid_ringEquiv_of_isPowerBounded (P : PairOfDefinition B)
    (P' : PairOfDefinition (uniformTilt p B)) {T : Finset (uniformTilt p B)} {g : uniformTilt p B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away (uniformTilt.coeff p B 0 g) S]
    (hden : HasDenominatorPower P (T.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S)
    (S' : Type u) [CommRing S'] [Algebra (uniformTilt p B) S'] [IsLocalization.Away g S']
    (hden' : HasDenominatorPower P' T g S')
    (hg : IsPowerBounded g) (hT : ∀ f ∈ T, IsPowerBounded f)
    (hTspan : Ideal.span (T : Set (uniformTilt p B)) = ⊤)
    [uS : UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [uS' : UniformSpace S'] [IsUniformAddGroup S'] [IsTopologicalRing S']
    (hS : uS = P.locUniformSpace _ _ S hden) (hS' : uS' = P'.locUniformSpace T g S' hden') :
    ∃ (D : Type u) (_ : CommRing D) (_ : UniformSpace D) (_ : IsUniformAddGroup D)
      (_ : IsTopologicalRing D) (_ : IsTateRing D) (_ : CompleteSpace D) (_ : T2Space D)
      (_ : IsUniform D) (_ : Fact (IsTopologicallyNilpotent (p : D)))
      (_ : IsPerfectoidTateRing p D) (φ : B →+* D) (hφ : Continuous φ)
      (e : uniformTilt p D ≃+* Completion S') (E : Completion S ≃+* D),
      IsHomeomorph e ∧ IsHomeomorph E ∧
        (∀ x, e (uniformTilt.map φ hφ x) = (algebraMap (uniformTilt p B) S' x : S')) ∧
          ∀ b, E (algebraMap B S b : S) = φ b := by
  subst hS hS'
  have _ := RingHom.isTateRing_uniformTilt (p := p) (RingHom.id B) continuous_id
  let _ := P.locUniformSpace _ _ S hden
  have _ := P.isUniformAddGroup_locUniformSpace _ _ S hden
  have _ := P.isTopologicalRing_locUniformSpace _ _ S hden
  let _ := P'.locUniformSpace T g S' hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T g S' hden'
  have _ := P'.isTopologicalRing_locUniformSpace T g S' hden'
  have _ := P'.isTateRing_completion_locTopology_of_isTateRing T g S' hden'
  have hp0 : (p : uniformTilt p B) = 0 := by
    rcases subsingleton_or_nontrivial B with _ | _
    · exact Subsingleton.elim _ _
    · exact CharP.cast_eq_zero _ p
  have := P'.perfectRing_completion_locTopology T g S' hden' hp0
  obtain ⟨D, _, _, _, _, _, _, _, _, _, hD, _, φ, hφ, e, he, heφ⟩ :=
    exists_untilt (P'.continuous_toCompletionLoc T g S' hden')
  obtain ⟨E, hE, hEφ⟩ :=
    P.exists_ringEquiv_of_tilt_equiv P' S hden S' hden' hg hT hTspan hφ e he heφ
  exact ⟨D, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hD, φ, hφ, e, E, he, hE,
    fun x ↦ (heφ x).trans (P'.toCompletionLoc_apply T g S' hden' x),
    fun b ↦ (congrArg E (P.toCompletionLoc_apply _ _ S hden b)).symm.trans (hEφ b)⟩

open scoped Classical in
/-- The completed localizations of a perfectoid Tate ring at sharps and of its tilt are related by a
perfectoid Tate ring `D` over `B`, which is the first one and has the second one as its tilt. -/
private theorem exists_perfectoid_ringEquiv (P : PairOfDefinition B)
    (P' : PairOfDefinition (uniformTilt p B)) {T : Finset (uniformTilt p B)} {g : uniformTilt p B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away (uniformTilt.coeff p B 0 g) S]
    (hden : HasDenominatorPower P (T.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S)
    (S' : Type u) [CommRing S'] [Algebra (uniformTilt p B) S'] [IsLocalization.Away g S']
    (hden' : HasDenominatorPower P' T g S')
    (hTspan : Ideal.span (T : Set (uniformTilt p B)) = ⊤)
    [uS : UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [uS' : UniformSpace S'] [IsUniformAddGroup S'] [IsTopologicalRing S']
    (hS : uS = P.locUniformSpace _ _ S hden) (hS' : uS' = P'.locUniformSpace T g S' hden') :
    ∃ (D : Type u) (_ : CommRing D) (_ : UniformSpace D) (_ : IsUniformAddGroup D)
      (_ : IsTopologicalRing D) (_ : IsTateRing D) (_ : CompleteSpace D) (_ : T2Space D)
      (_ : IsUniform D) (_ : Fact (IsTopologicallyNilpotent (p : D)))
      (_ : IsPerfectoidTateRing p D) (φ : B →+* D) (hφ : Continuous φ)
      (e : uniformTilt p D ≃+* Completion S') (E : Completion S ≃+* D),
      IsHomeomorph e ∧ IsHomeomorph E ∧
        (∀ x, e (uniformTilt.map φ hφ x) = (algebraMap (uniformTilt p B) S' x : S')) ∧
          ∀ b, E (algebraMap B S b : S) = φ b := by
  subst hS hS'
  have _ := RingHom.isTateRing_uniformTilt (p := p) (RingHom.id B) continuous_id
  -- a unit `c` for which `c g` and the `c f` are power-bounded
  obtain ⟨c, hc, hcT⟩ := IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring
    (insert g T).finite_toSet
  have hc₀ := uniformTilt.isUnit_iff_coeff_zero.mp hc
  set U := T.image ((c : uniformTilt p B) * ·)
  have hU : (U : Set (uniformTilt p B)) = ((c : uniformTilt p B) * ·) '' T := Finset.coe_image
  have hU₀ : ((U.image (uniformTilt.coeff p B 0) : Finset B) : Set B) =
      (uniformTilt.coeff p B 0 c * ·) '' (T.image (uniformTilt.coeff p B 0) : Finset B) := by
    simp only [Finset.coe_image, hU, Set.image_image, map_mul]
  have hUspan : Ideal.span (U : Set (uniformTilt p B)) = ⊤ := by
    refine top_le_iff.mp (hTspan.symm.le.trans (Ideal.span_le.mpr fun f hf ↦ ?_))
    exact (Ideal.unit_mul_mem_iff_mem _ hc).mp
      (Ideal.subset_span (hU ▸ Set.mem_image_of_mem _ hf))
  obtain ⟨_, hdenU⟩ : ∃ _ : IsLocalization.Away (uniformTilt.coeff p B 0 (c * g)) S,
      HasDenominatorPower P (U.image (uniformTilt.coeff p B 0) : Finset B)
        (uniformTilt.coeff p B 0 (c * g)) S := by
    rw [map_mul]
    have h : IsLocalization.Away (uniformTilt.coeff p B 0 c * uniformTilt.coeff p B 0 g) S :=
      .of_associated (associated_unit_mul_right _ _ hc₀)
    exact ⟨h, hden.of_eq_image_mul_left hc₀ hU₀⟩
  have _ : IsLocalization.Away ((c : uniformTilt p B) * g) S' :=
    .of_associated (associated_unit_mul_right _ _ hc)
  have hdenU' : HasDenominatorPower P' U ((c : uniformTilt p B) * g) S' :=
    hden'.of_eq_image_mul_left hc hU
  let _ := P.locUniformSpace _ _ S hden
  have _ := P.isUniformAddGroup_locUniformSpace _ _ S hden
  have _ := P.isTopologicalRing_locUniformSpace _ _ S hden
  let _ := P'.locUniformSpace T g S' hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T g S' hden'
  have _ := P'.isTopologicalRing_locUniformSpace T g S' hden'
  refine P.exists_perfectoid_ringEquiv_of_isPowerBounded P' S hdenU S' hdenU'
    (mem_powerBoundedSubring.mp (hcT g (by simp))) (fun f hf ↦ ?_) hUspan
    (P.locUniformSpace_eq_of_eq_image_mul_left S hden hdenU hU₀ (map_mul _ _ _)).symm
    (P'.locUniformSpace_eq_of_eq_image_mul_left S' hden' hdenU' hU rfl).symm
  obtain ⟨f, hfT, rfl⟩ := Finset.mem_image.mp hf
  exact mem_powerBoundedSubring.mp (hcT f (by simp [hfT]))

/-- A sufficiently high power of a topologically nilpotent element can be adjoined to the
numerators without changing the ring of definition. -/
private theorem eventually_pow_divBy_mem {A : Type*} [CommRing A] [UniformSpace A]
    (P : PairOfDefinition A) {T : Set A} {s : A}
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) {a : A} (ha : IsTopologicallyNilpotent a) :
    ∀ᶠ n in Filter.atTop, divBy (a ^ n) s ∈ P.locSubring T s S := by
  obtain ⟨N, hN⟩ := (hasDenominatorPower_iff P T s S).mp hden
  filter_upwards [ha.eventually_mem (P.hasBasis_nhds_zero.mem_of_mem (i := N) trivial)] with n hn
  obtain ⟨y, hy, heq⟩ := (P.mem_idealImage N).mp hn
  simpa [heq] using hN y hy

omit [IsPerfectoidTateRing p B] in
open scoped Classical in
/-- Adjoining a unit whose sharp fraction belongs to the ring of definition gives a set spanning
the unit ideal of the tilt and preserves the ring of definition on the untilt. -/
private theorem insert_unit_sharp (P : PairOfDefinition B)
    {T : Finset (uniformTilt p B)} {g u : uniformTilt p B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away (uniformTilt.coeff p B 0 g) S]
    (hden : P.HasDenominatorPower (T.image (uniformTilt.coeff p B 0)) (uniformTilt.coeff p B 0 g) S)
    (hu : IsUnit u) (h : divBy (uniformTilt.coeff p B 0 u) (uniformTilt.coeff p B 0 g) ∈
      P.locSubring (T.image (uniformTilt.coeff p B 0)) (uniformTilt.coeff p B 0 g) S) :
    Ideal.span (↑(insert u T) : Set (uniformTilt p B)) = ⊤ ∧
    P.HasDenominatorPower ((insert u T).image (uniformTilt.coeff p B 0))
      (uniformTilt.coeff p B 0 g) S ∧
    P.locSubring ((insert u T).image (uniformTilt.coeff p B 0)) (uniformTilt.coeff p B 0 g) S =
      P.locSubring (T.image (uniformTilt.coeff p B 0)) (uniformTilt.coeff p B 0 g) S := by
  refine ⟨Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_insert_self _ _)) hu,
    hden.mono (Finset.image_subset_image (Finset.subset_insert _ _)), ?_⟩
  rw [Finset.image_insert, Finset.coe_insert]
  exact P.locSubring_insert_eq_of_divBy_mem _ S h

open scoped Classical in
/-- **The completed localization of a perfectoid Tate ring at sharps is perfectoid.** Let `T` be a
finite set in the tilt `B♭` of a perfectoid Tate ring `B`, and let `g` be
an element of `B♭`. Then `B⟨T♯ / g♯⟩` is a perfectoid Tate ring. -/
theorem isPerfectoidTateRing_completion_locTopology_image_coeff_zero (P : PairOfDefinition B)
    {T : Finset (uniformTilt p B)} {g : uniformTilt p B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away (uniformTilt.coeff p B 0 g) S]
    (hden : HasDenominatorPower P (T.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S) :
    letI := P.locUniformSpace _ _ S hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ S hden
    letI := P.isTopologicalRing_locUniformSpace _ _ S hden
    letI := P.isTateRing_completion_locTopology_of_isTateRing _ _ S hden
    IsPerfectoidTateRing p (Completion S) := by
  let _ := P.locUniformSpace _ _ S hden
  have _ := P.isUniformAddGroup_locUniformSpace _ _ S hden
  have _ := P.isTopologicalRing_locUniformSpace _ _ S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing _ _ S hden
  have _ := RingHom.isTateRing_uniformTilt (p := p) (RingHom.id B) continuous_id
  obtain ⟨P'⟩ := IsHuberRing.nonempty_pairOfDefinition (A := uniformTilt p B)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  have hpow := P.eventually_pow_divBy_mem S hden
    (uniformTilt.isTopologicallyNilpotent_iff_coeff_zero.mp hϖ.isTopologicallyNilpotent)
  obtain ⟨n, hn⟩ := hpow.exists
  obtain ⟨hUspan, hdenU, hsub⟩ := P.insert_unit_sharp S hden (hϖ.isUnit.pow n)
    (by rw [map_pow]; exact hn)
  let U := insert (ϖ ^ n) T
  have hden' : HasDenominatorPower P' U g (Localization.Away g) :=
    P'.hasDenominatorPower_of_isOpen_span _ _ _ (by rw [hUspan]; exact isOpen_univ)
  let _ := P'.locUniformSpace U g (Localization.Away g) hden'
  have _ := P'.isUniformAddGroup_locUniformSpace U g (Localization.Away g) hden'
  have _ := P'.isTopologicalRing_locUniformSpace U g (Localization.Away g) hden'
  obtain ⟨D, _, _, _, _, _, _, _, _, _, _, -, -, -, E, -, hE, -⟩ :=
    P.exists_perfectoid_ringEquiv P' S hdenU _ hden' hUspan
      (P.locUniformSpace_congr _ _ _ _ S hden hdenU hsub).symm rfl
  exact .of_ringEquiv E.symm (E.toEquiv.continuous_symm_iff.mpr hE.isOpenMap) hE.continuous

open scoped Classical in
/-- **The tilt of a rational localization of a perfectoid Tate ring is the rational localization of
the tilt.** Let `T` be a finite set in the tilt `B♭` of a perfectoid Tate
ring `B`, and let `g` be an element of `B♭`. There is a unique ring isomorphism from
the tilt of `B⟨T♯ / g♯⟩` to `B♭⟨T / g⟩` which is a homeomorphism and is compatible with the
structure maps from `B♭`. -/
theorem existsUnique_ringEquiv_uniformTilt_completion_locTopology (P : PairOfDefinition B)
    (P' : PairOfDefinition (uniformTilt p B)) {T : Finset (uniformTilt p B)} {g : uniformTilt p B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away (uniformTilt.coeff p B 0 g) S]
    (hden : HasDenominatorPower P (T.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S)
    (S' : Type*) [CommRing S'] [Algebra (uniformTilt p B) S'] [IsLocalization.Away g S']
    (hden' : HasDenominatorPower P' T g S') :
    letI := P.locUniformSpace _ _ S hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ S hden
    letI := P.isTopologicalRing_locUniformSpace _ _ S hden
    letI := P.isTateRing_completion_locTopology_of_isTateRing _ _ S hden
    letI := P'.locUniformSpace T g S' hden'
    letI := P'.isUniformAddGroup_locUniformSpace T g S' hden'
    letI := P'.isTopologicalRing_locUniformSpace T g S' hden'
    letI := P.isPerfectoidTateRing_completion_locTopology_image_coeff_zero S hden
    letI := IsPerfectoidTateRing.isUniform p (R := Completion S)
    letI : Fact (IsTopologicallyNilpotent (p : Completion S)) :=
      ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
    ∃! e : uniformTilt p (Completion S) ≃+* Completion S', IsHomeomorph e ∧
      ∀ x, e (uniformTilt.map (P.toCompletionLoc _ _ S hden)
        (P.continuous_toCompletionLoc _ _ S hden) x) = P'.toCompletionLoc T g S' hden' x := by
  let _ := P.locUniformSpace _ _ S hden
  have _ := P.isUniformAddGroup_locUniformSpace _ _ S hden
  have _ := P.isTopologicalRing_locUniformSpace _ _ S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing _ _ S hden
  let _ := P'.locUniformSpace T g S' hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T g S' hden'
  have _ := P'.isTopologicalRing_locUniformSpace T g S' hden'
  have _ := P.isPerfectoidTateRing_completion_locTopology_image_coeff_zero S hden
  have _ := IsPerfectoidTateRing.isUniform p (R := Completion S)
  have _ : Fact (IsTopologicallyNilpotent (p : Completion S)) :=
    ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  have _ := RingHom.isTateRing_uniformTilt (p := p) (RingHom.id B) continuous_id
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  have hpow := P.eventually_pow_divBy_mem S hden
    (uniformTilt.isTopologicallyNilpotent_iff_coeff_zero.mp hϖ.isTopologicallyNilpotent)
  obtain ⟨n, hn, hn'⟩ :=
    (hpow.and (P'.eventually_pow_divBy_mem S' hden' hϖ.isTopologicallyNilpotent)).exists
  obtain ⟨hUspan, hdenU, hsub⟩ := P.insert_unit_sharp S hden (hϖ.isUnit.pow n)
    (by rw [map_pow]; exact hn)
  let U := insert (ϖ ^ n) T
  have hdenU' : P'.HasDenominatorPower U g S' := hden'.mono (Finset.subset_insert _ _)
  have hsub' : P'.locSubring U g S' = P'.locSubring T g S' := by
    rw [Finset.coe_insert]
    exact P'.locSubring_insert_eq_of_divBy_mem g S' hn'
  obtain ⟨D, _, _, _, _, _, _, _, _, _, _, φ, hφ, e, E, he, hE, heφ, hEφ⟩ :=
    P.exists_perfectoid_ringEquiv P' S hdenU S' hdenU' hUspan
      (P.locUniformSpace_congr _ _ _ _ S hden hdenU hsub).symm
      (P'.locUniformSpace_congr _ _ _ _ S' hden' hdenU' hsub').symm
  have hE' : Continuous E.symm := E.toEquiv.continuous_symm_iff.mpr hE.isOpenMap
  -- the tilt of the isomorphism `B⟨T♯ / g♯⟩ ≃ D`
  let t := E.uniformTilt (p := p) hE.continuous hE'
  have he₀ : IsHomeomorph (t.trans e) :=
    he.comp (E.isHomeomorph_uniformTilt hE.continuous hE')
  have h₀ (x : uniformTilt p B) : t.trans e (uniformTilt.map (P.toCompletionLoc _ _ S hden)
      (P.continuous_toCompletionLoc _ _ S hden) x) = P'.toCompletionLoc T g S' hden' x := by
    rw [P'.toCompletionLoc_apply, ← heφ]
    refine congrArg e (uniformTilt.ext fun n ↦ ?_)
    refine (E.coeff_uniformTilt hE.continuous hE' _ n).trans ?_
    rw [uniformTilt.coeff_map, uniformTilt.coeff_map, P.toCompletionLoc_apply]
    exact hEφ _
  refine ⟨t.trans e, ⟨he₀, h₀⟩, fun e' ⟨he', heφ'⟩ ↦ RingEquiv.ext fun y ↦ ?_⟩
  -- two such isomorphisms differ by an endomorphism of `B♭⟨T / g⟩` over `B♭`
  have hcomp (x : uniformTilt p B) : e' ((t.trans e).symm (P'.toCompletionLoc T g S' hden' x)) =
      P'.toCompletionLoc T g S' hden' x := by
    rw [← h₀ x, RingEquiv.symm_apply_apply, heφ', h₀]
  have hid := P'.eq_id_of_comp_toCompletionLoc_eq_self T g S' hden'
    ((e' : uniformTilt p (Completion S) →+* Completion S').comp
      ((t.trans e).symm : Completion S' →+* uniformTilt p (Completion S)))
    (he'.continuous.comp ((t.trans e).toEquiv.continuous_symm_iff.mpr he₀.isOpenMap))
    (RingHom.ext hcomp)
  simpa using DFunLike.congr_fun hid (t.trans e y)

end Sharp

end TauCeti.Huber.PairOfDefinition
