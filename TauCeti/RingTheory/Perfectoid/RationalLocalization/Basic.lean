/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Completion
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate
import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.OfTilt
import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Perfectoid
import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
import TauCeti.RingTheory.Perfectoid.RationalLocalization.TiltComparison
import TauCeti.RingTheory.Perfectoid.UniformTilt.Equiv
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Kernel
import TauCeti.Topology.UniformSpace.Completion

/-!
# Rational localizations at sharps of perfectoid Tate rings and their tilts

Let `B` be a perfectoid Tate ring with tilt `B♭`, let `T ⊆ B♭` be a finite set of power-bounded
elements generating the unit ideal, and let `g ∈ B♭` be power-bounded. The completed localization
`B⟨T♯ / g♯⟩` is a perfectoid Tate ring, and its tilt is `B♭⟨T / g⟩`. There is no perfectoid base
field, and `p` may be zero, invertible or neither in `B`.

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

/-- A perfect complete Hausdorff Tate ring of characteristic `p` over the tilt of a perfectoid Tate
ring `B` is the tilt of a perfectoid Tate ring over `B`. -/
private theorem exists_untilt_of_charP [IsPerfectoidTateRing p B] [IsTateRing (uniformTilt p B)]
    [Nontrivial B] {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C] [CharP C p]
    [PerfectRing C p] {f : uniformTilt p B →+* C} (hf : Continuous f) :
    ∃ (D : Type u) (_ : CommRing D) (_ : UniformSpace D) (_ : IsUniformAddGroup D)
      (_ : IsTopologicalRing D) (_ : IsTateRing D) (_ : CompleteSpace D) (_ : T2Space D)
      (_ : IsUniform D) (_ : Fact (IsTopologicallyNilpotent (p : D)))
      (_ : IsPerfectoidTateRing p D) (_ : IsTateRing (uniformTilt p D)) (φ : B →+* D)
      (hφ : Continuous φ) (e : uniformTilt p D ≃+* C),
      IsHomeomorph e ∧ ∀ x, e (uniformTilt.map φ hφ x) = f x := by
  let P₀ := Pair.powerBounded B
  let Q := Pair.powerBounded C
  have hF' (A : Subring B) (hA : A = powerBoundedSubring B) (x : A) :
      ∃ y, (p : A) ∣ x - y ^ p := by
    subst hA
    exact IsPerfectoidTateRing.exists_natCast_dvd_sub_pow x
  have hF := hF' P₀.plus Pair.powerBounded_plus
  have hfplus : ∀ x ∈ (P₀.tilt (p := p)).plus, f x ∈ Q.plus := fun x hx ↦ by
    rw [Pair.powerBounded_plus]
    exact mem_powerBoundedSubring.mpr (((P₀.tilt (p := p)).isRingOfIntegralElements
      |>.isPowerBounded_of_mem hx).map_of_isTateRing hf.continuousAt)
  obtain ⟨ξ, hξ, hker⟩ := P₀.exists_isPrimitive_ker_tiltTheta_eq_span (p := p)
  let ξ' := WittVector.map (f.restrict _ _ hfplus) ξ
  have hξ' : ξ'.IsPrimitive := hξ.map (hf.restrict hfplus)
  have _ : Fact ξ'.IsPrimitive := ⟨hξ'⟩
  have hJ : RingHom.ker (P₀.tiltTheta p) ≤
      (Ideal.span {ξ'}).comap (WittVector.map (f.restrict _ _ hfplus)) := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span rfl
  have hsymm : Continuous (P₀.untiltTiltEquiv hF).symm :=
    (P₀.untiltTiltEquiv hF).toEquiv.continuous_symm_iff.mpr
      (P₀.isHomeomorph_untiltTiltEquiv hF).isOpenMap
  let φ : B →+* untilt p Q (Ideal.span {ξ'}) :=
    (untilt.map f hfplus hJ).comp ((P₀.untiltTiltEquiv hF).symm : B →+* _)
  have hφ : Continuous φ := (untilt.continuous_map f hf hfplus hJ).comp hsymm
  let e : uniformTilt p (untilt p Q (Ideal.span {ξ'})) ≃+* C := untilt.tiltEquiv
  have h1 (z : C) : uniformTilt.coeff p _ 0 (e.symm z) = untilt.sharp p Q (Ideal.span {ξ'}) z := by
    rw [← untilt.sharp_tiltEquiv]
    exact congrArg _ (e.apply_symm_apply z)
  -- both sides have the same sharp
  have h2 : ((uniformTilt.map (p := p) φ hφ : uniformTilt p B →+* _) : uniformTilt p B →* _) =
      e.symm.toMulEquiv.toMonoidHom.comp (f : uniformTilt p B →* C) := by
    refine uniformTilt.monoidHom_ext fun y ↦ Eq.trans ?_ (h1 (f y)).symm
    refine (uniformTilt.coeff_map φ hφ y 0).trans ?_
    simp only [φ, RingHom.comp_apply, RingHom.coe_coe, Pair.untiltTiltEquiv_symm_coeff_zero,
      untilt.map_sharp]
  exact ⟨untilt p Q (Ideal.span {ξ'}), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    untilt.isPerfectoidTateRing hξ', inferInstance, φ, hφ, e, untilt.isHomeomorph_tiltEquiv,
    fun x ↦ e.eq_symm_apply.mp (DFunLike.congr_fun h2 x)⟩

/-- A complete Hausdorff Tate ring with `p = 0` which is perfect, possibly zero, over the tilt of a
perfectoid Tate ring `B` is the tilt of a perfectoid Tate ring over `B`. -/
private theorem exists_untilt [IsPerfectoidTateRing p B] [IsTateRing (uniformTilt p B)]
    {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C] (hp : (p : C) = 0)
    [PerfectRing C p] {f : uniformTilt p B →+* C} (hf : Continuous f) :
    ∃ (D : Type u) (_ : CommRing D) (_ : UniformSpace D) (_ : IsUniformAddGroup D)
      (_ : IsTopologicalRing D) (_ : IsTateRing D) (_ : CompleteSpace D) (_ : T2Space D)
      (_ : IsUniform D) (_ : Fact (IsTopologicallyNilpotent (p : D)))
      (_ : IsPerfectoidTateRing p D) (_ : IsTateRing (uniformTilt p D)) (φ : B →+* D)
      (hφ : Continuous φ) (e : uniformTilt p D ≃+* C),
      IsHomeomorph e ∧ ∀ x, e (uniformTilt.map φ hφ x) = f x := by
  rcases subsingleton_or_nontrivial C with _ | _
  · -- the zero ring
    let φ : B →+* C :=
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_zero' := Subsingleton.elim _ _
        map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
    have hperf := isPerfectoidTateRing_of_subsingleton p C
    have _ := IsPerfectoidTateRing.isUniform p (R := C)
    have _ : Fact (IsTopologicallyNilpotent (p : C)) :=
      ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
    have hφ : Continuous φ := continuous_const
    let e : uniformTilt p C ≃+* C :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
    exact ⟨C, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hperf, RingHom.isTateRing_uniformTilt φ hφ, φ, hφ, e,
      ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _, fun U _ ↦ isOpen_discrete _,
        e.bijective⟩, fun _ ↦ Subsingleton.elim _ _⟩
  · have := f.domain_nontrivial
    have : Nontrivial B := by
      by_contra h
      have := not_nontrivial_iff_subsingleton.mp h
      exact not_subsingleton (uniformTilt p B) inferInstance
    have : CharP C p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
    exact exists_untilt_of_charP hf

section Topology

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- A subring of `A[1 / s]` containing the power-bounded elements of `A` and the fractions `t / s`
is a neighbourhood of zero. -/
private theorem subring_mem_nhds_zero (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {R : Subring S}
    (hR : ∀ a, IsPowerBounded a → algebraMap A S a ∈ R) (hT : ∀ t ∈ T, divBy t s ∈ R) :
    letI := P.locUniformSpace T s S hden
    (R : Set S) ∈ 𝓝 0 := by
  have _ := P.toNonarchimedeanRing
  have h := P.isOpen_locSubring T s S hden
  rw [← P.locUniformSpace_toTopologicalSpace T s S hden] at h
  let _ := P.locUniformSpace T s S hden
  exact Filter.mem_of_superset (h.mem_nhds (zero_mem _)) ((P.locSubring_le_iff T s S).mpr
    ⟨fun a ha ↦ hR a (mem_powerBoundedSubring.mp (P.le_powerBoundedSubring ha)), hT⟩)

/-- An element of a localization is power-bounded if and only if its image in a Tate ring isomorphic
to the completion is. -/
private theorem isPowerBounded_equiv_symm_coe_iff {S R : Type*} [CommRing S] [UniformSpace S]
    [IsUniformAddGroup S] [IsTopologicalRing S] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] [IsTateRing (Completion S)] {e : R ≃+* Completion S}
    (he : IsHomeomorph e) (s : S) : IsPowerBounded (e.symm s) ↔ IsPowerBounded s := by
  refine ⟨fun h ↦ isPowerBounded_of_isPowerBounded_completion_coe ?_, fun h ↦ ?_⟩
  · simpa using h.map_of_isTateRing (f := (e : R →+* Completion S)) he.continuous.continuousAt
  · exact (isPowerBounded_completion_coe_of_isPowerBounded h).map_of_isTateRing
      (f := (e.symm : Completion S →+* R))
      (e.toEquiv.continuous_symm_iff.mpr he.isOpenMap).continuousAt

end Topology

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
  rw [← uniformTilt.coeff_map φ hφ, ← uniformTilt.isUnit_iff_coeff_zero, ← hψ']
  exact (IsLocalization.Away.algebraMap_isUnit g).map ψ'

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
    isPowerBounded_equiv_symm_coe_iff he s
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
  have hψc : Continuous ψ := hG.comp (Completion.continuous_coe S)
  have hψ (b : B) : ψ (algebraMap B S b) = φ b := by
    have h := DFunLike.congr_fun hGφ b
    rwa [RingHom.comp_apply, P.toCompletionLoc_apply] at h
  have hind : IsInducing ψ := by
    refine isInducing_of_forall_isPowerBounded_uniformTilt hφ hψ hψ' hg hT hTspan ?_
      (fun f hf ↦ P.isPowerBounded_divBy_locUniformSpace _ _ S hden
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hf))) (fun A hA hfA ↦ ?_) ?_
      (fun A hA hfA ↦ ?_) hψc fun s ↦ (hψ'pb s).mp
    · have := P.continuousSMul_locUniformSpace _ _ S hden
      exact continuous_algebraMap B S
    · refine P.subring_mem_nhds_zero _ _ S hden hA fun t ht ↦ ?_
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
      exact hfA f hf
    · have := P'.continuousSMul_locUniformSpace T g S' hden'
      exact continuous_algebraMap (uniformTilt p B) S'
    · exact P'.subring_mem_nhds_zero T g S' hden' hA hfA
  have hdense : DenseRange ψ := denseRange_of_denseRange_uniformTilt g hφ hψ hψ' <|
    e.symm.surjective.denseRange.comp Completion.denseRange_coe hes
  have hhom : IsHomeomorph G := Completion.isHomeomorph_of_isUniformInducing_comp_coe hG
    (AddMonoidHom.isUniformInducing_of_isInducing hind) hdense
  exact ⟨RingEquiv.ofBijective G hhom.bijective, hhom, DFunLike.congr_fun hGφ⟩

end Untilt

section Sharp

variable [IsPerfectoidTateRing p B]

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
    (hg : IsPowerBounded g) (hT : ∀ f ∈ T, IsPowerBounded f)
    (hTspan : Ideal.span (T : Set (uniformTilt p B)) = ⊤) :
    letI := P.locUniformSpace _ _ S hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ S hden
    letI := P.isTopologicalRing_locUniformSpace _ _ S hden
    letI := P'.locUniformSpace T g S' hden'
    letI := P'.isUniformAddGroup_locUniformSpace T g S' hden'
    letI := P'.isTopologicalRing_locUniformSpace T g S' hden'
    ∃ (D : Type u) (_ : CommRing D) (_ : UniformSpace D) (_ : IsUniformAddGroup D)
      (_ : IsTopologicalRing D) (_ : IsTateRing D) (_ : CompleteSpace D) (_ : T2Space D)
      (_ : IsUniform D) (_ : Fact (IsTopologicallyNilpotent (p : D)))
      (_ : IsPerfectoidTateRing p D) (φ : B →+* D) (hφ : Continuous φ)
      (e : uniformTilt p D ≃+* Completion S') (E : Completion S ≃+* D),
      IsHomeomorph e ∧ IsHomeomorph E ∧
        (∀ x, e (uniformTilt.map φ hφ x) = P'.toCompletionLoc T g S' hden' x) ∧
          ∀ b, E (P.toCompletionLoc _ _ S hden b) = φ b := by
  have _ := RingHom.isTateRing_uniformTilt (p := p) (RingHom.id B) continuous_id
  let _ := P.locUniformSpace _ _ S hden
  have _ := P.isUniformAddGroup_locUniformSpace _ _ S hden
  have _ := P.isTopologicalRing_locUniformSpace _ _ S hden
  let _ := P'.locUniformSpace T g S' hden'
  have _ := P'.isUniformAddGroup_locUniformSpace T g S' hden'
  have _ := P'.isTopologicalRing_locUniformSpace T g S' hden'
  have _ := P'.isTateRing_completion_locTopology_of_isTateRing T g S' hden'
  let ρ := P'.toCompletionLoc T g S' hden'
  have hp0 : (p : uniformTilt p B) = 0 := by
    rcases subsingleton_or_nontrivial B with _ | _
    · exact Subsingleton.elim _ _
    · exact CharP.cast_eq_zero _ p
  have hp : (p : Completion S') = 0 := by rw [← map_natCast ρ, hp0, map_zero]
  have := P'.perfectRing_completion_locTopology T g S' hden' hp0
  obtain ⟨D, _, _, _, _, _, _, _, _, _, hD, _, φ, hφ, e, he, heφ⟩ :=
    exists_untilt hp (P'.continuous_toCompletionLoc T g S' hden')
  obtain ⟨E, hE, hEφ⟩ :=
    P.exists_ringEquiv_of_tilt_equiv P' S hden S' hden' hg hT hTspan hφ e he heφ
  exact ⟨D, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hD, φ, hφ, e, E, he, hE, heφ, hEφ⟩

open scoped Classical in
/-- **The completed localization of a perfectoid Tate ring at sharps is perfectoid.** Let `T` be a
finite set of power-bounded elements generating the unit ideal of the tilt `B♭` of a perfectoid Tate
ring `B`, and let `g` be a power-bounded element of `B♭`. Then `B⟨T♯ / g♯⟩` is a perfectoid Tate
ring. -/
theorem isPerfectoidTateRing_completion_locTopology_image_coeff_zero (P : PairOfDefinition B)
    {T : Finset (uniformTilt p B)} {g : uniformTilt p B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away (uniformTilt.coeff p B 0 g) S]
    (hden : HasDenominatorPower P (T.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S)
    (hg : IsPowerBounded g) (hT : ∀ f ∈ T, IsPowerBounded f)
    (hTspan : Ideal.span (T : Set (uniformTilt p B)) = ⊤) :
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
  have hden' : HasDenominatorPower P' T g (Localization.Away g) :=
    P'.hasDenominatorPower_of_isOpen_span _ _ _ (by rw [hTspan]; exact isOpen_univ)
  obtain ⟨D, _, _, _, _, _, _, _, _, _, _, -, -, -, E, -, hE, -⟩ :=
    P.exists_perfectoid_ringEquiv P' S hden _ hden' hg hT hTspan
  exact .of_ringEquiv E.symm (E.toEquiv.continuous_symm_iff.mpr hE.isOpenMap) hE.continuous

open scoped Classical in
/-- **The tilt of a rational localization of a perfectoid Tate ring is the rational localization of
the tilt.** Let `T` be a finite set of power-bounded elements generating the unit ideal of the tilt
`B♭` of a perfectoid Tate ring `B`, and let `g` be a power-bounded element of `B♭`. There is a
unique ring isomorphism from the tilt of `B⟨T♯ / g♯⟩` to `B♭⟨T / g⟩` which is a homeomorphism and is
compatible with the structure maps from `B♭`. -/
theorem existsUnique_ringEquiv_uniformTilt_completion_locTopology (P : PairOfDefinition B)
    (P' : PairOfDefinition (uniformTilt p B)) {T : Finset (uniformTilt p B)} {g : uniformTilt p B}
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away (uniformTilt.coeff p B 0 g) S]
    (hden : HasDenominatorPower P (T.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S)
    (S' : Type*) [CommRing S'] [Algebra (uniformTilt p B) S'] [IsLocalization.Away g S']
    (hden' : HasDenominatorPower P' T g S')
    (hg : IsPowerBounded g) (hT : ∀ f ∈ T, IsPowerBounded f)
    (hTspan : Ideal.span (T : Set (uniformTilt p B)) = ⊤) :
    letI := P.locUniformSpace _ _ S hden
    letI := P.isUniformAddGroup_locUniformSpace _ _ S hden
    letI := P.isTopologicalRing_locUniformSpace _ _ S hden
    letI := P.isTateRing_completion_locTopology_of_isTateRing _ _ S hden
    letI := P'.locUniformSpace T g S' hden'
    letI := P'.isUniformAddGroup_locUniformSpace T g S' hden'
    letI := P'.isTopologicalRing_locUniformSpace T g S' hden'
    letI := P.isPerfectoidTateRing_completion_locTopology_image_coeff_zero S hden hg hT hTspan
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
  have _ := P.isPerfectoidTateRing_completion_locTopology_image_coeff_zero S hden hg hT hTspan
  have _ := IsPerfectoidTateRing.isUniform p (R := Completion S)
  have _ : Fact (IsTopologicallyNilpotent (p : Completion S)) :=
    ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  have _ := RingHom.isTateRing_uniformTilt (p := p) (RingHom.id B) continuous_id
  obtain ⟨D, _, _, _, _, _, _, _, _, _, _, φ, hφ, e, E, he, hE, heφ, hEφ⟩ :=
    P.exists_perfectoid_ringEquiv P' S hden S' hden' hg hT hTspan
  have hE' : Continuous E.symm := E.toEquiv.continuous_symm_iff.mpr hE.isOpenMap
  -- the tilt of the isomorphism `B⟨T♯ / g♯⟩ ≃ D`
  let t := E.uniformTilt (p := p) hE.continuous hE'
  have he₀ : IsHomeomorph (t.trans e) :=
    he.comp (E.isHomeomorph_uniformTilt hE.continuous hE')
  have h₀ (x : uniformTilt p B) : t.trans e (uniformTilt.map (P.toCompletionLoc _ _ S hden)
      (P.continuous_toCompletionLoc _ _ S hden) x) = P'.toCompletionLoc T g S' hden' x := by
    rw [← heφ]
    refine congrArg e (uniformTilt.ext fun n ↦ ?_)
    refine (E.coeff_uniformTilt hE.continuous hE' _ n).trans ?_
    rw [uniformTilt.coeff_map, uniformTilt.coeff_map]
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
