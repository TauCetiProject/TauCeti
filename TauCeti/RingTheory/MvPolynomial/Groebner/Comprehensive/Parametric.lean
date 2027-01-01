/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Gluing
public import TauCeti.RingTheory.MvPolynomial.Quotient.Fiber.BasicCondition
import TauCeti.Algebra.MvPolynomial.Map
import TauCeti.RingTheory.Spectrum.Prime.RingHom

/-!
# Parametric reduced Gröbner bases on locally closed sets

Let `a` be the vanishing ideal of a set `S` of primes of `A`. If `S` is parametric for an
ideal `I` of `A[σ]` with leading exponents `D`, then for every `p ∈ S` there is an `s ∈ A`
such that `p ∈ V(a) ∩ D(s) ⊆ S`. Over the coordinate ring of this basic chart,
`(A ⧸ a)[1/s]`, the extension of `I` has a reduced monic Gröbner basis with leading exponents
`D`. This is the basic-chart description of a family with regular coefficients in Michael
Wibmer, *Gröbner bases for families of affine or projective schemes* (arXiv:math/0608019v1),
Definition 1 and Theorems 2–3.

One can evaluate this local family over a nonempty reduced affine test scheme mapping into
the set, even when its image meets several charts. Pull back the charts
to a principal-open cover and use `MonomialOrder.exists_isReducedGroebnerBasis_of_span_eq_top`
to glue. Uniqueness forces agreement on overlaps. More generally the test ring may have
nilpotents if the coefficient map kills the vanishing ideal of the set.
-/

public section

namespace MonomialOrder

open MvPolynomial PrimeSpectrum TauCeti

variable {σ A : Type*} [CommRing A]

/-- A set of primes is parametric with leading exponents `D` if each point has a basic
neighbourhood in the reduced closure contained in the set and carrying a reduced monic
basis with those leading exponents. The empty set is allowed for restrictions. -/
def IsParametric (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ A))
    (S : Set (PrimeSpectrum A)) (D : Set (σ →₀ ℕ)) : Prop :=
  ∀ p ∈ S, ∃ c : BasicCondition A, c.equations = vanishingIdeal S ∧
    p ∈ c.carrier ∧ c.carrier ⊆ S ∧ ∃ G : Set (MvPolynomial σ c.coordinateRing),
      m.IsReducedGroebnerBasis G (I.map (map c.coefficientMap)) ∧ m.degree '' G = D

variable {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ A)}
  {S T : Set (PrimeSpectrum A)} {D : Set (σ →₀ ℕ)}

/-- Unfold parametricity into the pointwise basic-chart condition. -/
theorem isParametric_iff :
    m.IsParametric I S D ↔ ∀ p ∈ S, ∃ c : BasicCondition A, c.equations = vanishingIdeal S ∧
      p ∈ c.carrier ∧ c.carrier ⊆ S ∧ ∃ G : Set (MvPolynomial σ c.coordinateRing),
        m.IsReducedGroebnerBasis G (I.map (map c.coefficientMap)) ∧ m.degree '' G = D :=
  (Iff.rfl)

private theorem carrier_eq_closure_inter_basicOpen {c : BasicCondition A}
    (hc : c.equations = vanishingIdeal S) :
    c.carrier = closure S ∩ (basicOpen c.inequation : Set (PrimeSpectrum A)) := by
  rw [← zeroLocus_vanishingIdeal_eq_closure, ← hc]
  ext p
  simp only [BasicCondition.mem_carrier, Set.mem_inter_iff, mem_zeroLocus,
    SetLike.coe_subset_coe, SetLike.mem_coe, mem_basicOpen]

/-- A parametric set is open in its closure. -/
theorem IsParametric.isLocallyClosed (h : m.IsParametric I S D) : IsLocallyClosed S := by
  refine isLocallyClosed_iff_isLocallyClosedAt.2 fun p hp ↦ ?_
  obtain ⟨c, hc, hpc, hsub, -⟩ := h p hp
  rw [carrier_eq_closure_inter_basicOpen hc] at hpc hsub
  exact isLocallyClosedAt_iff_exists_inter_closure_subset.2
    ⟨_, (basicOpen c.inequation).isOpen.mem_nhds hpc.2, fun _ hq ↦ hsub ⟨hq.2, hq.1⟩⟩

variable {B : Type*} [CommRing B]

/-- Pull a local basis back to the principal open where its denominator is invertible. -/
private theorem IsParametric.exists_away (h : m.IsParametric I S D)
    (φ : A →+* B) (hφ : vanishingIdeal S ≤ RingHom.ker φ)
    (q : PrimeSpectrum B) (hq : comap φ q ∈ S) :
    ∃ b : B, b ∉ q.asIdeal ∧ Nontrivial (Localization.Away b) ∧
      ∃ G : Set (MvPolynomial σ (Localization.Away b)),
      m.IsReducedGroebnerBasis G
        ((I.map (map φ)).map (map (algebraMap B (Localization.Away b)))) ∧
        m.degree '' G = D := by
  obtain ⟨c, hc, hqc, -, H, hH, hD⟩ := h _ hq
  let b := φ c.inequation
  have hb : b ∉ q.asIdeal := fun hb ↦
    (BasicCondition.mem_carrier.1 hqc).2 (Ideal.mem_comap.2 hb)
  let ρ := algebraMap B (Localization.Away b)
  have hnt : Nontrivial (Localization.Away b) :=
    (IsLocalization.Away.lift b (g := algebraMap B q.asIdeal.ResidueField)
      (isUnit_iff_ne_zero.2 fun hz ↦ hb (Ideal.algebraMap_residueField_eq_zero.1 hz))
      (S := Localization.Away b)).domain_nontrivial
  have hz : ∀ a ∈ c.equations, ρ.comp φ a = 0 := by
    intro a ha
    rw [RingHom.comp_apply, RingHom.mem_ker.1 (hφ (hc ▸ ha)), map_zero]
  have hu : IsUnit (ρ.comp φ c.inequation) := IsLocalization.Away.algebraMap_isUnit b
  let ψ := c.lift (ρ.comp φ) hz hu
  refine ⟨b, hb, hnt, _, ?_, (hH.image_degree_eq_of_map ψ (hH.map ψ)).trans hD⟩
  have he : (I.map (map c.coefficientMap)).map (map ψ) = (I.map (map φ)).map (map ρ) := by
    rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (I.map ·) (RingHom.ext fun f ↦
      (map_map_of_comp_eq (c.lift_comp_coefficientMap _ hz hu) f).trans (map_map ..).symm)
  rw [← he]
  exact hH.map ψ

/-- **Affine gluing.** A coefficient map into a nonzero ring whose spectrum lands in the
parametric set and which kills its vanishing ideal induces a unique reduced monic basis
with the prescribed leading exponents. -/
theorem IsParametric.existsUnique_isReducedGroebnerBasis_map_of_le_ker
    (h : m.IsParametric I S D) (φ : A →+* B) [Nontrivial B]
    (hs : Set.range (comap φ) ⊆ S) (hφ : vanishingIdeal S ≤ RingHom.ker φ) :
    ∃! G, m.IsReducedGroebnerBasis G (I.map (map φ)) ∧ m.degree '' G = D := by
  choose b hb hnt G hG hD using fun q ↦ h.exists_away φ hφ q (hs ⟨q, rfl⟩)
  have htop : Ideal.span (Set.range b) = ⊤ := by
    refine iSup_basicOpen_eq_top_iff.1 (top_unique fun q _ ↦ ?_)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨q, (mem_basicOpen _ _).2 (hb q)⟩
  obtain ⟨H, hH, -⟩ := exists_isReducedGroebnerBasis_of_span_eq_top
    (G := G) htop (fun i _ ↦ hG i) (fun i _ ↦ hD i)
  refine ⟨H, ⟨hH, ?_⟩, fun K hK ↦ hK.1.eq hH⟩
  obtain ⟨q⟩ := nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial B)
  have := hnt q
  exact (hH.image_degree_eq_of_map _ (hG q)).symm.trans (hD q)

/-- Let `B` be a nonzero reduced ring. If the image of `Spec B` under the map induced by
`φ : A →+* B` lies in the parametric set `S`, then the extension of `I` to `B[σ]` has a
unique reduced monic Gröbner basis with leading exponents `D`. -/
theorem IsParametric.existsUnique_isReducedGroebnerBasis_map
    (h : m.IsParametric I S D) (φ : A →+* B) [Nontrivial B] [IsReduced B]
    (hs : Set.range (comap φ) ⊆ S) :
    ∃! G, m.IsReducedGroebnerBasis G (I.map (map φ)) ∧ m.degree '' G = D := by
  apply h.existsUnique_isReducedGroebnerBasis_map_of_le_ker φ hs
  have hle := vanishingIdeal_anti_mono hs
  rw [vanishingIdeal_range_comap, RingHom.ker_eq_comap_bot, ← Ideal.comap_radical,
    Ideal.isRadical_bot.radical] at hle
  exact hle

/-- **Chart criterion.** On a locally closed set it is equivalent to require a reduced basis
with the same leading exponents on every nonempty reduced basic subchart. -/
theorem isParametric_iff_forall_basicCondition :
    m.IsParametric I S D ↔ IsLocallyClosed S ∧
      ∀ c : BasicCondition A, IsReduced c.coordinateRing → c.carrier.Nonempty → c.carrier ⊆ S →
        ∃! G, m.IsReducedGroebnerBasis G (I.map (map c.coefficientMap)) ∧ m.degree '' G = D := by
  constructor
  · refine fun h ↦ ⟨h.isLocallyClosed, fun c hc hne hs ↦ ?_⟩
    obtain ⟨p, hp⟩ := hne
    have := (c.toResidueField p hp).domain_nontrivial
    exact h.existsUnique_isReducedGroebnerBasis_map c.coefficientMap
      (by rwa [c.range_comap_coefficientMap])
  · rintro ⟨hS, h⟩
    refine isParametric_iff.2 fun p hp ↦ ?_
    obtain ⟨U, hU, hsub⟩ := isLocallyClosedAt_iff_exists_inter_closure_subset.1
      (isLocallyClosed_iff_isLocallyClosedAt.1 hS p hp)
    obtain ⟨_, ⟨s, rfl⟩, hps, hs⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.1 hU
    let c : BasicCondition A := ⟨vanishingIdeal S, s⟩
    have he := carrier_eq_closure_inter_basicOpen (c := c) (S := S) rfl
    have hpc : p ∈ c.carrier := he.symm ▸ ⟨subset_closure hp, hps⟩
    have hc : c.carrier ⊆ S := by
      rw [he, Set.inter_comm]
      exact (Set.inter_subset_inter_left _ hs).trans hsub
    have hr := c.isReduced_coordinateRing (isRadical_vanishingIdeal S)
    exact ⟨c, rfl, hpc, hc, (h c hr ⟨p, hpc⟩ hc).exists⟩

/-- Parametric bases restrict to locally closed subsets with the same leading exponents. -/
theorem IsParametric.mono (h : m.IsParametric I S D) (hT : IsLocallyClosed T) (ht : T ⊆ S) :
    m.IsParametric I T D := by
  rw [isParametric_iff_forall_basicCondition] at h ⊢
  exact ⟨hT, fun c hc hne hs ↦ h.2 c hc hne (hs.trans ht)⟩

/-- At a field-valued point `φ : A →+* K` whose kernel lies in the parametric set `S`,
the extension of `I` to `K[σ]` has a unique reduced monic Gröbner basis with leading
exponents `D`, even when `K` is larger than the residue field. -/
theorem IsParametric.existsUnique_isReducedGroebnerBasis_of_ker_mem
    (h : m.IsParametric I S D) {K : Type*} [Field K] (φ : A →+* K)
    (hp : (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈ S) :
    ∃! G, m.IsReducedGroebnerBasis G (I.map (map φ)) ∧ m.degree '' G = D := by
  apply h.existsUnique_isReducedGroebnerBasis_map φ
  rintro _ ⟨q, rfl⟩
  have he : comap φ q = ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ :=
    PrimeSpectrum.ext (comap_asIdeal_eq_ker φ q)
  rwa [he]

/-- The leading exponents on a parametric set can be read off from any one fibre. -/
theorem IsParametric.eq_minimal (h : m.IsParametric I S D) {p : PrimeSpectrum A} (hp : p ∈ S) :
    D = {e | Minimal (· ∉ m.standardMonomials (I.fiberIdeal p)) e} := by
  obtain ⟨c, -, hpc, -, G, hG, hD⟩ := h _ hp
  rw [BasicCondition.fiberIdeal_eq_map_toResidueField hpc]
  have hmap := hG.map (c.toResidueField p hpc)
  rw [← hmap.image_degree_eq_minimal, hG.image_degree_eq_of_map _ hmap, hD]

/-- A set is quasi-compact and parametric exactly when it has a finite cover by basic charts
in its reduced closure carrying reduced bases with the prescribed leading exponents. -/
theorem isCompact_and_isParametric_iff_exists_finset_basicCondition :
    IsCompact S ∧ m.IsParametric I S D ↔
    ∃ t : Finset (BasicCondition A), S = ⋃ c ∈ t, c.carrier ∧
      ∀ c ∈ t, c.equations = vanishingIdeal S ∧
        ∃ G, m.IsReducedGroebnerBasis G (I.map (map c.coefficientMap)) ∧ m.degree '' G = D := by
  classical
  constructor
  · rintro ⟨hs, h⟩
    choose c hc hp hsub hG using fun p : S ↦ isParametric_iff.1 h p p.property
    have hopen (p : S) : (p : PrimeSpectrum A) ∈ basicOpen (c p).inequation := by
      have hpc := hp p
      rw [carrier_eq_closure_inter_basicOpen (hc p)] at hpc
      exact hpc.2
    obtain ⟨t, ht⟩ := hs.elim_finite_subcover
      (fun p ↦ (basicOpen (c p).inequation : Set (PrimeSpectrum A)))
      (fun p ↦ (basicOpen _).isOpen) (fun p hps ↦
        Set.mem_iUnion.2 ⟨⟨p, hps⟩, hopen ⟨p, hps⟩⟩)
    refine ⟨t.image c, Set.Subset.antisymm ?_ ?_, ?_⟩
    · intro p hps
      obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (ht hps)
      refine Set.mem_iUnion₂.2 ⟨c q, Finset.mem_image_of_mem c hq, ?_⟩
      rw [carrier_eq_closure_inter_basicOpen (hc q)]
      exact ⟨subset_closure hps, hpq⟩
    · refine Set.iUnion₂_subset fun d hd ↦ ?_
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hd
      exact hsub q
    · intro d hd
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨hc q, hG q⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨?_, isParametric_iff.2 fun p hp ↦ ?_⟩
    · rw [ht]
      refine t.isCompact_biUnion fun c _ ↦ ?_
      rw [← c.range_comap_coefficientMap]
      exact isCompact_range (continuous_comap _)
    obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht ▸ hp : p ∈ ⋃ c ∈ t, c.carrier)
    refine ⟨c, (h c hc).1, hpc, ?_, (h c hc).2⟩
    rw [ht]
    exact fun q hq ↦ Set.mem_iUnion₂.2 ⟨c, hc, hq⟩

end MonomialOrder
