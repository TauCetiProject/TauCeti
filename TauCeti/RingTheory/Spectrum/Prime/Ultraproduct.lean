/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Compactification.StoneCech
public import TauCeti.RingTheory.Localization.Ultraproduct

/-!
# Ultraproduct fibres of product spectra

A prime of a product ring selects an ultrafilter on the index set by testing the idempotents
of subsets. The fibre over each ultrafilter is the spectrum of the corresponding ultraproduct,
realized by localization at tuples eventually equal to one. For domains these fibres are
connected components, so one can study the components of a product of valuation rings
using the valuation rings obtained by ultraproducts.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Remark 3.16 and Construction 3.17.
-/

public section

open Filter

namespace PrimeSpectrum

variable {ι : Type*} {B : ι → Type*} [∀ i, CommSemiring (B i)]

/-- The ultrafilter attached to a prime of a product. A subset belongs to it if its
characteristic idempotent survives modulo the prime. -/
noncomputable def piUltrafilter (p : PrimeSpectrum (∀ i, B i)) : Ultrafilter ι := by
  classical
  let e (s : Set ι) := s.piecewise (1 : ∀ i, B i) 0
  have mul (s t : Set ι) : e s * e t = e (s ∩ t) := by
    funext i
    by_cases h : i ∈ s <;> simp [e, Set.piecewise, h]
  refine Ultrafilter.ofComplNotMemIff
    { sets := {s | e s ∉ p.asIdeal}
      univ_sets := by simpa [e] using p.isPrime.one_notMem
      sets_of_superset := fun {s t} hs hst ht ↦ hs ?_
      inter_sets := fun {s t} hs ht h ↦ ?_ } ?_
  · simpa only [mul, Set.inter_eq_self_of_subset_left hst] using p.asIdeal.mul_mem_left (e s) ht
  · rw [← mul] at h
    exact (p.isPrime.mem_or_mem h).elim hs ht
  · intro s
    suffices e sᶜ ∈ p.asIdeal ↔ e s ∉ p.asIdeal by
      exact not_not.trans this
    constructor
    · intro hc hs
      have add : e s + e sᶜ = 1 := by
        simp [e, Set.piecewise_compl, ← Set.piecewise_add]
      exact p.isPrime.one_notMem (add ▸ p.asIdeal.add_mem hs hc)
    · intro hs
      exact (p.isPrime.mem_or_mem (x := e s) (y := e sᶜ)
        (by rw [mul]; simp [e])).resolve_left hs

/-- Membership in the ultrafilter is detected by the basic open of an idempotent. -/
@[simp]
theorem mem_piUltrafilter_iff (p : PrimeSpectrum (∀ i, B i)) (s : Set ι)
    [d : DecidablePred (· ∈ s)] :
    s ∈ p.piUltrafilter ↔ s.piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal := by
  rw [Subsingleton.elim d (fun i ↦ Classical.propDecidable (i ∈ s))]
  -- Ultrafilter.ofComplNotMemIff keeps the supplied filter's sets definitionally.
  exact Iff.rfl

/-- The projection to the Stone–Čech compactification of the discrete index set is continuous. -/
@[fun_prop]
theorem continuous_piUltrafilter : Continuous (piUltrafilter (B := B)) := by
  classical
  apply ultrafilterBasis_is_basis.continuous_iff.mpr
  rintro _ ⟨s, rfl⟩
  have h : (piUltrafilter (B := B)) ⁻¹' {u : Ultrafilter ι | s ∈ u} =
      basicOpen (s.piecewise (1 : ∀ i, B i) 0) := by
    ext p
    exact mem_piUltrafilter_iff p s
  rw [h]
  exact (basicOpen _).isOpen

/-- A coordinatewise ring map preserves the ultrafilter of a prime under contraction. -/
@[simp]
theorem piUltrafilter_comap_pi {C : ι → Type*} [∀ i, CommSemiring (C i)]
    (f : ∀ i, B i →+* C i) (p : PrimeSpectrum (∀ i, C i)) :
    (comap (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom B i)) p).piUltrafilter =
      p.piUltrafilter := by
  classical
  apply Ultrafilter.ext
  intro s
  rw [mem_piUltrafilter_iff, mem_piUltrafilter_iff, comap_asIdeal, Ideal.mem_comap]
  apply not_congr
  apply Iff.of_eq
  apply congrArg (· ∈ p.asIdeal)
  funext i
  simp [Set.piecewise, apply_ite (f i)]

/-- The spectrum of the ultraproduct embeds with image the fibre over the ultrafilter.
Together with `localization_comap_isEmbedding` this identifies the subspace topology. -/
theorem range_comap_eventuallyOne (U : Ultrafilter ι) (L : Type*) [CommSemiring L]
    [Algebra (∀ i, B i) L] [IsLocalization (Submonoid.eventuallyOne (U : Filter ι) B) L] :
    Set.range (comap (algebraMap (∀ i, B i) L)) =
      {p : PrimeSpectrum (∀ i, B i) | p.piUltrafilter = U} := by
  classical
  rw [localization_comap_range L (Submonoid.eventuallyOne (U : Filter ι) B)]
  ext p
  simp only [Set.mem_ofPred_eq, Set.disjoint_left]
  constructor
  · intro h
    apply Ultrafilter.eq_of_le
    intro s hs
    rw [Ultrafilter.mem_coe, mem_piUltrafilter_iff]
    apply h
    exact (Submonoid.mem_eventuallyOne _ _).mpr
      (Filter.mem_of_superset hs fun i hi ↦ by simp [Set.piecewise, hi])
  · intro h x hx hp
    let s := {i | x i = 1}
    have hs : s ∈ p.piUltrafilter := h.symm ▸ (Submonoid.mem_eventuallyOne _ _).mp hx
    have mul : s.piecewise (1 : ∀ i, B i) 0 * x = s.piecewise (1 : ∀ i, B i) 0 := by
      funext i
      simp +contextual [s, Set.piecewise, ite_mul]
    exact (mem_piUltrafilter_iff p s).mp hs (mul ▸ p.asIdeal.mul_mem_left _ hp)

/-- The fibre over a principal ultrafilter is the image of the corresponding factor
under the embedding induced by evaluation. -/
theorem range_comap_evalRingHom (i : ι) :
    Set.range (comap (Pi.evalRingHom B i)) =
      {p : PrimeSpectrum (∀ i, B i) | p.piUltrafilter = pure i} := by
  let _ := (Pi.evalRingHom B i).toAlgebra
  have : IsLocalization (Submonoid.eventuallyOne ((pure i : Ultrafilter ι) : Filter ι) B) (B i) :=
    by simpa only [Ultrafilter.coe_pure] using IsLocalization.eventuallyOne_pure (B := B) i
  exact range_comap_eventuallyOne (B := B) (pure i) (B i)

/-- A prime contracted from the ultraproduct lies over the defining ultrafilter. -/
@[simp]
theorem piUltrafilter_comap_eventuallyOne {U : Ultrafilter ι}
    (p : PrimeSpectrum (Localization (Submonoid.eventuallyOne (U : Filter ι) B))) :
    (comap (algebraMap (∀ i, B i)
      (Localization (Submonoid.eventuallyOne (U : Filter ι) B))) p).piUltrafilter = U :=
  (range_comap_eventuallyOne (B := B) U _).le ⟨p, rfl⟩

/-- A prime contracted from a single factor selects the principal ultrafilter. -/
@[simp]
theorem piUltrafilter_comap_evalRingHom (i : ι) (p : PrimeSpectrum (B i)) :
    (comap (Pi.evalRingHom B i) p).piUltrafilter = pure i :=
  (range_comap_evalRingHom (B := B) i).le ⟨p, rfl⟩

/-- Every ultrafilter occurs precisely when all factors are nontrivial. -/
theorem piUltrafilter_surjective_iff :
    Function.Surjective (piUltrafilter (B := B)) ↔ ∀ i, Nontrivial (B i) := by
  constructor
  · intro h i
    obtain ⟨p, hp⟩ := h (pure i)
    have hp' : p ∈ Set.range (comap (Pi.evalRingHom B i)) := by
      rw [range_comap_evalRingHom]
      exact hp
    obtain ⟨q, _⟩ := hp'
    exact nonempty_iff_nontrivial.mp ⟨q⟩
  · intro h U
    obtain ⟨p⟩ := (inferInstance :
      Nonempty (PrimeSpectrum (Localization (Submonoid.eventuallyOne (U : Filter ι) B))))
    exact ⟨_, piUltrafilter_comap_eventuallyOne p⟩

/-- For a product of domains, the connected component through a prime consists exactly
of the primes selecting the same ultrafilter. -/
theorem connectedComponent_eq_fiber_piUltrafilter [∀ i, IsDomain (B i)]
    (p : PrimeSpectrum (∀ i, B i)) :
    connectedComponent p = {q : PrimeSpectrum (∀ i, B i) | q.piUltrafilter = p.piUltrafilter} := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_) ?_
  · exact continuous_piUltrafilter.image_eq_of_connectedComponent_eq q p
      (connectedComponent_eq hq).symm
  · let L := Localization (Submonoid.eventuallyOne (p.piUltrafilter : Filter ι) B)
    have hr := range_comap_eventuallyOne (B := B) p.piUltrafilter L
    rw [← hr]
    exact (isPreconnected_range (continuous_comap _)).subset_connectedComponent (by rw [hr]; rfl)

end PrimeSpectrum
