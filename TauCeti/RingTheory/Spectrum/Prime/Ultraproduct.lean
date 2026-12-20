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

/-- Restricting a tuple to a set and extending by zero avoids the prime exactly when
both the characteristic idempotent and the tuple avoid it. -/
theorem piecewise_zero_notMem_asIdeal_iff (p : PrimeSpectrum (∀ i, B i)) (s : Set ι)
    [DecidablePred (· ∈ s)] (x : ∀ i, B i) :
    s.piecewise x 0 ∉ p.asIdeal ↔ s.piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal ∧ x ∉ p.asIdeal := by
  have mul : s.piecewise (1 : ∀ i, B i) 0 * x = s.piecewise x 0 := by
    simpa using (s.piecewise_mul 1 x 0 x).symm
  rw [← mul, p.isPrime.mul_mem_iff_mem_or_mem, not_or]

/-- A tuple equal to one on the support of a characteristic idempotent outside the prime
is itself outside the prime. -/
theorem notMem_asIdeal_of_piecewise_notMem (p : PrimeSpectrum (∀ i, B i)) {s : Set ι}
    [DecidablePred (· ∈ s)] (hs : s.piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal)
    {x : ∀ i, B i} (hx : ∀ i ∈ s, x i = 1) : x ∉ p.asIdeal := by
  refine ((p.piecewise_zero_notMem_asIdeal_iff s x).mp ?_).2
  suffices s.piecewise x 0 = s.piecewise (1 : ∀ i, B i) 0 by rwa [this]
  funext i
  by_cases hi : i ∈ s
  · simp [Set.piecewise, hi, hx i hi]
  · simp [Set.piecewise, hi]

/-- The idempotent of an intersection survives modulo the prime exactly when both
characteristic idempotents do. -/
theorem piecewise_inter_notMem_asIdeal_iff (p : PrimeSpectrum (∀ i, B i)) (s t : Set ι)
    [DecidablePred (· ∈ s)] [DecidablePred (· ∈ t)] [d : DecidablePred (· ∈ s ∩ t)] :
    (s ∩ t).piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal ↔
      s.piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal ∧ t.piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal := by
  rw [← p.piecewise_zero_notMem_asIdeal_iff]
  suffices (s ∩ t).piecewise (1 : ∀ i, B i) 0 =
      s.piecewise (t.piecewise (1 : ∀ i, B i) 0) 0 by rw [this]
  funext i
  by_cases h : i ∈ s <;> simp [Set.piecewise, h]

open Classical in
private noncomputable def piFilter (p : PrimeSpectrum (∀ i, B i)) : Filter ι where
  sets := {s | s.piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal}
  univ_sets := by simpa using p.isPrime.one_notMem
  sets_of_superset := fun {s t} hs hst ↦
    p.notMem_asIdeal_of_piecewise_notMem (s := s) hs fun i hi ↦
      Set.piecewise_eq_of_mem t _ _ (hst hi)
  inter_sets := fun {s t} hs ht ↦ by
    apply (p.piecewise_inter_notMem_asIdeal_iff s t
      (d := fun i ↦ Classical.propDecidable (i ∈ s ∩ t))).mpr ⟨hs, ht⟩

private theorem mem_piFilter_iff (p : PrimeSpectrum (∀ i, B i)) (s : Set ι)
    [d : DecidablePred (· ∈ s)] :
    s ∈ p.piFilter ↔ s.piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal := by
  rw [Subsingleton.elim d (fun i ↦ Classical.propDecidable (i ∈ s))]
  simp only [piFilter, Filter.mem_mk, Set.mem_ofPred_eq]

private theorem compl_notMem_piFilter_iff (p : PrimeSpectrum (∀ i, B i)) (s : Set ι) :
    sᶜ ∉ p.piFilter ↔ s ∈ p.piFilter := by
  classical
  constructor
  · rw [mem_piFilter_iff, mem_piFilter_iff, not_not]
    intro hc hs
    apply p.isPrime.one_notMem
    simpa [Set.piecewise_compl, ← Set.piecewise_add] using p.asIdeal.add_mem hs hc
  · intro hs hc
    have h := inter_mem hs hc
    rw [Set.inter_compl_self, mem_piFilter_iff] at h
    simp at h

/-- The ultrafilter attached to a prime of a product. A subset belongs to it if its
characteristic idempotent survives modulo the prime. -/
noncomputable def piUltrafilter (p : PrimeSpectrum (∀ i, B i)) : Ultrafilter ι :=
  Ultrafilter.ofComplNotMemIff p.piFilter p.compl_notMem_piFilter_iff

/-- Membership in the ultrafilter is detected by the basic open of an idempotent. -/
@[simp]
theorem mem_piUltrafilter_iff (p : PrimeSpectrum (∀ i, B i)) (s : Set ι)
    [DecidablePred (· ∈ s)] :
    s ∈ p.piUltrafilter ↔ s.piecewise (1 : ∀ i, B i) 0 ∉ p.asIdeal :=
  Ultrafilter.mem_coe.symm.trans (p.mem_piFilter_iff s)

/-- The projection to the Stone–Čech compactification of the discrete index set is continuous. -/
@[fun_prop]
theorem continuous_piUltrafilter : Continuous (piUltrafilter (B := B)) := by
  classical
  apply ultrafilterBasis_is_basis.continuous_iff.mpr
  rintro _ ⟨s, rfl⟩
  have h : (piUltrafilter (B := B)) ⁻¹' {u : Ultrafilter ι | s ∈ u} =
      basicOpen (s.piecewise (1 : ∀ i, B i) 0) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe, mem_basicOpen,
      mem_piUltrafilter_iff]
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
  have map : (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom B i))
      (s.piecewise 1 0) = s.piecewise (1 : ∀ i, C i) 0 := by
    funext i
    simpa [RingHom.pi_apply] using! (s.apply_piecewise (1 : ∀ i, B i) 0
      (fun j ↦ f j) (x := i))
  rw [map]

/-- Contraction along a map of reduced products commutes with the maps to product spectra.
At an ultrafilter this gives the induced map between the corresponding fibres. -/
theorem comap_eventuallyOneMap {C : ι → Type*} [∀ i, CommSemiring (C i)]
    (l : Filter ι) (f : ∀ i, B i →+* C i)
    (p : PrimeSpectrum (Localization (Submonoid.eventuallyOne l C))) :
    comap (algebraMap (∀ i, B i) _) (comap (Localization.eventuallyOneMap l f) p) =
      comap (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom B i))
        (comap (algebraMap (∀ i, C i) _) p) := by
  rw [← comap_comp_apply, ← comap_comp_apply]
  congr 1
  ext x
  simp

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
      (Filter.mem_of_superset hs fun i hi ↦ Set.piecewise_eq_of_mem _ _ _ hi)
  · intro h x hx hp
    let s := {i | x i = 1}
    have hs : s ∈ p.piUltrafilter := h.symm ▸ (Submonoid.mem_eventuallyOne _ _).mp hx
    exact p.notMem_asIdeal_of_piecewise_notMem ((mem_piUltrafilter_iff p s).mp hs)
      (fun _ hi ↦ hi) hp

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
    exact (isPreconnected_range (continuous_comap _)).subset_connectedComponent (by simp [hr])

end PrimeSpectrum
