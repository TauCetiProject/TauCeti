/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.Idempotents.Clopen.Basic
public import TauCeti.RingTheory.Spectrum.Maximal.Comap
public import TauCeti.RingTheory.Spectrum.Prime.Idempotent

/-!
# Local idempotents for rings with discrete prime spectrum

Whenever a commutative ring `R` has discrete `PrimeSpectrum R` (for example when `R` is finite or
Artinian), each singleton `{m.toPrimeSpectrum}` is clopen, and applying Mathlib's
`PrimeSpectrum.isIdempotentElemEquivClopens.symm` produces the canonical family of local
idempotents `MaximalSpectrum.localIdempotent m` separating the maximal ideals
(`MaximalSpectrum.completeOrthogonalIdempotents_localIdempotent`,
`MaximalSpectrum.isIdempotentElem_localIdempotent`,
`MaximalSpectrum.localIdempotent_mul_of_ne`, `MaximalSpectrum.localIdempotent_mem_iff`,
`MaximalSpectrum.localIdempotent_notMem`, `MaximalSpectrum.eq_localIdempotent_iff`).
Every surjective ring homomorphism between rings with discrete prime spectra preserves these
idempotents under pullback of maximal ideals (`RingHom.map_localIdempotent_comap`), via
`PrimeSpectrum.isIdempotentElemEquivClopens_symm_preimage`.
-/

public section

open TopologicalSpace

namespace MaximalSpectrum

variable {R : Type*} [CommRing R] [DiscreteTopology (PrimeSpectrum R)]

/-- The canonical idempotent of `R` (with discrete `PrimeSpectrum R`) corresponding via
`PrimeSpectrum.isIdempotentElemEquivClopens` to the clopen singleton `{m.toPrimeSpectrum}`. -/
noncomputable def localIdempotent (m : MaximalSpectrum R) : R :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm
    ⟨{m.toPrimeSpectrum}, isClopen_discrete _⟩).val

/-- In a ring with discrete `PrimeSpectrum R` and finite `MaximalSpectrum R`, the local
idempotents form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_localIdempotent [Fintype (MaximalSpectrum R)] :
    CompleteOrthogonalIdempotents (localIdempotent (R := R)) := by
  refine PrimeSpectrum.completeOrthogonalIdempotents_isIdempotentElemEquivClopens_symm
    (fun m : MaximalSpectrum R ↦ ⟨{m.toPrimeSpectrum}, isClopen_discrete _⟩)
    (fun m n hmn ↦ Clopens.coe_disjoint.mp
      (Set.disjoint_singleton.mpr (toPrimeSpectrum_injective.ne hmn))) ?_
  ext p
  simp only [Clopens.coe_finset_sup, Clopens.coe_top, Set.mem_univ, iff_true, Set.mem_iUnion,
    Finset.mem_univ, exists_const]
  have hmax : p.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp (isClosed_discrete {p})
  exact ⟨⟨p.asIdeal, hmax⟩, rfl⟩

/-- Each `MaximalSpectrum.localIdempotent m` is idempotent. -/
theorem isIdempotentElem_localIdempotent (m : MaximalSpectrum R) :
    IsIdempotentElem (localIdempotent m) :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm
    ⟨{m.toPrimeSpectrum}, isClopen_discrete _⟩).property

/-- Distinct local idempotents are orthogonal. -/
theorem localIdempotent_mul_of_ne {m n : MaximalSpectrum R} (h : m ≠ n) :
    localIdempotent m * localIdempotent n = 0 :=
  PrimeSpectrum.isIdempotentElemEquivClopens_symm_mul_eq_zero_of_disjoint
    (Clopens.coe_disjoint.mp (Set.disjoint_singleton.mpr (toPrimeSpectrum_injective.ne h)))

/-- The local idempotent `localIdempotent m` lies in a prime ideal `p` if and only if
`p ≠ m.toPrimeSpectrum`. -/
@[simp]
theorem localIdempotent_mem_iff (m : MaximalSpectrum R) {p : PrimeSpectrum R} :
    localIdempotent m ∈ p.asIdeal ↔ p ≠ m.toPrimeSpectrum := by
  rw [localIdempotent, PrimeSpectrum.mem_asIdeal_isIdempotentElemEquivClopens_symm_iff]
  exact Set.mem_singleton_iff.not

/-- The local idempotent `localIdempotent m` does not lie in `m.asIdeal`. -/
theorem localIdempotent_notMem (m : MaximalSpectrum R) : localIdempotent m ∉ m.asIdeal :=
  fun hm ↦ (localIdempotent_mem_iff m (p := m.toPrimeSpectrum)).mp hm rfl

/-- An idempotent equals `localIdempotent m` if and only if its basic open set is the singleton
`{m.toPrimeSpectrum}`. -/
theorem eq_localIdempotent_iff {e : R} (he : IsIdempotentElem e) (m : MaximalSpectrum R) :
    e = localIdempotent m ↔
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) = {m.toPrimeSpectrum} := by
  have hbasic : (PrimeSpectrum.basicOpen (localIdempotent m) : Set (PrimeSpectrum R)) =
      {m.toPrimeSpectrum} := by
    rw [localIdempotent, PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm]
    rfl
  refine ⟨fun h ↦ h ▸ hbasic, fun h ↦ ?_⟩
  exact PrimeSpectrum.basicOpen_injOn_isIdempotentElem he (isIdempotentElem_localIdempotent m)
    (Opens.ext (h.trans hbasic.symm))

end MaximalSpectrum

namespace RingHom

/-- A surjective ring homomorphism between rings with discrete prime spectra maps the local
idempotent at `f.maximalSpectrumComap hf m` to the local idempotent at `m`. -/
theorem map_localIdempotent_comap {R S : Type*} [CommRing R] [CommRing S]
    [DiscreteTopology (PrimeSpectrum R)] [DiscreteTopology (PrimeSpectrum S)]
    (f : R →+* S) (hf : Function.Surjective f) (m : MaximalSpectrum S) :
    f (MaximalSpectrum.localIdempotent (f.maximalSpectrumComap hf m)) =
      MaximalSpectrum.localIdempotent m := by
  have hpre := congrArg Subtype.val
    (PrimeSpectrum.isIdempotentElemEquivClopens_symm_preimage f
      ⟨{(f.maximalSpectrumComap hf m).toPrimeSpectrum}, isClopen_discrete _⟩)
  have hcl : (⟨PrimeSpectrum.comap f ⁻¹'
        (⟨{(f.maximalSpectrumComap hf m).toPrimeSpectrum}, isClopen_discrete _⟩ :
          Clopens (PrimeSpectrum R)),
      (isClopen_discrete _).preimage (PrimeSpectrum.continuous_comap f)⟩ :
        Clopens (PrimeSpectrum S)) =
      ⟨{m.toPrimeSpectrum}, isClopen_discrete _⟩ := by
    ext p
    change PrimeSpectrum.comap f p = (f.maximalSpectrumComap hf m).toPrimeSpectrum ↔
      p = m.toPrimeSpectrum
    rw [PrimeSpectrum.ext_iff, PrimeSpectrum.ext_iff, PrimeSpectrum.comap_asIdeal]
    change Ideal.comap f p.asIdeal = (f.maximalSpectrumComap hf m).asIdeal ↔ _
    rw [RingHom.maximalSpectrumComap_asIdeal]
    exact (Ideal.comap_injective_of_surjective f hf).eq_iff
  rw [hcl] at hpre
  exact hpre.symm

end RingHom
