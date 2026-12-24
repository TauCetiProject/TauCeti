/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.RingTheory.RingHom.Pure
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Flat.Annihilator
import TauCeti.RingTheory.Ideal.KrullIntersection

/-!
# Krull detection along faithfully flat algebras with an idempotent ideal

Let `S` be a faithfully flat algebra over a Noetherian ring `R`, let `M` be a finite `R`-module
and let `K` be an idempotent ideal of `S` that kills `S ⊗[R] M`. Then every `s : R` whose image
lies in `K` satisfies `(1 - r) * s = 0` for some `r` in the annihilator of `M`. If `R` is local
and such an `s` is nonzero, then `M = 0`. In this form, vanishing up to an idempotent ideal
after a large faithfully flat extension, such as an almost vanishing statement over a perfectoid
algebra, gives honest vanishing over a Noetherian ring.

## Main results

* `RingHom.IsPure.exists_mem_one_sub_mul_eq_zero`: let `f : R →+* S` be pure with `R` Noetherian.
  If an idempotent ideal lies in the extension of an ideal `J` of `R`, every element `s` of its
  contraction satisfies `(1 - r) * s = 0` for some `r ∈ J`.
* `Module.FaithfullyFlat.exists_mem_annihilator_one_sub_mul_eq_zero`: the detection theorem for a
  finite module, with `r` in its annihilator.
* `Module.FaithfullyFlat.subsingleton_of_comap_ne_bot`: over a Noetherian local ring, a module
  killed after base change by an idempotent ideal with nonzero contraction is zero. The module need
  not be finite.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Lemme 1.1.2.
-/

public section

open TensorProduct

namespace RingHom.IsPure

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} {J : Ideal R} {K : Ideal S}

/-- Let `f : R →+* S` be a pure ring map with `R` Noetherian and `K` an idempotent ideal of `S`
contained in the extension of an ideal `J` of `R`. Then every `s : R` with `f s ∈ K` satisfies
`(1 - r) * s = 0` for some `r ∈ J`. -/
theorem exists_mem_one_sub_mul_eq_zero [IsNoetherianRing R] (hf : f.IsPure)
    (hK : IsIdempotentElem K) (hKJ : K ≤ J.map f) {s : R} (hs : f s ∈ K) :
    ∃ r ∈ J, (1 - r) * s = 0 := by
  have h := hf.comap_le_iInf_pow_of_isIdempotentElem hK hKJ (Ideal.mem_comap.mpr hs)
  simpa using (J.mem_iInf_sup_pow_iff ⊥ s).mp (by simpa using h)

end RingHom.IsPure

namespace Module.FaithfullyFlat

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  [AddCommGroup M] [Module R M] [IsNoetherianRing R] {K : Ideal S}

/-- **Krull detection.** Let `S` be a faithfully flat algebra over a Noetherian ring `R`, let `M`
be a finite `R`-module, and let `K` be an idempotent ideal of `S` that kills `S ⊗[R] M`. For every
`s : R` whose image lies in `K` there is `r` in the annihilator of `M` with `(1 - r) * s = 0`. -/
theorem exists_mem_annihilator_one_sub_mul_eq_zero [Module.Finite R M] (hK : IsIdempotentElem K)
    (hKM : K ≤ Module.annihilator S (S ⊗[R] M)) {s : R} (hs : algebraMap R S s ∈ K) :
    ∃ r ∈ Module.annihilator R M, (1 - r) * s = 0 := by
  have hpure : (algebraMap R S).IsPure :=
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).isPure
  rw [TauCeti.annihilator_flat_baseChange] at hKM
  exact hpure.exists_mem_one_sub_mul_eq_zero hK hKM hs

/-- **Krull detection over a local ring.** Let `S` be a faithfully flat algebra over a Noetherian
local ring `R` and let `K` be an idempotent ideal of `S` whose contraction to `R` is nonzero. Every
`R`-module `M` such that `K` kills `S ⊗[R] M` is zero. The module `M` need not be finite. -/
theorem subsingleton_of_comap_ne_bot [IsLocalRing R] (hK : IsIdempotentElem K)
    (hKR : K.comap (algebraMap R S) ≠ ⊥) (hKM : K ≤ Module.annihilator S (S ⊗[R] M)) :
    Subsingleton M := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKR
  refine subsingleton_of_forall_eq 0 fun m ↦ ?_
  -- `K` also kills the base change of the finite module spanned by `m`.
  have hinj : Function.Injective ((Submodule.span R {m}).subtype.baseChange S) :=
    (LinearMap.baseChange_injective_iff _ _).mpr (Submodule.injective_subtype _)
  obtain ⟨r, hr, hrs⟩ := exists_mem_annihilator_one_sub_mul_eq_zero hK
    (hKM.trans (LinearMap.annihilator_le_of_injective _ hinj)) (Ideal.mem_comap.mp hs)
  have hrm : r • m = 0 := (Submodule.mem_annihilator_span_singleton m r).mp hr
  -- `1 - r` is not a unit since it kills `s ≠ 0`, so `r` is a unit, and it kills `m`.
  have hu : IsUnit r := (IsLocalRing.isUnit_or_isUnit_one_sub_self r).resolve_right fun h ↦
    hs0 (h.mul_right_eq_zero.mp hrs)
  exact hu.smul_eq_zero.mp hrm

end Module.FaithfullyFlat
