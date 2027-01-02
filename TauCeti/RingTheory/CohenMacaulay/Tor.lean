/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Support
public import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.Regular.Tor

/-!
# `Tor` of Cohen–Macaulay quotients

The expected codimension controls `Tor`. Let `B` be a Cohen–Macaulay quotient of a ring `R`, and let
`V(r₁, …, rₘ) ∩ Spec B = V(K) ∪ V(K')`, where `r₁, …, rₘ` is a regular sequence in `R` and `V(K)`
has the expected codimension `m` in `Spec B`. Away from `V(K')` the sequence generates `K` in `B`,
so it is regular there, and the modules `Tor_n^R(R ⧸ (r₁, …, rₘ), B)` with `n > 0` are supported on
`V(K')`.

## Main results

* `TauCeti.Ring.IsCohenMacaulay.le_of_mem_support_Tor_succ`: if one component has the expected
  codimension, the higher `Tor` modules are supported on the other component.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B, Lemma B.2(ii).
-/

public section

universe u

namespace TauCeti

open CategoryTheory RingTheory.Sequence in
/-- **Higher `Tor` on a component of the expected codimension.** Let `J` be an ideal of a ring `R`
such that `R ⧸ J` is Cohen–Macaulay, and `r₁, …, rₘ` a weakly regular sequence in `R`. Let `K` and
`K'` be ideals such that `V(r₁, …, rₘ) ∩ V(J) ⊆ V(K * K')`, as an inclusion of closed subschemes.
If the image of `K` in `R ⧸ J` has height at least `m`, then the support of
`Torₙ₊₁^R(R ⧸ (r₁, …, rₘ), R ⧸ J)` is contained in `V(K')`. -/
theorem Ring.IsCohenMacaulay.le_of_mem_support_Tor_succ {R : Type u} [CommRing R]
    {J : Ideal R} [Ring.IsCohenMacaulay (R ⧸ J)] {rs : List R} (hrs : IsWeaklyRegular R rs)
    {K K' : Ideal R} (hmul : K * K' ≤ Ideal.ofList rs ⊔ J)
    (hlen : rs.length ≤ (K.map (Ideal.Quotient.mk J)).height) {n : ℕ} {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R (((Tor (ModuleCat.{u} R) (n + 1)).obj
      (.of R (R ⧸ Ideal.ofList rs))).obj (.of R (R ⧸ J)))) :
    K' ≤ p.asIdeal := by
  by_contra h
  -- `Tor` is killed by `(r₁, …, rₘ)` and by `J`, so `p` contains both
  have hrp : Ideal.ofList rs ≤ p.asIdeal := Ideal.annihilator_quotient.ge.trans <|
    (ModuleCat.annihilator_le_annihilator_Tor_left (.of R (R ⧸ Ideal.ofList rs)) _ _).trans
      (Module.annihilator_le_of_mem_support hp)
  have hJp : J ≤ p.asIdeal := Ideal.annihilator_quotient.ge.trans <|
    (ModuleCat.annihilator_le_annihilator_Tor_right _ (.of R (R ⧸ J)) _).trans
      (Module.annihilator_le_of_mem_support hp)
  obtain ⟨f, hf, hfp⟩ := not_le_iff_exists_mem_notMem.1 h
  refine ModuleCat.notMem_support_Tor_succ_quotient_ofList hrs ?_ n hp
  -- `p` is the preimage of a prime `q` of `R ⧸ J`
  let q := p.asIdeal.map (Ideal.Quotient.mk J)
  have hq : q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJp
  have hmem (r : R) : Ideal.Quotient.mk J r ∈ q ↔ r ∈ p.asIdeal := Ideal.mem_quotient_iff_mem hJp
  have : q.LiesOver p.asIdeal := ⟨(Ideal.comap_map_mk hJp).symm⟩
  let A := Localization.AtPrime q
  let φ : R →+* A := (algebraMap (R ⧸ J) A).comp (Ideal.Quotient.mk J)
  have hreg : IsRegular A ((rs.map (Ideal.Quotient.mk J)).map (algebraMap (R ⧸ J) A)) := by
    refine (Ring.IsCohenMacaulay.isCohenMacaulay_localization q)
      |>.isRegular_localization_atPrime_of_length_le_height (List.forall_mem_map.2 fun r hr ↦
        (hmem r).2 (hrp (Ideal.subset_span hr)))
        (by rwa [List.length_map]) ?_
    rw [← Ideal.map_ofList, ← Ideal.map_ofList, Ideal.map_map, Ideal.map_map,
      Ideal.map_le_iff_le_comap]
    -- the sequence generates `K` at `q`, since `K * f` lies in `(r₁, …, rₘ) ⊔ J` and `f` is a unit
    intro k hk
    have hu : IsUnit (φ f) :=
      IsLocalization.map_units A (⟨_, fun h ↦ hfp ((hmem f).1 h)⟩ : q.primeCompl)
    have hJ : J.map φ = ⊥ := by
      rw [← Ideal.map_map, Ideal.map_quotient_self, Ideal.map_bot]
    have h := Ideal.mem_map_of_mem φ (hmul (Ideal.mul_mem_mul hk hf))
    rwa [Ideal.map_sup, hJ, sup_bot_eq, map_mul, Ideal.mul_unit_mem_iff_mem _ hu] at h
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ J) p.asIdeal.primeCompl) A := by
    rw [Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective q p.asIdeal
      Ideal.Quotient.mk_surjective]
    exact inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime q) q)
  have hloc : IsLocalizedModule p.asIdeal.primeCompl
      (IsScalarTower.toAlgHom R (R ⧸ J) A).toLinearMap :=
    isLocalizedModule_iff_isLocalization.2 this
  refine ((IsLocalizedModule.iso _
    (IsScalarTower.toAlgHom R (R ⧸ J) A).toLinearMap).isWeaklyRegular_congr rs).2 ?_
  rw [← isWeaklyRegular_map_algebraMap_iff (R ⧸ J), ← isWeaklyRegular_map_algebraMap_iff A]
  exact hreg.toIsWeaklyRegular

end TauCeti
