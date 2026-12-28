/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.Irreducible.Absolute.RankOne
import TauCeti.RepresentationTheory.Irreducible.Absolute.Restriction
import TauCeti.RepresentationTheory.Irreducible.UnipotentRestriction
import TauCeti.RingTheory.Nilpotent.GeomSum

/-!
# Absolute irreducibility on a normal image containing a power of a unipotent

In the restriction argument of C. Skinner, *A converse to a theorem of Gross, Zagier, and
Kolyvagin*, Ann. of Math. 191 (2020), Lemma 2.8.1, the unipotent also rules out a splitting
after extending the coefficient field. Indeed its power is still nonscalar and has eigenvalue
one over the original field. We state this for restriction along a homomorphism so that it
applies directly to maps between absolute Galois groups.
-/

public section

open Module

namespace Representation

/-- An irreducible plane representation restricts absolutely irreducibly along a map with
normal image containing a power of an element acting by a nonidentity unipotent, provided
the exponent is invertible in the coefficient field. -/
theorem IsIrreducible.isAbsolutelyIrreducible_comp_of_isNilpotent_sub_one
    {k G H V : Type*} [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (h : ρ.IsIrreducible) (hV : finrank k V = 2)
    {f : H →* G} [f.range.Normal] {g : G} {n : ℕ}
    (hu : IsNilpotent (ρ g - 1)) (hne : ρ g ≠ 1) (hg : g ^ n ∈ f.range)
    (hn : (n : k) ≠ 0) : IsAbsolutelyIrreducible (ρ.comp f) := by
  have hirr := h.comp_subtype_of_isNilpotent_sub_one hV hu hne hg hn
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
  have hunit : IsUnit (n : End k V) := by
    simpa using hn.isUnit.map (algebraMap k (End k V))
  have hpow : ρ g ^ n ≠ 1 := by
    intro he
    apply hne
    ext x
    exact (hu.pow_smul_eq_self_iff hunit x).mp (by rw [he, one_smul])
  have heig : End.HasEigenvalue (ρ g ^ n) 1 := by
    rw [End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff, map_one]
    simpa only [neg_sub] using (hu.isNilpotent_pow_sub_one n).neg.not_isUnit
  have habs : IsAbsolutelyIrreducible (ρ.comp f.range.subtype) := by
    refine isAbsolutelyIrreducible_of_hasEigenvalue_of_finrank_eq_two hirr hV
      (g := ⟨g ^ n, hg⟩) (a := 1) ?_ ?_
    · simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_pow] using heig
    · simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_pow, map_one] using hpow
  have hinfl := (f.rangeRestrict.isAbsolutelyIrreducible_comp_surjective_iff
    f.rangeRestrict_surjective _).mpr habs
  rwa [MonoidHom.comp_assoc, MonoidHom.subtype_comp_rangeRestrict] at hinfl

end Representation
