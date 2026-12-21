/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.RingHom.QuasiFinite

/-!
# Consequences of Zariski's main theorem

Mathlib's algebraic Zariski main theorem
(`Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective`) is local: at a prime
`p` of a finite type `R`-algebra `A` that is quasi-finite at `p`, it produces a module-finite
subalgebra `A'` and some `r ∉ p` in `A'` with `A'[1/r] = A[1/r]`. When `A` is quasi-finite at every
prime containing an ideal `I`, finitely many such basic opens cover the closed subset `V(I)` of
`Spec A`, and the subalgebras can be merged into one. This file records the resulting statement, in
the form in which it is used to reduce questions about quasi-finite algebras to finite ones: a
single module-finite subalgebra `A'` and finitely many elements `r ∈ A'` generating the unit ideal
of `A` modulo `I`, such that every element of `A` is moved into `A'` by a large enough power of
each `r`. Taking `I = ⊥` gives the statement for algebras that are quasi-finite everywhere.

The quotient criterion below checks quasi-finiteness at a prime using a quasi-finite quotient
by an ideal contained in the extension of the contracted prime. It is deduced from Mathlib's
`Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt`, which derives `Algebra.QuasiFiniteAt R q` for a
finite type `R`-algebra from quasi-finiteness at `q` modulo the extension of `q.under R`.

## Main results

* `Algebra.QuasiFiniteAt.of_quasiFinite_quotient`: quasi-finiteness from a quasi-finite quotient.
* `Algebra.WeaklyQuasiFiniteAt.of_map_eq_maximalIdeal` and
  `Algebra.QuasiFiniteAt.of_map_eq_maximalIdeal`: local quasi-finiteness from a maximal-ideal
  equality and a finite residue field extension.

* `Ideal.exists_fg_subalgebra_and_span_sup_eq_top`: the global form of Zariski's main theorem
  over the closed subset `V(I)`, for an algebra of finite type that is quasi-finite at every prime
  containing `I`.
* `Algebra.QuasiFinite.exists_fg_subalgebra_and_span_eq_top`: the global form of Zariski's main
  theorem for a quasi-finite algebra of finite type.

## References

* [Stacks Project, Tag 00Q9](https://stacks.math.columbia.edu/tag/00Q9), Zariski's main theorem.
-/

public section

open Filter

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

namespace Ideal

/-- **Zariski's main theorem, global form over a closed subset.** Let `A` be an `R`-algebra of
finite type that is quasi-finite at every prime containing the ideal `I`. Then `A` has a
module-finite subalgebra `A'` and finitely many elements `r ∈ A'` generating the unit ideal of `A`
modulo `I`, such that for every `x ∈ A` and every such `r`, all large enough powers of `r` move `x`
into `A'`. Geometrically, the closed subset `V(I)` of `Spec A` is covered by finitely many basic
opens `D(r)` on which `Spec A` agrees with the finite `R`-scheme `Spec A'`. -/
theorem exists_fg_subalgebra_and_span_sup_eq_top [Algebra.FiniteType R A] (I : Ideal A)
    (hI : ∀ (P : Ideal A) [P.IsPrime], I ≤ P → Algebra.QuasiFiniteAt R P) :
    ∃ (A' : Subalgebra R A) (s : Finset A), Module.Finite R A' ∧ (s : Set A) ⊆ A' ∧
      Ideal.span (s : Set A) ⊔ I = ⊤ ∧ ∀ r ∈ s, ∀ x : A, ∀ᶠ m in atTop, r ^ m * x ∈ A' := by
  classical
  -- Apply the local form at every prime containing `I`.
  choose B hB r hr hbij using fun P : {P : PrimeSpectrum A // I ≤ P.asIdeal} ↦
    have := hI P.val.asIdeal P.property
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) P.val.asIdeal
  -- The basic opens `D(r P)` cover `V(I)`, so finitely many of the `r P` generate `⊤` modulo `I`.
  have hspan : Ideal.span (Set.range fun P ↦ (r P : A)) ⊔ I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hr ⟨⟨M, hM.isPrime⟩, le_sup_right.trans hle⟩
      (hle (Ideal.mem_sup_left (Ideal.subset_span ⟨_, rfl⟩)))
  obtain ⟨s, hs, hspan⟩ : ∃ s : Finset A, (s : Set A) ⊆ Set.range (fun P ↦ (r P : A)) ∧
      Ideal.span (s : Set A) ⊔ I = ⊤ := by
    obtain ⟨y, hy, i, hi, hyi⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hspan)
    obtain ⟨s, hs, hys⟩ := Submodule.mem_span_finite_of_mem_span hy
    exact ⟨s, hs, (Ideal.eq_top_iff_one _).mpr (hyi ▸ Submodule.add_mem_sup hys hi)⟩
  choose P hP using fun x : s ↦ Set.mem_range.mp (hs x.property)
  -- Merge the finitely many module-finite subalgebras.
  choose t ht using fun x : s ↦ hB (P x)
  let A' := Algebra.adjoin R (⋃ x : s, (t x : Set A))
  have hle (x : s) : B (P x) ≤ A' := fun y hy ↦
    Algebra.span_le_adjoin R _ (Submodule.span_mono (Set.subset_iUnion _ x) ((ht x).ge hy))
  have hsA' : (s : Set A) ⊆ A' := fun y hy ↦ by
    simpa [hP ⟨y, hy⟩] using hle _ (r (P ⟨y, hy⟩)).property
  refine ⟨A', s, Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_iUnion fun x ↦ (t x).finite_toSet) (Set.forall_mem_iUnion.mpr fun x y hy ↦
      IsIntegral.of_mem_of_fg _ (hB (P x)) y ((ht x).le (Submodule.subset_span hy))),
    hsA', hspan, fun y hy z ↦ ?_⟩
  -- `A'[1/y] → A[1/y]` is surjective, so `y ^ m * z ∈ A'` for some `m`.
  obtain ⟨b, m, hb⟩ := Localization.awayMap_surjective_iff.mp (hbij (P ⟨y, hy⟩)).2 z
  have hb' : (b : A) = y ^ m * z := by simpa [hP ⟨y, hy⟩] using hb
  refine eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
  rw [← Nat.sub_add_cancel hn, pow_add, mul_assoc, ← hb']
  exact A'.mul_mem (A'.pow_mem (hsA' hy) _) (hle _ b.property)

end Ideal

namespace Algebra.QuasiFinite

/-- **Zariski's main theorem, global form.** A quasi-finite algebra `A` of finite type over `R`
has a module-finite subalgebra `A'` and finitely many elements `r ∈ A'` generating the unit ideal
of `A`, such that for every `x ∈ A` and every such `r`, all large enough powers of `r` move `x`
into `A'`. Geometrically, `Spec A` is covered by finitely many basic opens `D(r)` on which it
agrees with the finite `R`-scheme `Spec A'`. -/
theorem exists_fg_subalgebra_and_span_eq_top [Algebra.FiniteType R A] [Algebra.QuasiFinite R A] :
    ∃ (A' : Subalgebra R A) (s : Finset A), Module.Finite R A' ∧ (s : Set A) ⊆ A' ∧
      Ideal.span (s : Set A) = ⊤ ∧ ∀ r ∈ s, ∀ x : A, ∀ᶠ m in atTop, r ^ m * x ∈ A' := by
  simpa only [sup_bot_eq] using
    Ideal.exists_fg_subalgebra_and_span_sup_eq_top (R := R) (⊥ : Ideal A) fun _ _ _ ↦
      inferInstance

end Algebra.QuasiFinite

namespace Algebra.QuasiFiniteAt

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A finite type algebra is quasi-finite at a prime `q` if its quotient by an ideal
contained in the extension of `q.under R` is quasi-finite over the base. -/
theorem of_quasiFinite_quotient [Algebra.FiniteType R A] (q : Ideal A) [q.IsPrime]
    (I : Ideal A) [Algebra.QuasiFinite R (A ⧸ I)]
    (hI : I ≤ (q.under R).map (algebraMap R A)) : Algebra.QuasiFiniteAt R q := by
  have : Algebra.QuasiFinite R (A ⧸ (q.under R).map (algebraMap R A)) :=
    .of_surjective_algHom (Ideal.Quotient.factorₐ R hI) (Ideal.Quotient.factor_surjective hI)
  have : Algebra.WeaklyQuasiFiniteAt R q := inferInstance
  exact .of_weaklyQuasiFiniteAt q

end Algebra.QuasiFiniteAt

/-- If `p S_q = 𝔪_{S_q}` and the residue field extension is finite, then `S` is weakly
quasi-finite over `R` at `q`. -/
theorem Algebra.WeaklyQuasiFiniteAt.of_map_eq_maximalIdeal
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (hmap : p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (hfin : (IsLocalRing.ResidueField.map
      (Localization.localRingHom p q (algebraMap R S) hqp)).Finite) :
    Algebra.WeaklyQuasiFiniteAt R q := by
  have hunder : q.under R = p := hqp.symm
  rw [Algebra.weaklyQuasiFiniteAt_iff, hunder]
  let eqQ : (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q))) ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime q) :=
    Ideal.quotEquivOfEq hmap
  have hfac : eqQ.toRingHom.comp (algebraMap R _) =
      (IsLocalRing.ResidueField.map (Localization.localRingHom p q (algebraMap R S) hqp)).comp
        ((IsLocalRing.residue (Localization.AtPrime p)).comp
          (algebraMap R (Localization.AtPrime p))) := by
    refine RingHom.ext fun r ↦ ?_
    simp only [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue,
      Localization.localRingHom_to_map]
    -- The algebra map into the quotient sends each element to its localized class.
    change eqQ (Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime q) r)) = _
    exact (Ideal.quotEquivOfEq_mk hmap (algebraMap R (Localization.AtPrime q) r)).trans
      (congrArg (IsLocalRing.residue (Localization.AtPrime q))
        (IsScalarTower.algebraMap_apply R S (Localization.AtPrime q) r))
  rw [← RingHom.quasiFinite_algebraMap]
  have hcomp : (eqQ.toRingHom.comp (algebraMap R _)).QuasiFinite := by
    rw [hfac]
    exact (RingHom.QuasiFinite.of_finite hfin).comp
      ((RingHom.QuasiFinite.of_finite
        (RingHom.Finite.of_surjective _ IsLocalRing.residue_surjective)).comp
        (RingHom.quasiFinite_algebraMap.mpr (.of_isLocalization p.primeCompl)))
  have hsymm := (RingHom.QuasiFinite.of_finite
    (RingHom.Finite.of_surjective eqQ.symm.toRingHom eqQ.symm.surjective)).comp hcomp
  simpa only [← RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom,
    RingHom.id_comp] using hsymm

/-- A finite type algebra is quasi-finite at a prime if the extended prime generates
the local maximal ideal and the residue field extension is finite. -/
theorem Algebra.QuasiFiniteAt.of_map_eq_maximalIdeal
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (hmap : p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (hfin : (IsLocalRing.ResidueField.map
      (Localization.localRingHom p q (algebraMap R S) hqp)).Finite) :
    Algebra.QuasiFiniteAt R q := by
  have := Algebra.WeaklyQuasiFiniteAt.of_map_eq_maximalIdeal p q hqp hmap hfin
  exact Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt q
