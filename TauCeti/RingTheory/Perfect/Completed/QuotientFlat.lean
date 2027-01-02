/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.Completed.Perfection
public import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.Flat.Quotient
import TauCeti.RingTheory.AdicCompletion.Perfect
import TauCeti.RingTheory.Perfect.Colimit
import TauCeti.RingTheory.Perfect.IsPRadical.QuotientFlat

/-!
# Faithful flatness modulo an element after completed perfection

Let `R` be perfect of prime characteristic `p` and suppose that `R → B` is faithfully flat
modulo all positive powers of `t`. We construct a perfect, `t`-adically complete `B`-algebra
that is faithfully flat over `R` modulo `t`, for use in adjoining roots to perfectoid rings.
The perfection of `B` is faithfully flat over `R` modulo `t`. Completing it at `t` preserves
both perfectness and the reduction modulo `t`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, §7.
-/

public section

open Ideal

namespace TauCeti

universe u

/-- If `R → B` is faithfully flat modulo every positive power of a nonunit `t` of a perfect
ring `R` of characteristic `p`, there is a map `B → D` to a perfect, `t`-adically complete ring `D`
such that `R/t → D/t` is faithfully flat. -/
theorem exists_perfectRing_isAdicComplete_faithfullyFlat_quotientMap {R : Type*} {B : Type u}
    [CommRing R] [CommRing B] (i : R →+* B) (p : ℕ) [Fact p.Prime] [CharP R p]
    [PerfectRing R p] (t : R) (ht : ¬ IsUnit t)
    (h : ∀ n : ℕ, 0 < n → (quotientMap ((span {t ^ n}).map i) i le_comap_map).FaithfullyFlat) :
    ∃ (D : Type u) (_ : CommRing D) (g : B →+* D),
      CharP D p ∧ PerfectRing D p ∧ IsAdicComplete (span {g (i t)}) D ∧
        (quotientMap ((span {t}).map (g.comp i)) (g.comp i) le_comap_map).FaithfullyFlat := by
  -- We take for `D` the `t`-adic completion of the perfection of `B`.
  have hB : (p : B) = 0 := by rw [← map_natCast i, CharP.cast_eq_zero, map_zero]
  let P := ColimitPerfection B p hB
  let j := ColimitPerfection.of B p hB
  let f := j.comp i
  let I := span {f t}
  let D := AdicCompletion I P
  let q := algebraMap P D
  have hP := IsPRadical.faithfullyFlat_quotientMap i j p t h
  have hI : (span {t}).map f = I := by rw [map_span, Set.image_singleton]
  have hD := AdicCompletion.faithfullyFlat_quotientMap f (span {t})
    (hI ▸ Submodule.fg_span_singleton _) hP
  rw [hI] at hD
  have : Nontrivial (R ⧸ span {t}) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt span_singleton_eq_top.mp ht)
  have := hD.injective.nontrivial
  have := (Ideal.Quotient.mk ((span {t}).map (q.comp f))).domain_nontrivial
  have := q.domain_nontrivial
  have := charP_of_ringHom_of_prime f p
  refine ⟨D, inferInstance, q.comp j, charP_of_ringHom_of_prime (q.comp f) p, ?_, ?_, hD⟩
  · exact AdicCompletion.perfectRing (Submodule.fg_span_singleton _) p
  · exact AdicCompletion.isAdicComplete_span_algebraMap (f t)

end TauCeti
