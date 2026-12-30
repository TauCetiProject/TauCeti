/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.RingTheory.Henselian.Radical
public import TauCeti.RingTheory.Henselian.Quotient
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Ideal.Quotient.LocalHom
import TauCeti.RingTheory.Jacobson.Polynomial

/-!
# Henselian pairs and nested ideals

For ideals `J ≤ I`, the pair `(R, I)` is henselian if and only if `(R, J)` and
`(R ⧸ J, I/J)` are henselian. In particular, henselianity passes to smaller ideals
and to quotients by ideals contained in the henselian ideal. These results allow
simple-root lifting to be performed in two stages, first modulo `J` and then in `R`.

Combined with henselianity along radicals, the smaller-ideal theorem also shows that
henselianity depends only on the radical of the ideal. No Noetherian, completeness,
locality or finite-generation hypotheses are needed. In particular, every ideal of nilpotent
elements is henselian (`Ideal.henselianRing_of_le_nilradical`), even when no power of it vanishes,
and so is its extension along any ring map (`Ideal.henselianRing_map_of_le_nilradical`).
It follows that a local ring of Krull dimension zero, for instance an Artinian local ring, is
henselian (`TauCeti.HenselianLocalRing.of_krullDimLE_zero`).

## References

* [Stacks Project, Lemma 15.11.9](https://stacks.math.columbia.edu/tag/0DYD),
  henselian pairs and nested ideals.
* [Stacks Project, Lemma 15.11.7](https://stacks.math.columbia.edu/tag/09XJ),
  henselian pairs and radicals.
* [Stacks Project, Lemma 15.11.2](https://stacks.math.columbia.edu/tag/0ALI),
  pairs with a locally nilpotent ideal: base change identifies their étale algebras, and the pair
  is henselian.
-/

public section

open Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R}

/-- Every ideal contained in a henselian ideal is henselian. -/
theorem henselianRing_of_le (hJI : J ≤ I) [HenselianRing R I] : HenselianRing R J where
  jac := hJI.trans HenselianRing.jac
  is_henselian f hf a₀ ha hu := by
    have := isLocalHom_of_le_jacobson (hJI.trans HenselianRing.jac)
    have hder : IsUnit (f.derivative.eval a₀) := isUnit_of_map_unit _ _ hu
    obtain ⟨a, hfa, haa⟩ := HenselianRing.is_henselian f hf a₀ (hJI ha)
      (hder.map (Quotient.mk I))
    refine ⟨a, hfa, (f.eval_sub_eval_mem_iff_sub_mem (HenselianRing.jac haa) hder).mp ?_⟩
    simpa [hfa.eq_zero] using J.neg_mem ha

/-- Simple-root lifting can be performed first in `R/J` and then in `R`: henselianity
along `J` and along `I/J` implies henselianity along `I`. -/
theorem henselianRing_of_quotient (hJI : J ≤ I) [HenselianRing R J]
    [HenselianRing (R ⧸ J) (I.map (Quotient.mk J))] : HenselianRing R I := by
  have hjac : I ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot]
    have h : I ≤ (I.map (Quotient.mk J)).comap (Quotient.mk J) := le_comap_map
    refine h.trans ((comap_mono HenselianRing.jac).trans ?_)
    rw [comap_ringJacobson_quotient_mk]
    exact (jacobson_mono ((HenselianRing.jac (I := J)).trans jacobson_bot.ge)).trans_eq
      jacobson_idem
  have := isLocalHom_of_le_jacobson hjac
  refine ⟨hjac, fun f hf a₀ ha hu ↦ ?_⟩
  have hunit : IsUnit (f.derivative.eval a₀) := isUnit_of_map_unit _ _ hu
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian
    (I := I.map (Quotient.mk J)) (f.map (Quotient.mk J)) (hf.map _) (Quotient.mk J a₀)
    (by simpa [eval_map_apply] using mem_map_of_mem (Quotient.mk J) ha)
    (by simpa [derivative_map, eval_map_apply] using
      (hunit.map (Quotient.mk J)).map (Quotient.mk (I.map (Quotient.mk J))))
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective b
  have hfb : f.eval b ∈ J := by
    apply Quotient.eq_zero_iff_mem.1
    simpa [eval_map_apply] using hb.eq_zero
  have hbaI : b - a₀ ∈ I := by
    rw [← comap_map_mk hJI, mem_comap, map_sub]
    exact hba
  have hder : IsUnit (Quotient.mk J (f.derivative.eval b)) := by
    have heq : Quotient.mk I b = Quotient.mk I a₀ := Quotient.eq.2 hbaI
    have hderI : IsUnit (Quotient.mk I (f.derivative.eval b)) := by
      rw [← eval_map_apply, heq, eval_map_apply]
      exact hunit.map (Quotient.mk I)
    exact (isUnit_of_map_unit (Quotient.mk I) _ hderI).map (Quotient.mk J)
  obtain ⟨a, hfa, hab⟩ := HenselianRing.is_henselian f hf b hfb hder
  exact ⟨a, hfa, by simpa using I.add_mem (hJI hab) hbaI⟩

/-- For `J ≤ I`, a pair is henselian exactly when its two successive pairs are henselian. -/
@[stacks 0DYD]
theorem henselianRing_iff_quotient (hJI : J ≤ I) :
    HenselianRing R I ↔ HenselianRing R J ∧ HenselianRing (R ⧸ J) (I.map (Quotient.mk J)) := by
  constructor
  · intro h
    exact ⟨henselianRing_of_le hJI, inferInstance⟩
  · rintro ⟨hJ, hquot⟩
    exact henselianRing_of_quotient hJI

/-- Passing to the radical of an ideal preserves and reflects henselianity. -/
@[simp]
theorem henselianRing_radical_iff : HenselianRing R I.radical ↔ HenselianRing R I :=
  ⟨fun _ ↦ henselianRing_of_le le_radical, fun _ ↦ inferInstance⟩

/-- Henselianity depends only on the radical: ideals with the same radical are henselian
together. -/
theorem henselianRing_iff_of_radical_eq (h : I.radical = J.radical) :
    HenselianRing R I ↔ HenselianRing R J := by
  rw [← henselianRing_radical_iff, h, henselianRing_radical_iff]

/-- An ideal of nilpotent elements is henselian. No power of the ideal needs to vanish: in
`𝔽₂[x₀, x₁, …] ⧸ (x₀², x₁², …)` the ideal of all `xᵢ` is henselian, although it is not nilpotent. -/
@[stacks 0ALI "the pair is henselian"]
theorem henselianRing_of_le_nilradical (hI : I ≤ nilradical R) : HenselianRing R I :=
  have : HenselianRing R (nilradical R) := henselianRing_radical ⊥
  henselianRing_of_le hI

/-- The extension of an ideal of nilpotent elements along a ring map is henselian. -/
theorem henselianRing_map_of_le_nilradical {S : Type*} [CommRing S] (f : R →+* S)
    (hI : I ≤ nilradical R) : HenselianRing S (I.map f) :=
  henselianRing_of_le_nilradical <| map_le_iff_le_comap.mpr fun _ hx ↦
    mem_nilradical.mpr ((mem_nilradical.mp (hI hx)).map f)

end Ideal

namespace TauCeti

-- see Note [lower instance priority]
/-- A local ring of Krull dimension zero is henselian: its maximal ideal is the nilradical. -/
instance (priority := 100) HenselianLocalRing.of_krullDimLE_zero (R : Type*) [CommRing R]
    [IsLocalRing R] [Ring.KrullDimLE 0 R] : HenselianLocalRing R :=
  have := Ideal.henselianRing_of_le_nilradical (Ring.KrullDimLE.nilradical_eq_maximalIdeal R).ge
  HenselianRing.henselianLocalRing R

end TauCeti
