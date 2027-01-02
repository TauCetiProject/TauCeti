/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.RingTheory.Perfect.Completed.QuotientFlat
import TauCeti.RingTheory.MvPolynomial.RootEquations.Quotient
import TauCeti.RingTheory.WittVector.Root.Equations

/-!
# Making Witt vectors Teichmüller representatives after base change

For a perfect ring `k` of characteristic `p` and a nonunit `P`, we construct a perfect
`P`-adically complete algebra faithfully flat over `k` modulo `P` in which every Witt
vector from `k` becomes a Teichmüller lift modulo `p + [P]v`. The simultaneous equations
are pure powers of the variables modulo `P`. Their quotient is thus free modulo every
power of `P`, which lets us pass to the completed perfection.
-/

public section

open Ideal

namespace WittVector

universe u

/-- After a base change faithfully flat modulo `P`, every Witt vector from the base has
a Teichmüller representative modulo `p + [P]v`. -/
theorem exists_teichmuller_root_cover (p : ℕ) [Fact p.Prime] {k : Type u} [CommRing k]
    [CharP k p] [PerfectRing k p] (P : k) (hP : ¬IsUnit P) (v : WittVector p k) :
    ∃ (S : Type u) (_ : CommRing S) (f : k →+* S), CharP S p ∧ PerfectRing S p ∧
      IsAdicComplete (span {f P}) S ∧
      (Ideal.quotientMap ((span {P}).map f) f le_comap_map).FaithfullyFlat ∧
      ∀ w, ∃ y : S, map f ((p : WittVector p k) + teichmuller p P * v) ∣
        teichmuller p y - map f w := by
  obtain ⟨σ, e, he, h⟩ :=
    exists_rootEquations p P v (id : WittVector p k → _) (surjective_frobenius k p)
  let J := span (Set.range e)
  let i := algebraMap k (MvPolynomial σ k ⧸ J)
  obtain ⟨S, _, g, hc, hp, ha, hf⟩ :=
    TauCeti.exists_perfectRing_isAdicComplete_faithfullyFlat_quotientMap i p P hP
      fun n _ ↦ MvPolynomial.faithfullyFlat_quotientMap_rootEquations p e he n
  refine ⟨S, _, g.comp i, hc, hp, ha, hf, h S (g.comp (Ideal.Quotient.mk J)) ?_⟩
  intro j
  have hj : e j ∈ J := mem_span_range_self (x := j)
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero]

end WittVector
