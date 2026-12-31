/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.AdicLift

import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.AdicCompletion.ModPrime
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction

/-!
# Complete rings with perfect reduction are rings of Witt vectors

Let `A` be a `p`-adically complete ring in which `p` is a nonzerodivisor, and let `k` be a perfect
ring of characteristic `p` with an isomorphism `e : k ≃+* A ⧸ (p)`. The lift `W(k) → A` of `e`
(`TauCeti.WittVector.adicLift`) is then an isomorphism, `TauCeti.WittVector.equivOfQuotientEquiv`.
So `A` is determined by the perfect ring `A ⧸ (p)`, and by the universal property of `W(k)` so are
the ring homomorphisms out of `A`: for every `p`-adically complete ring `B`, each ring homomorphism
`A ⧸ (p) → B ⧸ (p)` lifts to exactly one ring homomorphism `A → B`
(`TauCeti.WittVector.existsUnique_comp_mk_eq`).

Rings `A` as above are often called strict `p`-rings, and these results are classical (Serre,
Chapter II, §§5–6). Bhatt and Scholze use them for perfect `δ`-rings in Corollary 2.31.

## Main declarations

* `TauCeti.WittVector.equivOfQuotientEquiv`: the isomorphism `W(k) ≃+* A` lifting
  `k ≃+* A ⧸ (p)`.
* `TauCeti.WittVector.existsUnique_comp_mk_eq`: reduction modulo `p` is fully faithful on
  `p`-torsion-free, `p`-adically complete rings with perfect reduction.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter II,
  §5 (strict `p`-rings, and Proposition 10 on lifting homomorphisms of residue rings) and §6
  (Witt vectors).
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 2.31.
-/

public section

noncomputable section

open Ideal

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {A B k : Type*} [CommRing A] [CommRing B] [CommRing k]

local notation "𝕎" => WittVector p

section Equiv

variable [CharP k p] [PerfectRing k p] [IsAdicComplete (span {(p : A)}) A]

/-- **A `p`-torsion-free, `p`-adically complete ring `A` whose reduction `A ⧸ (p)` is a perfect ring
`k` is the ring of Witt vectors of `k`** (Serre, *Local Fields*, Chapter II, §§5–6), by the unique
ring homomorphism `W(k) → A` lifting `e : k ≃+* A ⧸ (p)`. -/
def equivOfQuotientEquiv (hA : IsRegular (p : A)) (e : k ≃+* A ⧸ span {(p : A)}) : 𝕎 k ≃+* A :=
  RingEquiv.ofBijective (adicLift (span {(p : A)}) (e : k →+* _)) <| by
    set g := adicLift (span {(p : A)}) (e : k →+* _)
    have hg (x) : Ideal.Quotient.mk _ (g x) = e (x.coeff 0) := mk_adicLift _ x
    have hgp : g (p : 𝕎 k) = p := map_natCast g p
    have : IsHausdorff (span {g (p : 𝕎 k)}) A := by rw [hgp]; infer_instance
    refine g.bijective_of_bijective_mod_regular (a := (p : 𝕎 k)) (by rwa [hgp]) (fun x hx ↦ ?_) ?_
    · rw [hgp, ← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, hg,
        map_eq_zero_iff e e.injective] at hx
      exact mem_span_singleton.1 ((mem_span_p_iff_coeff_zero_eq_zero x).2 hx)
    · rw [hgp]
      exact fun y ↦ ⟨teichmuller p (e.symm y), by simp [hg]⟩

/-- `equivOfQuotientEquiv` is the lift `adicLift` of the given isomorphism. -/
theorem coe_equivOfQuotientEquiv (hA : IsRegular (p : A)) (e : k ≃+* A ⧸ span {(p : A)}) :
    (equivOfQuotientEquiv hA e : 𝕎 k →+* A) = adicLift (span {(p : A)}) (e : k →+* _) :=
  (rfl)

/-- The isomorphism `W(k) ≃+* A` reduces modulo `p` to the zeroth Witt coordinate. -/
@[simp]
theorem mk_equivOfQuotientEquiv (hA : IsRegular (p : A)) (e : k ≃+* A ⧸ span {(p : A)}) (x : 𝕎 k) :
    Ideal.Quotient.mk _ (equivOfQuotientEquiv hA e x) = e (x.coeff 0) :=
  mk_adicLift _ x

/-- The zeroth Witt coordinate of the vector corresponding to `a : A` is the class of `a`. -/
@[simp]
theorem coeff_zero_equivOfQuotientEquiv_symm (hA : IsRegular (p : A))
    (e : k ≃+* A ⧸ span {(p : A)}) (a : A) :
    ((equivOfQuotientEquiv hA e).symm a).coeff 0 = e.symm (Ideal.Quotient.mk _ a) := by
  rw [RingEquiv.eq_symm_apply, ← mk_equivOfQuotientEquiv hA, RingEquiv.apply_symm_apply]

end Equiv

/-- **Reduction modulo `p` is fully faithful**: let `A` be a `p`-torsion-free, `p`-adically
complete ring with `A ⧸ (p)` perfect, and `B` a `p`-adically complete ring. Every ring homomorphism
`A ⧸ (p) → B ⧸ (p)` lifts to a unique ring homomorphism `A → B`. For `B ⧸ (p)` perfect this is
Serre, *Local Fields*, Chapter II, §5, Proposition 10. -/
theorem existsUnique_comp_mk_eq [PerfectRing (A ⧸ span {(p : A)}) p]
    [IsAdicComplete (span {(p : A)}) A] [IsAdicComplete (span {(p : B)}) B]
    (hA : IsRegular (p : A)) (φ : A ⧸ span {(p : A)} →+* B ⧸ span {(p : B)}) :
    ∃! f : A →+* B, (Ideal.Quotient.mk _).comp f = φ.comp (Ideal.Quotient.mk _) := by
  cases subsingleton_or_nontrivial A
  · -- `A ⧸ (p) = 0`, so `B ⧸ (p) = 0` and `B = 0`
    have : Subsingleton (B ⧸ span {(p : B)}) :=
      (φ.comp (Ideal.Quotient.mk _)).codomain_trivial
    have : Subsingleton B := IsHausdorff.subsingleton (R := B) <| by
      rw [← Ideal.Quotient.subsingleton_iff.1 this]
      infer_instance
    let := uniqueOfSubsingleton (0 : A)
    let := uniqueOfSubsingleton (0 : B)
    exact ⟨(RingEquiv.ofUnique : A ≃+* B), RingHom.ext fun _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  · have := IsHausdorff.charP_quotient_span_natCast (p := p) (A := A) inferInstance
    let e := equivOfQuotientEquiv hA (RingEquiv.refl _)
    refine ⟨(adicLift _ φ).comp (e.symm : A →+* _), RingHom.ext fun a ↦ by simp [e],
      fun f hf ↦ RingHom.ext fun a ↦ ?_⟩
    have h : f.comp (e : _ →+* A) = adicLift _ φ := eq_adicLift φ <| RingHom.ext fun x ↦ by
      simpa [e] using congr($hf (e x))
    simp [← h]

end TauCeti.WittVector
