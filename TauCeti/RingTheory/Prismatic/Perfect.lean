/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.Prismatic.Prism
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.DeltaRing.Distinguished.Quotient
import TauCeti.RingTheory.DeltaRing.Torsion
import TauCeti.RingTheory.Prismatic.Frobenius.Pullback
import TauCeti.RingTheory.Prismatic.Orientation

/-!
# Perfect prisms are orientable and bounded

Let `(B, J)` be a perfect prism, that is, a prism on a `δ`-ring `B` whose Frobenius lift `φ` is
bijective. For every prism the ideal `φ(J) B` is principal
(`TauCeti.Prism.isPrincipal_map_frobenius`); as `φ` is an automorphism of `B`, so is `J`. Hence
`(B, J)` is orientable, and `B ⧸ J` is the quotient of `B` by a distinguished element. A perfect
`δ`-ring is `p`-torsion-free with reduced reduction modulo `p`, so the torsion bound for such
quotients (`TauCeti.DeltaRing.IsDistinguished.torsion'_powers_eq_torsionBy`) gives
`(B ⧸ J)[p ^ ∞] = (B ⧸ J)[p]`. In particular `(B, J)` is bounded.

Moreover `B`, being derived `p`-complete and `p`-torsion-free, is `p`-adically separated, so every
distinguished element of `B` is a nonzerodivisor, whether or not it lies in `J`.

## Main results

* `TauCeti.Prism.isOrientable_of_isPerfect`: a perfect prism is orientable.
* `TauCeti.Prism.natCast_mul_eq_zero_of_isPerfect`: an element of `B ⧸ J` killed by a power of `p`
  is killed by `p`.
* `TauCeti.Prism.torsion'_powers_eq_torsionBy_of_isPerfect`: `(B ⧸ J)[p ^ ∞] = (B ⧸ J)[p]`.
* `TauCeti.Prism.isBounded_of_isPerfect`: a perfect prism is bounded.
* `TauCeti.Prism.mem_nonZeroDivisors_of_isPerfect`: distinguished elements of the ring of a perfect
  prism are nonzerodivisors.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.34, Lemma 3.6 and Lemma 3.8.
-/

public section

namespace TauCeti.Prism

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B] (P : Prism p B)

/-- **A perfect prism is orientable** (Bhatt and Scholze, Lemma 3.8): if `φ(J) B = (d)`, then
`J = (φ⁻¹ d)`. -/
theorem isOrientable_of_isPerfect (hB : IsPerfect p B) : P.IsOrientable := by
  obtain ⟨d, hd⟩ := P.isPrincipal_map_frobenius
  refine P.isOrientable_iff.2 ⟨hB.frobeniusEquiv.symm d, ?_⟩
  rw [← Ideal.comap_map_of_bijective _ hB.bijective (I := P.ideal), hd]
  ext x
  rw [Ideal.mem_comap, Ideal.submodule_span_eq, Ideal.submodule_span_eq, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton, ← map_dvd_iff hB.frobeniusEquiv (a := hB.frobeniusEquiv.symm d),
    RingEquiv.apply_symm_apply, IsPerfect.frobeniusEquiv_apply]

/-- **The sharp torsion bound for perfect prisms** (Bhatt and Scholze, Lemma 3.8): for a perfect
prism `(B, J)`, the submodule of elements of `B ⧸ J` killed by a power of `p` is the submodule of
elements killed by `p`. -/
theorem torsion'_powers_eq_torsionBy_of_isPerfect (hB : IsPerfect p B) :
    Submodule.torsion' (B ⧸ P.ideal) (B ⧸ P.ideal) (Submonoid.powers (p : B ⧸ P.ideal)) =
      Submodule.torsionBy (B ⧸ P.ideal) (B ⧸ P.ideal) (p : B ⧸ P.ideal) := by
  obtain ⟨d⟩ := (P.isOrientable_of_isPerfect hB).nonempty_orientation
  have := hB.isReduced_quotient
  rw [d.ideal_eq]
  exact d.isDistinguished.torsion'_powers_eq_torsionBy hB.isRegular_natCast

/-- For a perfect prism `(B, J)`, an element of `B ⧸ J` killed by a power of `p` is killed by `p`
(Bhatt and Scholze, Lemma 3.8). -/
theorem natCast_mul_eq_zero_of_isPerfect (hB : IsPerfect p B) {x : B ⧸ P.ideal} {n : ℕ}
    (hx : (p : B ⧸ P.ideal) ^ n * x = 0) : (p : B ⧸ P.ideal) * x = 0 := by
  have h : x ∈ Submodule.torsion' (B ⧸ P.ideal) (B ⧸ P.ideal)
      (Submonoid.powers (p : B ⧸ P.ideal)) := ⟨⟨_, n, rfl⟩, hx⟩
  rwa [P.torsion'_powers_eq_torsionBy_of_isPerfect hB, Submodule.mem_torsionBy_iff,
    smul_eq_mul] at h

/-- **A perfect prism is bounded** (Bhatt and Scholze, Lemma 3.8). -/
theorem isBounded_of_isPerfect (hB : IsPerfect p B) : P.IsBounded :=
  P.isBounded_iff.2 ⟨1, fun _ ⟨_, hx⟩ ↦ by
    rw [pow_one]
    exact P.natCast_mul_eq_zero_of_isPerfect hB hx⟩

include P in
/-- **Distinguished elements of the ring of a perfect prism are nonzerodivisors** (Bhatt and
Scholze, Lemma 2.34). -/
theorem mem_nonZeroDivisors_of_isPerfect (hB : IsPerfect p B) {d : B} (hd : IsDistinguished p d) :
    d ∈ nonZeroDivisors B := by
  have := hB.isReduced_quotient
  have := (P.isDerivedComplete.of_le le_sup_left).isHausdorff_span_singleton_of_isSMulRegular
    hB.isRegular_natCast.left
  exact hd.mem_nonZeroDivisors

end TauCeti.Prism
