/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Perfectoid.PreTilt.Sharp.Root

/-!
# A sharp criterion for perfectoid Tate rings

For a prime `p`, a nonzero complete Hausdorff Tate ring `R` and a ring of integral elements
`A`, `isPerfectoidTateRing_iff_isIntegralPerfectoid_and_exists_pseudoUniformizer_untilt`
characterises perfectoidness of `R` using `A` and the sharp map on `PreTilt A p`.

The converse needs only surjectivity of Frobenius modulo `p` on `A`, not that `A` is integral
perfectoid. This is
`isPerfectoidTateRing_of_exists_natCast_dvd_sub_pow_and_pseudoUniformizer_untilt`. It follows from
`TauCeti.Huber.IsRingOfIntegralElements.isPerfectoidTateRing_of_exists_pow_dvd_sub_pow`, which
involves no sharp, applied to the sharp of an iterated inverse Frobenius.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, §3.2, Lemma 3.20
  and the preceding discussion, for the comparison with integral perfectoid rings.
* `IsRingOfIntegralElements.isIntegralPerfectoid` for the forward implication on `A` and
  `isPseudoUniformizer_untilt_iterate_frobeniusEquiv_symm_and_pow_dvd_of_dvd_pow`
  for divisibility by powers of sharps.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid

/-- Let `R` be a complete Hausdorff Tate ring with a bounded ring of integral elements `A` on
which Frobenius is surjective modulo the prime `p`. If `p` is topologically nilpotent in `R` and
the sharp of some `z : PreTilt A p` is a pseudouniformiser of `R`, then `R` is perfectoid
at `p`. -/
theorem isPerfectoidTateRing_of_exists_natCast_dvd_sub_pow_and_pseudoUniformizer_untilt
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    {A : Subring R} (hA : IsRingOfIntegralElements A)
    (hb : IsBounded (A : Set R)) (hF : ∀ x : A, ∃ y, (p : A) ∣ x - y ^ p)
    (hp : IsTopologicallyNilpotent (p : R)) [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] {z : PreTilt A p}
    (hz : IsPseudoUniformizer (z.untilt : R)) : IsPerfectoidTateRing p R := by
  obtain ⟨N, hd⟩ := A.exists_dvd_pow_of_isTopologicallyNilpotent hA.isOpen hz.isUnit
    (b := (p : A)) (by simpa only [Subring.coe_natCast] using hp)
  obtain ⟨hπ, hdiv⟩ :=
    hA.isPseudoUniformizer_untilt_iterate_frobeniusEquiv_symm_and_pow_dvd_of_dvd_pow
      (z := z) hz (Associated.refl _) hd p
  exact hA.isPerfectoidTateRing_of_exists_pow_dvd_sub_pow hb hπ hdiv fun x ↦
    (hF x).imp fun _ ↦ hdiv.trans

-- The right side introduces an existential witness, so this is not a simp rule.
/-- Let `p` be prime, `R` a nonzero complete Hausdorff Tate ring and `A` a ring of integral
elements of `R`. Then `R` is perfectoid at `p` if and only if `A` is bounded and integral
perfectoid at `p`, `p` is topologically nilpotent in `R`, and some `z : PreTilt A p` has
sharp a pseudouniformiser of `R`. Integral perfectoidness of `A` supplies what the sharp map
needs: `p` is not a unit in `A`, and `A` is `p`-adically complete. -/
theorem isPerfectoidTateRing_iff_isIntegralPerfectoid_and_exists_pseudoUniformizer_untilt
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [Nontrivial R]
    {A : Subring R} (hA : IsRingOfIntegralElements A) :
    IsPerfectoidTateRing p R ↔ IsBounded (A : Set R) ∧ IsTopologicallyNilpotent (p : R) ∧
      ∃ _ : IsIntegralPerfectoid p A,
        letI : Fact ¬IsUnit (p : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
        ∃ z : PreTilt A p, IsPseudoUniformizer (z.untilt : R) := by
  constructor
  · intro hR
    have := IsPerfectoidTateRing.isUniform p (R := R)
    have hInt := hA.isIntegralPerfectoid (p := p)
    let : Fact ¬IsUnit (p : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
    obtain ⟨π, hπ, c, hc, -⟩ := hA.exists_pseudoUniformizer_natCast_eq_pow_mul (p := p)
    have := hA.isAdicComplete_span_singleton π hπ
    obtain ⟨z, -, hz⟩ := IsIntegralPerfectoid.exists_associated_untilt (π := π) ⟨c, hc⟩
    exact ⟨hA.isBounded, IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p, hInt, _,
      (hA.isPseudoUniformizer_untilt_iterate_frobeniusEquiv_symm_and_pow_dvd_of_dvd_pow
        hπ hz (dvd_pow_self π one_ne_zero) 0).1⟩
  · rintro ⟨hb, hp, hInt, z, hz⟩
    let : Fact ¬IsUnit (p : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
    exact isPerfectoidTateRing_of_exists_natCast_dvd_sub_pow_and_pseudoUniformizer_untilt
      hA hb IsIntegralPerfectoid.exists_natCast_dvd_sub_pow hp hz

end TauCeti.Perfectoid
