/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Perfectoid.PreTilt.SharpRoot

/-!
# A sharp criterion for perfectoid Tate rings

For a prime `p`, a nonzero complete Hausdorff Tate ring `R` and a ring of integral elements
`A`, `isPerfectoidTateRing_iff_isIntegralPerfectoid_and_exists_pseudoUniformizer_untilt`
characterises perfectoidness of `R` using `A` and the sharp map on `PreTilt A p`.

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

-- The right side introduces an existential witness, so this is not a simp rule.
/-- Let `p` be prime, `R` a nonzero complete Hausdorff Tate ring and `A` a ring of integral
elements of `R`. Then `R` is perfectoid at `p` if and only if `A` is bounded and integral
perfectoid at `p`, `p` is topologically nilpotent in `R`, and some `z : PreTilt A p` has
sharp a pseudouniformiser of `R`. The witness includes the nonunit and completeness
conditions needed to form the sharp. -/
theorem isPerfectoidTateRing_iff_isIntegralPerfectoid_and_exists_pseudoUniformizer_untilt
    {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [Nontrivial R]
    {A : Subring R} (hA : IsRingOfIntegralElements A) :
    IsPerfectoidTateRing p R ↔ IsBounded (A : Set R) ∧ IsIntegralPerfectoid p A ∧
      IsTopologicallyNilpotent (p : R) ∧
      ∃ (hp : ¬IsUnit (p : A)) (hc : IsAdicComplete (Ideal.span {(p : A)}) A),
        letI : Fact ¬IsUnit (p : A) := ⟨hp⟩
        letI : IsAdicComplete (Ideal.span {(p : A)}) A := hc
        ∃ z : PreTilt A p, IsPseudoUniformizer (z.untilt : R) := by
  constructor
  · intro hR
    have := IsPerfectoidTateRing.isUniform p (R := R)
    have hInt := hA.isIntegralPerfectoid (p := p)
    have hp := hA.not_isUnit_natCast (p := p)
    let : Fact ¬IsUnit (p : A) := ⟨hp⟩
    obtain ⟨π, hπ, c, hc, -⟩ := hA.exists_pseudoUniformizer_natCast_eq_pow_mul (p := p)
    have := hA.isAdicComplete_span_singleton π hπ
    obtain ⟨z, -, u, hu⟩ := IsIntegralPerfectoid.exists_associated_untilt (π := π) ⟨c, hc⟩
    refine ⟨hA.isBounded, hInt, IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p,
      hp, inferInstance, z, ?_⟩
    rw [← hu, Subring.coe_mul, mul_comm]
    exact hπ.mul_left_of_isUnit_of_isPowerBounded (u.isUnit.map A.subtype)
      (hA.isPowerBounded_of_mem (u : A).property)
  · rintro ⟨hb, hInt, hp, hnu, hc, z, hz⟩
    let : Fact ¬IsUnit (p : A) := ⟨hnu⟩
    obtain ⟨N, hd⟩ := A.exists_dvd_pow_of_isTopologicallyNilpotent hA.isOpen hz.isUnit
      (b := (p : A)) (by simpa only [Subring.coe_natCast] using hp)
    obtain ⟨hπ, hdiv⟩ :=
      hA.isPseudoUniformizer_untilt_iterate_frobeniusEquiv_symm_and_pow_dvd_of_dvd_pow
        (z := z) hz (Associated.refl _) hd p
    have := A.isAdicComplete_span_singleton hA.isOpen hb _ hπ
    exact .of_bijective_frobeniusModPow hA.isOpen hb hπ hdiv
      (IsIntegralPerfectoid.frobeniusModPow_bijective hdiv)

end TauCeti.Perfectoid
