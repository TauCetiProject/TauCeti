/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Division
import TauCeti.RingTheory.Perfectoid.Integral.Root.Cover
import TauCeti.RingTheory.Perfectoid.Integral.Root.Descent
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.CompletedDivision

/-!
# Surjectivity of perfectoidization

Let `B` be a quotient of an integral perfectoid ring `R`. If `i : B → C` exhibits `C` as
the universal integral perfectoid `B`-algebra, then `i` is surjective. No finiteness
hypothesis on the defining ideal or completeness hypothesis on the quotient is needed.

For existence, present `B` as a quotient of `W(R♭)`. We adjoin the quotients of the defining
relations by a generator of Fontaine's kernel, perfect and complete the resulting coefficient
ring, and take its untilt.

After a base change faithfully flat modulo `p`, every element of `R` admits compatible
`p`-power roots. Apply this to generators of the defining ideal and descend surjectivity
from the calculation for rooted quotients.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Proposition 7.2,
  Corollary 7.3 and Theorem 7.4.
-/

public section

namespace TauCeti.Perfectoid

universe u

variable {p : ℕ} [Fact p.Prime] {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [IsIntegralPerfectoid p R] [IsIntegralPerfectoid p C]

/-- **Surjectivity of perfectoidization** (Bhatt–Scholze, Theorem 7.4). The universal map
from a quotient of an integral perfectoid ring to an integral perfectoid ring is surjective. -/
theorem surjective_perfectoidization (q : R →+* B) (hq : Function.Surjective q)
    (i : B →+* C) (hi : ∀ (T : Type u) [CommRing T] [IsIntegralPerfectoid p T],
      Function.Bijective fun g : C →+* T ↦ g.comp i) : Function.Surjective i := by
  let I := RingHom.ker q
  let e : R ⧸ I ≃+* B := RingHom.quotientKerEquivOfSurjective hq
  obtain ⟨D, _, _, a, ha, hroots⟩ := exists_isIntegralPerfectoid_root_cover p R
  choose r hr₀ hr using fun j : I ↦ hroots j
  have hI : I.map a = Ideal.span (Set.range fun j ↦ r j 0) := by
    simp only [hr₀]
    conv_lhs => rw [← Ideal.span_eq I, Ideal.map_span]
    congr 1
    ext x
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩, fun ⟨y, h⟩ ↦ ⟨y, y.property, h⟩⟩
  suffices Function.Surjective (i.comp e.toRingHom) from fun c ↦ by
    obtain ⟨b, hb⟩ := this c
    exact ⟨e b, hb⟩
  refine surjective_perfectoidization_of_root_cover p I _ ?_ a ha.isPure r hr hI
  intro T _ _
  constructor
  · intro g h hgh
    apply (hi T).injective
    exact (RingHom.cancel_right e.surjective).mp hgh
  · intro h
    obtain ⟨g, hg⟩ := (hi T).surjective (h.comp e.symm.toRingHom)
    refine ⟨g, ?_⟩
    change g.comp i = h.comp e.symm.toRingHom at hg
    ext x
    exact (RingHom.congr_fun hg (e x)).trans (congrArg h (e.symm_apply_apply x))

variable (p) in
/-- **Existence of a surjective perfectoidization.** Every quotient of an integral perfectoid
ring admits a surjection to an integral perfectoid ring through which every map to an
integral perfectoid ring factors uniquely. -/
theorem exists_surjective_perfectoidization (q : R →+* B) (hq : Function.Surjective q) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsIntegralPerfectoid p C) (i : B →+* C),
      Function.Surjective i ∧
        ∀ (T : Type u) [CommRing T] [IsIntegralPerfectoid p T],
          Function.Bijective fun g : C →+* T ↦ g.comp i := by
  rcases subsingleton_or_nontrivial R with h | h
  · have := q.codomain_trivial
    exact ⟨B, _, .of_subsingleton _ _, RingHom.id B, Function.bijective_id.surjective,
      fun T _ _ ↦ Function.bijective_id⟩
  have : Fact ¬IsUnit (p : R) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  obtain ⟨ξ, -, hξ⟩ :=
    IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := R)
  obtain ⟨S, _, j, -, hp, hc, hdiv, hu⟩ :=
    WittVector.exists_completed_division_algebra (CharP.cast_eq_zero _ _) ξ
      (RingHom.ker (q.comp (WittVector.fontaineTheta R p)))
  obtain ⟨C, _, _, i, hi⟩ := exists_perfectoidization_of_wittVector_dvd q hq hξ j hdiv
    fun T _ _ _ ↦ hu T
  exact ⟨C, _, inferInstance, i, surjective_perfectoidization q hq i hi, hi⟩

end TauCeti.Perfectoid
