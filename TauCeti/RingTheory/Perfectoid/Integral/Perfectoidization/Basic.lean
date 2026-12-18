/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Perfectoidization.Defs
import TauCeti.RingTheory.Perfectoid.Integral.Perfectoidization.Division
import TauCeti.RingTheory.Perfectoid.Integral.Root.Cover
import TauCeti.RingTheory.Perfectoid.Integral.Root.Descent
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.UniversalDvd.Completed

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

universe u v

variable {p : ℕ} [Fact p.Prime] {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [IsIntegralPerfectoid p R] [IsIntegralPerfectoid p C]

/-- **Surjectivity of perfectoidization** (Bhatt–Scholze, Theorem 7.4). The universal map
from a quotient of an integral perfectoid ring to an integral perfectoid ring is surjective. -/
theorem surjective_perfectoidization (q : R →+* B) (hq : Function.Surjective q)
    (i : B →+* C) (hi : IsPerfectoidization.{u} p i) : Function.Surjective i := by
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
  intro c
  obtain ⟨b, hb⟩ := surjective_perfectoidization_of_root_cover p I _ (hi.comp_ringEquiv e) a
    ha.isPure r hr hI c
  exact ⟨e b, hb⟩

variable (p) in
/-- **Existence of a surjective perfectoidization.** Every quotient of an integral perfectoid
ring admits a surjection to an integral perfectoid ring through which every map to an
integral perfectoid ring factors uniquely. -/
theorem exists_surjective_perfectoidization (q : R →+* B) (hq : Function.Surjective q) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsIntegralPerfectoid p C) (i : B →+* C),
      Function.Surjective i ∧ IsPerfectoidization.{v} p i := by
  rcases subsingleton_or_nontrivial R with h | h
  · have := q.codomain_trivial
    exact ⟨B, _, .of_subsingleton _ _, RingHom.id B, Function.bijective_id.surjective,
      ⟨fun T _ _ ↦ Function.bijective_id⟩⟩
  have : Fact ¬IsUnit (p : R) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  obtain ⟨ξ, -, hξ⟩ :=
    IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := R)
  obtain ⟨S, _, j, -, hp, hc, hdiv, hu⟩ :=
    WittVector.exists_completed_universal_dvd_algebra.{u, max u v} (CharP.cast_eq_zero _ _) ξ
      (RingHom.ker (q.comp (WittVector.fontaineTheta R p)))
  obtain ⟨C, _, _, i, hi⟩ := exists_perfectoidization_of_wittVector_dvd.{u, max u v} q hq hξ j
    hdiv fun T _ _ _ ↦ hu T
  exact ⟨C, _, inferInstance, i, surjective_perfectoidization q hq i hi.down, hi.down⟩

end TauCeti.Perfectoid
