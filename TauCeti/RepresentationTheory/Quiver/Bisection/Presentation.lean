/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Bisection.Basic

/-!
# Bisected presentations with equal lifts

In a bisected presentation the bad-pair relation uses the two arrow systems in a
specific order. We identify the case when both systems come from the same algebra map
with special biserial presentations on the given quiver.

See R. Vila-Freyer and W. Crawley-Boevey, *The structure of biserial algebras*,
Definitions 1–3, and J. Külshammer, *Biserial algebras via subalgebras and the path
algebra of D₄*, Definition 2.2.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w z

/-- Two presentations of the same algebra on a bisected quiver, agreeing on the
vertices. We require both kernels to be admissible. In a bad composite the first
arrow is lifted by `p` and the second by `q`. -/
@[ext]
structure BisectedPresentation (k : Type w) (A : Type z) (Q : Type u)
    [CommSemiring k] [Semiring A] [Algebra k A] [Quiver.{v} Q] [Finite Q]
    extends Bisection Q where
  /-- The lifts used for the first arrow. -/
  p : pathAlgebra k Q →ₐ[k] A
  /-- The lifts used for the second arrow. -/
  q : pathAlgebra k Q →ₐ[k] A
  /-- The first set of lifts generates the algebra together with the vertices. -/
  p_surjective : Function.Surjective p
  /-- The second set of lifts generates the algebra together with the vertices. -/
  q_surjective : Function.Surjective q
  /-- The first system presents the algebra by admissible relations. -/
  p_admissible : IsAdmissibleIdeal (RingHom.ker p.toRingHom)
  /-- The second system presents the algebra by admissible relations. -/
  q_admissible : IsAdmissibleIdeal (RingHom.ker q.toRingHom)
  /-- The vertex idempotents do not depend on the choice of lifts. -/
  p_vertexIdempotent_eq : ∀ i : Q, p (vertexIdempotent k i) = q (vertexIdempotent k i)
  /-- Bad pairs vanish under mixed multiplication. -/
  q_mul_p_eq_zero : ∀ ⦃i j l : Q⦄ (a : i ⟶ j) (b : j ⟶ l),
    sourceSign b ≠ targetSign a → q (ofArrow b) * p (ofArrow a) = 0

variable {k : Type w} {A : Type z} {Q : Type u} [Quiver.{v} Q] [Finite Q]

section Semiring

variable [CommSemiring k] [Semiring A] [Algebra k A]

/-- Compatibility with the kernel of an algebra map is the unmixed bad-pair equation. -/
theorem Bisection.compatible_ker_iff (s : Bisection Q) (f : pathAlgebra k Q →ₐ[k] A) :
    s.Compatible (RingHom.ker f.toRingHom) ↔ ∀ ⦃i j l : Q⦄ (a : i ⟶ j) (b : j ⟶ l),
      s.sourceSign b ≠ s.targetSign a → f (ofArrow b) * f (ofArrow a) = 0 := by
  simp only [compatible_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]

namespace BisectedPresentation

/-- Use a single compatible presentation for both systems of lifts. -/
def diagonal (s : Bisection Q) (f : pathAlgebra k Q →ₐ[k] A)
    (hf : Function.Surjective f) (ha : IsAdmissibleIdeal (RingHom.ker f.toRingHom))
    (hs : s.Compatible (RingHom.ker f.toRingHom)) : BisectedPresentation k A Q where
  toBisection := s
  p := f
  q := f
  p_surjective := hf
  q_surjective := hf
  p_admissible := ha
  q_admissible := ha
  p_vertexIdempotent_eq _ := rfl
  q_mul_p_eq_zero := (s.compatible_ker_iff f).mp hs

variable (s : Bisection Q) (f : pathAlgebra k Q →ₐ[k] A)
    (hf : Function.Surjective f) (ha : IsAdmissibleIdeal (RingHom.ker f.toRingHom))
    (hs : s.Compatible (RingHom.ker f.toRingHom))

@[simp]
theorem diagonal_toBisection : (diagonal s f hf ha hs).toBisection = s := (rfl)

@[simp]
theorem diagonal_p : (diagonal s f hf ha hs).p = f := (rfl)

@[simp]
theorem diagonal_q : (diagonal s f hf ha hs).q = f := (rfl)

/-- When both systems coincide, the mixed equations give compatibility with the kernel. -/
theorem compatible_of_eq (P : BisectedPresentation k A Q) (h : P.p = P.q) :
    P.toBisection.Compatible (RingHom.ker P.p.toRingHom) := by
  apply (P.toBisection.compatible_ker_iff P.p).mpr
  intro i j l a b hne
  simpa only [← h] using P.q_mul_p_eq_zero a b hne

/-- Equal lifts force special biseriality of the actual presentation. -/
theorem isSpecialBiserialPresentation_of_eq (P : BisectedPresentation k A Q) (h : P.p = P.q) :
    IsSpecialBiserialPresentation (RingHom.ker P.p.toRingHom) :=
  (isSpecialBiserialPresentation_iff_exists_compatible_bisection P.p_admissible).mpr
    ⟨_, P.compatible_of_eq h⟩

end BisectedPresentation

/-- A fixed map supplies both halves of a bisected presentation precisely when it is
surjective and its kernel is special biserial. -/
theorem exists_bisectedPresentation_p_eq_and_q_eq_iff (f : pathAlgebra k Q →ₐ[k] A) :
    (∃ P : BisectedPresentation k A Q, P.p = f ∧ P.q = f) ↔
      Function.Surjective f ∧ IsSpecialBiserialPresentation (RingHom.ker f.toRingHom) := by
  constructor
  · rintro ⟨P, rfl, h⟩
    exact ⟨P.p_surjective, P.isSpecialBiserialPresentation_of_eq h.symm⟩
  · rintro ⟨hf, hi⟩
    obtain ⟨s, hs⟩ :=
      (isSpecialBiserialPresentation_iff_exists_compatible_bisection hi.isAdmissibleIdeal).mp hi
    exact ⟨.diagonal s f hf hi.isAdmissibleIdeal hs, rfl, rfl⟩

end Semiring

/-- The canonical quotient map can serve as both systems of lifts exactly in the
special biserial case. -/
theorem isSpecialBiserialPresentation_iff_exists_bisectedPresentation_mkₐ [CommRing k]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    IsSpecialBiserialPresentation I ↔
      ∃ P : BisectedPresentation k (pathAlgebra k Q ⧸ I) Q,
        P.p = Ideal.Quotient.mkₐ k I ∧ P.q = Ideal.Quotient.mkₐ k I := by
  simp only [exists_bisectedPresentation_p_eq_and_q_eq_iff, AlgHom.toRingHom_eq_coe,
    Ideal.Quotient.mkₐ_ker,
    and_iff_right (Ideal.Quotient.mkₐ_surjective k I)]

end TauCeti.PathAlgebra
