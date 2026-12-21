/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Path.Power
public import TauCeti.RepresentationTheory.Quiver.String.Basic
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Periodic strings for admissible ideals

A nonempty closed word whose powers are all strings must use both orientations.
Indeed, admissibility kills every sufficiently long path in the original quiver.
-/

public section

namespace TauCeti.PathAlgebra.IsString

open _root_.Quiver

universe u v w

variable {k : Type w} [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] {a : Q}
  {p : Path (Symmetrify.of.obj a) (Symmetrify.of.obj a)}

/-- A nonempty periodic string cannot consist entirely of direct letters. -/
theorem not_direct_of_loopPow (hI : IsAdmissibleIdeal I) (hp : p.length ≠ 0)
    (h : ∀ n, IsString I (p.loopPow n)) :
    ¬ ∃ q : Path a a, Symmetrify.of.mapPath q = p := by
  rintro ⟨q, rfl⟩
  rw [Prefunctor.length_mapPath] at hp
  obtain ⟨N, hN⟩ := hI.exists_ofPath_mem
  have hlen : N + 1 ≤ (q.loopPow (N + 1)).length := by
    rw [Path.length_loopPow]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp)
  refine (h (N + 1)).direct (q.loopPow (N + 1)) (by omega) ?_ (hN _ ((Nat.le_succ N).trans hlen))
  rw [Prefunctor.mapPath_loopPow Symmetrify.of q]

/-- A nonempty periodic string cannot consist entirely of inverse letters. -/
theorem not_inverse_of_loopPow (hI : IsAdmissibleIdeal I) (hp : p.length ≠ 0)
    (h : ∀ n, IsString I (p.loopPow n)) :
    ¬ ∃ q : Path a a, (Symmetrify.of.mapPath q).reverse = p := by
  have hr : ∀ n, IsString I (p.reverse.loopPow n) := fun n => by
    simpa only [Path.reverse_loopPow] using (h n).reverse
  rintro ⟨q, hq⟩
  apply not_direct_of_loopPow hI (by simpa only [Path.length_reverse] using hp) hr
  exact ⟨q, by rw [← hq, Path.reverse_reverse]⟩

end TauCeti.PathAlgebra.IsString
