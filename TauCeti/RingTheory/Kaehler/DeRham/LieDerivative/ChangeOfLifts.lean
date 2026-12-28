/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Changing both lifts on a Čech intersection

On a double intersection the Katz–Oda action takes the Lie derivative along the first
lift and adds the contraction of the second vertex form by the difference of the lifts,
with sign `(-1)^b` in form degree `b`. This is the ordinary-form case of Katz (1972),
(3.4.1.5). For two choices of lifts, the diagonal contractions by their vertical changes
give a homotopy `H`: the difference of the corrected actions is `D H + H D`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect
  to parameters*, J. Math. Kyoto Univ. **8** (1968), §3, Theorem 2 (Čech construction,
  as cited in GaussManinAndKatzPCurvature §3.3).
* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), p. 45, (3.4.1.5) (signed first-edge term).
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

/-- The two corrected actions on the restricted vertex and edge forms differ by
the total differential anticommuted with the vertex contractions. -/
theorem deRhamLieDeriv_change_of_lifts {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k S] [Algebra R S] {P Q P' Q' : Derivation k S S} {α β ε ε' : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (hε' : ∀ s, P' s - Q' s = ε' s)
    (hα : ∀ s, P s - P' s = α s) (hβ : ∀ s, Q s - Q' s = β s)
    (x y z : ExteriorAlgebra S Ω[S⁄R]) :
    let E := ExteriorAlgebra S Ω[S⁄R]
    let σ := involute (Q := (0 : QuadraticForm S Ω[S⁄R]))
    let I := fun δ : Derivation R S S ↦
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential
    let d := extDeriv R S
    let D := fun w : E × E × E ↦ (d w.1, d w.2.1, d w.2.2 + σ (w.2.1 - w.1))
    let H := fun w : E × E × E ↦ (I α w.1, I β w.2.1, I α w.2.2)
    let hQ := D_algebraMap_eq_zero_of_sub_eq hP hε
    (P.deRhamLieDeriv hP x, Q.deRhamLieDeriv hQ y, P.deRhamLieDeriv hP z + I ε (σ y)) -
      (P'.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hα) x,
       Q'.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hQ hβ) y,
       P'.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hα) z + I ε' (σ y)) =
      D (H (x, y, z)) + H (D (x, y, z)) := by
  intro E σ I d D H hQ
  have he : ε - ε' = α - β := by
    ext s
    rw [_root_.sub_apply, _root_.sub_apply, ← hε, ← hε', ← hα, ← hβ, sub_sub_sub_comm]
  have hi : I ε (σ y) - I ε' (σ y) = I α (σ y) - I β (σ y) := by
    have hl := congrArg (KaehlerDifferential.linearMapEquivDerivation R S).symm he
    simp only [map_sub, KaehlerDifferential.linearMapEquivDerivation_symm_apply] at hl
    dsimp only [I]
    rw [← LinearMap.sub_apply, ← LinearMap.sub_apply, ← map_sub, ← map_sub, hl]
  refine Prod.ext (deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq
    hP hα x) (Prod.ext (deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq
    hQ hβ y) ?_)
  dsimp only [D, H, Prod.snd_sub, Prod.snd_add]
  rw [add_sub_add_comm, hi, map_sub, map_add, map_sub]
  dsimp only [σ, d, I]
  rw [deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hα,
    involute_contractLeft, involute_contractLeft, map_sub]
  abel

end Derivation
