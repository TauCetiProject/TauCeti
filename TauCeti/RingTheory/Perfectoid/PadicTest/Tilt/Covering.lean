/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
import TauCeti.RingTheory.Perfectoid.PadicTest.Covering
import TauCeti.RingTheory.Perfectoid.PreTilt.Lift

/-!
# Covering points in the tilts of p-adic tests

Let `B` be a perfect `PreTilt R p`-algebra with an algebra map to the tilt of some `p`-adic test
over `R`. Then there are a test `c₀` and a point `y : B → c₀♭` such that every point `B → c♭` in the
tilt of a test `c` is the composite of `y` with the tilt of a map of tests `c₀ ⟶ c`
(`TauCeti.PadicTest.exists_coveringTiltPoint`). The map `c₀ ⟶ c` need not be unique.

Let `Ainf = W(PreTilt R p)` act on `R` through Fontaine's map and on `W(B)` through functoriality of
Witt vectors. Points `B → c♭` correspond, naturally in `c`, to `R`-algebra maps
`R ⊗[Ainf] W(B) → c.ProdRing` (`TauCeti.PreTilt.wittVectorAlgHomEquiv`), so the statement follows
from the covering points of the `R`-algebra `R ⊗[Ainf] W(B)` in the rings of tests
(`TauCeti.PadicTest.exists_coveringPoint`). It supplies the cover used in almost descent for perfect
algebras.

## Provenance

Adapted from `New.Variety.exists_isPointwiseSurjective_and_isAcyclicAt` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R B : Type u} [CommRing R] [CommRing B]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Algebra (PreTilt R p) B] [PerfectRing B p]

/-- A perfect algebra with a point in the tilt of a test has a point through which every point
in the tilt of any test factors. -/
theorem exists_coveringTiltPoint
    (h : ∃ c : PadicTest p R, Nonempty (B →ₐ[PreTilt R p] c.TiltRing)) :
    ∃ (c₀ : PadicTest p R) (y : B →ₐ[PreTilt R p] c₀.TiltRing),
      ∀ (c : PadicTest p R) (g : B →ₐ[PreTilt R p] c.TiltRing),
        ∃ f : c₀ ⟶ c, (c₀.tiltAlgHom f).comp y = g := by
  let : Algebra (WittVector p (PreTilt R p)) R := (WittVector.fontaineTheta R p).toAlgebra
  let : Algebra (WittVector p (PreTilt R p)) (WittVector p B) :=
    (WittVector.map (algebraMap (PreTilt R p) B)).toAlgebra
  have hR : algebraMap (WittVector p (PreTilt R p)) R = WittVector.fontaineTheta R p :=
    RingHom.algebraMap_toAlgebra _
  have hB : algebraMap (WittVector p (PreTilt R p)) (WittVector p B) =
      WittVector.map (algebraMap (PreTilt R p) B) := RingHom.algebraMap_toAlgebra _
  -- `Ainf` acts on the ring of every test through `R`.
  let (c : PadicTest p R) : Algebra (WittVector p (PreTilt R p)) c.ProdRing :=
    ((algebraMap R c.ProdRing).comp (algebraMap (WittVector p (PreTilt R p)) R)).toAlgebra
  have (c : PadicTest p R) : IsScalarTower (WittVector p (PreTilt R p)) R c.ProdRing :=
    IsScalarTower.of_algebraMap_eq' rfl
  -- The tilt of the base acts on the tilt of a test through the tilt of the structure map.
  have halg (c : PadicTest p R) : algebraMap (PreTilt R p) c.TiltRing =
      PreTilt.map p (algebraMap R c.ProdRing) := by
    rw [algebraMap_tiltRing, algebraMap_prodRing]
  have hcomp (c : PadicTest p R) (g : B →ₐ[PreTilt R p] c.TiltRing) :
      (g : B →+* c.TiltRing).comp (algebraMap (PreTilt R p) B) =
        PreTilt.map p (algebraMap R c.ProdRing) :=
    g.comp_algebraMap.trans (halg c)
  -- Points of `B` in the tilt of a test are `R`-algebra maps `R ⊗[Ainf] W(B) → c.ProdRing`.
  let e (c : PadicTest p R) := PreTilt.wittVectorAlgHomEquiv p B c.ProdRing R hR hB
  obtain ⟨c, ⟨g⟩⟩ := h
  obtain ⟨c₀, x, hx⟩ := exists_coveringPoint p ⟨c, ⟨e c ⟨g, hcomp c g⟩⟩⟩
  let y := (e c₀).symm x
  refine ⟨c₀, { y.val with
    commutes' := RingHom.congr_fun (y.property.trans (halg c₀).symm) }, fun c' g' ↦ ?_⟩
  obtain ⟨f, hf⟩ := hx c' (e c' ⟨g', hcomp c' g'⟩)
  rw [← (e c₀).apply_symm_apply x, PreTilt.comp_wittVectorAlgHomEquiv] at hf
  refine ⟨f, AlgHom.ext fun b ↦ ?_⟩
  exact (c₀.tiltAlgHom_apply f (y.val b)).trans
    (RingHom.congr_fun (congrArg Subtype.val ((e c').injective hf)) b)

end TauCeti.PadicTest
