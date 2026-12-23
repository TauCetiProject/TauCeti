/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Covering
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt
import TauCeti.RingTheory.Perfectoid.PreTilt.Lift

/-!
# Covering points in the tilts of p-adic tests

Adapted from `New.Variety.exists_isPointwiseSurjective_and_isAcyclicAt` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R B : Type u} [CommRing R] [CommRing B]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Algebra (PreTilt R p) B] [PerfectRing B p]
  [Algebra (WittVector p (PreTilt R p)) R] [Algebra (WittVector p (PreTilt R p)) (WittVector p B)]

local notation "Ainf" => WittVector p (PreTilt R p)

/-- The algebra structure over the Witt vectors of the base tilt on the product ring of a test,
obtained by composing the structure maps through the base ring `R`. -/
noncomputable local instance (c : PadicTest p R) : Algebra Ainf c.ProdRing :=
  (algebraMap R c.ProdRing).comp (algebraMap Ainf R) |>.toAlgebra

local instance (c : PadicTest p R) : IsScalarTower Ainf R c.ProdRing :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [IsAdicComplete (Ideal.span {(p : R)}) R] [Algebra Ainf R] in
private theorem tiltPoint_algebraMap (c : PadicTest p R) :
    algebraMap (PreTilt R p) c.TiltRing = PreTilt.map p (algebraMap R c.ProdRing) :=
  c.algebraMap_tiltRing.trans (congrArg (PreTilt.map p) c.algebraMap_prodRing.symm)

omit [IsAdicComplete (Ideal.span {(p : R)}) R] [Algebra Ainf R]
  [PerfectRing B p] [Algebra Ainf (WittVector p B)] in
private theorem tiltPoint_comp_algebraMap (c : PadicTest p R) (f : B →ₐ[PreTilt R p] c.TiltRing) :
    f.toRingHom.comp (algebraMap (PreTilt R p) B) = PreTilt.map p (algebraMap R c.ProdRing) :=
  f.comp_algebraMap.trans (tiltPoint_algebraMap c)

private noncomputable def tiltPointEquiv (c : PadicTest p R)
    (hR : algebraMap Ainf R = WittVector.fontaineTheta R p)
    (hB : algebraMap Ainf (WittVector p B) = WittVector.map (algebraMap (PreTilt R p) B)) :
    (B →ₐ[PreTilt R p] c.TiltRing) ≃ (R ⊗[Ainf] WittVector p B →ₐ[R] c.ProdRing) := by
  let e : (B →ₐ[PreTilt R p] c.TiltRing) ≃
      {f : B →+* c.TiltRing //
        f.comp (algebraMap (PreTilt R p) B) = PreTilt.map p (algebraMap R c.ProdRing)} :=
    { toFun := fun f ↦ ⟨f.toRingHom, tiltPoint_comp_algebraMap c f⟩
      invFun := fun f ↦ { f.val with
        commutes' := fun b ↦
          RingHom.congr_fun (f.prop.trans (tiltPoint_algebraMap c).symm) b }
      left_inv := fun f ↦ AlgHom.ext fun _ ↦ rfl
      right_inv := fun f ↦ Subtype.ext (RingHom.ext fun _ ↦ rfl) }
  exact e.trans (PreTilt.wittVectorAlgHomEquiv p B c.ProdRing R hR hB)

private theorem tiltPointEquiv_natural {c d : PadicTest p R}
    (hR : algebraMap Ainf R = WittVector.fontaineTheta R p)
    (hB : algebraMap Ainf (WittVector p B) = WittVector.map (algebraMap (PreTilt R p) B))
    (f : c ⟶ d) (g : B →ₐ[PreTilt R p] c.TiltRing) :
    f.comp (tiltPointEquiv c hR hB g) = tiltPointEquiv d hR hB ((c.tiltAlgHom f).comp g) := by
  have h₀ := PreTilt.comp_wittVectorAlgHomEquiv hR hB f
    ⟨g.toRingHom, tiltPoint_comp_algebraMap c g⟩
  have hf : ((c.tiltAlgHom f).comp g).toRingHom =
      (PreTilt.map p f.toRingHom).comp g.toRingHom :=
    RingHom.ext fun x ↦ c.tiltAlgHom_apply f (g x)
  dsimp only [tiltPointEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  exact h₀.trans
    (congrArg (PreTilt.wittVectorAlgHomEquiv p B d.ProdRing R hR hB) (Subtype.ext hf.symm))

/-- A perfect algebra with a point in the tilt of a test has a point through which every point
in the tilt of any test factors. -/
theorem exists_coveringTiltPoint
    (hR : algebraMap Ainf R = WittVector.fontaineTheta R p)
    (hB : algebraMap Ainf (WittVector p B) = WittVector.map (algebraMap (PreTilt R p) B))
    (h : ∃ c : PadicTest p R, Nonempty (B →ₐ[PreTilt R p] c.TiltRing)) :
    ∃ (c₀ : PadicTest p R) (y : B →ₐ[PreTilt R p] c₀.TiltRing),
      ∀ (c : PadicTest p R) (g : B →ₐ[PreTilt R p] c.TiltRing),
        ∃ f : c₀ ⟶ c, (c₀.tiltAlgHom f).comp y = g := by
  obtain ⟨c, ⟨g⟩⟩ := h
  obtain ⟨c₀, x, hx⟩ := exists_coveringPoint p ⟨c, ⟨tiltPointEquiv c hR hB g⟩⟩
  let y := (tiltPointEquiv c₀ hR hB).symm x
  refine ⟨c₀, y, fun c' g' ↦ ?_⟩
  obtain ⟨f, hf⟩ := hx c' (tiltPointEquiv c' hR hB g')
  refine ⟨f, (tiltPointEquiv c' hR hB).injective ?_⟩
  exact (tiltPointEquiv_natural hR hB f y).symm.trans
    (by simpa only [y, Equiv.apply_symm_apply] using hf)

end TauCeti.PadicTest
