/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.AffineDescent
public import TauCeti.RingTheory.Perfectoid.PadicTest.Covering
public import TauCeti.RingTheory.Perfectoid.PadicTest.Tilt.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Lift

/-!
# Flat base change for points in tilts of tests

Let `B` be a perfect `PreTilt R p`-algebra and let `Ainf = W(PreTilt R p)` act on `R` through
Fontaine's map and on `W(B)` through functoriality. A point `B → c♭` in the tilt of a `p`-adic test
is the same as an `R`-algebra map `R ⊗[Ainf] W(B) → c.ProdRing`, naturally in `c`
(`TauCeti.PadicTest.tiltPointEquiv`). So the points of `B` in tilts of tests are the points of
an `R`-algebra in the rings of tests, which are affinely covered because the underlying-algebra
functor has covering points. Hence the free abelian functor on the points of `B` in tilts of tests
has flat base change. Almost descent applies this to the Čech objects of a perfect algebra.

* `TauCeti.PadicTest.tiltPointEquiv`: tilt points as points of `R ⊗[Ainf] W(B)`, with its
  naturality `TauCeti.PadicTest.tiltPointEquiv_natural`.
* `TauCeti.PadicTest.tiltPointsIsoRepresented`: the corresponding isomorphism of point functors.
* `TauCeti.PadicTest.hasCoveringPoints_algFunctor`: the underlying-algebra functor of tests has
  covering points.
* `TauCeti.PadicTest.hasFlatBaseChange_tiltPoints`: flat base change for the points of `B`.

## Provenance

Adapted from `New.Variety.hasFlatBaseChange_of_iso_reprBy` and `New.Variety.homTiltIso` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` and `TestCategory.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u t

open CategoryTheory CategoryTheory.Functor
open scoped TensorProduct

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R B : Type u} [CommRing R] [CommRing B]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Algebra (PreTilt R p) B] [PerfectRing B p]
  [Algebra (WittVector p (PreTilt R p)) R] [Algebra (WittVector p (PreTilt R p)) (WittVector p B)]

local notation "Ainf" => WittVector p (PreTilt R p)

/-- The Witt vectors of the base tilt act on the test ring through the base ring `R`. -/
noncomputable local instance prodRingWittAlgebra (c : PadicTest p R) : Algebra Ainf c.ProdRing :=
  (algebraMap R c.ProdRing).comp (algebraMap Ainf R) |>.toAlgebra

/-- The action of `Ainf` on the test ring factors through `R`. -/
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

/-- A point of a perfect algebra in a test tilt is equivalent to a point of the scalar
extension of its Witt vector algebra in the underlying test ring. -/
noncomputable def tiltPointEquiv (c : PadicTest p R)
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

/-- The equivalence of tilt points and Witt-vector points commutes with maps of tests. -/
theorem tiltPointEquiv_natural {c d : PadicTest p R}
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

/-- The Witt-vector point associated to a tilt point sends `r ⊗ w` to
`r • θ(W(g) w)`. -/
@[simp]
theorem tiltPointEquiv_apply_tmul (c : PadicTest p R)
    (hR : algebraMap Ainf R = WittVector.fontaineTheta R p)
    (hB : algebraMap Ainf (WittVector p B) = WittVector.map (algebraMap (PreTilt R p) B))
    (g : B →ₐ[PreTilt R p] c.TiltRing) (r : R) (w : WittVector p B) :
    tiltPointEquiv c hR hB g (r ⊗ₜ w) =
      r • WittVector.fontaineTheta c.ProdRing p (WittVector.map g.toRingHom w) := by
  exact PreTilt.wittVectorAlgHomEquiv_apply_tmul hR hB
    ⟨g.toRingHom, tiltPoint_comp_algebraMap c g⟩ r w

/-- The untilt of the inverse point at `b` is the value of the Witt-vector point at
the tensor of the scalar unit and the Teichmüller representative of `b`. -/
@[simp]
theorem untilt_tiltPointEquiv_symm_apply (c : PadicTest p R)
    (hR : algebraMap Ainf R = WittVector.fontaineTheta R p)
    (hB : algebraMap Ainf (WittVector p B) = WittVector.map (algebraMap (PreTilt R p) B))
    (g : R ⊗[Ainf] WittVector p B →ₐ[R] c.ProdRing) (b : B) :
    ((tiltPointEquiv c hR hB).symm g b).untilt = g (1 ⊗ₜ WittVector.teichmuller p b) := by
  exact PreTilt.untilt_wittVectorAlgHomEquiv_symm_apply hR hB g b

/-- On tests, points of a perfect algebra in the tilt correspond to points of the scalar
extension of its Witt vector algebra. -/
noncomputable def tiltPointsIsoRepresented
    (hR : algebraMap Ainf R = WittVector.fontaineTheta R p)
    (hB : algebraMap Ainf (WittVector p B) = WittVector.map (algebraMap (PreTilt R p) B)) :
    tilt ⋙ coyoneda.obj (Opposite.op (CommAlgCat.of (PreTilt R p) B)) ≅
      algFunctor ⋙ coyoneda.obj (Opposite.op (CommAlgCat.of R (R ⊗[Ainf] WittVector p B))) :=
  NatIso.ofComponents (fun c ↦
    ({ toFun := fun x ↦ CommAlgCat.ofHom (tiltPointEquiv c hR hB x.hom)
       invFun := fun x ↦ CommAlgCat.ofHom ((tiltPointEquiv c hR hB).symm x.hom)
       left_inv := fun x ↦ CommAlgCat.hom_ext ((tiltPointEquiv c hR hB).symm_apply_apply x.hom)
       right_inv := fun x ↦ CommAlgCat.hom_ext ((tiltPointEquiv c hR hB).apply_symm_apply x.hom) } :
      (CommAlgCat.of (PreTilt R p) B ⟶ tilt.obj c) ≃
        (CommAlgCat.of R (R ⊗[Ainf] WittVector p B) ⟶ algFunctor.obj c)).toIso)
    fun {c d} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ CommAlgCat.hom_ext <| by
      change tiltPointEquiv d hR hB ((c.tiltAlgHom f).comp x.hom) =
        f.comp (tiltPointEquiv c hR hB x.hom)
      exact (tiltPointEquiv_natural hR hB f x.hom).symm

omit [Algebra Ainf R] [IsAdicComplete (Ideal.span {(p : R)}) R] [Fact ¬IsUnit (p : R)] in
/-- The functor sending a test to its underlying algebra has covering points. -/
theorem hasCoveringPoints_algFunctor : HasCoveringPoints (algFunctor (p := p) (R := R)) := by
  apply (hasCoveringPoints_iff _).2
  intro A h
  have h' : ∃ c : PadicTest p R, Nonempty (A →ₐ[R] c.ProdRing) := by
    obtain ⟨c, ⟨f⟩⟩ := h
    exact ⟨c, ⟨f.hom⟩⟩
  obtain ⟨c, y, hy⟩ := exists_coveringPoint p h'
  refine ⟨c, CommAlgCat.ofHom y, fun d f ↦ ?_⟩
  obtain ⟨g, hg⟩ := hy d f.hom
  exact ⟨g, CommAlgCat.hom_ext hg⟩

/-- Points of a perfect algebra in test tilts give a free functor with flat base change. -/
theorem hasFlatBaseChange_tiltPoints [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u})]
    (hR : algebraMap Ainf R = WittVector.fontaineTheta R p)
    (hB : algebraMap Ainf (WittVector p B) = WittVector.map (algebraMap (PreTilt R p) B)) :
    HasFlatBaseChange.{t}
      ((tilt ⋙ coyoneda.obj (Opposite.op (CommAlgCat.of (PreTilt R p) B))) ⋙
        AddCommGrpCat.free) := by
  let ι := algFunctor (p := p) (R := R)
  have : ι.Full := ⟨fun f ↦ ⟨f.hom, by exact CommAlgCat.hom_ext rfl⟩⟩
  have : ι.Faithful := ⟨fun h ↦ congrArg CommAlgCat.Hom.hom h⟩
  exact HasFlatBaseChange.of_iso
    (Functor.isoWhiskerRight (tiltPointsIsoRepresented hR hB).symm _)
    ((isAffinelyCovered_coyoneda ι _).hasFlatBaseChange ι hasCoveringPoints_algFunctor)

end TauCeti.PadicTest
