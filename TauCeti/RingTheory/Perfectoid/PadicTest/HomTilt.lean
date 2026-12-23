/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
public import TauCeti.RingTheory.Perfectoid.Integral.Pi
public import Mathlib.CategoryTheory.Yoneda

/-!
# Maps into the tilts of `p`-adic tests are corepresentable

Let `R` be a `p`-adically complete ring in which `p` is not a unit, regarded as an algebra over
`W(R♭)` through Fontaine's map `θ_R`, and let `k` be a perfect `R♭`-algebra. For a `p`-adic test
`S` over `R`, maps of `R♭`-algebras `k → S♭` correspond to maps of `R`-algebras
`R ⊗_{W(R♭)} W(k) → S`, by `f ↦ (r ⊗ w ↦ r • θ_S (W(f) w))`
(`TauCeti.PreTilt.wittVectorAlgHomEquiv`). This correspondence is natural in `S`, so the functor
`S ↦ Hom_{R♭}(k, S♭)` (`TauCeti.PadicTest.homTilt k`) is corepresented on `p`-adic tests by the
`R`-algebra `R ⊗_{W(R♭)} W(k)`.

## Main definitions and results

* `TauCeti.PadicTest.homTiltEquiv`: the bijection
  `Hom_{R♭}(k, S♭) ≃ Hom_R(R ⊗_{W(R♭)} W(k), S)` at a test.
* `TauCeti.PadicTest.homTiltEquiv_apply_tmul`: it sends `f` to `r ⊗ w ↦ r • θ_S (W(f) w)`.
* `TauCeti.PadicTest.untilt_homTiltEquiv_symm_apply`: its inverse sends `g` to the map whose value
  at `x` has untilt `g (1 ⊗ [x])`.
* `TauCeti.PadicTest.homTiltEquiv_map`: it is natural in the test.
* `TauCeti.PadicTest.homTiltIso`: the natural isomorphism
  `homTilt k ≅ algFunctor ⋙ coyoneda.obj (op (R ⊗_{W(R♭)} W(k)))`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.2 and §3.2.
* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Descent/TestCovers.lean` (`New.Variety.homTiltIso`), where the base is
  the ring of integers `O_C` of `ℂ_p` and `k` is a perfect `O_C♭`-algebra.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] [Algebra (WittVector p (PreTilt R p)) R]
  (hR : algebraMap (WittVector p (PreTilt R p)) R = WittVector.fontaineTheta R p)
  (k : Type u) [CommRing k] [PerfectRing k p] [Algebra (PreTilt R p) k]
  [Algebra (WittVector p (PreTilt R p)) (WittVector p k)]
  (hk : algebraMap (WittVector p (PreTilt R p)) (WittVector p k) =
    WittVector.map (algebraMap (PreTilt R p) k))

variable (p R) in
/-- The `R`-algebra `R ⊗_{W(R♭)} W(k)` corepresenting maps from `k` into tilts of tests. -/
noncomputable abbrev homTiltCorepr : CommAlgCat.{u} R :=
  CommAlgCat.of R (R ⊗[WittVector p (PreTilt R p)] WittVector p k)

/-- The `W(R♭)`-algebra structure on the ring of a test through `R`. -/
private noncomputable abbrev wittAlgebra (c : PadicTest p R) :
    Algebra (WittVector p (PreTilt R p)) c.ProdRing :=
  ((algebraMap R c.ProdRing).comp (algebraMap (WittVector p (PreTilt R p)) R)).toAlgebra

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- The `W(R♭)`-algebra structure on the ring of a test is the one through `R`. -/
private theorem isScalarTower_wittAlgebra (c : PadicTest p R) :
    letI := wittAlgebra c
    IsScalarTower (WittVector p (PreTilt R p)) R c.ProdRing :=
  letI := wittAlgebra c
  IsScalarTower.of_algebraMap_eq' rfl

/-- Maps of `R♭`-algebras from `k` to a tilt are ring maps compatible with the structure maps. -/
private def algHomEquivSubtype (c : PadicTest p R) :
    (k →ₐ[PreTilt R p] c.TiltRing) ≃
      {f : k →+* PreTilt c.ProdRing p //
        f.comp (algebraMap (PreTilt R p) k) = PreTilt.map p (algebraMap R c.ProdRing)} where
  toFun g := ⟨g.toRingHom, RingHom.ext g.commutes⟩
  invFun f := { f.val with commutes' := RingHom.congr_fun f.property }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Maps into the tilt of a test.** For a test `S`, maps of `R♭`-algebras `k → S♭` correspond to
maps of `R`-algebras `R ⊗_{W(R♭)} W(k) → S`. -/
noncomputable def homTiltEquiv (c : PadicTest p R) :
    (homTilt k).obj c ≃ (homTiltCorepr p R k ⟶ algFunctor.obj c) :=
  letI := wittAlgebra c
  letI := isScalarTower_wittAlgebra c
  (algHomEquivSubtype k c).trans <|
    (PreTilt.wittVectorAlgHomEquiv p k c.ProdRing R hR hk).trans
      (ConcreteCategory.homEquiv (C := CommAlgCat R) (X := homTiltCorepr p R k)
        (Y := CommAlgCat.of R c.ProdRing)).symm

/-- `homTiltEquiv` sends `f : k → S♭` to the map `r ⊗ w ↦ r • θ_S (W(f) w)`. -/
@[simp]
theorem homTiltEquiv_apply_tmul (c : PadicTest p R) (f : (homTilt k).obj c) (r : R)
    (w : WittVector p k) :
    (homTiltEquiv hR k hk c f).hom (r ⊗ₜ w) =
      r • WittVector.fontaineTheta c.ProdRing p
        (WittVector.map (f : k →ₐ[PreTilt R p] c.TiltRing).toRingHom w) := by
  let := wittAlgebra c
  have := isScalarTower_wittAlgebra c
  exact PreTilt.wittVectorAlgHomEquiv_apply_tmul (p := p) (k := k) (A := c.ProdRing) (R := R) hR hk
    (algHomEquivSubtype k c f) r w

/-- The inverse of `homTiltEquiv` sends `g` to the map `k → S♭` whose value at `x` has untilt
`g (1 ⊗ [x])`. -/
@[simp]
theorem untilt_homTiltEquiv_symm_apply (c : PadicTest p R)
    (g : homTiltCorepr p R k ⟶ algFunctor.obj c) (x : k) :
    (DFunLike.coe (F := k →ₐ[PreTilt R p] c.TiltRing) ((homTiltEquiv hR k hk c).symm g) x).untilt =
      g.hom (1 ⊗ₜ WittVector.teichmuller p x) := by
  let := wittAlgebra c
  have := isScalarTower_wittAlgebra c
  let g' : R ⊗[WittVector p (PreTilt R p)] WittVector p k →ₐ[R] c.ProdRing := g.hom
  exact PreTilt.untilt_wittVectorAlgHomEquiv_symm_apply hR hk g' x

/-- `homTiltEquiv` is natural in the test: composing `f : k → S♭` with the tilt of a map of tests
`π` corresponds to composing the map `R ⊗_{W(R♭)} W(k) → S` with `π`. -/
theorem homTiltEquiv_map {c d : PadicTest p R} (π : c ⟶ d) (f : (homTilt k).obj c) :
    homTiltEquiv hR k hk d ((homTilt k).map π f) =
      homTiltEquiv hR k hk c f ≫ algFunctor.map π := by
  let := wittAlgebra c
  have := isScalarTower_wittAlgebra c
  let := wittAlgebra d
  have := isScalarTower_wittAlgebra d
  refine CommAlgCat.hom_ext (.trans ?_
    (PreTilt.comp_wittVectorAlgHomEquiv (A := c.ProdRing) (A' := d.ProdRing) hR hk π
      (algHomEquivSubtype k c f)).symm)
  -- The two sides are the images of `π♭ ∘ f` as an algebra map and as a ring map.
  exact congrArg (PreTilt.wittVectorAlgHomEquiv p k d.ProdRing R hR hk)
    (Subtype.ext (RingHom.ext fun x ↦ c.tiltAlgHom_apply π (AlgHom.toRingHom f x)))

/-- **Maps into tilts of tests are corepresentable.** The functor `S ↦ Hom_{R♭}(k, S♭)` on
`p`-adic tests is isomorphic to `S ↦ Hom_R(R ⊗_{W(R♭)} W(k), S)`. -/
noncomputable def homTiltIso :
    homTilt (p := p) (R := R) k ≅ algFunctor ⋙ coyoneda.obj (op (homTiltCorepr p R k)) :=
  NatIso.ofComponents (fun c ↦ (homTiltEquiv hR k hk c).toIso) fun π ↦ by
    ext f
    exact homTiltEquiv_map hR k hk π f

/-- The components of `homTiltIso` are `homTiltEquiv`. -/
theorem homTiltIso_hom_app (c : PadicTest p R) (f : (homTilt k).obj c) :
    (homTiltIso hR k hk).hom.app c f = homTiltEquiv hR k hk c f :=
  (rfl)

/-- The components of the inverse of `homTiltIso` are the inverses of `homTiltEquiv`. -/
theorem homTiltIso_inv_app (c : PadicTest p R) (g : homTiltCorepr p R k ⟶ algFunctor.obj c) :
    (homTiltIso hR k hk).inv.app c g = (homTiltEquiv hR k hk c).symm g :=
  (rfl)

end TauCeti.PadicTest
