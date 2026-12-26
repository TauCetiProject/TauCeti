/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic

/-!
# Base change of fibre homotopy equivalences in `TopCat`

A fibre homotopy equivalence `Φ` over `B` between `p : E ⟶ B` and `p' : E' ⟶ B` in `TopCat`
base-changes along any map `g : B' ⟶ B` to a fibre homotopy equivalence over `B'` between the
pullbacks `TopCat.pullbackFst g p` and `TopCat.pullbackFst g p'`
(`TauCeti.FiberHomotopyEquiv.pullbackTopCat`). Its forward map is the map
`TopCat.pullbackMapOfCompEq` of the pullbacks induced by `Φ`
(`TauCeti.FiberHomotopyEquiv.ofHom_pullbackTopCat_toFun`), and its inverse map is the one
induced by the inverse of `Φ` (`TauCeti.FiberHomotopyEquiv.ofHom_pullbackTopCat_invFun`).
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.FiberHomotopyEquiv

universe u

variable {E E' B B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B}

/-- **The base change of a fibre homotopy equivalence in `TopCat`.** For a fibre homotopy
equivalence `Φ` over `B` between `p` and `p'` and a map `g : B' ⟶ B`, the fibre homotopy
equivalence over `B'` between the pullbacks `TopCat.pullbackFst g p` and
`TopCat.pullbackFst g p'`: the base change `TauCeti.FiberHomotopyEquiv.pullback`, read on the
pullbacks in `TopCat`, which have the same points. -/
def pullbackTopCat (Φ : FiberHomotopyEquiv p.hom p'.hom) (g : B' ⟶ B) :
    FiberHomotopyEquiv (TopCat.pullbackFst g p).hom (TopCat.pullbackFst g p').hom :=
  -- The carrier `{x : B' × E // g x.1 = p x.2}` of the pullback `TopCat.pullbackFst g p` is by
  -- definition the type `Function.Pullback g p` of `ContinuousMap.pullbackFst g p`, with the same
  -- topology, so `Homeomorph.refl` converts between the two presentations of each base change.
  (ofHomeomorph (Homeomorph.refl _) (by ext; simp [Function.Pullback.fst])).trans
    ((Φ.pullback g).trans (ofHomeomorph (Homeomorph.refl _)
      (by ext; simp [Function.Pullback.fst])))

/-- The forward map of the base change `TauCeti.FiberHomotopyEquiv.pullbackTopCat` of a fibre
homotopy equivalence `Φ` along `g` is the map `B' ×_B E ⟶ B' ×_B E'` of the pullbacks in
`TopCat` induced by `Φ`. -/
@[simp]
theorem ofHom_pullbackTopCat_toFun (Φ : FiberHomotopyEquiv p.hom p'.hom) (g : B' ⟶ B) :
    TopCat.ofHom (Φ.pullbackTopCat g).toFun =
      TopCat.pullbackMapOfCompEq (f := TopCat.ofHom Φ.toFun) g (TopCat.hom_ext Φ.comp_toFun) := by
  ext x
  -- Both sides send `(c, e)` to `(c, Φ e)`; on the shared carrier, `simpa` reads the components
  -- of `Φ.pullbackTopCat g` off `Φ.pullback g` and compares them with
  -- `TopCat.coe_pullbackMapOfCompEq_apply`.
  · simpa [pullbackTopCat, Function.Pullback.fst] using
      (congrArg Prod.fst (TopCat.coe_pullbackMapOfCompEq_apply g _ x)).symm
  · simpa [pullbackTopCat, Function.Pullback.snd] using (congrArg Prod.snd
      (TopCat.coe_pullbackMapOfCompEq_apply (f := TopCat.ofHom Φ.toFun) g _ x)).symm

/-- The inverse map of the base change `TauCeti.FiberHomotopyEquiv.pullbackTopCat` of a fibre
homotopy equivalence `Φ` along `g` is the map `B' ×_B E' ⟶ B' ×_B E` of the pullbacks in
`TopCat` induced by the inverse of `Φ`. -/
@[simp]
theorem ofHom_pullbackTopCat_invFun (Φ : FiberHomotopyEquiv p.hom p'.hom) (g : B' ⟶ B) :
    TopCat.ofHom (Φ.pullbackTopCat g).invFun =
      TopCat.pullbackMapOfCompEq (f := TopCat.ofHom Φ.invFun) g
        (TopCat.hom_ext Φ.comp_invFun) := by
  ext x
  -- As for `ofHom_pullbackTopCat_toFun`, both sides send `(c, e')` to `(c, Φ⁻¹ e')`.
  · simpa [pullbackTopCat, Function.Pullback.fst] using
      (congrArg Prod.fst (TopCat.coe_pullbackMapOfCompEq_apply g _ x)).symm
  · simpa [pullbackTopCat, Function.Pullback.snd] using (congrArg Prod.snd
      (TopCat.coe_pullbackMapOfCompEq_apply (f := TopCat.ofHom Φ.invFun) g _ x)).symm

end TauCeti.FiberHomotopyEquiv
