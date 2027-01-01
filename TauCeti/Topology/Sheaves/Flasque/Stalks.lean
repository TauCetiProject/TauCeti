/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Germs of quotients of flasque presheaves

Let `g : E ⟶ Q` be a locally surjective morphism of presheaves on `X`, for instance an epimorphism
of sheaves of modules, with `E` flasque. Every section of `Q` lifts locally to `E`, and the lift
extends to a global section of `E`, as `E` is flasque. So every germ of `Q` is the germ of a global
section. In particular, for a continuous map `f : X ⟶ Y`, every germ of `Q` at `x` comes from a
germ of the direct image `f_* Q` at `f x`
(`TopCat.Hom.stalkPushforward_surjective_of_isFlasque`).

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, Chapter II, §3.1, for
  flasque sheaves.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TopCat.Hom

variable {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).PreservesEpimorphisms]
  {X Y : TopCat.{u}}

/-- Let `g : E ⟶ Q` be a locally surjective morphism of presheaves on `X` with `E` flasque, and let
`f : X ⟶ Y`. Then every germ of `Q` at `x` comes from a germ of `f_* Q` at `f x`: it is the germ of
a global section. -/
theorem stalkPushforward_surjective_of_isFlasque (f : X ⟶ Y) {E Q : X.Presheaf A} (g : E ⟶ Q)
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) g]
    [TopCat.Presheaf.IsFlasque E] (x : X) :
    Function.Surjective (TopCat.Presheaf.stalkPushforward A f Q x) := by
  intro c
  obtain ⟨N, hxN, q, rfl⟩ := TopCat.Presheaf.exists_germ_eq Q c
  -- `q` lifts to a section `e` of `E` near `x`
  obtain ⟨N', i, ⟨e, he⟩, hxN'⟩ :=
    Presheaf.imageSieve_mem (Opens.grothendieckTopology X) g q x hxN
  -- extend the local lift `e` to a global section `e'` of the flasque presheaf `E`
  obtain ⟨e', rfl⟩ := (CategoryTheory.epi_iff_surjective ((CategoryTheory.forget A).map
    (E.map (homOfLE (le_top : N' ≤ ⊤)).op))).1 inferInstance e
  let q' : ToType (Q.obj (op ⊤)) := g.app (op ⊤) e'
  refine ⟨TopCat.Presheaf.germ ((TopCat.Presheaf.pushforward A f).obj Q) ⊤ (f x)
    (Opens.mem_top _) q', ?_⟩
  refine (TopCat.Presheaf.stalkPushforward_germ_apply A f Q ⊤ x (Opens.mem_top _) q').trans ?_
  refine (TopCat.Presheaf.germ_res_apply Q (homOfLE le_top) x hxN' q').symm.trans ?_
  refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply Q i x hxN' q)
  exact congrArg _ ((NatTrans.naturality_apply g (homOfLE le_top).op e').symm.trans he)

end TopCat.Hom
