/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.BassModule
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bass
public import TauCeti.RingTheory.Flat.Balanced.SingleObj

import TauCeti.CategoryTheory.SingleObj

/-!
# Bass's module is flat, and projective only under a chain condition

For a sequence `a` in a ring `A`, Bass's module `TauCeti.BassModule a` is the quotient of
`ℕ →₀ A` by the relations `eᵢ - a i • eᵢ₊₁`. This file proves Bass's two facts about it:

* it is flat (`TauCeti.BassModule.balancedFlat`);
* if it is projective, then the chain of principal right ideals
  `a 0 A ⊇ a 0 a 1 A ⊇ a 0 a 1 a 2 A ⊇ ⋯` stabilizes
  (`TauCeti.BassModule.exists_span_singleton_prod_eq_of_projective`).

Both are read off from Bass modules over a preadditive category (`TauCeti.ModCat.bassModule`). In
`ModuleCat A`, Bass's module is the colimit of the sequence `A → A → ⋯` whose `i`-th map is right
multiplication by `a i` (`TauCeti.BassModule.isColimitCocone`). Under the equivalence
`TauCeti.moduleCatEquivModCat` between left `A`-modules and modules over the one-object category
`SingleObj Aᵐᵒᵖ`, the module `A` becomes the representable `Hom(-, ∗)` and right multiplication by
`a i` becomes composition with `op (a i)`, so Bass's module becomes the Bass module of the
sequence of arrows `op (a i) : ∗ ⟶ ∗` (`TauCeti.moduleCatEquivModCatBassModuleIso`). That module
is flat, and when it is projective its sequence is factorizable. Since composition in
`SingleObj Aᵐᵒᵖ` is multiplication in `A` in the written order, factorizability at the first
stage says exactly that the products `a 0 * ⋯ * a (n - 1)` eventually generate the same principal
right ideal.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Lemma 1.1 (flatness, p. 468) and Lemma 1.3
  (the chain condition, p. 469).
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, 2001, (24.24),
  pp. 367–368, for right modules.
-/

public section

open CategoryTheory Limits MulOpposite

universe u

namespace TauCeti

variable {A : Type u} [Ring A] (a : ℕ → A)

namespace BassModule

/-- The sequence `A → A → ⋯` of free left modules whose `i`-th map is right multiplication by
`a i`. Bass's module is its colimit (`TauCeti.BassModule.isColimitCocone`). -/
noncomputable abbrev diagram : ℕ ⥤ ModuleCat.{u} A :=
  Functor.ofSequence fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton A A (a i))

/-- Bass's module with the maps `ι a i : A → BassModule a`, as a cocone over
`TauCeti.BassModule.diagram a`. -/
-- Exposed so that the cone point is `ModuleCat.of A (BassModule a)` by definition, which the
-- statement of `cocone_ι_app` needs.
@[expose]
noncomputable def cocone : Cocone (diagram a) where
  pt := ModuleCat.of A (BassModule a)
  ι := NatTrans.ofSequence (fun i ↦ ModuleCat.ofHom (ι a i)) fun i ↦ by
    ext
    simpa using ι_succ_mul a i 1

/-- The cone point of `TauCeti.BassModule.cocone a` is Bass's module. -/
@[simp]
theorem cocone_pt : (cocone a).pt = ModuleCat.of A (BassModule a) :=
  (rfl)

/-- The `i`-th leg of `TauCeti.BassModule.cocone a` is `TauCeti.BassModule.ι a i`. -/
@[simp]
theorem cocone_ι_app (i : ℕ) : (cocone a).ι.app i = ModuleCat.ofHom (ι a i) :=
  (rfl)

/-- **Bass's module is the direct limit** of the sequence `A → A → ⋯` of right multiplications by
the terms of `a`. -/
noncomputable def isColimitCocone : IsColimit (cocone a) where
  desc s := ModuleCat.ofHom <| lift a (fun i ↦ s.ι.app i (1 : A)) fun i ↦ by
    have h := ConcreteCategory.congr_hom (s.w (homOfLE (Nat.le_succ i))) (1 : A)
    simp only [Functor.ofSequence_map_homOfLE_succ, ConcreteCategory.comp_apply,
      ModuleCat.hom_ofHom] at h
    rw [← h]
    simp [← map_smul]
  fac s i := by
    ext
    exact (lift_ι a _ _ i 1).trans (one_smul A _)
  uniq s m hm := by
    ext : 1
    exact hom_ext a fun i ↦ (ConcreteCategory.congr_hom (hm i) (1 : A)).trans
      ((lift_ι (M := s.pt) a (fun j ↦ s.ι.app j (1 : A)) _ i 1).trans (one_smul A _)).symm

/-- The comparison of `TauCeti.BassModule.diagram a`, carried to `SingleObj Aᵐᵒᵖ`, with the Bass
diagram of the arrows `op (a i)`, by `moduleCatEquivModCatSelfIso` at each stage. -/
private noncomputable def diagramHom :
    diagram a ⋙ (moduleCatEquivModCat.{u} A).functor ⟶
      ModCat.bassDiagram (fun _ ↦ SingleObj.star Aᵐᵒᵖ) fun i ↦ (op (a i) : Aᵐᵒᵖ) :=
  NatTrans.ofSequence (fun _ ↦ (moduleCatEquivModCatSelfIso A).hom) fun i ↦ by
    rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ,
      ModCat.bassDiagram_map_homOfLE_succ]
    exact moduleCatEquivModCat_functor_map_toSpanSingleton_comp_moduleCatEquivModCatSelfIso_hom A
      (a i)

/-- `moduleCatEquivModCat` carries the sequence `A → A → ⋯` of right multiplications by the terms
of `a` to the Bass diagram of the arrows `op (a i)` in `SingleObj Aᵐᵒᵖ`, through
`moduleCatEquivModCatSelfIso` at each stage. -/
noncomputable def diagramIso :
    diagram a ⋙ (moduleCatEquivModCat.{u} A).functor ≅
      ModCat.bassDiagram (fun _ ↦ SingleObj.star Aᵐᵒᵖ) fun i ↦ (op (a i) : Aᵐᵒᵖ) :=
  NatIso.ofComponents (fun _ ↦ moduleCatEquivModCatSelfIso A) fun f ↦ by
    simpa [diagramHom] using (diagramHom a).naturality f

/-- Each component of `TauCeti.BassModule.diagramIso a` is `moduleCatEquivModCatSelfIso`. -/
@[simp]
theorem diagramIso_hom_app (i : ℕ) :
    (diagramIso a).hom.app i = (moduleCatEquivModCatSelfIso A).hom :=
  (rfl)

/-- Each component of the inverse of `TauCeti.BassModule.diagramIso a` is the inverse of
`moduleCatEquivModCatSelfIso`. -/
@[simp]
theorem diagramIso_inv_app (i : ℕ) :
    (diagramIso a).inv.app i = (moduleCatEquivModCatSelfIso A).inv :=
  (rfl)

end BassModule

/-- **Bass's module over a ring and over its one-object category.** Under the equivalence
`TauCeti.moduleCatEquivModCat`, Bass's module of a sequence `a` in `A` corresponds to the Bass
module of the sequence of arrows `op (a i) : ∗ ⟶ ∗` in `SingleObj Aᵐᵒᵖ`. -/
noncomputable def moduleCatEquivModCatBassModuleIso :
    (moduleCatEquivModCat.{u} A).functor.obj (ModuleCat.of A (BassModule a)) ≅
      ModCat.bassModule (fun _ ↦ SingleObj.star Aᵐᵒᵖ) fun i ↦ (op (a i) : Aᵐᵒᵖ) :=
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (moduleCatEquivModCat.{u} A).functor (BassModule.isColimitCocone a))
    (colimit.isColimit _) (BassModule.diagramIso a)

/-- `moduleCatEquivModCatBassModuleIso a` sends the image of the `i`-th copy of `A` in Bass's
module to the `i`-th colimit leg of the categorical Bass diagram, through
`moduleCatEquivModCatSelfIso`. -/
@[reassoc (attr := simp)]
theorem moduleCatEquivModCat_functor_map_ι_comp_moduleCatEquivModCatBassModuleIso_hom (i : ℕ) :
    (moduleCatEquivModCat.{u} A).functor.map (ModuleCat.ofHom (BassModule.ι a i)) ≫
        (moduleCatEquivModCatBassModuleIso a).hom =
      (moduleCatEquivModCatSelfIso A).hom ≫
        colimit.ι (ModCat.bassDiagram (fun _ ↦ SingleObj.star Aᵐᵒᵖ) fun i ↦ (op (a i) : Aᵐᵒᵖ))
          i := by
  rw [moduleCatEquivModCatBassModuleIso]
  exact IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimitOfPreserves (moduleCatEquivModCat.{u} A).functor (BassModule.isColimitCocone a))
    (colimit.isColimit _) (BassModule.diagramIso a) i

namespace BassModule

/-- **Bass's module is flat**, as a sequential colimit of free modules. -/
instance balancedFlat : Module.BalancedFlat A (BassModule a) :=
  Module.balancedFlat_iff_flat_singleObj.mpr
    (ModCat.Flat.of_iso (moduleCatEquivModCatBassModuleIso a).symm)

/-- **Bass's module is projective only under a chain condition.** If Bass's module of `a` is
projective, then the descending chain of principal right ideals generated by the products
`a 0 * ⋯ * a (n - 1)` stabilizes. -/
theorem exists_span_singleton_prod_eq_of_projective [Module.Projective A (BassModule a)] :
    ∃ n, ∀ m, n ≤ m → Submodule.span Aᵐᵒᵖ {((List.range m).map a).prod} =
      Submodule.span Aᵐᵒᵖ {((List.range n).map a).prod} := by
  let f : ℕ → (SingleObj.star Aᵐᵒᵖ ⟶ SingleObj.star Aᵐᵒᵖ) := fun i ↦ (op (a i) : Aᵐᵒᵖ)
  have : Projective (ModCat.bassModule (fun _ ↦ SingleObj.star Aᵐᵒᵖ) f) :=
    Projective.of_iso (moduleCatEquivModCatBassModuleIso a)
      (Module.projective_iff_projective_singleObj.mp ‹_›)
  obtain ⟨j, hj, H⟩ := Functor.isFactorizable_iff.mp
    (ModCat.isFactorizable_of_projective_bassModule (fun _ ↦ SingleObj.star Aᵐᵒᵖ) f) 0
  refine ⟨j, fun k hjk ↦ le_antisymm ?_ ?_⟩ <;>
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  · -- The product up to `k` is the product up to `j` times the product of the later terms.
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    exact ⟨op ((List.range d).map fun i ↦ a (j + i)).prod, by
      simp [List.range_add, List.prod_append, Function.comp_def]⟩
  · -- Factorizability writes the composite `∗ ⟶ ∗` of the first `j` arrows as the composite of
    -- the first `k` arrows followed by some `t`; composites in `SingleObj Aᵐᵒᵖ` are products.
    obtain ⟨t, ht⟩ := H k hjk
    exact ⟨op (unop t), by
      simpa [f, SingleObj.unop_ofSequence_map_homOfLE_zero_comp,
        SingleObj.unop_ofSequence_map_homOfLE_zero] using congrArg unop ht⟩

end BassModule

end TauCeti
