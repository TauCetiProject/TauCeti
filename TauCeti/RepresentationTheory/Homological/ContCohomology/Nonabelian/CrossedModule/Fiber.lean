/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.H1
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.Twist

/-!
# The fibres of `H¹(G, H) → H¹(G, T → H)`

Let a topological group `G` act compatibly on a crossed module `∂ : T → H` with `T` discrete. The
fibre of `H¹(G, H) → H¹(G, T → H)` over the base point is the image of `H¹(G, T)`
(`TauCeti.CrossedModule.H1.ofH1_eq_one_iff`). This file describes all fibres, by twisting: for a
cocycle `c` of `H`, the fibre through the class of `c` is the image of

`H¹(G, ₍c₎T) → H¹(G, ₍c₎H) ≃ H¹(G, H)`,

where the bijection is the twist `TauCeti.NonabelianH1.ofTwistEquiv`. So two cocycles `c` and `c'`
have the same image in `H¹(G, T → H)` exactly when `c'` is cohomologous to `g ↦ ∂ (d g) * c g`
for a cocycle `d` of `₍c₎T`.

For the map `G_sc → G` from the simply connected cover of the derived group of a connected
reductive group over a local field, this is the relation on `H¹(F, G)` whose quotient is
Kaletha's `H¹_sc`, in the case of the trivial central subgroup `Z = 1`. When the twisted groups
`₍c₎G_sc` have trivial `H¹`, as over a `p`-adic field by Kneser's theorem, the quotient map is
injective.

## Main results

* `TauCeti.CrossedModule.H1.ofH1_eq_ofH1_mk_iff_mem_range`: the fibre of
  `H¹(G, H) → H¹(G, T → H)` through the class of `c` is the image of `H¹(G, ₍c₎T)`.
* `TauCeti.CrossedModule.H1.ofH1_injective_iff`: the map `H¹(G, H) → H¹(G, T → H)` is injective
  exactly when all maps `H¹(G, ₍c₎T) → H¹(G, ₍c₎H)` are trivial.
* `TauCeti.CrossedModule.H1.ofH1_injective`: it is injective when all `H¹(G, ₍c₎T)` are trivial.

## References

* The group-extension analogues followed here are
  `TauCeti.NonabelianH1.IsGroupExtension.map_eq_mk_map_iff_mem_range` and
  `TauCeti.NonabelianH1.IsGroupExtension.map_injective_iff`.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.4.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3–I.5.5.
-/

public section

namespace TauCeti

namespace CrossedModule

namespace H1

open NonabelianH1 (Cocycle ofTwistEquiv)

variable {G T H : Type*} [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
  [DiscreteTopology T] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MulDistribMulAction G T] [MulDistribMulAction G H] {M : CrossedModule T H} [M.IsEquivariant G]

/-- **The fibres of `H¹(G, H) → H¹(G, T → H)`**: a class has the same image as the class of the
cocycle `c` exactly when it comes from `H¹(G, ₍c₎T)` through
`H¹(G, ₍c₎T) → H¹(G, ₍c₎H) ≃ H¹(G, H)`. For `c = 1` this is
`TauCeti.CrossedModule.H1.ofH1_eq_one_iff`. -/
theorem ofH1_eq_ofH1_mk_iff_mem_range (c : Cocycle G H) {x : NonabelianH1 G H} :
    ofH1 x = (ofH1 (NonabelianH1.mk c) : H1 G M) ↔
      x ∈ Set.range (ofTwistEquiv c ∘ NonabelianH1.map (ContinuousMonoidHom.id G)
        (M.twist c).continuousBoundary (M.twist c).continuousBoundary_smul) := by
  constructor
  · induction x using NonabelianH1.induction_on with | mk f =>
    rw [eq_comm, ofH1_mk, ofH1_mk, mk_eq_mk_iff]
    rintro ⟨a, v, hp, hu⟩
    simp only [OneCocycle.ofCocycle_cochain, OneCocycle.ofCocycle_defect, _root_.map_one,
      mul_one] at hp hu
    -- The gauge `v` from the twist of `c` by `a` to `f`, moved back by `a`, is a cocycle of `₍c₎T`.
    refine ⟨NonabelianH1.mk ⟨fun g ↦ .ofOriginal (M.act a (v g)),
      Twist.continuous_ofOriginal.comp (continuous_of_discreteTopology.comp v.continuous),
      fun g k ↦ ?_⟩, ?_⟩
    · ext
      simp [← mul_inv_eq_one.mp (hu g k).symm]
    · rw [Function.comp_apply, NonabelianH1.map_mk, NonabelianH1.ofTwistEquiv_mk,
        NonabelianH1.mk_eq_mk_iff]
      exact ⟨a, fun g ↦ by simp [hp, mul_assoc]⟩
  · rintro ⟨y, rfl⟩
    induction y using NonabelianH1.induction_on with | mk d =>
    rw [Function.comp_apply, NonabelianH1.map_mk, NonabelianH1.ofTwistEquiv_mk, ofH1_mk, ofH1_mk]
    refine (mk_eq_mk_of_gauge ⟨fun g ↦ (d g).toOriginal, by fun_prop⟩ (fun g ↦ by simp)
      fun g k ↦ ?_).symm
    simp [d.apply_mul]

/-- The map `H¹(G, H) → H¹(G, T → H)` is injective exactly when, for each cocycle `c` of `H`, the
map `H¹(G, ₍c₎T) → H¹(G, ₍c₎H)` is trivial. -/
theorem ofH1_injective_iff :
    Function.Injective (ofH1 : NonabelianH1 G H → H1 G M) ↔
      ∀ (c : Cocycle G H) (y : NonabelianH1 G (M.Twist c)),
        NonabelianH1.map (ContinuousMonoidHom.id G) (M.twist c).continuousBoundary
          (M.twist c).continuousBoundary_smul y = 1 := by
  constructor
  · intro hinj c y
    rw [← (ofTwistEquiv c).apply_eq_iff_eq, NonabelianH1.ofTwistEquiv_one]
    exact hinj ((ofH1_eq_ofH1_mk_iff_mem_range c).mpr ⟨y, rfl⟩)
  · intro h x x' hxx'
    induction x' using NonabelianH1.induction_on with | mk c =>
    obtain ⟨y, rfl⟩ := (ofH1_eq_ofH1_mk_iff_mem_range c).mp hxx'
    rw [Function.comp_apply, h c y, NonabelianH1.ofTwistEquiv_one]

/-- The map `H¹(G, H) → H¹(G, T → H)` is injective when `H¹(G, ₍c₎T)` is trivial for each cocycle
`c` of `H`. -/
theorem ofH1_injective [∀ c : Cocycle G H, Subsingleton (NonabelianH1 G (M.Twist c))] :
    Function.Injective (ofH1 : NonabelianH1 G H → H1 G M) :=
  ofH1_injective_iff.mpr fun c y ↦ by rw [Subsingleton.elim y 1, NonabelianH1.map_one]

end H1

end CrossedModule

end TauCeti
