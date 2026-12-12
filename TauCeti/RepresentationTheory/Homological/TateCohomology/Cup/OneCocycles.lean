/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Cup
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.GroupCohomology
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta

/-!
# The Tate cup product of two one-cocycles

`TauCeti.TateCohomology.cup_fromGroupCohomology_H1π` computes the Tate product on
representatives in bidegree `(1, 1)`. It identifies the dimension-shifting product with the
inhomogeneous formula `(g, h) ↦ x(g) ⊗ g y(h)`, including for nontrivial actions.

The first cocycle `x` becomes a coboundary in the coinduced module. Its primitive gives an
invariant in the quotient, so the connecting-map rule for the first factor reduces the
calculation to the degree-zero product. This uses the dimension-shifting construction of
`TauCeti.TateCohomology.cup` and the cochain formula for `groupCohomology.δ₁_apply`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter V, §3 and Chapter VI, §5.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory Rep groupCohomology

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] {M N : Rep k G}

variable [Fintype G]

/-- Cup product of two degree-one Tate classes is represented by the ordinary inhomogeneous
cup product of their one-cocycles. -/
theorem cup_fromGroupCohomology_H1π (x : cocycles₁ M) (y : cocycles₁ N) :
    cup M N 1 1 2 (by decide) (fromGroupCohomology M 1 (H1π M x))
        (fromGroupCohomology N 1 (H1π N y)) =
      fromGroupCohomology (M ⊗ N) 2 (H2π _ (cocycles₁.cup x y)) := by
  let S := ShortComplex.mk (coindBotUnit M) (dimensionShiftUpπ M)
    (coindBotUnit_comp_dimensionShiftUpπ M)
  have hS : S.ShortExact := dimensionShiftUpSES_shortExact M
  -- Right translation of the function x by g differs from x by the image of x(g).
  let b := (coindBotEquivPi k G M.V).symm x
  have hx : (coindBotUnit M).hom ∘ x = d₀₁ (coindBot k G M.V) b := by
    funext g
    rw [Function.comp_apply, d₀₁_hom_apply]
    ext l
    simp only [coindBotUnit_hom_apply_coe, Submodule.coe_sub, Pi.sub_apply, b,
      Representation.coe_coind_apply, coindBotEquivPi_symm_apply_coe]
    exact (sub_eq_iff_eq_add.2 ((mem_cocycles₁_iff x).1 x.property l g)).symm
  have ha : S.g.hom b ∈ S.X₃.ρ.invariants := by
    intro g
    have h := congrFun hx g
    rw [Function.comp_apply, d₀₁_hom_apply] at h
    rw [← Rep.hom_comm_apply, ← sub_eq_zero, ← map_sub, ← h]
    exact DFunLike.congr_fun (congrArg Rep.Hom.hom S.zero) (x g)
  let a : S.X₃.ρ.invariants := ⟨S.g.hom b, ha⟩
  have hδ : _root_.TateCohomology.δ hS 0 (H0π _ a) =
      fromGroupCohomology M 1 (H1π M x) := by
    have e := ConcreteCategory.congr_hom (δ_comp_fromGroupCohomology hS 0)
      ((H0Iso _).inv a)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, fromGroupCohomology_zero,
      ModuleCat.comp_apply, Iso.inv_hom_id_apply, δ₀_apply hS a b rfl x hx] at e
    exact e.symm
  let φ := N.tensorInvariant a ≫ (β_ N S.X₃).hom
  have hmap : (tateCohomologyFunctor 1).map φ (fromGroupCohomology N 1 (H1π N y)) =
      fromGroupCohomology _ 1 (H1π _ (mapCocycles₁ (MonoidHom.id G) φ y)) := by
    rw [← H1π_comp_map_apply, fromGroupCohomology_succ N 0, fromGroupCohomology_succ _ 0]
    exact (ConcreteCategory.congr_hom
      ((_root_.TateCohomology.isoGroupCohomology 1).inv.naturality φ) _).symm
  have hSN : (S.map (tensorRight N)).ShortExact :=
    haveI := hS.epi_g
    shortExact_map_tensorRight_of_leftInverse hS.exact N (leftInverse_coindBotUnit M)
  rw [← hδ]
  refine (δ_cup_of_leftInverse hS (leftInverse_coindBotUnit M) N (zero_add 1)
    (H0π _ a) (fromGroupCohomology N 1 (H1π N y))).symm.trans ?_
  rw [cup_zero_left, cup0H_H0π, hmap]
  exact (ConcreteCategory.congr_hom (δ_comp_fromGroupCohomology hSN 1) _).symm.trans
    (congrArg (fromGroupCohomology _ 2)
      (TauCeti.groupCohomology.δ₁_tensorInvariant_cup hSN a b rfl x hx y))

end TauCeti.TateCohomology
