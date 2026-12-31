/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Projection
public import TauCeti.CategoryTheory.Preadditive.Mat.Biproduct
public import TauCeti.RepresentationTheory.TwoKacMoody.Presentation

/-!
# Commuting a raising and a lowering morphism

At weight `y` write `n = ⟨hᵢ, y⟩`. Rouquier's inversion relation exhibits
`EᵢFᵢ` as the biproduct of `FᵢEᵢ` and `n` identities for `n ≥ 0`, and gives the reverse
decomposition for `n ≤ 0`. The projections in the first case and the inclusions in the
second are the sideways crossing and the dotted caps or cups. The inverse matrix supplies
the complementary maps. In particular these biproducts exist in the hom-category itself,
even if it does not have all finite biproducts.

For distinct colours the sideways crossing is an isomorphism in the presented 2-category.
For equal colours the crossing alone is invertible precisely at pairing zero or when the
identity 1-morphism is a zero object. This criterion only uses the inversion relation.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §4.1.3.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350,
  equations (1.8)–(1.9).
-/

public section

noncomputable section

universe u v w uI uX

namespace TauCeti.TwoKacMoody

/-- The index of a side of `ρ` reduces to its crossing term when the signed pairing
for that side is nonpositive. -/
theorem subsingleton_rhoIndex {n : ℤ} (hn : n ≤ 0) :
    Subsingleton (Unit ⊕ Fin n.toNat) := by
  simp [subsingleton_iff, Sum.forall, Fin.forall_iff]
  omega

namespace Family

open CategoryTheory Limits

variable {I : Type uI} {X : Type uX} [AddCommGroup X] {A : SymmetrizableDatum I}
  {D : KacMoodyRootDatum A X} {C : Type u} [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] (G : Family D C)
  (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z)
  [IsIso (G.rho i h h')]

/-- For nonnegative pairing, the crossing and dotted counits are the projections
from `EᵢFᵢ` onto `FᵢEᵢ` and the identity summands, respectively. -/
@[simps bicone_pt bicone_π bicone_ι]
abbrev efBiproduct (hn : 0 ≤ D.coroot i y) : LimitBicone (G.rhoTarget i h').X :=
  haveI : Subsingleton (G.rhoSource i h).ι :=
    subsingleton_rhoIndex (neg_nonpos.mpr hn)
  (G.rhoSource i h).limitBiconeOfIso (.inl ()) (asIso (G.rho i h h'))

/-- For nonpositive pairing, the crossing and dotted units are the inclusions
of `EᵢFᵢ` and the identity summands into `FᵢEᵢ`, respectively. -/
@[simps bicone_pt bicone_π bicone_ι]
abbrev feBiproduct (hn : D.coroot i y ≤ 0) : LimitBicone (G.rhoSource i h).X :=
  haveI : Subsingleton (G.rhoTarget i h').ι :=
    subsingleton_rhoIndex hn
  (G.rhoTarget i h').limitBiconeOfIso (.inl ()) (asIso (G.rho i h h')).symm

/-- The sideways crossing splits onto the lowering-raising composite. -/
theorem isSplitEpi_sideways (hn : 0 ≤ D.coroot i y) :
    IsSplitEpi (G.sideways h h h' h') := by
  rw [← G.rho_inl_inl i h h' () ()]
  exact (G.efBiproduct i h h' hn).bicone.retract (.inl ()) |>.instIsSplitEpiR

/-- The sideways crossing embeds the raising-lowering composite as a summand. -/
theorem isSplitMono_sideways (hn : D.coroot i y ≤ 0) :
    IsSplitMono (G.sideways h h h' h') := by
  rw [← G.rho_inl_inl i h h' () ()]
  exact (G.feBiproduct i h h' hn).bicone.retract (.inl ()) |>.instIsSplitMonoI

/-- The extra identity summands are the only obstruction to invertibility of the
same-colour sideways crossing. -/
theorem isIso_sideways_iff :
    IsIso (G.sideways h h h' h') ↔ D.coroot i y = 0 ∨ IsZero (𝟙 (G.obj y)) := by
  rw [← G.rho_inl_inl i h h' () ()]
  rcases le_total 0 (D.coroot i y) with hn | hn
  · refine ((G.efBiproduct i h h' hn).isBilimit.isLimit.isIso_π_iff (.inl ())).trans ?_
    simp [rhoTarget, Sum.forall, Fin.forall_iff]
    grind
  · refine ((G.feBiproduct i h h' hn).isBilimit.isLimit.isIso_ι_iff (.inl ())).trans ?_
    simp [rhoSource, Sum.forall, Fin.forall_iff]
    grind

end Family

namespace KacMoodyTwoCategory

open CategoryTheory Limits

variable {I : Type uI} {X : Type uX} [AddCommGroup X] {A : SymmetrizableDatum I}
  (D : KacMoodyRootDatum A X) {k : Type w} [CommRing k] (P : KLR.Parameters A k)

/-- Distinct colours commute via the sideways crossing in the presented 2-category. -/
theorem isIso_ofFree_map₂_sideways {i j : I} (hij : i ≠ j) {x x' y y' : X}
    (hi : x + D.root i = y) (hj : x + D.root j = x') (hj' : y + D.root j = y')
    (hi' : x' + D.root i = y') :
    IsIso ((ofFree D P).map₂ ((freeFamily D k).sideways hi hj hj' hi')) :=
  (isIso_map_invertedMatrix_sideways_iff hij hi hj hj' hi'
    (ofFree D P).toPrelaxFunctor).mp (TwoComputad.Presented.isIso_map_adjoinInverses
      (invertedMatrix D k) (relations D P) (.sideways hij hi hj hj' hi'))

variable (i : I) {x y z : X} (h : x + D.root i = y) (h' : y + D.root i = z)

/-- The ungraded commutation relation in the presented 2-category at nonnegative
pairing. The point is the image of `EᵢFᵢ`. -/
@[expose, simps bicone_ι]
def efBiproduct (hn : 0 ≤ D.coroot i y) :
    LimitBicone (fun j ↦ (ofFree D P).map (((freeFamily D k).rhoTarget i h').X j)) :=
  haveI : Subsingleton (invertedMatrix D k (.rho i h h')).ι :=
    subsingleton_rhoIndex (neg_nonpos.mpr hn)
  haveI := TwoComputad.Presented.isIso_map_adjoinInverses (invertedMatrix D k)
    (relations D P) (.rho i h h')
  Mat_.limitBiconeOfIso _ (Sum.inl ())
    (asIso ((invertedMatrix D k (.rho i h h')).map (ofFree D P).toPrelaxFunctor))

@[simp]
theorem efBiproduct_bicone_pt (hn : 0 ≤ D.coroot i y) :
    (efBiproduct D P i h h' hn).bicone.pt =
      (ofFree D P).map ((freeFamily D k).F i h ≫ (freeFamily D k).E i h) := (rfl)

@[simp]
theorem efBiproduct_bicone_π (hn : 0 ≤ D.coroot i y)
    (j : ((freeFamily D k).rhoTarget i h').ι) :
    (efBiproduct D P i h h' hn).bicone.π j =
      (ofFree D P).map₂ ((freeFamily D k).rho i h h' (.inl ()) j) :=
  invertedMatrix_rho_map_apply i h h' (ofFree D P).toPrelaxFunctor (.inl ()) j

/-- The ungraded commutation relation in the presented 2-category at nonpositive
pairing. The point is the image of `FᵢEᵢ`. -/
@[expose, simps bicone_π]
def feBiproduct (hn : D.coroot i y ≤ 0) :
    LimitBicone (fun j ↦ (ofFree D P).map (((freeFamily D k).rhoSource i h).X j)) :=
  haveI : Subsingleton (invertedMatrix D k (.rho i h h')).κ :=
    subsingleton_rhoIndex hn
  haveI := TwoComputad.Presented.isIso_map_adjoinInverses (invertedMatrix D k)
    (relations D P) (.rho i h h')
  Mat_.limitBiconeOfIso _ (Sum.inl ())
    (asIso ((invertedMatrix D k (.rho i h h')).map (ofFree D P).toPrelaxFunctor)).symm

@[simp]
theorem feBiproduct_bicone_pt (hn : D.coroot i y ≤ 0) :
    (feBiproduct D P i h h' hn).bicone.pt =
      (ofFree D P).map ((freeFamily D k).E i h' ≫ (freeFamily D k).F i h') := (rfl)

@[simp]
theorem feBiproduct_bicone_ι (hn : D.coroot i y ≤ 0)
    (j : ((freeFamily D k).rhoSource i h).ι) :
    (feBiproduct D P i h h' hn).bicone.ι j =
      (ofFree D P).map₂ ((freeFamily D k).rho i h h' j (.inl ())) :=
  invertedMatrix_rho_map_apply i h h' (ofFree D P).toPrelaxFunctor j (.inl ())

end KacMoodyTwoCategory

end TauCeti.TwoKacMoody
