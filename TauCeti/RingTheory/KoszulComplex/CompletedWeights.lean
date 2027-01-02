/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.CompletedSumRegular
public import TauCeti.Algebra.Ring.Commute
public import TauCeti.RingTheory.KoszulComplex.CochainComplex

/-!
# Completed sums of Koszul weight complexes

Cartan's identity gives actual homotopies on Koszul complexes. When each weight has
a scalar entry dividing a fixed `f`, even if its position varies from weight to weight,
these homotopies show that `f` kills the cohomology of the termwise adically completed
sum. This is the scalar nonintegral weight calculation used in Bhatt–Morrow–Scholze, §8.
-/

public section

open CategoryTheory CochainComplex

universe v u

namespace TauCeti

variable {R : Type u} [CommRing R] {ι : Type v} [LinearOrder ι] {M : Type v}
  [AddCommGroup M] [Module R M] (D : ι → Module.End R M)
  (hD : Pairwise fun i j ↦ Commute (D i) (D j)) (i : ι)

private noncomputable def contractionAt (n m : ℤ) :
    (koszulCochainComplex D hD).X n ⟶ (koszulCochainComplex D hD).X m :=
  if h : m + 1 = n then
    ModuleCat.ofHom ((koszulCochainContraction R i).restrict (fun _ hx ↦ by
      rw [show m = n - 1 by omega]
      exact koszulCochainContraction_mem_koszulCochainsInt i hx))
  else 0

private lemma contractionAt_apply {n m : ℤ} (h : m + 1 = n)
    (x : (koszulCochainComplex D hD).X n) :
    Subtype.val (contractionAt D hD i n m x) = koszulCochainContraction R i x.val := by
  erw [contractionAt, dite_eq_left h]
  rfl

/-- A scalar entry of a commuting Koszul family is null-homotopic, via the
contraction in its direction. -/
noncomputable def koszulCochainComplexScalarHomotopy {r : R} (hi : D i = r • 1) :
    Homotopy (r • 𝟙 (koszulCochainComplex D hD)) 0 where
  hom := contractionAt D hD i
  zero _ _ h := dite_eq_right h
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from sub_add_cancel n 1),
      HomologicalComplex.zero_f, add_zero, add_comm]
    refine ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
    let K := koszulCochainComplex D hD
    change Subtype.val (r • x) = Subtype.val (K.d (n - 1) n (contractionAt D hD i n (n - 1) x) +
      contractionAt D hD i (n + 1) n (K.d n (n + 1) x))
    erw [Submodule.coe_add, koszulCochainComplex_d_apply D hD (sub_add_cancel n 1),
      contractionAt_apply D hD i (sub_add_cancel n 1), contractionAt_apply D hD i rfl,
      koszulCochainComplex_d_apply D hD rfl, koszulCochainDifferential_koszulCochainContraction_add,
      hi]
    rfl

variable {J : Type v} (g : J → ι → R) (j : J)

/-- A Koszul weight summand whose entries are scalar operators. -/
noncomputable abbrev scalarWeightComplex (M : Type v) [AddCommGroup M] [Module R M] :=
  koszulCochainComplex (fun i ↦ g j i • (1 : Module.End R M))
    (pairwise_commute_smul_one (g j))

variable {g} {f : R} (idx : J → ι) (hd : ∀ j, g j (idx j) ∣ f)

include hd in
theorem smul_homology_completedScalarWeights_eq_zero (I : Ideal R) (n : ℤ)
    (x : (completedCoproduct I (fun j ↦ scalarWeightComplex g j M)).homology n) : f • x = 0 :=
  smul_homology_completedCoproduct_eq_zero I
    (fun j ↦ koszulCochainComplexScalarHomotopy _ _ (idx j) rfl) hd n x

include hd in
theorem exactAt_principalDecalage_completedScalarWeights (hM : IsSMulRegular M f) (n : ℤ) :
    ((completedCoproduct (Ideal.span {f}) (fun j ↦ scalarWeightComplex g j M)).principalDecalage
      f (isSMulRegular_completedCoproduct_X
        (fun _ ↦ isSMulRegular_koszulCochainComplex_X _ _ hM))).ExactAt n :=
  exactAt_principalDecalage_completedCoproduct_span (fun _ ↦
    isSMulRegular_koszulCochainComplex_X _ _ hM)
    (fun j ↦ koszulCochainComplexScalarHomotopy _ _ (idx j) rfl) hd n

end TauCeti
