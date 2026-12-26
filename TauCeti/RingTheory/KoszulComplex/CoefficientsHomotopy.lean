/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Linear
public import TauCeti.RingTheory.KoszulComplex.Coefficients
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Contraction of scalar Koszul factors with complex coefficients

Multiplication by any member of the list is null-homotopic on the Koszul total
complex. In particular, if a member divides `f`, principal décalage by `f`
is acyclic (Bhatt–Morrow–Scholze, Lemma 7.9).
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{v} R) ℤ) (g : R)

namespace KoszulStep

private noncomputable def contraction (i j : ℤ) : (C.koszulStep g).X i ⟶ (C.koszulStep g).X j :=
  if h : j + 1 = i then
    ModuleCat.ofHom ((cast C (show i - 1 = j by omega) ∘ₗ
      LinearMap.snd R (C.X i) (C.X (i - 1))).prod 0)
  else 0

private lemma contraction_apply {i j : ℤ} (h : j + 1 = i) (x : C.X i × C.X (i - 1)) :
    contraction C g i j x = (cast C (show i - 1 = j by omega) x.2, 0) := by
  rw [contraction, dite_eq_left h]
  rfl

/-- Contraction onto the first column is a homotopy from the scalar to zero. -/
noncomputable def homotopy : Homotopy (g • 𝟙 (C.koszulStep g)) 0 where
  hom := contraction C g
  zero i j h := dite_eq_right h
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
      HomologicalComplex.zero_f, add_zero]
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    change g • x = contraction C g (i + 1) i ((C.koszulStep g).d i (i + 1) x) +
      (C.koszulStep g).d (i - 1) i (contraction C g i (i - 1) x)
    rw [contraction_apply C g rfl, contraction_apply C g (sub_add_cancel i 1),
      koszulStep_d_apply C g _ _ rfl, koszulStep_d_apply C g _ _ (sub_add_cancel i 1)]
    simp only [map_sub, map_smul, cast_symm, cast_d, d_cast, map_zero, sub_zero,
      Prod.mk_add_mk, sub_add_cancel, zero_add]
    rfl

variable {C} {r : R} (s : Homotopy (r • 𝟙 C) 0)

private lemma homotopy_eq (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (x : C.X j) :
    r • x = s.hom k j (C.d j k x) + C.d i j (s.hom j i x) := by
  have e := s.comm j
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel j k from hjk),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel i j from hij), HomologicalComplex.zero_f,
    add_zero] at e
  exact ConcreteCategory.congr_hom e x

private lemma cast_hom {i j k l : ℤ} (h : i = j) (e : k = l) (x : C.X i) :
    s.hom j l (cast C h x) = cast C e (s.hom i k x) := by
  subst j
  subst l
  rw [cast_rfl, cast_rfl]

private noncomputable def extend (i j : ℤ) : (C.koszulStep g).X i ⟶ (C.koszulStep g).X j :=
  ModuleCat.ofHom ((s.hom i j).hom.prodMap (-(s.hom (i - 1) (j - 1)).hom))

private lemma extend_apply (i j : ℤ) (x : C.X i × C.X (i - 1)) :
    extend g s i j x = (s.hom i j x.1, -s.hom (i - 1) (j - 1) x.2) := rfl

/-- Extending a scalar contraction to a new Koszul factor changes its sign
on the shifted column. -/
noncomputable def extendHomotopy : Homotopy (r • 𝟙 (C.koszulStep g)) 0 where
  hom := extend g s
  zero i j h := by
    have hn : ¬j + 1 = i := h
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    rw [extend_apply, s.zero i j h, s.zero (i - 1) (j - 1)
      (show ¬(j - 1 + 1 = i - 1) by omega)]
    simp
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
      HomologicalComplex.zero_f, add_zero]
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    change r • x = extend g s (i + 1) i ((C.koszulStep g).d i (i + 1) x) +
      (C.koszulStep g).d (i - 1) i (extend g s i (i - 1) x)
    rw [extend_apply, extend_apply, koszulStep_d_apply C g _ _ rfl,
      koszulStep_d_apply C g _ _ (sub_add_cancel i 1)]
    refine Prod.ext (homotopy_eq s _ i _ (sub_add_cancel i 1) rfl x.1) ?_
    simp only [Prod.smul_snd, Prod.snd_add, map_sub, map_smul, map_neg, sub_neg_eq_add,
      cast_hom s (show i = i + 1 - 1 by omega) (rfl : i - 1 = i - 1), cast_rfl]
    rw [homotopy_eq s (i - 1 - 1) (i - 1) (i + 1 - 1) (by omega) (by omega)]
    abel

end KoszulStep

/-- A scalar in any position in the ordered family is null-homotopic on the total complex. -/
noncomputable def koszulCoefficientsHomotopy (rs : List R) (hg : g ∈ rs) :
    Homotopy (g • 𝟙 (C.koszulCoefficients rs)) 0 := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil hg)
  | cons r rs ih =>
    by_cases h : g = r
    · subst r
      exact KoszulStep.homotopy (C.koszulCoefficients rs) g
    · exact KoszulStep.extendHomotopy r (ih ((List.mem_cons.mp hg).resolve_left h))

variable {C g} {f : R}

/-- Every multiple of a scalar factor annihilates the cohomology, with no regularity
or boundedness assumptions on the coefficient complex. -/
lemma smul_homology_koszulCoefficients_eq_zero {rs : List R} (hg : g ∈ rs)
    (hgf : g ∣ f) (n : ℤ) (x : (C.koszulCoefficients rs).homology n) : f • x = 0 := by
  obtain ⟨r, rfl⟩ := hgf
  rw [mul_comm, mul_smul]
  suffices ∀ y : (C.koszulCoefficients rs).homology n, g • y = 0 by rw [this x, smul_zero]
  let K := C.koszulCoefficients rs
  rw [K.forall_smul_homology_eq_zero_iff (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)]
  intro z hz
  let s := C.koszulCoefficientsHomotopy g rs hg
  refine ⟨s.hom n (n - 1) z, ?_⟩
  have h := KoszulStep.homotopy_eq s (n - 1) n (n + 1) (sub_add_cancel n 1) rfl z
  rw [hz, map_zero, zero_add] at h
  exact h.symm

/-- The acyclic case of BMS1, Lemma 7.9, for a finite list with complex coefficients.
Only one scalar needs to divide `f`. -/
lemma exactAt_principalDecalage_koszulCoefficients (hC : ∀ i, IsSMulRegular (C.X i) f)
    {rs : List R} (hg : g ∈ rs) (hgf : g ∣ f) (n : ℤ) :
    ((C.koszulCoefficients rs).principalDecalage f
      (isSMulRegular_koszulCoefficients hC rs)).ExactAt n :=
  (exactAt_principalDecalage_iff _).2 (smul_homology_koszulCoefficients_eq_zero hg hgf n)

end CochainComplex
