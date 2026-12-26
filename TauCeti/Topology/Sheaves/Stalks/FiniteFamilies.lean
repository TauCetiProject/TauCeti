/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Common representatives for finite families of germs

A finite family of germs can be represented on one neighbourhood, and finitely many equalities
of germs can be witnessed on one neighbourhood. These forms of the filteredness of open
neighbourhoods allow finitary operations on sections to descend to stalks.

If the objects carry a multiplication preserved by the morphisms, then likewise a factorization
`s_x = a * t_x` of the germ of a section `s`, with `t` a section and `a` an element of the stalk,
lifts to a factorization `s = r * t` on one neighbourhood of `x`
(`TopCat.Presheaf.exists_germ_eq_and_mul_map_eq`). For commutative rings, germs commute with finite
combinations of sections (`TopCat.Presheaf.germ_sum_mul_map`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace TopCat.Presheaf

variable {X : TopCat.{u}} {x : X}
  {C : Type v} [Category.{u} C] {FC : C → C → Type u}
  {CC : C → Type u} [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory C FC] [HasColimits C] [PreservesFilteredColimits (forget C)]
  (P : X.Presheaf C) {ι : Type w} [Finite ι]

/-- Finitely many germs have representatives on a common neighbourhood, inside any prescribed
neighbourhood. -/
theorem exists_le_germ_eq_family (t : ι → ToType (P.stalk x)) {V : Opens X} (hxV : x ∈ V) :
    ∃ U ≤ V, ∃ (hxU : x ∈ U) (s : ι → ToType (P.obj (op U))),
      ∀ i, P.germ U x hxU (s i) = t i := by
  classical
  choose U hxU s hs using fun i ↦ P.exists_germ_eq (t i)
  let W := V ⊓ ⨅ i, U i
  have hW : x ∈ W := ⟨hxV, by simpa only [← SetLike.mem_coe, Opens.coe_iInf,
    Set.mem_iInter] using hxU⟩
  have hWU (i : ι) : W ≤ U i := inf_le_right.trans (iInf_le U i)
  exact ⟨W, inf_le_left, hW, fun i ↦ P.map (homOfLE (hWU i)).op (s i),
    fun i ↦ (P.germ_res_apply (homOfLE (hWU i)) x hW (s i)).trans (hs i)⟩

/-- Equality of finitely many germs can be witnessed simultaneously on one neighbourhood. -/
theorem germ_eq_family {U V : Opens X} (hxU : x ∈ U) (hxV : x ∈ V)
    (s : ι → ToType (P.obj (op U))) (t : ι → ToType (P.obj (op V)))
    (h : ∀ i, P.germ U x hxU (s i) = P.germ V x hxV (t i)) :
    ∃ (W : Opens X) (_hxW : x ∈ W) (a : W ⟶ U) (b : W ⟶ V),
      ∀ i, P.map a.op (s i) = P.map b.op (t i) := by
  classical
  choose W hxW a b hab using fun i ↦ P.germ_eq x hxU hxV (s i) (t i) (h i)
  let A := (U ⊓ V) ⊓ ⨅ i, W i
  have hxA : x ∈ A := ⟨⟨hxU, hxV⟩, by simpa only [← SetLike.mem_coe, Opens.coe_iInf,
    Set.mem_iInter] using hxW⟩
  have hAW (i : ι) : A ≤ W i := inf_le_right.trans (iInf_le W i)
  refine ⟨A, hxA, homOfLE (inf_le_left.trans inf_le_left),
    homOfLE (inf_le_left.trans inf_le_right), fun i ↦ ?_⟩
  have hi := congrArg (P.map (homOfLE (hAW i)).op) (hab i)
  simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← op_comp, Subsingleton.elim (homOfLE (hAW i) ≫ a i)
      (homOfLE (inf_le_left.trans inf_le_left)),
    Subsingleton.elim (homOfLE (hAW i) ≫ b i)
      (homOfLE (inf_le_left.trans inf_le_right))] using hi

/-- If finitely many sections over `U` have the same germs at `x` as sections over `V`, then they
have the same germs at every point of some neighbourhood of `x`. -/
theorem exists_forall_germ_eq_family {U V : Opens X} (hxU : x ∈ U) (hxV : x ∈ V)
    (s : ι → ToType (P.obj (op U))) (t : ι → ToType (P.obj (op V)))
    (h : ∀ i, P.germ U x hxU (s i) = P.germ V x hxV (t i)) :
    ∃ (W : Opens X) (hWU : W ≤ U) (hWV : W ≤ V), x ∈ W ∧ ∀ y (hy : y ∈ W) i,
      P.germ U y (hWU hy) (s i) = P.germ V y (hWV hy) (t i) := by
  obtain ⟨W, hxW, a, b, hab⟩ := P.germ_eq_family hxU hxV s t h
  refine ⟨W, a.le, b.le, hxW, fun y hy i ↦ ?_⟩
  rw [← P.germ_res_apply a y hy (s i), hab i, P.germ_res_apply b y hy (t i)]

/-- **Lifting a factorization of germs.** Let the objects carry a multiplication preserved by the
morphisms. If the germs at `x` of sections `s` and `t` satisfy `s_x = a * t_x` for an element `a` of
the stalk, then there is a section `r` near `x`, with germ `a`, such that `s = r * t` near `x`. -/
theorem exists_germ_eq_and_mul_map_eq [∀ A, Mul (CC A)]
    [∀ A B, MulHomClass (FC A B) (CC A) (CC B)] {U W : Opens X} {hxU : x ∈ U} {hxW : x ∈ W}
    {s : ToType (P.obj (op U))} {t : ToType (P.obj (op W))} {a : ToType (P.stalk x)}
    (h : a * P.germ W x hxW t = P.germ U x hxU s) :
    ∃ (V : Opens X) (hxV : x ∈ V) (i : V ⟶ U) (j : V ⟶ W) (r : ToType (P.obj (op V))),
      P.germ V x hxV r = a ∧ r * P.map j.op t = P.map i.op s := by
  obtain ⟨V, hVW, hxV, r, rfl⟩ := P.exists_le_germ_eq a hxW
  rw [← P.germ_res_apply (homOfLE hVW) x hxV t, ← map_mul] at h
  obtain ⟨V', hxV', k, i, e⟩ := P.germ_eq x hxV hxU _ s h
  refine ⟨V', hxV', i, k ≫ homOfLE hVW, P.map k.op r, P.germ_res_apply k x hxV' r, ?_⟩
  rw [← e, map_mul, op_comp, P.map_comp, ConcreteCategory.comp_apply]

omit [Finite ι] in
/-- The germ of a combination of sections of a presheaf of commutative rings over an open `U`, with
coefficients over a smaller open `V`, is the combination of their germs. -/
theorem germ_sum_mul_map (S : X.Presheaf CommRingCat.{u}) [Fintype ι] {U V : Opens X} (f : V ⟶ U)
    (hx : x ∈ V) (c : ι → S.obj (op V)) (s : ι → S.obj (op U)) :
    S.germ V x hx (∑ i, c i * S.map f.op (s i)) =
      ∑ i, S.germ V x hx (c i) * S.germ U x (f.le hx) (s i) := by
  simp only [map_sum, map_mul, germ_res_apply]

end TopCat.Presheaf
