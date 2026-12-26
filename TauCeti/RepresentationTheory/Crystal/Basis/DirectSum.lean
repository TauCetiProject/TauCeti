/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.RepresentationTheory.Crystal.Basis
import Mathlib.LinearAlgebra.DirectSum.Basis
import TauCeti.Algebra.DirectSum.Submodule

/-!
# Direct sums of crystal bases

Let `(L_a, B_a)` be crystal bases of vector spaces `V_a`, for operators indexed by the same set.
Then `⨁ L_a`, with the union of the images of the `B_a`, is a crystal basis of `⨁ V_a` for the
operators that act on each summand by the given ones. The number of summands can be infinite.

## Main results

* `TauCeti.IsCrystalBasis.directSum`: direct sums of crystal bases are crystal bases.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, Proposition 4.1.
-/

public section

open _root_.Module IsLocalRing Submodule DirectSum

namespace TauCeti

namespace IsCrystalBasis

variable {A κ X K O : Type*} [DecidableEq A] {V : A → Type*} [Field K] [∀ a, AddCommGroup (V a)]
  [∀ a, Module K (V a)] [CommRing O] [IsLocalRing O] [Algebra O K] [∀ a, Module O (V a)]
  [∀ a, IsScalarTower O K (V a)] {F E : ∀ a, κ → End K (V a)} {P : ∀ a, X → Submodule K (V a)}
  {L : ∀ a, Submodule O (V a)} {B : ∀ a, Set (V a)}

omit [IsLocalRing O] [Algebra O K] [∀ a, IsScalarTower O K (V a)] in
/-- An element of the summand `V_a` lies in `I • ⨁ L_a` if and only if it lies in `I • L_a`. -/
private theorem lof_mem_smul_iff {I : Ideal O} {a : A} {v : V a} :
    lof K A V a v ∈ I • ⨆ a, (L a).map (lof O A V a) ↔ v ∈ I • L a := by
  rw [smul_iSup_map_lof, lof_eq_of, ← lof_eq_of O, lof_mem_iSup_map_lof_iff]

omit [IsLocalRing O] [Algebra O K] [∀ a, IsScalarTower O K (V a)] in
/-- If every `L_a` spans `V_a` over `K`, then `⨁ L_a` spans `⨁ V_a`. -/
private theorem span_iSup_map_lof_eq_top (h : ∀ a, span K (L a : Set (V a)) = ⊤) :
    span K ((⨆ a, (L a).map (lof O A V a) : Submodule O (⨁ a, V a)) : Set (⨁ a, V a)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x ∈ ⨆ a, (⊤ : Submodule K (V a)).map (lof K A V a) :=
    mem_iSup_map_lof_iff.mpr fun _ => mem_top
  refine IsMemLE.le_iff_mem_imp_mem.mp (iSup_le fun a => ?_) hx
  rw [← h a, map_span]
  refine span_mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact mem_iSup_of_mem a ⟨v, hv, rfl⟩

omit [Algebra O K] [∀ a, IsScalarTower O K (V a)] in
/-- If operators `g_a` map every `B_a` to `B_a ∪ {0}` modulo `𝔪 L_a`, then the operator on `⨁ V_a`
that they induce maps the union `B` of the images of the `B_a` to `B ∪ {0}` modulo `𝔪 ⨁ L_a`. -/
private theorem lmap_mem_or_exists {g : ∀ a, End K (V a)}
    (hB : ∀ a, ∀ b ∈ B a, g a b ∈ maximalIdeal O • L a ∨
      ∃ c ∈ B a, g a b - c ∈ maximalIdeal O • L a) :
    ∀ b ∈ ⋃ a, lof K A V a '' B a, lmap g b ∈ maximalIdeal O • ⨆ a, (L a).map (lof O A V a) ∨
      ∃ c ∈ ⋃ a, lof K A V a '' B a,
        lmap g b - c ∈ maximalIdeal O • ⨆ a, (L a).map (lof O A V a) := by
  intro b hb
  obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hb
  rw [lmap_lof]
  refine (hB a v hv).imp lof_mem_smul_iff.mpr ?_
  rintro ⟨c, hc, hvc⟩
  exact ⟨_, Set.mem_iUnion.mpr ⟨a, c, hc, rfl⟩, map_sub (lof K A V a) _ _ ▸
    lof_mem_smul_iff.mpr hvc⟩

/-- A vector of one summand is not congruent to a member of `B_a` for another summand. -/
private theorem lof_sub_lof_notMem (h : ∀ a, IsCrystalBasis (F a) (E a) (P a) (L a) (B a))
    {a a' : A} (ha : a ≠ a') (v : V a) {w : V a'} (hw : w ∈ B a') :
    lof K A V a v - lof K A V a' w ∉ maximalIdeal O • ⨆ a, (L a).map (lof O A V a) := by
  intro hmem
  rw [smul_iSup_map_lof] at hmem
  have h1 := mem_iSup_map_lof_iff.mp hmem a'
  rw [DirectSum.sub_apply, lof_eq_of, lof_eq_of, of_eq_of_ne _ _ _ ha.symm, of_eq_same, zero_sub,
    neg_mem_iff] at h1
  exact (h a').notMem_smul hw h1

/-- The members of the `B_a` are independent modulo `𝔪 ⨁ L_a`. -/
private theorem mem_maximalIdeal_of_sum_mem_iSup
    (h : ∀ a, IsCrystalBasis (F a) (E a) (P a) (L a) (B a))
    (c : ↥(⋃ a, lof K A V a '' B a) →₀ O)
    (hc : (c.sum fun b r => r • (b : ⨁ a, V a)) ∈ maximalIdeal O • ⨆ a, (L a).map (lof O A V a))
    (b : ↥(⋃ a, lof K A V a '' B a)) : c b ∈ maximalIdeal O := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hb
  let j (w : B a) : ↥(⋃ a, lof K A V a '' B a) :=
    ⟨lof K A V a w, Set.mem_iUnion.mpr ⟨a, w, w.property, rfl⟩⟩
  have hj : Function.Injective j := fun w w' hww =>
    Subtype.ext (of_injective a (congrArg Subtype.val hww))
  refine (h a).mem_maximalIdeal_of_sum_mem (c.comapDomain j hj.injOn) ?_ ⟨v, hv⟩
  -- The component at `a` of the given combination is the combination of the members of `B a`.
  rw [smul_iSup_map_lof] at hc
  convert mem_iSup_map_lof_iff.mp hc a using 1
  rw [Finsupp.sum, Finsupp.sum, apply_eq_component O, map_sum]
  refine Finset.sum_of_injOn j hj.injOn (fun w hw => ?_) (fun b' hb' hne => ?_) fun w _ => ?_
  · simpa using hw
  · obtain ⟨a', w, hw, hwb⟩ := Set.mem_iUnion.mp b'.property
    by_cases ha : a' = a
    · subst ha
      have hjb : j ⟨w, hw⟩ = b' := Subtype.ext hwb
      exact absurd ⟨⟨w, hw⟩, by simpa [hjb] using hb', hjb⟩ hne
    · rw [map_smul, ← apply_eq_component, ← hwb, lof_eq_of, of_eq_of_ne _ _ _ (Ne.symm ha),
        smul_zero]
  · rw [map_smul, ← apply_eq_component]
    simp [j, lof_apply]

/-- **Direct sums of crystal bases.** Let `K` be the fraction field of the local ring `O`, let
`(L_a, B_a)` be crystal bases of the `V_a` for operators `F_(a, k)`, `E_(a, k)` and subspaces
`P_(a, μ)`, let `Gₖ`, `Hₖ` be operators on `⨁ V_a` that act on each summand by the given ones, and
let `Q_μ` be subspaces that contain the images of the `P_(a, μ)`. Then `⨁ L_a` with the images of
the members of the `B_a` is a crystal basis of `⨁ V_a`. -/
theorem directSum [IsFractionRing O K] (h : ∀ a, IsCrystalBasis (F a) (E a) (P a) (L a) (B a))
    {G H : κ → End K (⨁ a, V a)} {Q : X → Submodule K (⨁ a, V a)}
    (hG : ∀ k a v, G k (lof K A V a v) = lof K A V a (F a k v))
    (hH : ∀ k a v, H k (lof K A V a v) = lof K A V a (E a k v))
    (hQ : ∀ a μ, ∀ v ∈ P a μ, lof K A V a v ∈ Q μ) :
    IsCrystalBasis G H Q (⨆ a, (L a).map (lof O A V a)) (⋃ a, lof K A V a '' B a) := by
  obtain rfl : G = fun k => lmap fun a => F a k := funext fun k => linearMap_ext K fun a =>
    LinearMap.ext fun v => by simp [hG]
  obtain rfl : H = fun k => lmap fun a => E a k := funext fun k => linearMap_ext K fun a =>
    LinearMap.ext fun v => by simp [hH]
  exact {
    isFractionRing := inferInstance
    free := by
      have := fun a => (h a).free
      rw [← range_lmap_subtype]
      exact .of_equiv (LinearEquiv.ofInjective _
        ((lmap_injective _).mpr fun a => (L a).injective_subtype))
    span_eq_top := span_iSup_map_lof_eq_top fun a => (h a).span_eq_top
    le_iSup := by
      refine iSup_le fun a => (map_mono (h a).le_iSup).trans ?_
      rw [Submodule.map_iSup]
      refine iSup_mono fun μ => ?_
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨mem_iSup_of_mem a ⟨v, hv.1, rfl⟩, hQ a μ v hv.2⟩
    F_mem k x hx := mem_iSup_map_lof_iff.mpr fun a =>
      (h a).F_mem k _ (mem_iSup_map_lof_iff.mp hx a)
    E_mem k x hx := mem_iSup_map_lof_iff.mpr fun a =>
      (h a).E_mem k _ (mem_iSup_map_lof_iff.mp hx a)
    subset := Set.iUnion_subset fun a =>
      (Set.image_mono (h a).subset).trans fun _ hx => mem_iSup_of_mem a hx
    exists_mem := by
      intro b hb
      obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hb
      exact ((h a).exists_mem v hv).imp fun μ => hQ a μ v
    le_span_sup := by
      refine iSup_le fun a => (map_mono (h a).le_span_sup).trans ?_
      rw [Submodule.map_sup, map_span, map_smul'']
      exact sup_le_sup (span_mono (Set.subset_iUnion (fun a => lof K A V a '' B a) a))
        (smul_mono_right _ (_root_.le_iSup (fun a => (L a).map (lof O A V a)) a))
    mem_maximalIdeal_of_sum_mem := mem_maximalIdeal_of_sum_mem_iSup h
    F_mem_or_exists k := lmap_mem_or_exists fun a => (h a).F_mem_or_exists k
    E_mem_or_exists k := lmap_mem_or_exists fun a => (h a).E_mem_or_exists k
    F_sub_mem_iff := by
      intro k b hb b' hb'
      obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hb
      obtain ⟨a', w, hw, rfl⟩ := Set.mem_iUnion.mp hb'
      rw [lmap_lof, lmap_lof]
      by_cases ha : a = a'
      · subst ha
        rw [← map_sub, ← map_sub, lof_mem_smul_iff, lof_mem_smul_iff]
        exact (h a).F_sub_mem_iff k v hv w hw
      · exact iff_of_false (lof_sub_lof_notMem h ha _ hw) (lof_sub_lof_notMem h (Ne.symm ha) _ hv) }

end IsCrystalBasis

end TauCeti
