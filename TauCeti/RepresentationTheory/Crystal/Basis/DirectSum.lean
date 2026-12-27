/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic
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

open _root_.Module IsLocalRing Submodule DirectSum TauCeti.DirectSum

namespace TauCeti

namespace IsCrystalBasis

variable {A κ X K O : Type*} [DecidableEq A] {V : A → Type*} [Field K] [∀ a, AddCommGroup (V a)]
  [∀ a, Module K (V a)] [CommRing O] [∀ a, Module O (V a)] {L : ∀ a, Submodule O (V a)}
  {B : ∀ a, Set (V a)} {I : Ideal O}

/-- If operators `g_a` map every `B_a` to `B_a ∪ {0}` modulo `I L_a`, then the operator on `⨁ V_a`
that they induce maps the union `B` of the images of the `B_a` to `B ∪ {0}` modulo `I ⨁ L_a`. -/
private theorem lmap_mem_or_exists {g : ∀ a, End K (V a)}
    (hB : ∀ a, ∀ b ∈ B a, g a b ∈ I • L a ∨ ∃ c ∈ B a, g a b - c ∈ I • L a) :
    ∀ b ∈ ⋃ a, lof K A V a '' B a, lmap g b ∈ I • piSubmodule L ∨
      ∃ c ∈ ⋃ a, lof K A V a '' B a, lmap g b - c ∈ I • piSubmodule L := by
  intro b hb
  obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hb
  rw [lmap_lof]
  refine (hB a v hv).imp lof_mem_smul_piSubmodule_iff.mpr ?_
  rintro ⟨c, hc, hvc⟩
  refine ⟨_, Set.mem_iUnion.mpr ⟨a, c, hc, rfl⟩, ?_⟩
  rw [← map_sub]
  exact lof_mem_smul_piSubmodule_iff.mpr hvc

/-- A vector of one summand is not congruent modulo `I ⨁ L_a` to a vector of another summand that is
not in `I L_a`. -/
private theorem lof_sub_lof_notMem {a a' : A} (ha : a ≠ a') (v : V a) {w : V a'}
    (hw : w ∉ I • L a') : lof K A V a v - lof K A V a' w ∉ I • piSubmodule L := by
  intro hmem
  rw [smul_piSubmodule, mem_piSubmodule_iff] at hmem
  have h1 := hmem a'
  rw [DirectSum.sub_apply, lof_eq_of, lof_eq_of, of_eq_of_ne _ _ _ ha.symm, of_eq_same, zero_sub,
    neg_mem_iff] at h1
  exact hw h1

/-- If every `B_a` generates `L_a` modulo `I L_a`, then the union of the images of the `B_a`
generates `⨁ L_a` modulo `I ⨁ L_a`. -/
private theorem piSubmodule_le_span_sup (h : ∀ a, L a ≤ span O (B a) ⊔ I • L a) :
    piSubmodule L ≤ span O (⋃ a, lof K A V a '' B a) ⊔ I • piSubmodule L := by
  refine (piSubmodule_eq_iSup_map_lof L).trans_le (iSup_le fun a => map_le_iff_le_comap.mpr <|
    (h a).trans (sup_le (span_le.mpr fun v hv => ?_) fun v hv => ?_))
  · rw [SetLike.mem_coe, mem_comap, lof_eq_lof O K]
    exact mem_sup_left (subset_span (Set.mem_iUnion.mpr ⟨a, v, hv, rfl⟩))
  · exact mem_comap.mpr (mem_sup_right (lof_mem_smul_piSubmodule_iff.mpr hv))

/-- If the members of every `B_a` are independent modulo `I L_a`, then the members of the union of
their images are independent modulo `I ⨁ L_a`. -/
private theorem mem_of_sum_mem_smul_piSubmodule
    (h : ∀ a, ∀ c : B a →₀ O, (c.sum fun b r => r • (b : V a)) ∈ I • L a → ∀ b, c b ∈ I)
    (c : ↥(⋃ a, lof K A V a '' B a) →₀ O)
    (hc : (c.sum fun b r => r • (b : ⨁ a, V a)) ∈ I • piSubmodule L)
    (b : ↥(⋃ a, lof K A V a '' B a)) : c b ∈ I := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hb
  let j (w : B a) : ↥(⋃ a, lof K A V a '' B a) :=
    ⟨lof K A V a w, Set.mem_iUnion.mpr ⟨a, w, w.property, rfl⟩⟩
  have hj : Function.Injective j := fun w w' hww => by
    have hww' : lof K A V a w = lof K A V a w' := congrArg Subtype.val hww
    rw [lof_eq_of, lof_eq_of] at hww'
    exact Subtype.ext (of_injective a hww')
  refine h a (c.comapDomain j hj.injOn) ?_ ⟨v, hv⟩
  -- The component at `a` of the given combination is the combination of the members of `B a`.
  rw [smul_piSubmodule, mem_piSubmodule_iff] at hc
  convert hc a using 1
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

variable [IsLocalRing O] [Algebra O K] [∀ a, IsScalarTower O K (V a)] {F E : ∀ a, κ → End K (V a)}
  {P : ∀ a, X → Submodule K (V a)}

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
    IsCrystalBasis G H Q (piSubmodule L) (⋃ a, lof K A V a '' B a) := by
  obtain rfl : G = fun k => lmap fun a => F a k := funext fun k => linearMap_ext K fun a =>
    LinearMap.ext fun v => by simp [hG]
  obtain rfl : H = fun k => lmap fun a => E a k := funext fun k => linearMap_ext K fun a =>
    LinearMap.ext fun v => by simp [hH]
  have hmem {a : A} {v : V a} (hv : v ∈ L a) : lof K A V a v ∈ piSubmodule L := by
    rwa [lof_eq_lof K O, lof_mem_piSubmodule_iff]
  exact {
    isFractionRing := inferInstance
    free := by
      have := fun a => (h a).free
      exact .of_equiv (piSubmoduleEquiv L)
    span_eq_top := by
      ext
      simp [span_piSubmodule, (h _).span_eq_top]
    le_iSup := by
      refine (piSubmodule_eq_iSup_map_lof L).trans_le
        (iSup_le fun a => (map_mono (h a).le_iSup).trans ?_)
      rw [Submodule.map_iSup]
      refine iSup_mono fun μ => map_le_iff_le_comap.mpr fun v hv => ?_
      rw [mem_inf, restrictScalars_mem] at hv
      rw [mem_comap, lof_eq_lof O K, mem_inf, restrictScalars_mem]
      exact ⟨hmem hv.1, hQ a μ v hv.2⟩
    F_mem k x hx := (mem_piSubmodule_iff _ _).mpr fun a => by
      rw [lmap_apply]
      exact (h a).F_mem k _ ((mem_piSubmodule_iff _ _).mp hx a)
    E_mem k x hx := (mem_piSubmodule_iff _ _).mpr fun a => by
      rw [lmap_apply]
      exact (h a).E_mem k _ ((mem_piSubmodule_iff _ _).mp hx a)
    subset := Set.iUnion_subset fun a =>
      Set.image_subset_iff.mpr fun _ hv => hmem ((h a).subset hv)
    exists_mem := by
      intro b hb
      obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hb
      exact ((h a).exists_mem v hv).imp fun μ => hQ a μ v
    le_span_sup := piSubmodule_le_span_sup fun a => (h a).le_span_sup
    mem_maximalIdeal_of_sum_mem :=
      mem_of_sum_mem_smul_piSubmodule fun a => (h a).mem_maximalIdeal_of_sum_mem
    F_mem_or_exists k := lmap_mem_or_exists fun a => (h a).F_mem_or_exists k
    E_mem_or_exists k := lmap_mem_or_exists fun a => (h a).E_mem_or_exists k
    F_sub_mem_iff := by
      intro k b hb b' hb'
      obtain ⟨a, v, hv, rfl⟩ := Set.mem_iUnion.mp hb
      obtain ⟨a', w, hw, rfl⟩ := Set.mem_iUnion.mp hb'
      rw [lmap_lof, lmap_lof]
      by_cases ha : a = a'
      · subst ha
        rw [← map_sub, ← map_sub, lof_mem_smul_piSubmodule_iff, lof_mem_smul_piSubmodule_iff]
        exact (h a).F_sub_mem_iff k v hv w hw
      · exact iff_of_false (lof_sub_lof_notMem ha _ ((h a').notMem_smul hw))
          (lof_sub_lof_notMem (Ne.symm ha) _ ((h a).notMem_smul hv)) }

end IsCrystalBasis

end TauCeti
