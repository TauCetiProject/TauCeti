/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.CyclicReflection
public import TauCeti.RepresentationTheory.Species.RankTwo.ReflectionHom

/-!
# Survival under sink reflection

The index of an indecomposable counts exactly how many times it can be
reflected before reaching the sink simple. The next reflection kills it.
This gives a numerical test for using the Hom and endomorphism equivalences
of iterated reflection in the rank-two argument of Dowbor, Ringel and Simson,
*Hereditary artinian rings of finite representation type*, LNM 832 (1980), §1.
-/

public section

open CategoryTheory Comma Limits

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} (h : M.FiniteLeft) (hf : Finite (M.IndecomposableClasses h))
    {X : Comma (M.tensorFunctor h) (𝟭 _)} (hX : Indecomposable X)

local notation "hdual" => finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf

/-- As long as the incoming maps have been epic, the index of the actual
reflected object agrees with the position given by the extended bijection. -/
theorem indecomposableIndexEquiv_rightDualReflection_obj (k : ℕ)
    (he : ∀ i < k, Epi ((rightDualReflection hdual i).obj X).hom) :
    (indecomposableIndexEquiv _ (Finite.of_equiv _ (rightDualIterateIndecomposableEquiv h hf k))
      (toSkeleton ⟨_, indecomposable_rightDualReflection_obj hdual k hX he⟩)).val =
        (reflectionIndexEquiv h hf k (toSkeleton ⟨X, hX⟩)).val := by
  rw [reflectionIndexEquiv_apply,
    rightDualIterateIndecomposableEquiv_toSkeleton_of_epi h hf k hX he]

/-- Every incoming map strictly before the first visit to the sink is epic.
This discharges the hypothesis of `rightDualReflectionHomEquiv` for any segment
of length at most the initial index. -/
theorem epi_rightDualReflection_obj_of_lt_index (k : ℕ)
    (hk : k < (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val) :
    Epi ((rightDualReflection hdual k).obj X).hom := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have he := fun i (hi : i < k) ↦ ih i hi (hi.trans hk)
    have hind := indecomposable_rightDualReflection_obj hdual k hX he
    have hi := indecomposableIndexEquiv_rightDualReflection_obj h hf hX k he
    have hd := reflectionIndexEquiv_add_of_le h hf k _ hk.le
    exact (indecomposableIndexEquiv_pos_iff_epi _ _ hind).mp
      (hi.symm ▸ (by omega : 0 < (reflectionIndexEquiv h hf k (toSkeleton ⟨X, hX⟩)).val))

/-- The object at the original index is the sink simple of the corresponding dual. -/
theorem nonempty_iso_atSink_rightDualReflection_obj
    (k : ℕ) (hk : k = (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val) :
    Nonempty ((rightDualReflection hdual k).obj X ≅
      atSink _ (FGModuleCat.of (rightDual^[k] M).left (rightDual^[k] M).left)) := by
  have he := fun i (hi : i < k) ↦ epi_rightDualReflection_obj_of_lt_index h hf hX i (hi.trans_eq hk)
  have hc := (rightDualIterateIndecomposableEquiv_eq_atSink_iff h hf k
    (hk.trans_lt (Fin.isLt _)) _).mpr hk
  rw [rightDualIterateIndecomposableEquiv_toSkeleton_of_epi h hf k hX he,
    ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso] at hc
  exact hc

private theorem isZero_reflection_succ
    (hd : ∀ i : ℕ, (rightDual^[i] M).FiniteLeft ∧ (rightDual^[i] M).FiniteRight)
    {Y : Comma ((rightDual^[0] M).tensorFunctor (hd 0).1) (𝟭 _)} (k : ℕ)
    (hz : IsZero ((rightDualReflection hd k).obj Y).left) :
    IsZero ((rightDualReflection hd (k + 1)).obj Y) := by
  rw [rightDualReflection_succ]
  -- The successor recursion applies the sink reflection to the preceding object.
  let adj := (rightDual^[k] M).tensorAdjunction (hd k).1 (hd k).2
  change IsZero (adj.commaSinkReflection.obj ((rightDualReflection hd k).obj Y))
  rw [Adjunction.commaSinkReflection_obj]
  exact adj.commaEquivalence.functor.map_isZero
    ((isZero_kernelFunctor_obj_iff _ _).mpr hz)

/-- After passing the initial index the actual reflection functor gives zero,
even though the extended bijection of classes continues around the cycle. -/
theorem isZero_rightDualReflection_obj_of_index_lt (k : ℕ)
    (hk : (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val < k) :
    IsZero ((rightDualReflection hdual k).obj X) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨e⟩ := nonempty_iso_atSink_rightDualReflection_obj h hf hX _ rfl
    apply isZero_reflection_succ hdual
    apply IsZero.of_iso _ ((fst _ _).mapIso e)
    simp only [fst_obj, atSink_left]
    exact isZero_zero _
  | succ k _ ih =>
    exact isZero_reflection_succ hdual k ((Comma.isZero_iff _).mp ih).1

/-- The index counts the steps for which all earlier incoming maps are epic. -/
theorem forall_lt_epi_rightDualReflection_obj_iff (k : ℕ) :
    (∀ i < k, Epi ((rightDualReflection hdual i).obj X).hom) ↔
      k ≤ (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val := by
  refine ⟨fun he ↦ le_of_not_gt fun hk ↦ ?_, fun hk i hi ↦
    epi_rightDualReflection_obj_of_lt_index h hf hX i (hi.trans_le hk)⟩
  exact (indecomposable_rightDualReflection_obj hdual k hX he).1
    (isZero_rightDualReflection_obj_of_index_lt h hf hX k hk)

/-- Up to and including the original index an indecomposable stays indecomposable. -/
theorem indecomposable_rightDualReflection_obj_iff (k : ℕ) :
    Indecomposable ((rightDualReflection hdual k).obj X) ↔
      k ≤ (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val := by
  exact ⟨fun hi ↦ le_of_not_gt fun hk ↦ hi.1
    (isZero_rightDualReflection_obj_of_index_lt h hf hX k hk),
    fun hk ↦ indecomposable_rightDualReflection_obj hdual k hX
      ((forall_lt_epi_rightDualReflection_obj_iff h hf hX k).mpr hk)⟩

/-- Every morphism from a higher-index indecomposable to a lower-index one is zero. -/
theorem hom_eq_zero_of_index_lt {Y : Comma (M.tensorFunctor h) (𝟭 _)}
    (hY : Indecomposable Y)
    (hlt : (indecomposableIndexEquiv h hf (toSkeleton ⟨Y, hY⟩)).val <
      (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val) (f : X ⟶ Y) : f = 0 := by
  -- Reflect past the target's index while reflection is still faithful out of the source.
  let k := (indecomposableIndexEquiv h hf (toSkeleton ⟨Y, hY⟩)).val + 1
  have he := (forall_lt_epi_rightDualReflection_obj_iff h hf hX k).mpr hlt
  apply (rightDualReflection_map_bijective hdual k X Y he).injective
  exact (isZero_rightDualReflection_obj_of_index_lt h hf hY k (Nat.lt_succ_self _)).eq_of_tgt _ _

end TauCeti.Species.Arrow
