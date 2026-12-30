/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Uniserial.Basic
public import TauCeti.Algebra.Module.Projective.Local
import TauCeti.Algebra.Module.Projective.Jacobson

/-!
# Uniserial submodules and projective radicals

The submodules below a uniserial submodule form a chain in the ambient module.
In particular, if a sum of pairwise incomparable submodules is uniserial, the
family has at most one member. For a projective with local endomorphism ring,
it suffices to check uniseriality on the radical, since it contains every proper submodule.
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Two submodules contained in a uniserial submodule are comparable. -/
theorem le_total_of_le {U V W : Submodule R M} [Std.Total (α := Submodule R W) (· ≤ ·)]
    (hU : U ≤ W) (hV : V ≤ W) : U ≤ V ∨ V ≤ U := by
  have : Std.Total (α := Set.Iic W) (· ≤ ·) := W.mapIic.symm.toRelEmbedding.total
  exact total_of (· ≤ ·) (⟨U, hU⟩ : Set.Iic W) ⟨V, hV⟩

/-- A sum of pairwise incomparable submodules is uniserial precisely when at most
one summand occurs and each summand is uniserial. The empty sum is allowed. -/
theorem submodule_le_total_iff_of_eq_iSup {ι : Type*} {U : ι → Submodule R M}
    {W : Submodule R M} (hsum : W = ⨆ i, U i)
    (h : ∀ i j, U i ≤ U j → i = j) :
    Std.Total (α := Submodule R W) (· ≤ ·) ↔
      Subsingleton ι ∧ ∀ i, Std.Total (α := Submodule R (U i)) (· ≤ ·) := by
  subst W
  constructor
  · intro ht
    have : Subsingleton ι := by
      refine ⟨fun i j ↦ ?_⟩
      exact (le_total_of_le (le_iSup U i) (le_iSup U j)).elim (h i j) (fun hji ↦ (h j i hji).symm)
    exact ⟨this, fun i ↦ by rwa [ciSup_subsingleton i] at ht⟩
  · rintro ⟨hι, ht⟩
    rcases isEmpty_or_nonempty ι with hem | hne
    · rw [iSup_of_empty]
      infer_instance
    · obtain ⟨i⟩ := hne
      rw [ciSup_subsingleton i]
      exact ht i

/-- A projective submodule with local endomorphism ring is uniserial exactly when
its radical is uniserial. The product with the ring radical is taken in the ambient module. -/
theorem submodule_le_total_iff_jacobson_smul {A N : Type*} [Ring A] [AddCommMonoid N]
    [Module A N] (P : Submodule A N) [Module.Projective A P] [IsLocalRing (Module.End A P)] :
    Std.Total (α := Submodule A P) (· ≤ ·) ↔
      Std.Total (α := Submodule A (Ring.jacobson A • P : Submodule A N)) (· ≤ ·) := by
  let := Module.addCommMonoidToAddCommGroup A (M := N)
  have hr : (Module.jacobson A P).map P.subtype = Ring.jacobson A • P := by
    rw [TauCeti.jacobson_eq_jacobson_smul_top_of_projective, map_smul'', map_subtype_top]
  rw [← hr, submodule_le_total_map_subtype_iff]
  refine ⟨fun _ ↦ inferInstance, fun ht ↦ ⟨fun U V ↦ ?_⟩⟩
  by_cases hu : U = ⊤
  · exact Or.inr (hu ▸ le_top)
  by_cases hv : V = ⊤
  · exact Or.inl (hv ▸ le_top)
  exact le_total_of_le (Module.Projective.le_jacobson_of_isLocalRing_end hu)
    (Module.Projective.le_jacobson_of_isLocalRing_end hv)

end Submodule
