/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Lifting pairs of cohomology classes

For a short exact sequence with a biproduct in the middle and vanishing degree `n`
cohomology of the last term, `existsUnique_map_fst_map_snd_iff_of_isZero` characterizes
pairs of degree `n + 1` classes with a unique common lift. This is the comparison used
for the two components of a compatible triple.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §6.2, Lemma 6.3.
* `groupCohomology.mapShortComplex₁_exact`, `groupCohomology.mapShortComplex₂_exact`
  and `CategoryTheory.Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv`.
-/

public section

open CategoryTheory groupCohomology

universe u

namespace CategoryTheory.Limits.BinaryBicone.IsBilimit

variable {k G : Type u} [CommRing k] [Group G] {A B X Y : Rep k G} {c : BinaryBicone A B}

/-- For a short exact sequence `0 → X → A ⊕ B → Y → 0` with `Hⁿ(G, Y) = 0`, two classes
of degree `n + 1` lift uniquely to a class with coefficients in `X` if and only if their
images in the cohomology of `Y` agree after negating the second comparison map. -/
theorem existsUnique_map_fst_map_snd_iff_of_isZero (hc : c.IsBilimit)
    {f : X ⟶ c.pt} {g : c.pt ⟶ Y} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) {n : ℕ} (hY : IsZero (groupCohomology Y n))
    (a : groupCohomology A (n + 1)) (b : groupCohomology B (n + 1)) :
    (∃! x : groupCohomology X (n + 1),
      map (MonoidHom.id G) (f ≫ c.fst) (n + 1) x = a ∧
      map (MonoidHom.id G) (f ≫ c.snd) (n + 1) x = b) ↔
    map (MonoidHom.id G) (c.inl ≫ g) (n + 1) a =
      -map (MonoidHom.id G) (c.inr ≫ g) (n + 1) b := by
  have inj : Function.Injective (map (MonoidHom.id G) f (n + 1)) :=
    (ModuleCat.mono_iff_injective _).mp
      ((mapShortComplex₁_exact h (i := n) rfl).mono_g (hY.eq_zero_of_src _))
  have ex : Function.Exact (map (MonoidHom.id G) f (n + 1))
      (map (MonoidHom.id G) g (n + 1)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (mapShortComplex₂_exact h (n + 1))
  have pair (x : groupCohomology X (n + 1)) :
      (map (MonoidHom.id G) (f ≫ c.fst) (n + 1) x = a ∧
       map (MonoidHom.id G) (f ≫ c.snd) (n + 1) x = b) ↔
      map (MonoidHom.id G) f (n + 1) x = (hc.groupCohomologyProdEquiv (n + 1)).symm (a, b) := by
    simp only [LinearEquiv.eq_symm_apply, groupCohomologyProdEquiv_apply, Prod.mk.injEq,
      map_id_comp, ModuleCat.comp_apply]
  simp_rw [pair]
  rw [inj.existsUnique_iff_exists, ← Set.mem_range, ← ex _, groupCohomologyProdEquiv_symm_apply]
  simp only [map_add, map_id_comp, ModuleCat.comp_apply, eq_neg_iff_add_eq_zero]

end CategoryTheory.Limits.BinaryBicone.IsBilimit
