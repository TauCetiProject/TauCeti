/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.SubmoduleTheorem

/-!
# Dominance triangularity for maps out of a Specht module

If the shape of `lam` does not dominate `μ`, then `2` annihilates every intertwiner
`f : S^{lam} → M^μ` over any commutative ring. Indeed, the column group of a tableau `t` acts
on `f e_t` by sign. By `TauCeti.dominates_of_forall_swap_smul_ne`, each `μ`-tabloid is fixed
by some column transposition, so its coefficient in `f e_t` equals its negative. Thus `2 • f`
vanishes on `e_t`, whose orbit spans the Specht module.

When multiplication by `2` is injective, the whole intertwiner space therefore vanishes off the
dominance order. Merely assuming `2 ≠ 0` would not suffice: from the sign line of `S₂` to the
trivial line over `ℤ/4ℤ`, multiplication by `2` is a nonzero intertwiner. It is not an
isomorphism; `Specht/Distinctness.lean` uses the annihilation statement before cancellation.

## Main results

* `TauCeti.YoungTableau.exists_mem_asAlgebraHom_columnAntisymmetrizer_eq_polytabloid`: the
  rational polytabloid is `b_t` applied to a vector already inside the Specht module.
* `Nat.Partition.two_smul_intertwiningMap_eq_zero_of_not_dominates`: off the dominance order,
  twice every intertwiner is zero.
* `IsLeftRegular.dominates_of_intertwiningMap_ne_zero`: a nonzero map `S^{lam} → M^μ` forces
  dominance when multiplication by `2` is injective.
* `IsLeftRegular.intertwiningMap_eq_zero_of_not_dominates`: the contrapositive.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

variable {lam : YoungDiagram}

namespace YoungTableau

/-! ### A preimage of the polytabloid inside the Specht module -/

/-- **The polytabloid is already in the image of the column antisymmetrizer on `S^{lam}`.**
Splitting the tabloid `{t}` as `e + w` along the invariant orthogonal decomposition
`M^{lam} = S^{lam} ⊕ (S^{lam})ᗮ` and applying `b_t`, the two images stay in their summands while
their sum is the polytabloid `e_t`, which lies in `S^{lam}`; so the second image lies in the
intersection of the two summands and vanishes.

This is what lets `b_t` be moved across a map that is defined only on the Specht module: the
tabloid `{t}` itself is not available there, but `e` is. -/
theorem exists_mem_asAlgebraHom_columnAntisymmetrizer_eq_polytabloid (t : YoungTableau lam) :
    ∃ e ∈ (spechtSubrepresentation (R := ℚ) lam).toSubmodule,
      (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom (columnAntisymmetrizer (R
        := ℚ) t) e =
        polytabloid (R := ℚ) t := by
  have hc : IsCompl (spechtSubrepresentation (R := ℚ) lam)
      (orthogonalSubrepresentation (spechtSubrepresentation (R := ℚ) lam)) :=
    isCompl_orthogonalSubrepresentation _
  have hstable : ∀ (σ : Subrepresentation (permutationModule (R := ℚ) (shapePartition lam)).ρ)
      (g : Equiv.Perm (Fin lam.card)), ∀ v ∈ σ.toSubmodule,
      (permutationModule (R := ℚ) (shapePartition lam)).ρ g v ∈ σ.toSubmodule :=
    fun σ g _ hv => σ.apply_mem_toSubmodule g hv
  -- split the tabloid along the invariant decomposition
  have hsup : MonoidAlgebra.single (tabloid t) (1 : ℚ) ∈
      (spechtSubrepresentation (R := ℚ) lam).toSubmodule ⊔
        (orthogonalSubrepresentation (spechtSubrepresentation (R := ℚ) lam)).toSubmodule := by
    have h := congrArg Subrepresentation.toSubmodule hc.sup_eq_top
    rw [Subrepresentation.toSubmodule_sup, Subrepresentation.toSubmodule_top] at h
    rw [h]
    exact Submodule.mem_top
  obtain ⟨e, he, w, hw, hsum⟩ := Submodule.mem_sup.mp hsup
  refine ⟨e, he, ?_⟩
  -- the two images stay in their summands
  have hmemS : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
    (columnAntisymmetrizer (R := ℚ) t) e ∈
      (spechtSubrepresentation (R := ℚ) lam).toSubmodule :=
    Representation.asAlgebraHom_mem_of_forall_mem _ _ (hstable _) e he _
  have hmemW : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
    (columnAntisymmetrizer (R := ℚ) t) w ∈
      (orthogonalSubrepresentation (spechtSubrepresentation (R := ℚ) lam)).toSubmodule :=
    Representation.asAlgebraHom_mem_of_forall_mem _ _ (hstable _) w hw _
  -- their sum is the polytabloid, so the second image lies in both summands
  have hadd : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
    (columnAntisymmetrizer (R := ℚ) t) e +
      (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom (columnAntisymmetrizer (R
        := ℚ) t) w =
      polytabloid (R := ℚ) t := by
    rw [← map_add, hsum, polytabloid_def]
  have hmemW' : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
      (columnAntisymmetrizer (R := ℚ) t) w ∈ (spechtSubrepresentation (R := ℚ) lam).toSubmodule
        := by
    have : (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
      (columnAntisymmetrizer (R := ℚ) t) w =
        polytabloid (R := ℚ) t -
          (permutationModule (R := ℚ) (shapePartition lam)).ρ.asAlgebraHom
            (columnAntisymmetrizer (R := ℚ) t) e := by
      rw [← hadd]
      exact (add_sub_cancel_left _ _).symm
    rw [this]
    exact Submodule.sub_mem _ (polytabloid_mem_spechtSubrepresentation t) hmemS
  have hdisj : Disjoint (spechtSubrepresentation (R := ℚ) lam).toSubmodule
      (orthogonalSubrepresentation (spechtSubrepresentation (R := ℚ) lam)).toSubmodule :=
    disjoint_iff.mpr (by
      rw [← Subrepresentation.toSubmodule_inf, hc.inf_eq_bot, Subrepresentation.toSubmodule_bot])
  rw [← hadd, Submodule.disjoint_def.mp hdisj _ hmemW' hmemW, add_zero]

end YoungTableau

/-! ### Intertwiners off the dominance order -/

open YoungTableau

variable {R : Type*} [CommRing R]

/-- **Off the dominance order, `2` annihilates `Hom(S^{lam}, M^μ)`** over every commutative
ring, without any irreducibility or cancellation assumption. -/
@[simp]
theorem _root_.Nat.Partition.two_smul_intertwiningMap_eq_zero_of_not_dominates
    (μ : lam.card.Partition)
    (h : ¬(shapePartition lam).Dominates μ)
    (f : Representation.IntertwiningMap (spechtSubrepresentation (R := R) lam).toRepresentation
      (permutationModule (R := R) μ).ρ) :
    (2 : R) • f = 0 := by
  obtain ⟨t⟩ := YoungTableau.nonempty lam
  apply spechtSubrepresentation_intertwiningMap_ext t
  rw [Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_zero,
    Pi.zero_apply]
  ext T
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_zero,
    FunLike.coe_zero, Pi.zero_apply, two_mul, ← eq_neg_iff_add_eq_zero]
  by_contra hne
  exact h (dominates_of_forall_swap_smul_ne t μ T fun _ _ hxy hc hfix ↦
    hne (t.coeff_eq_neg_of_swap_smul_eq_self (f.apply_polytabloid_of_mem_colSubgroup t)
      hxy hc hfix))

/-- When multiplication by `2` is injective, every intertwiner `S^{lam} → M^μ` vanishes
unless the shape of `lam` dominates `μ`. -/
theorem _root_.IsLeftRegular.intertwiningMap_eq_zero_of_not_dominates (h2 : IsLeftRegular (2 : R))
    (μ : lam.card.Partition)
    (h : ¬(shapePartition lam).Dominates μ)
    (f : Representation.IntertwiningMap (spechtSubrepresentation (R := R) lam).toRepresentation
      (permutationModule (R := R) μ).ρ) :
    f = 0 := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  have hv := DFunLike.congr_fun (μ.two_smul_intertwiningMap_eq_zero_of_not_dominates h f) v
  simpa only [Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_zero,
    Pi.zero_apply, (isLeftRegular_iff_isRegular.mp h2).smul_eq_zero_iff_right] using hv

/-- **Dominance triangularity.** When multiplication by `2` is injective, a nonzero
intertwiner `S^{lam} → M^μ` forces the shape of `lam` to dominate `μ`. -/
theorem _root_.IsLeftRegular.dominates_of_intertwiningMap_ne_zero (h2 : IsLeftRegular (2 : R))
    (μ : lam.card.Partition)
    {f : Representation.IntertwiningMap (spechtSubrepresentation (R := R) lam).toRepresentation
      (permutationModule (R := R) μ).ρ} (hf : f ≠ 0) :
    (shapePartition lam).Dominates μ := by
  by_contra h
  exact hf (h2.intertwiningMap_eq_zero_of_not_dominates μ h f)

end TauCeti
