/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Strict
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The fixed field of inertia is strictly henselian

Let `L / K` be a field extension and `B` a strictly henselian valuation subring of `L`, for instance
any valuation subring of a separably closed field. The valuation ring which `B` induces on the fixed
field of its inertia group in `Gal(L/K)`, or of any subgroup `H` of it, is strictly henselian.

The reason is the uniqueness in Hensel's lemma. A simple root modulo the maximal ideal of `B` of a
polynomial `p` over the fixed field lifts to a unique root of `p` in `B`. An element of the inertia
group permutes the roots of `p` and preserves the residue classes of `B`, so it fixes this root.
For `K` the fraction field of a henselian discrete valuation ring and `L` its separable closure, the
fixed field of inertia is the maximal unramified extension of `K`.

## Main results

* `ValuationSubring.exists_isRoot_comap_fixedField_of_le_inertiaGroup`: Hensel's lemma over the
  fixed field, for approximate roots in `B`.
* `ValuationSubring.henselianLocalRing_comap_fixedField_of_le_inertiaGroup`: the valuation ring of
  the fixed field is henselian, if `B` is.
* `ValuationSubring.isStrictlyHenselianLocalRing_comap_fixedField_of_le_inertiaGroup`: the valuation
  ring of the fixed field is strictly henselian.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §5.2.
-/

public section

open IsLocalRing Polynomial TauCeti IntermediateField

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {B : ValuationSubring L}

/-- **Hensel's lemma over the fixed field of inertia.** Let `B` be a henselian valuation subring of
`L`, `H` a subgroup of its inertia group in `Gal(L/K)`, and `C` the pullback of `B` to the fixed
field of `H`. Let `p` be a polynomial over `C`, and `b₀ ∈ B` a simple root of `p` modulo the maximal
ideal of `B`. Then `p` has a root in `C` which is congruent to `b₀`. -/
theorem exists_isRoot_comap_fixedField_of_le_inertiaGroup [HenselianLocalRing B]
    {H : Subgroup (L ≃ₐ[K] L)} (hH : H ≤ B.inertiaGroup (L ≃ₐ[K] L))
    {p : (B.comap (algebraMap (fixedField H) L))[X]} {b₀ : B}
    (h₀ : p.eval₂ ((algebraMap (fixedField H) L).restrict _ B fun _ hx ↦ hx) b₀ ∈ maximalIdeal B)
    (h₁ : IsUnit
      (p.derivative.eval₂ ((algebraMap (fixedField H) L).restrict _ B fun _ hx ↦ hx) b₀)) :
    ∃ a : B.comap (algebraMap (fixedField H) L), p.IsRoot a ∧
      (algebraMap (fixedField H) L).restrict _ B (fun _ hx ↦ hx) a - b₀ ∈ maximalIdeal B := by
  set f := (algebraMap (fixedField H) L).restrict (B.comap (algebraMap (fixedField H) L)) B
    fun _ hx ↦ hx
  have hf : Function.Injective f := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : B → L) h))
  obtain ⟨b, ⟨hb, hbb₀⟩, huniq⟩ := existsUnique_isRoot_sub_mem (J := maximalIdeal B) (p.map f)
    (by rwa [eval_map]) (by rw [derivative_map, eval_map]; exact h₁.map _)
  -- `b` is fixed by `H`, being the only root of `p` in its residue class
  have hbE : (b : L) ∈ fixedField H := by
    refine (mem_fixedField_iff _ _).2 fun σ hσ ↦ ?_
    have hσ' := (isFrob_iff _ B).1 ((mem_inertiaGroup_iff _ B).1 (hH hσ))
    have hσb : σ b ∈ B := smul_mem_of_mem_decompositionGroup _ B hσ'.1 b.property
    refine congrArg Subtype.val (huniq ⟨σ b, hσb⟩ ⟨?_, ?_⟩)
    · -- `σ` fixes the coefficients of `p`, which lie in the fixed field
      have hfix : (σ : L →+* L).comp (B.subtype.comp f) = B.subtype.comp f :=
        RingHom.ext fun c ↦ (mem_fixedField_iff _ _).1 (c : fixedField H).property σ hσ
      have key (z : B) : (((p.map f).eval z : B) : L) = p.eval₂ (B.subtype.comp f) z := by
        rw [eval_map]
        exact hom_eval₂ p f B.subtype z
      refine Subtype.ext ((key _).trans ?_)
      rw [← hfix]
      refine (hom_eval₂ p (B.subtype.comp f) (σ : L →+* L) b).symm.trans ?_
      rw [← key, hb.eq_zero, ZeroMemClass.coe_zero, map_zero]
    · have hsub : (⟨σ b, hσb⟩ : B) - b ∈ maximalIdeal B := by
        rw [← coe_mem_nonunits_iff]
        simpa using hσ'.2 b b.property
      simpa using (maximalIdeal B).add_mem hsub hbb₀
  refine ⟨⟨⟨b, hbE⟩, b.property⟩, hf ?_, hbb₀⟩
  rw [map_zero, ← eval_map_apply]
  exact hb

/-- **The fixed field of inertia is henselian.** Let `B` be a henselian valuation subring of `L`,
and `H` a subgroup of the inertia group of `B` in `Gal(L/K)`. Then the pullback of `B` to the fixed
field of `H` is henselian. The pullback of `B` to `K` need not be henselian. -/
theorem henselianLocalRing_comap_fixedField_of_le_inertiaGroup [HenselianLocalRing B]
    {H : Subgroup (L ≃ₐ[K] L)} (hH : H ≤ B.inertiaGroup (L ≃ₐ[K] L)) :
    HenselianLocalRing (B.comap (algebraMap (fixedField H) L)) where
  is_henselian p _ a₀ h₀ h₁ := by
    let f := (algebraMap (fixedField H) L).restrict (B.comap (algebraMap (fixedField H) L)) B
      fun _ hx ↦ hx
    have : IsLocalHom f := isLocalHom_restrict B _ rfl
    obtain ⟨a, ha, haa₀⟩ := exists_isRoot_comap_fixedField_of_le_inertiaGroup hH (p := p)
      (b₀ := f a₀) (by rw [eval₂_hom]; exact map_nonunit f _ h₀)
      (by rw [eval₂_hom]; exact h₁.map f)
    refine ⟨a, ha, ?_⟩
    rw [← map_sub] at haa₀
    exact (map_mem_nonunits_iff f _).1 haa₀

/-- **The fixed field of inertia is strictly henselian.** Let `B` be a strictly henselian valuation
subring of `L`, for instance any valuation subring of a separably closed field, and `H` a subgroup
of the inertia group of `B` in `Gal(L/K)`. Then the pullback of `B` to the fixed field of `H` is
strictly henselian. The pullback of `B` to `K` need not be henselian. -/
theorem isStrictlyHenselianLocalRing_comap_fixedField_of_le_inertiaGroup
    [IsStrictlyHenselianLocalRing B] {H : Subgroup (L ≃ₐ[K] L)}
    (hH : H ≤ B.inertiaGroup (L ≃ₐ[K] L)) :
    IsStrictlyHenselianLocalRing (B.comap (algebraMap (fixedField H) L)) := by
  let C := B.comap (algebraMap (fixedField H) L)
  let f : C →+* B := (algebraMap (fixedField H) L).restrict C B fun _ hx ↦ hx
  have : IsLocalHom f := isLocalHom_restrict B _ rfl
  have := henselianLocalRing_comap_fixedField_of_le_inertiaGroup hH
  have := IsStrictlyHenselianLocalRing.isSepClosed_residueField (S := B)
  suffices IsSepClosed (ResidueField C) from .of_isSepClosed
  refine .of_exists_root _ fun q hq hirr hsep ↦ ?_
  obtain ⟨p, rfl⟩ := map_surjective _ residue_surjective q
  obtain ⟨y, hy⟩ := IsSepClosed.exists_eval₂_eq_zero (ResidueField.map f) (p.map (residue C))
    (degree_pos_of_irreducible hirr).ne' hsep
  obtain ⟨b₀, rfl⟩ := residue_surjective y
  have hres (r : C[X]) : (r.map (residue C)).eval₂ (ResidueField.map f) (residue B b₀) =
      residue B (r.eval₂ f b₀) := by
    rw [eval₂_map, ResidueField.map_comp_residue, hom_eval₂]
  obtain ⟨a, ha, -⟩ := exists_isRoot_comap_fixedField_of_le_inertiaGroup hH (p := p) (b₀ := b₀)
    ((residue_eq_zero_iff _).1 ((hres p).symm.trans hy))
    ((residue_ne_zero_iff_isUnit _).1 (by
      rw [← hres, ← derivative_map]
      exact hsep.eval₂_derivative_ne_zero _ hy))
  exact ⟨residue C a, by rw [eval_map, eval₂_hom, ha.eq_zero, map_zero]⟩

end ValuationSubring
