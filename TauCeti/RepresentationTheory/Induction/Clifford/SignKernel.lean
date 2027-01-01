/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Induction.LiesOver

/-!
# Recovery from the kernel of a sign homomorphism

Let `ε : G →* ℤˣ` be a sign and `χ` its image in the units of a field `k`. A simple
representation lying over the restriction of a simple representation `B` to `ε.ker` is
isomorphic to `B` or its twist by `χ` (`FDRep.liesOver_res_ker_iff_of_sign`). We restrict
to the kernel of the integer sign, not the scalar character: in characteristic two `χ`
is trivial even when `ε` is not.

For any `s` of sign `-1`, adding a kernel intertwiner to its translate by `s` gives a
`G`-intertwiner. Unless the two representations are isomorphic, Schur's lemma forces this
sum to vanish, so the original map intertwines the twist. This neither divides by two nor
requires that an element of sign `-1` exist. Conversely, `FDRep.resCharTwistIsoOfLeKer`
identifies the restrictions over any commutative ring.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6, for the finite-group setting.
-/

public section

open CategoryTheory Representation

universe u v

namespace FDRep

variable {k : Type u} {G : Type v} [Group G]

section Restriction

variable [CommRing k] (B : FDRep k G) (χ : G →* kˣ) {U : Subgroup G}

/-- On any subgroup of the kernel of a linear character, the identity on carriers identifies
the restriction of the twist with the original restriction. -/
noncomputable def resCharTwistIsoOfLeKer (hU : U ≤ χ.ker) :
    U.resFDRep (FDRep.of (charTwist χ B.ρ)) ≅ U.resFDRep B := by
  refine Action.mkIso (Iso.refl _) fun g => ?_
  ext x
  -- Both restricted actions are precomposed with `U.subtype`, on the same carrier.
  exact LinearMap.congr_fun (DFunLike.congr_fun (charTwist_comp_subtype_of_le_ker χ B.ρ hU) g) x

/-- The restriction isomorphism for a character twist is the identity on elements. -/
@[simp]
theorem resCharTwistIsoOfLeKer_hom_apply (hU : U ≤ χ.ker) (x : B) :
    ((resCharTwistIsoOfLeKer B χ hU).hom x : B) = x :=
  (rfl)

/-- The inverse restriction isomorphism for a character twist is the identity on elements. -/
@[simp]
theorem resCharTwistIsoOfLeKer_inv_apply (hU : U ≤ χ.ker) (x : B) :
    ((resCharTwistIsoOfLeKer B χ hU).inv x : B) = x :=
  (rfl)

end Restriction

variable [Field k]

/-- A simple representation lies over the restriction of `B` to the kernel of a sign `ε`
exactly when it is isomorphic to `B` or to its twist by the scalar image `χ` of `ε`.
Neither the group nor its kernel needs to be finite. -/
theorem liesOver_res_ker_iff_of_sign (W B : FDRep k G) [Simple W] [Simple B]
    (ε : G →* ℤˣ) (χ : G →* kˣ) (hχ : ∀ g, (χ g : k) = ((ε g : ℤ) : k)) :
    W.LiesOver ε.ker.subtype (ε.ker.resFDRep B) ↔
      Nonempty (B ≅ W) ∨ Nonempty (FDRep.of (charTwist χ B.ρ) ≅ W) := by
  have hB := isIrreducible_of_simple B
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := liesOver_iff.mp h
    let e := (linHom.invariantsEquivFDRepHom (ε.ker.resFDRep B) (ε.ker.resFDRep W)).symm
    let f : B →ₗ[k] W := (e φ).val
    have hf : f ≠ 0 := fun h₀ => e.map_ne_zero_iff.mpr hφ (Subtype.ext h₀)
    let ρ := linHom B.ρ W.ρ
    have heven (g : G) (hg : ε g = 1) : ρ g f = f := by
      let a : ε.ker := ⟨g, MonoidHom.mem_ker.mpr hg⟩
      have ha := (linHom_apply (ε.ker.resFDRep B).ρ (ε.ker.resFDRep W).ρ a f).symm.trans
        ((mem_invariants _ _).mp (e φ).property a)
      simp only [Subgroup.resFDRep_ρ] at ha
      -- The inclusion sends `a` and `a⁻¹` to `g` and `g⁻¹` by definition.
      exact (linHom_apply B.ρ W.ρ g f).trans ha
    have recover (X : FDRep k G) [Simple X] (t : X →ₗ[k] W) (ht : t ≠ 0)
        (hfix : t ∈ (linHom X.ρ W.ρ).invariants) : Nonempty (X ≅ W) := by
      let E := linHom.invariantsEquivFDRepHom X W
      have hn : E ⟨t, hfix⟩ ≠ 0 :=
        E.map_ne_zero_iff.mpr fun h₀ => ht (congrArg Subtype.val h₀)
      have := isIso_of_hom_simple hn
      exact ⟨asIso (E ⟨t, hfix⟩)⟩
    refine or_iff_not_imp_left.mpr fun hne => ?_
    have hsign : f ∈ (charTwist χ ρ).invariants := by
      intro s
      rcases Int.units_eq_one_or (ε s) with hs | hs
      · simp [hχ, hs, heven s hs]
      have hodd (g : G) (hg : ε g = -1) : ρ g f = ρ s f := by
        apply (Representation.inv_apply_eq_iff ρ).mp
        rw [← mul_apply_eq_comp, ← map_mul]
        exact heven _ (by simp [hs, hg])
      -- A nonzero sum of the two translates would give the excluded isomorphism.
      have hsum : f + ρ s f = 0 := by
        by_contra hn
        refine hne (recover B _ hn ((mem_invariants ρ _).mpr fun g => ?_))
        rw [map_add, ← mul_apply_eq_comp, ← map_mul]
        rcases Int.units_eq_one_or (ε g) with hg | hg
        · rw [heven g hg, hodd (g * s) (by simp [hg, hs])]
        · rw [hodd g hg, heven (g * s) (by simp [hg, hs]), add_comm]
      simp [hχ, hs, eq_neg_of_add_eq_zero_right hsum]
    refine recover (FDRep.of (charTwist χ B.ρ)) f hf ?_
    -- Twisting the source contributes the sign at the inverse, equal to the original sign.
    simpa only [ρ, of_ρ', mem_invariants, linHom_apply, charTwist_apply, LinearMap.smul_apply,
      LinearMap.comp_smul, hχ, map_inv ε, Int.units_inv_eq_self] using hsign
  · have : Nontrivial B := hB.nontrivial
    have hself := liesOver_res_self B ε.ker.subtype
    rintro (h | h) <;> obtain ⟨e⟩ := h
    · exact hself.of_iso_left e
    · have hker : ε.ker ≤ χ.ker := fun g hg =>
        MonoidHom.mem_ker.mpr (Units.ext (by simp [hχ, MonoidHom.mem_ker.mp hg]))
      exact (hself.of_res_iso (resCharTwistIsoOfLeKer B χ hker).symm).of_iso_left e

end FDRep
