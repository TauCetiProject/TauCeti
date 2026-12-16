/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Residue fields of valued field extensions and roots of reduced polynomials

Let `W` be a valuation subring of a field `L` lying over a valuation subring `V` of a subfield
`K`, that is `W.comap (algebraMap K L) = V`. A root `x ∈ L` of a monic polynomial `g` over `V` is
integral over `V`, so it lies in `W`, and its residue is a root of the reduction of `g` modulo the
maximal ideal of `V`, read in the residue field of `W`. When this reduction is irreducible, it is
the minimal polynomial of the residue of `x` over the residue field `k_V`, so the residue degree
`[k_W : k_V]` is at least the degree of `g`. With finite residue fields this is a lower bound for
the order of `k_W`. It is the standard way of exhibiting unramified extensions, for instance the
unramified extensions of `ℚ_p` obtained from lifts of irreducible polynomials over `𝔽_p`.

## Main results

* `ValuationSubring.natCard_pow_natDegree_le_natCard_residueField`: if `k_W` is finite, `g` is a
  monic polynomial over `V` with irreducible reduction, and `g` has a root in `L`, then
  `#k_V ^ deg g ≤ #k_W`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979, Chapter I, §6.
-/

public section

open IsLocalRing Polynomial

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **A root of a monic polynomial with irreducible reduction bounds the residue field from
below.** Let `W` be a valuation subring of `L` with finite residue field, lying over the valuation
subring `V` of `K`. If `g` is a monic polynomial over `V` whose reduction modulo the maximal ideal
of `V` is irreducible, and `g` has a root in `L`, then the residue field of `W` has at least
`#k_V ^ deg g` elements, where `k_V` is the residue field of `V`. -/
theorem natCard_pow_natDegree_le_natCard_residueField (W : ValuationSubring L)
    {V : ValuationSubring K} (hW : W.comap (algebraMap K L) = V) [Finite (ResidueField W)]
    {g : V[X]} (hg : g.Monic) (hirr : Irreducible (g.map (residue V))) {x : L}
    (hx : aeval x (g.map (algebraMap V K)) = 0) :
    Nat.card (ResidueField V) ^ g.natDegree ≤ Nat.card (ResidueField W) := by
  have hVW : ∀ a ∈ V, algebraMap K L a ∈ W := fun _ ha ↦ mem_comap.mp (hW ▸ ha)
  let φ : V →+* W := (algebraMap K L).restrict V W hVW
  have := isLocalHom_restrict W (algebraMap K L) hW.symm
  -- The root `x` is integral over `V`, so it lies in `W`.
  have hxW : x ∈ W := by
    refine (isIntegral_iff_forall_comap_le V).mp ⟨g, hg, ?_⟩ W hW.ge
    rwa [aeval_map_algebraMap] at hx
  -- Its residue is a root of the reduction of `g`, read in `k_W` along `ρ : k_V →+* k_W`.
  let ρ : ResidueField V →+* ResidueField W := ResidueField.map φ
  let := ρ.toAlgebra
  have := Finite.of_injective ρ ρ.injective
  have : Module.Finite (ResidueField V) (ResidueField W) := .of_finite
  have hroot : aeval (residue W ⟨x, hxW⟩) (g.map (residue V)) = 0 := by
    have hcomp : W.subtype.comp φ = (algebraMap K L).comp (algebraMap V K) :=
      RingHom.ext fun a ↦ RingHom.coe_restrict_apply _ _ _ hVW a
    have hφ : eval₂ φ ⟨x, hxW⟩ g = 0 := W.subtype_injective <| by
      rw [map_zero, hom_eval₂, hcomp, ← eval₂_map, ← hx, aeval_def, coe_subtype]
    rw [aeval_def, eval₂_map, RingHom.algebraMap_toAlgebra, ResidueField.map_comp_residue,
      ← hom_eval₂, hφ, map_zero]
  -- The reduction is the minimal polynomial of that residue, of degree at most `[k_W : k_V]`.
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot (hg.map _)
  have hdeg : g.natDegree ≤ Module.finrank (ResidueField V) (ResidueField W) := by
    rw [← hg.natDegree_map (residue V), hmin]
    exact minpoly.natDegree_le _
  rw [Module.natCard_eq_pow_finrank (K := ResidueField V) (V := ResidueField W)]
  exact Nat.pow_le_pow_right Nat.card_pos hdeg

end ValuationSubring
