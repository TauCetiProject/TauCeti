/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.DivisionField
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import TauCeti.RingTheory.Norm.Units
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.RingTheory.Norm.Basic

/-!
# Ramification of Lubin–Tate division fields

Let `O` be a discrete valuation ring with fraction field `K` and uniformizer `π`, and let `f` be a
Lubin–Tate polynomial for `π`. Let `t` be a primitive root of the `m`-th iterate `f^{∘m}`: a root
that is not a root of `f^{∘(m-1)}`. Then `t` is a root of a monic Eisenstein polynomial over `O`
of degree `(q - 1) q ^ (m - 1)` with constant coefficient `π`
(`TauCeti.IsLubinTatePolynomial.exists_isEisensteinAt_aeval_eq_zero`), which is its minimal
polynomial. This file draws the two consequences of that Eisenstein equation.

* **`π` is a norm from `K(t)`.** If `L = K(t)`, the norm of `-t` from `L` to `K` is `π`:
  up to the sign `(-1) ^ [L : K]`, the norm of `t` is the constant coefficient of its minimal
  polynomial. So `π` lies in the norm group `N_{L/K}(Lˣ)`. By local class field theory this says
  that the Artin symbol of `π` is trivial on `K(t)`.
* **Total ramification.** If `K` is a nonarchimedean local field and `L = K(t)` is a
  nonarchimedean local field over it, then `L/K` is totally ramified of degree
  `(q - 1) q ^ (m - 1)`, the root `t` is a uniformizer of `L`, and it generates `𝒪[L]` as an
  `𝒪[K]`-algebra. When `K` is complete and `q` is the cardinality of the residue field, `L`
  contains every root of `f^{∘m}`
  (`TauCeti.IsLubinTatePolynomial.mem_adjoin_simple_of_aeval_iterate_eq_zero`), so this describes
  the division field `K(F_f[π^m])`.

## Main results

* `TauCeti.IsLubinTatePolynomial.coeff_zero_minpoly`: the constant coefficient of the minimal
  polynomial of a primitive root over `K` is `π`.
* `TauCeti.IsLubinTatePolynomial.norm_neg_eq_of_adjoin_eq_top`: the norm of `-t` from `K(t)` to
  `K` is `π`.
* `TauCeti.IsLubinTatePolynomial.mem_normGroup_of_adjoin_eq_top`: `π` is a norm from `K(t)`.
* `TauCeti.IsLubinTatePolynomial.mem_normGroup_divisionField`: `π` is a norm from every division
  field, when `O` is complete.
* `TauCeti.IsLubinTatePolynomial.isTotallyRamified_of_adjoin_eq_top`,
  `TauCeti.IsLubinTatePolynomial.ramificationIndex_eq_of_adjoin_eq_top`: over a nonarchimedean
  local field, `K(t)` is totally ramified with ramification index `(q - 1) q ^ (m - 1)`.
* `TauCeti.IsLubinTatePolynomial.irreducible_of_adjoin_eq_top`: a primitive root is a uniformizer
  of `K(t)`.
* `TauCeti.IsLubinTatePolynomial.algebra_adjoin_eq_top_of_adjoin_eq_top`: a primitive root
  generates the integers of `K(t)` over `𝒪[K]`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, Theorem 2 and its proof, and the proof of Theorem 3.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), Chapter VI, §3.4.
-/

public section

open Polynomial IsLocalRing ValuativeRel IsNonarchimedeanLocalField
open scoped IntermediateField

namespace TauCeti

namespace IsLubinTatePolynomial

/-! ### The norm of a primitive root -/

section Norm

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {q : ℕ}
  {f : O[X]} {K L : Type*} [Field K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra O L]
  [Algebra K L] [IsScalarTower O K L] {m : ℕ} {t : L}

/-- The constant coefficient of the minimal polynomial over `K` of a primitive root of the `m`-th
iterate of a Lubin–Tate polynomial for `π` is `π`. -/
theorem coeff_zero_minpoly (hπ : Irreducible π) (hf : IsLubinTatePolynomial π q f)
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    (minpoly K t).coeff 0 = algebraMap O K π := by
  obtain ⟨g, -, -, hg₀, hmin⟩ := exists_minpoly_eq_map (K := K) hπ hf ht ht'
  rw [hmin, coeff_map, hg₀]

/-- **`π` is the norm of a primitive root.** If `t` is a root of the `m`-th iterate of a Lubin–Tate
polynomial for a uniformizer `π`, but not of the `(m - 1)`-st, and `t` generates `L` over `K`, then
the norm of `-t` from `L` to `K` is `π`. -/
theorem norm_neg_eq_of_adjoin_eq_top (hπ : Irreducible π) (hf : IsLubinTatePolynomial π q f)
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0)
    (hgen : K⟮t⟯ = ⊤) : Algebra.norm K (-t) = algebraMap O K π := by
  have hint : IsIntegral K t := IsIntegral.tower_top (R := O)
    ⟨_, (hf.isMonicOfDegree_iterate m).monic, by rwa [← aeval_def]⟩
  let pb : PowerBasis K L := .ofAdjoinSimpleEqTop hint hgen
  have hgen' : pb.gen = t := PowerBasis.ofAdjoinSimpleEqTop_gen hint hgen
  -- The norm of `0 - t` is the value at `0` of the minimal polynomial of `t`.
  rw [← zero_sub, ← map_zero (algebraMap K L), ← hgen', pb.norm_algebraMap_sub_gen, hgen',
    ← coeff_zero_eq_eval_zero, coeff_zero_minpoly hπ hf ht ht']

/-- **`π` is a norm from `K(t)`.** If `t` is a root of the `m`-th iterate of a Lubin–Tate
polynomial for a uniformizer `π`, but not of the `(m - 1)`-st, and `t` generates `L` over `K`, then
every `ϖ ∈ Kˣ` equal to `π` lies in the norm group `N_{L/K}(Lˣ)`. -/
theorem mem_normGroup_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮t⟯ = ⊤) {ϖ : Kˣ}
    (hϖ : (ϖ : K) = algebraMap O K π) : ϖ ∈ normGroup K L :=
  mem_normGroup_of_norm_eq ((norm_neg_eq_of_adjoin_eq_top hπ hf ht ht' hgen).trans hϖ.symm)

open IntermediateField LubinTate in
variable (L) in
/-- **`π` is a norm from every division field.** For a Lubin–Tate polynomial `f` for a uniformizer
`π` of a complete discrete valuation ring, every `ϖ ∈ Kˣ` equal to `π` is a norm from the `m`-th
division field of `f` in any extension `L/K`. -/
theorem mem_normGroup_divisionField [IsAdicComplete (maximalIdeal O) O] (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f) {ϖ : Kˣ}
    (hϖ : (ϖ : K) = algebraMap O K π) (m : ℕ) : ϖ ∈ normGroup K (divisionField K L f m) := by
  induction m with
  | zero =>
    have h : Module.finrank K (divisionField K L f 0) = 1 := by
      rw [divisionField_zero, IntermediateField.finrank_bot]
    rw [normGroup_eq_top_of_finrank_eq_one h]
    exact Subgroup.mem_top ϖ
  | succ m ih =>
    by_cases H : ∃ t : L, aeval t (f.comp^[m + 1] X) = 0 ∧ aeval t (f.comp^[m] X) ≠ 0
    · obtain ⟨t, ht, ht'⟩ := H
      rw [hf.divisionField_eq_adjoin_simple K hπ ht ht']
      have hgen (n : ℕ) : aeval (AdjoinSimple.gen K t) (f.comp^[n] X) = 0 ↔
          aeval t (f.comp^[n] X) = 0 := by
        have h := aeval_algHom_apply (K⟮t⟯.val.restrictScalars O) (AdjoinSimple.gen K t)
          (f.comp^[n] X)
        rw [AlgHom.restrictScalars_apply, IntermediateField.coe_val, AdjoinSimple.coe_gen] at h
        exact h ▸ (map_eq_zero_iff _ K⟮t⟯.val.injective).symm
      exact mem_normGroup_of_adjoin_eq_top (m := m + 1) hπ hf ((hgen _).mpr ht)
        ((hgen _).not.mpr ht') (adjoin_adjoinSimple_gen_eq_top t) hϖ
    · push Not at H
      rwa [hf.divisionField_succ_eq_of_forall K H]

end Norm

/-! ### Total ramification over a nonarchimedean local field -/

section LocalField

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] {π : 𝒪[K]} {q : ℕ}
  {f : 𝒪[K][X]} {m : ℕ} {t : 𝒪[L]}

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The Eisenstein equation of a primitive root, in the form the local-field API consumes. -/
private theorem exists_isEisensteinAt_isRoot (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) :
    ∃ g : 𝒪[K][X], g.natDegree = (q - 1) * q ^ (m - 1) ∧ g.IsEisensteinAt 𝓂[K] ∧
      (g.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot t := by
  obtain ⟨g, hg, hgE, -, hgt⟩ := exists_isEisensteinAt_aeval_eq_zero hπ hf ht ht'
  exact ⟨g, hg.natDegree_eq, hgE, by rwa [IsRoot, eval_map, ← aeval_def]⟩

/-- **Lubin–Tate division fields are totally ramified.** Let `K` be a nonarchimedean local field,
`π` a uniformizer and `f` a Lubin–Tate polynomial for `π`. If `t ∈ 𝒪[L]` is a root of the `m`-th
iterate of `f` but not of the `(m - 1)`-st, and `t` generates `L` over `K`, then `L/K` is totally
ramified. -/
theorem isTotallyRamified_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮(t : L)⟯ = ⊤) :
    IsTotallyRamified K L := by
  obtain ⟨g, -, hgE, hroot⟩ := exists_isEisensteinAt_isRoot hπ hf ht ht'
  exact isTotallyRamified_of_eisenstein_adjoin_eq_top hgE hroot hgen

/-- The ramification index of the extension generated by a primitive root of the `m`-th iterate of
a Lubin–Tate polynomial for `π` is `(q - 1) q ^ (m - 1)`. -/
theorem ramificationIndex_eq_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮(t : L)⟯ = ⊤) :
    ramificationIndex K L = (q - 1) * q ^ (m - 1) := by
  obtain ⟨g, hdeg, hgE, hroot⟩ := exists_isEisensteinAt_isRoot hπ hf ht ht'
  rw [ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top g hgE t hroot hgen, hdeg]

/-- **A primitive Lubin–Tate root is a uniformizer.** If `t ∈ 𝒪[L]` is a root of the `m`-th
iterate of a Lubin–Tate polynomial for a uniformizer `π`, but not of the `(m - 1)`-st, and `t`
generates `L` over `K`, then `t` is a uniformizer of `L`. -/
theorem irreducible_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮(t : L)⟯ = ⊤) :
    Irreducible t := by
  obtain ⟨g, -, hgE, hroot⟩ := exists_isEisensteinAt_isRoot hπ hf ht ht'
  exact irreducible_of_eisenstein_adjoin_eq_top g hgE t hroot hgen

/-- A primitive root `t ∈ 𝒪[L]` of the `m`-th iterate of a Lubin–Tate polynomial for a uniformizer
`π` that generates `L` over `K` also generates `𝒪[L]` as an `𝒪[K]`-algebra. -/
theorem algebra_adjoin_eq_top_of_adjoin_eq_top (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π q f) (ht : aeval t (f.comp^[m] X) = 0)
    (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) (hgen : K⟮(t : L)⟯ = ⊤) :
    Algebra.adjoin 𝒪[K] {t} = ⊤ := by
  obtain ⟨g, -, hgE, hroot⟩ := exists_isEisensteinAt_isRoot hπ hf ht ht'
  exact algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top hgE hroot hgen

end LocalField

end IsLubinTatePolynomial

end TauCeti
