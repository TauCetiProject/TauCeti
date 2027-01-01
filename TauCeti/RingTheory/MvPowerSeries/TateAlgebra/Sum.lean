/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum

import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Restricted series in two families of variables

For positive polyradii `c` on `σ` and `d` on `τ`, a power series in `σ ⊕ τ` is restricted at the
polyradii `Sum.elim c d` exactly when, viewed through `MvPowerSeries.sumAlgEquiv` as a
power series in `σ` over power series in `τ`, each coefficient is restricted at `d` and the
Gauss norms of these coefficients make the series restricted at `c`. This identifies

```text
R{X/c, Y/d} ≅ R{Y/d}{X/c}
```

as normed rings, with the Gauss norms on both sides. Unlike
`MvPowerSeries.restrictedOptionEquiv`, which separates a single variable into a univariate
series, both families of variables are arbitrary. Arbitrary radii are needed to present
restricted series over a quotient of a ring of restricted series, as in Kedlaya's proof that the
interval rings of the Fargues–Fontaine curve are strongly noetherian.

## Main results

* `TauCeti.MvPowerSeries.isRestricted_coeff_sumAlgEquiv`: the coefficients in `σ` of a restricted
  series in `σ ⊕ τ` are restricted series in `τ`.
* `TauCeti.MvPowerSeries.restrictedSumEquiv`: the ring isomorphism `R{X/c, Y/d} ≃+* R{Y/d}{X/c}`,
  and `TauCeti.MvPowerSeries.restrictedSumAlgEquiv`: the same map as an algebra isomorphism over
  every algebra `S` of coefficients.
* `TauCeti.MvPowerSeries.coeff_coeff_restrictedSumEquiv` and
  `TauCeti.MvPowerSeries.coeff_restrictedSumEquiv_symm`: its coefficients.
* `TauCeti.MvPowerSeries.norm_restrictedSumEquiv` and
  `TauCeti.MvPowerSeries.isometry_restrictedSumEquiv`: it preserves the Gauss norms.
* `TauCeti.MvPowerSeries.map_subtype_restrictedSumEquiv`: on the underlying formal series it is
  `MvPowerSeries.sumAlgEquiv`.
* `TauCeti.MvPowerSeries.restrictedSumEquiv_X_inl`, `TauCeti.MvPowerSeries.restrictedSumEquiv_X_inr`
  and `TauCeti.MvPowerSeries.restrictedSumEquiv_polynomialToRestricted`: its values on the
  variables and on polynomials.
* `TauCeti.MvPowerSeries.restrictedSumAssoc` and
  `TauCeti.MvPowerSeries.map_restrictedSumEquiv_restrictedSumAssoc`: reassociating three families
  of variables, and the associativity of iteration.
* `TauCeti.MvPowerSeries.restrictedSumCongr` and
  `TauCeti.MvPowerSeries.coe_restrictedSumEquiv_restrictedSumCongr`: renaming each family of
  variables, and the compatibility of iteration with these renamings.
* `TauCeti.MvPowerSeries.restrictedFinAddEquiv`,
  `TauCeti.MvPowerSeries.restrictedFinAddFirstBlockAlgHom` and
  `TauCeti.MvPowerSeries.restrictedFinAddLastBlockAlgHom`: separating a block `Fin (k + m)` into
  `Fin k` inner variables and `Fin m` outer variables, the isometric inclusion of the first
  block, and the isometric inclusion of the last block.

Its compatibility with bounded coefficient maps is
`TauCeti.MvPowerSeries.coe_restrictedSumEquiv_restrictedMap`, in
`TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map`.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.1.
* K. S. Kedlaya, *Noetherian properties of Fargues–Fontaine curves*, IMRN 2016, no. 8,
  2544–2567; arXiv:1410.5160v3, Theorem 4.10 and Remark 4.11.
-/

public section

namespace TauCeti.MvPowerSeries

open Filter _root_.MvPowerSeries
open scoped Topology

variable {σ τ R : Type*} [NormedCommRing R] [IsUltrametricDist R] {c : σ → ℝ} {d : τ → ℝ}
  [∀ i, Fact (0 < c i)] [∀ j, Fact (0 < d j)]

local notation "Inner" => IsRestricted.subring (R := R) d
local notation "Flat" => IsRestricted.subring (R := R) (Sum.elim c d)
local notation "Iter" => IsRestricted.subring (R := Inner) c

omit [IsUltrametricDist R] [∀ j, Fact (0 < d j)] in
/-- Each coefficient of a restricted series in `σ ⊕ τ`, viewed as a series in `σ` over series in
`τ`, is restricted. -/
theorem isRestricted_coeff_sumAlgEquiv {f : MvPowerSeries (σ ⊕ τ) R}
    (hf : IsRestricted (Sum.elim c d) f) (a : σ →₀ ℕ) :
    IsRestricted d (coeff a (sumAlgEquiv R R σ τ f)) := by
  apply (isRestrictedFamily_coeff_iff _).mp
  simpa only [coeff_coeff_sumAlgEquiv] using
    ((isRestrictedFamily_coeff_iff f).mpr hf).comp_sumElim a

/-- The coefficients of a restricted series in `σ ⊕ τ`, as a formal series in `σ` over the
restricted series in `τ`. -/
private noncomputable def sumSlices (f : Flat) : MvPowerSeries σ Inner :=
  fun a ↦ ⟨coeff a (sumAlgEquiv R R σ τ f), isRestricted_coeff_sumAlgEquiv f.property a⟩

omit [∀ j, Fact (0 < d j)] in
private theorem coe_coeff_sumSlices (f : Flat) (a : σ →₀ ℕ) :
    ((coeff a (sumSlices f) : Inner) : MvPowerSeries τ R) = coeff a (sumAlgEquiv R R σ τ f) :=
  (rfl)

private theorem sumAddEquiv_subringLinearEquiv (f : Flat) (s : σ →₀ ℕ) :
    IsRestrictedFamily.Gauss.sumAddEquiv
        (IsRestrictedFamily.Gauss.ofAddSubgroup (IsRestrictedFamily.subringLinearEquiv f)) s =
      IsRestrictedFamily.Gauss.ofAddSubgroup
        (IsRestrictedFamily.subringLinearEquiv (coeff s (sumSlices f))) := by
  ext t
  simp [coe_coeff_sumSlices, coeff_coeff_sumAlgEquiv]

private theorem norm_sumAddEquiv_subringLinearEquiv (f : Flat) (s : σ →₀ ℕ) :
    ‖IsRestrictedFamily.Gauss.sumAddEquiv
        (IsRestrictedFamily.Gauss.ofAddSubgroup (IsRestrictedFamily.subringLinearEquiv f)) s‖ =
      ‖coeff s (sumSlices f)‖ := by
  rw [sumAddEquiv_subringLinearEquiv, IsRestrictedFamily.Gauss.norm_subringLinearEquiv]

private theorem isRestricted_sumSlices (f : Flat) : IsRestricted c (sumSlices f) := by
  have h := IsRestrictedFamily.mem_addSubgroup.mp
    (IsRestrictedFamily.Gauss.sumAddEquiv
      (IsRestrictedFamily.Gauss.ofAddSubgroup
        (IsRestrictedFamily.subringLinearEquiv f))).toAddSubgroup.property
  apply (isRestrictedFamily_coeff_iff _).mp
  apply isRestrictedFamily_iff.mpr
  simpa only [norm_sumAddEquiv_subringLinearEquiv] using isRestrictedFamily_iff.mp h

/-- Flattening a restricted series in `σ` over the restricted series in `τ` gives a restricted
series in `σ ⊕ τ`. -/
private theorem isRestricted_sumAlgEquiv_symm (g : Iter) :
    IsRestricted (Sum.elim c d) ((sumAlgEquiv R R σ τ).symm (map (Inner).subtype g)) := by
  let a : (σ →₀ ℕ) → IsRestrictedFamily.Gauss d R := fun s ↦
    .ofAddSubgroup (IsRestrictedFamily.subringLinearEquiv
      (coeff s (g : MvPowerSeries σ Inner)))
  have ha : IsRestrictedFamily c a := by
    apply isRestrictedFamily_iff.mpr
    have hg := (isRestrictedFamily_coeff_iff _).mpr (IsRestricted.mem_subring.mp g.property)
    simpa only [a, IsRestrictedFamily.Gauss.norm_subringLinearEquiv] using
      isRestrictedFamily_iff.mp hg
  have h := IsRestrictedFamily.Gauss.isRestrictedFamily_flatten
    (.ofAddSubgroup ⟨a, IsRestrictedFamily.mem_addSubgroup.mpr ha⟩)
  apply (isRestrictedFamily_coeff_iff _).mp
  apply isRestrictedFamily_iff.mpr
  refine (isRestrictedFamily_iff.mp h).congr fun k ↦ ?_
  rw [← Finsupp.comapDomain_sumElim_comapDomain k, coeff_sumAlgEquiv_symm]
  simp [a]

/-- Flattening, as a ring homomorphism from `R{Y/d}{X/c}` to `R{X/c, Y/d}`. -/
private noncomputable def sumFlatten : Iter →+* Flat :=
  (((sumAlgEquiv R R σ τ).symm.toRingEquiv.toRingHom.comp (map (Inner).subtype)).comp
    (Iter).subtype).codRestrict _ isRestricted_sumAlgEquiv_symm

private theorem sumFlatten_sumSlices (f : Flat) :
    sumFlatten ⟨sumSlices f, isRestricted_sumSlices f⟩ = f := by
  refine Subtype.ext ((sumAlgEquiv R R σ τ).injective ?_)
  ext a : 1
  simpa [sumFlatten] using coe_coeff_sumSlices f a

private theorem sumFlatten_bijective :
    Function.Bijective (sumFlatten (R := R) (c := c) (d := d)) := by
  refine ⟨fun g h hgh ↦ Subtype.ext ?_, fun f ↦ ⟨_, sumFlatten_sumSlices f⟩⟩
  have := (sumAlgEquiv R R σ τ).symm.injective (congrArg Subtype.val hgh)
  ext a : 1
  exact Subtype.ext (by simpa using congrArg (coeff a) this)

/-- **Restricted series in `σ ⊕ τ` are restricted series in `σ` over restricted series in `τ`.**
For positive polyradii `c` and `d`, this is the ring isomorphism `R{X/c, Y/d} ≃+* R{Y/d}{X/c}`
induced by `MvPowerSeries.sumAlgEquiv`. No completeness of `R` and no finiteness of `σ`
or `τ` is needed. -/
noncomputable def restrictedSumEquiv : Flat ≃+* Iter :=
  (RingEquiv.ofBijective _ (sumFlatten_bijective (R := R) (c := c) (d := d))).symm

private theorem restrictedSumEquiv_apply (f : Flat) :
    restrictedSumEquiv f = ⟨sumSlices f, isRestricted_sumSlices f⟩ := by
  rw [restrictedSumEquiv, RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply,
    sumFlatten_sumSlices]

/-- The coefficients of `restrictedSumEquiv`: the coefficient of `yᵇ` in the coefficient of `xᵃ`
of the image of `f` is the coefficient of `xᵃ yᵇ` in `f`. -/
@[simp]
theorem coeff_coeff_restrictedSumEquiv (f : Flat) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff b ((coeff a (restrictedSumEquiv f : MvPowerSeries σ Inner) : Inner) :
      MvPowerSeries τ R) =
      coeff (a.sumElim b) (f : MvPowerSeries (σ ⊕ τ) R) := by
  rw [restrictedSumEquiv_apply]
  exact (congrArg (coeff b) (coe_coeff_sumSlices f a)).trans (coeff_coeff_sumAlgEquiv _ a b)

/-- The coefficients of the inverse of `restrictedSumEquiv`: the coefficient of `xᵃ yᵇ` is the
coefficient of `yᵇ` in the coefficient of `xᵃ`. -/
@[simp]
theorem coeff_restrictedSumEquiv_symm (g : Iter) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff (a.sumElim b) (restrictedSumEquiv.symm g : MvPowerSeries (σ ⊕ τ) R) =
      coeff b ((coeff a (g : MvPowerSeries σ Inner) : Inner) : MvPowerSeries τ R) := by
  rw [← coeff_coeff_restrictedSumEquiv, RingEquiv.apply_symm_apply]

/-- `restrictedSumEquiv` sends constants to constants: the constant `r` in `σ ⊕ τ` goes to the
constant series in `σ` whose value is the constant `r` in `τ`. -/
@[simp]
theorem restrictedSumEquiv_algebraMap {S : Type*} [CommSemiring S] [Algebra S R] (s : S) :
    restrictedSumEquiv (algebraMap S Flat s) = algebraMap S Iter s := by
  rw [restrictedSumEquiv, RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply]
  refine Subtype.ext ((sumAlgEquiv R R σ τ).injective ?_)
  simp [sumFlatten, coe_algebraMap_isRestrictedSubring_apply]

/-- **Iteration of restricted series as an algebra isomorphism**: over every algebra `S` of
coefficients, `restrictedSumEquiv` is an `S`-algebra isomorphism `R{X/c, Y/d} ≃ₐ[S] R{Y/d}{X/c}`.
-/
noncomputable def restrictedSumAlgEquiv {S : Type*} [CommSemiring S] [Algebra S R] :
    Flat ≃ₐ[S] Iter :=
  AlgEquiv.ofCommutes restrictedSumEquiv restrictedSumEquiv_algebraMap

/-- `restrictedSumAlgEquiv` has the same underlying map as `restrictedSumEquiv`. -/
@[simp]
theorem coe_restrictedSumAlgEquiv {S : Type*} [CommSemiring S] [Algebra S R] :
    ⇑(restrictedSumAlgEquiv (S := S) (R := R) (c := c) (d := d)) = restrictedSumEquiv := (rfl)

/-- `restrictedSumEquiv` preserves the Gauss norms. -/
@[simp]
theorem norm_restrictedSumEquiv (f : Flat) : ‖restrictedSumEquiv f‖ = ‖f‖ := by
  calc
    ‖restrictedSumEquiv f‖ = ‖IsRestrictedFamily.Gauss.sumAddEquiv
        (IsRestrictedFamily.Gauss.ofAddSubgroup (IsRestrictedFamily.subringLinearEquiv f))‖ := by
      rw [← IsRestrictedFamily.Gauss.norm_subringLinearEquiv (restrictedSumEquiv f),
        IsRestrictedFamily.Gauss.norm_eq_iSup, IsRestrictedFamily.Gauss.norm_eq_iSup]
      simp only [IsRestrictedFamily.coe_subringLinearEquiv,
        norm_sumAddEquiv_subringLinearEquiv, restrictedSumEquiv_apply]
    _ = ‖f‖ := by
      rw [IsRestrictedFamily.Gauss.norm_sumAddEquiv,
        IsRestrictedFamily.Gauss.norm_subringLinearEquiv]

/-- `restrictedSumEquiv` is an isometry for the Gauss norms. -/
theorem isometry_restrictedSumEquiv :
    Isometry (restrictedSumEquiv (R := R) (c := c) (d := d)) :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr norm_restrictedSumEquiv

/-- On the underlying formal series, `restrictedSumEquiv` is `MvPowerSeries.sumAlgEquiv`. -/
@[simp]
theorem map_subtype_restrictedSumEquiv (f : Flat) :
    map (Inner).subtype (restrictedSumEquiv f : MvPowerSeries σ Inner) =
      sumAlgEquiv R R σ τ (f : MvPowerSeries (σ ⊕ τ) R) := by
  ext a b
  simp [coeff_map]

omit [∀ i, Fact (0 < c i)] in
/-- Iterated restricted series are determined by their underlying formal series. -/
private theorem eq_of_map_subtype_eq {F G : Iter}
    (h : map (Inner).subtype (F : MvPowerSeries σ Inner) = map (Inner).subtype G) : F = G :=
  Subtype.ext (MvPowerSeries.ext fun a ↦ Subtype.ext (by simpa using congrArg (coeff a) h))

/-- `restrictedSumEquiv` sends a variable of the first family to the corresponding variable. -/
@[simp]
theorem restrictedSumEquiv_X_inl (i : σ) :
    restrictedSumEquiv (⟨X (.inl i), isRestricted_X _ _⟩ : Flat) = ⟨X i, isRestricted_X c i⟩ := by
  apply eq_of_map_subtype_eq
  rw [map_subtype_restrictedSumEquiv, sumAlgEquiv_X_inl, map_X]

/-- `restrictedSumEquiv` sends a variable of the second family to the corresponding constant. -/
@[simp]
theorem restrictedSumEquiv_X_inr (j : τ) :
    restrictedSumEquiv (⟨X (.inr j), isRestricted_X _ _⟩ : Flat) =
      algebraMap Inner Iter ⟨X j, isRestricted_X d j⟩ := by
  apply eq_of_map_subtype_eq
  rw [map_subtype_restrictedSumEquiv, sumAlgEquiv_X_inr, coe_algebraMap_isRestrictedSubring_apply,
    map_C, Algebra.algebraMap_self_apply, Subring.subtype_apply]

/-- `restrictedSumEquiv` is compatible with the polynomial inclusions: a polynomial in `σ ⊕ τ` goes
to the polynomial in `σ` whose coefficients are its coefficients in `τ`, read through
`MvPolynomial.sumAlgEquiv`. -/
theorem restrictedSumEquiv_polynomialToRestricted (p : MvPolynomial (σ ⊕ τ) R) :
    restrictedSumEquiv (polynomialToRestricted (Sum.elim c d) p) =
      polynomialToRestricted c ((MvPolynomial.sumAlgEquiv R σ τ p).map
        (polynomialToRestricted (R := R) d : MvPolynomial τ R →+* Inner)) := by
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (restrictedSumEquiv : Flat ≃+* Iter).toRingHom.comp
      (polynomialToRestricted (R := R) (Sum.elim c d) : MvPolynomial (σ ⊕ τ) R →+* Flat))
    (g := ((polynomialToRestricted (R := Inner) c : MvPolynomial σ Inner →+* Iter).comp
      (MvPolynomial.map (polynomialToRestricted (R := R) d : MvPolynomial τ R →+* Inner))).comp
        (MvPolynomial.sumAlgEquiv R σ τ : MvPolynomial (σ ⊕ τ) R →+* _)) (fun r ↦ ?_) ?_) p
  · refine Subtype.ext ?_
    simp [← MvPolynomial.algebraMap_eq, coe_algebraMap_isRestrictedSubring_apply]
  · rintro (i | j)
    · simp
    · simp [← MvPolynomial.algebraMap_eq]

/-! ### Renaming and reassociating the families of variables -/

section Rename

variable {σ' τ' υ : Type*} {ρ : υ → ℝ} [∀ k, Fact (0 < ρ k)]

/-- **Reassociating three families of variables.** Renaming along `Equiv.sumAssoc` is an
`R`-algebra isomorphism `R{(X, Y)/(c, d), Z/ρ} ≃ R{X/c, (Y, Z)/(d, ρ)}`, preserving the Gauss
norms. -/
noncomputable def restrictedSumAssoc :
    IsRestricted.subring (R := R) (Sum.elim (Sum.elim c d) ρ) ≃ₐ[R]
      IsRestricted.subring (R := R) (Sum.elim c (Sum.elim d ρ)) :=
  IsRestricted.renameAlgEquivOfEq (Equiv.sumAssoc σ τ υ) _
    (by funext x; rcases x with (i | j) | k <;> rfl)

omit [∀ i, Fact (0 < c i)] [∀ j, Fact (0 < d j)] [∀ k, Fact (0 < ρ k)] in
/-- `restrictedSumAssoc` renames the underlying series along `Equiv.sumAssoc`. -/
@[simp]
theorem coe_restrictedSumAssoc (f : IsRestricted.subring (R := R) (Sum.elim (Sum.elim c d) ρ)) :
    (restrictedSumAssoc f : MvPowerSeries (σ ⊕ (τ ⊕ υ)) R) =
      rename (Equiv.sumAssoc σ τ υ) (f : MvPowerSeries ((σ ⊕ τ) ⊕ υ) R) :=
  IsRestricted.coe_renameAlgEquivOfEq _ _ _ f

/-- `restrictedSumAssoc` preserves the Gauss norms. -/
@[simp]
theorem norm_restrictedSumAssoc (f : IsRestricted.subring (R := R) (Sum.elim (Sum.elim c d) ρ)) :
    ‖restrictedSumAssoc f‖ = ‖f‖ :=
  IsRestricted.norm_renameAlgEquivOfEq _ _ _ f

/-- `restrictedSumAssoc` is an isometry for the Gauss norms. -/
theorem isometry_restrictedSumAssoc :
    Isometry (restrictedSumAssoc (R := R) (c := c) (d := d) (ρ := ρ)) :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr norm_restrictedSumAssoc

/-- **Iteration is associative.** Separating the last family `Z` from `R{X/c, Y/d, Z/ρ}` and then
`Y` from the remaining outer family `(X, Y)`, over the coefficient ring `R{Z/ρ}`, gives the same
series in `X` over `R{Z/ρ}{Y/d}` as reassociating, separating `(Y, Z)` and then separating `Z`
coefficientwise. -/
theorem map_restrictedSumEquiv_restrictedSumAssoc
    (f : IsRestricted.subring (R := R) (Sum.elim (Sum.elim c d) ρ)) :
    map (restrictedSumEquiv (R := R) (c := d) (d := ρ) :
        IsRestricted.subring (R := R) (Sum.elim d ρ) →+*
          IsRestricted.subring (R := IsRestricted.subring (R := R) ρ) d)
        (restrictedSumEquiv (restrictedSumAssoc f) :
          MvPowerSeries σ (IsRestricted.subring (R := R) (Sum.elim d ρ))) =
      (restrictedSumEquiv (R := IsRestricted.subring (R := R) ρ) (c := c) (d := d)
          (restrictedSumEquiv (R := R) (c := Sum.elim c d) (d := ρ) f) :
        MvPowerSeries σ (IsRestricted.subring (R := IsRestricted.subring (R := R) ρ) d)) := by
  refine MvPowerSeries.ext fun a ↦ Subtype.ext <| MvPowerSeries.ext fun b ↦ Subtype.ext <|
    MvPowerSeries.ext fun k ↦ ?_
  have hk : ((a.sumElim b).sumElim k).equivMapDomain (Equiv.sumAssoc σ τ υ) =
      a.sumElim (b.sumElim k) :=
    Finsupp.ext fun x ↦ by rcases x with i | j | l <;> simp [Finsupp.equivMapDomain_apply]
  simp only [coeff_map, RingHom.coe_coe, coeff_coeff_restrictedSumEquiv, coe_restrictedSumAssoc,
    ← hk, coeff_equivMapDomain_rename]

variable (e₁ : σ' ≃ σ) (e₂ : τ' ≃ τ)

/-- **Renaming each family of variables.** For `e₁ : σ' ≃ σ` and `e₂ : τ' ≃ τ`, renaming along
`Equiv.sumCongr e₁ e₂` is an `R`-algebra isomorphism `R{X'/(c ∘ e₁), Y'/(d ∘ e₂)} ≃ R{X/c, Y/d}`,
preserving the Gauss norms. -/
noncomputable def restrictedSumCongr :
    IsRestricted.subring (R := R) (Sum.elim (c ∘ e₁) (d ∘ e₂)) ≃ₐ[R] Flat :=
  IsRestricted.renameAlgEquivOfEq (Equiv.sumCongr e₁ e₂) _
    (by funext x; rcases x with i | j <;> rfl)

omit [∀ i, Fact (0 < c i)] [∀ j, Fact (0 < d j)] in
/-- `restrictedSumCongr` renames the underlying series along `Equiv.sumCongr`. -/
@[simp]
theorem coe_restrictedSumCongr (f : IsRestricted.subring (R := R) (Sum.elim (c ∘ e₁) (d ∘ e₂))) :
    (restrictedSumCongr e₁ e₂ f : MvPowerSeries (σ ⊕ τ) R) =
      rename (Equiv.sumCongr e₁ e₂) (f : MvPowerSeries (σ' ⊕ τ') R) :=
  IsRestricted.coe_renameAlgEquivOfEq _ _ _ f

/-- `restrictedSumCongr` preserves the Gauss norms. -/
@[simp]
theorem norm_restrictedSumCongr (f : IsRestricted.subring (R := R) (Sum.elim (c ∘ e₁) (d ∘ e₂))) :
    ‖restrictedSumCongr e₁ e₂ f‖ = ‖f‖ :=
  IsRestricted.norm_renameAlgEquivOfEq _ _ _ f

/-- `restrictedSumCongr` is an isometry for the Gauss norms. -/
theorem isometry_restrictedSumCongr :
    Isometry (restrictedSumCongr (R := R) (c := c) (d := d) e₁ e₂) :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr (norm_restrictedSumCongr e₁ e₂)

/-- **Iteration commutes with renaming.** Renaming both families and then separating `Y` is
separating `Y'` first, renaming the coefficients along `e₂` and then the outer variables along
`e₁`. -/
theorem coe_restrictedSumEquiv_restrictedSumCongr
    (f : IsRestricted.subring (R := R) (Sum.elim (c ∘ e₁) (d ∘ e₂))) :
    (restrictedSumEquiv (restrictedSumCongr e₁ e₂ f) : MvPowerSeries σ Inner) =
      rename e₁ (map (IsRestricted.renameAlgEquiv (R := R) e₂ d :
          IsRestricted.subring (R := R) (d ∘ e₂) →+* Inner)
        (restrictedSumEquiv f : MvPowerSeries σ' (IsRestricted.subring (R := R) (d ∘ e₂)))) := by
  refine MvPowerSeries.ext fun a ↦ Subtype.ext <| MvPowerSeries.ext fun b ↦ ?_
  obtain ⟨a, rfl⟩ := (Finsupp.equivCongrLeft e₁).surjective a
  obtain ⟨b, rfl⟩ := (Finsupp.equivCongrLeft e₂).surjective b
  have hab : (a.equivMapDomain e₁).sumElim (b.equivMapDomain e₂) =
      (a.sumElim b).equivMapDomain (Equiv.sumCongr e₁ e₂) :=
    Finsupp.ext fun x ↦ by rcases x with i | j <;> simp [Finsupp.equivMapDomain_apply]
  simp [hab]

end Rename

/-! ### Splitting a finite block `Fin (k + m)` of variables -/

section FinAdd

variable {k m : ℕ} {r : Fin (k + m) → ℝ} [∀ l, Fact (0 < r l)]

omit [∀ l, Fact (0 < r l)] in
/-- **Inclusion of the first `k` variables** into restricted series in `k + m` variables,
sending `X i` to `X (Fin.castAdd m i)`. -/
noncomputable def restrictedFinAddFirstBlockAlgHom :
    IsRestricted.subring (R := R) (r ∘ Fin.castAdd m) →ₐ[R]
      IsRestricted.subring (R := R) r where
  __ := ((rename (Fin.castAddEmb m)).toRingHom.comp
    (IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)).subtype).codRestrict _
    fun f ↦ f.property.rename_of_injective (Fin.castAddEmb m)
  commutes' a := Subtype.ext (rename_C _ a)

omit [∀ l, Fact (0 < r l)] in
/-- `restrictedFinAddFirstBlockAlgHom` acts as `MvPowerSeries.rename (Fin.castAddEmb m)` on the
underlying series. -/
@[simp]
theorem coe_restrictedFinAddFirstBlockAlgHom
    (f : IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)) :
    (restrictedFinAddFirstBlockAlgHom (m := m) f : MvPowerSeries (Fin (k + m)) R) =
      rename (Fin.castAddEmb m) (f : MvPowerSeries (Fin k) R) := (rfl)

omit [∀ l, Fact (0 < r l)] in
/-- `restrictedFinAddFirstBlockAlgHom` sends `X i` to `X (Fin.castAdd m i)`. -/
@[simp]
theorem restrictedFinAddFirstBlockAlgHom_X (i : Fin k) :
    restrictedFinAddFirstBlockAlgHom (m := m) ⟨X i, isRestricted_X (r ∘ Fin.castAdd m) i⟩ =
      (⟨X (Fin.castAdd m i), isRestricted_X r (Fin.castAdd m i)⟩ :
        IsRestricted.subring (R := R) r) :=
  Subtype.ext (rename_X _ i)

omit [∀ l, Fact (0 < r l)] in
/-- **Inclusion of the last `m` variables** into restricted series in `k + m` variables,
sending `X j` to `X (Fin.natAdd k j)`. -/
noncomputable def restrictedFinAddLastBlockAlgHom :
    IsRestricted.subring (R := R) (r ∘ Fin.natAdd k) →ₐ[R]
      IsRestricted.subring (R := R) r where
  __ := ((rename (Fin.natAddEmb k)).toRingHom.comp
    (IsRestricted.subring (R := R) (r ∘ Fin.natAdd k)).subtype).codRestrict _
    fun f ↦ f.property.rename_of_injective (Fin.natAddEmb k)
  commutes' a := Subtype.ext (rename_C _ a)

omit [∀ l, Fact (0 < r l)] in
/-- `restrictedFinAddLastBlockAlgHom` acts as `MvPowerSeries.rename (Fin.natAddEmb k)` on the
underlying series. -/
@[simp]
theorem coe_restrictedFinAddLastBlockAlgHom
    (f : IsRestricted.subring (R := R) (r ∘ Fin.natAdd k)) :
    (restrictedFinAddLastBlockAlgHom (k := k) f : MvPowerSeries (Fin (k + m)) R) =
      rename (Fin.natAddEmb k) (f : MvPowerSeries (Fin m) R) := (rfl)

omit [∀ l, Fact (0 < r l)] in
/-- `restrictedFinAddLastBlockAlgHom` sends `X j` to `X (Fin.natAdd k j)`. -/
@[simp]
theorem restrictedFinAddLastBlockAlgHom_X (j : Fin m) :
    restrictedFinAddLastBlockAlgHom (k := k) ⟨X j, isRestricted_X (r ∘ Fin.natAdd k) j⟩ =
      (⟨X (Fin.natAdd k j), isRestricted_X r (Fin.natAdd k j)⟩ :
        IsRestricted.subring (R := R) r) :=
  Subtype.ext (rename_X _ j)

/-- **Restricted series in `k + m` variables are restricted series in the last `m` variables over
restricted series in the first `k` variables.** Reindexing `Fin (k + m)` into `Fin m ⊕ Fin k` and
applying `restrictedSumEquiv` gives a Gauss-norm-preserving ring isomorphism
`R{X₁, …, X_{k+m} / r} ≃+* R{X₁, …, Xₖ / r₁}{Y₁, …, Yₘ / r₂}`, matching the variable convention of
`TauCeti.Huber.iterateRingEquiv`. -/
noncomputable def restrictedFinAddEquiv :
    IsRestricted.subring (R := R) r ≃+*
      IsRestricted.subring
        (R := IsRestricted.subring (R := R) (r ∘ Fin.castAdd m))
        (r ∘ Fin.natAdd k) :=
  (IsRestricted.renameAlgEquivOfEq
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m)))
    (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
    (funext fun l ↦ Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) l)).toRingEquiv.trans
    restrictedSumEquiv

/-- `restrictedFinAddEquiv` sends constants over any coefficient algebra `S` to constants. -/
@[simp]
theorem restrictedFinAddEquiv_algebraMap {S : Type*} [CommSemiring S] [Algebra S R] (s : S) :
    restrictedFinAddEquiv (algebraMap S (IsRestricted.subring (R := R) r) s) =
      algebraMap S _ s := by
  have hren : IsRestricted.renameAlgEquivOfEq
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m)))
      (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
      (funext fun l ↦ Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) l)
      (algebraMap S (IsRestricted.subring (R := R) r) s) =
      algebraMap S _ s :=
    Subtype.ext (by simp [coe_algebraMap_isRestrictedSubring_apply])
  simp [restrictedFinAddEquiv, hren]

/-- `restrictedFinAddEquiv` as an `S`-algebra isomorphism over any algebra `S` of coefficients. -/
noncomputable def restrictedFinAddAlgEquiv {S : Type*} [CommSemiring S] [Algebra S R] :
    IsRestricted.subring (R := R) r ≃ₐ[S]
      IsRestricted.subring
        (R := IsRestricted.subring (R := R) (r ∘ Fin.castAdd m))
        (r ∘ Fin.natAdd k) :=
  AlgEquiv.ofCommutes restrictedFinAddEquiv restrictedFinAddEquiv_algebraMap

/-- `restrictedFinAddAlgEquiv` has the same underlying map as `restrictedFinAddEquiv`. -/
@[simp]
theorem coe_restrictedFinAddAlgEquiv {S : Type*} [CommSemiring S] [Algebra S R] :
    ⇑(restrictedFinAddAlgEquiv (S := S) (R := R) (r := r) (k := k) (m := m)) =
      restrictedFinAddEquiv := (rfl)

/-- The inverse of `restrictedFinAddAlgEquiv` has the same underlying map as
`restrictedFinAddEquiv.symm`. -/
@[simp]
theorem coe_restrictedFinAddAlgEquiv_symm {S : Type*} [CommSemiring S] [Algebra S R] :
    ⇑(restrictedFinAddAlgEquiv (S := S) (R := R) (r := r) (k := k) (m := m)).symm =
      restrictedFinAddEquiv.symm := (rfl)

/-- `restrictedFinAddEquiv` preserves the Gauss norms. -/
@[simp]
theorem norm_restrictedFinAddEquiv (f : IsRestricted.subring (R := R) r) :
    ‖restrictedFinAddEquiv f‖ = ‖f‖ := by
  simp [restrictedFinAddEquiv]

/-- The inverse of `restrictedFinAddEquiv` preserves the Gauss norms. -/
@[simp]
theorem norm_restrictedFinAddEquiv_symm
    (g : IsRestricted.subring
      (R := IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)) (r ∘ Fin.natAdd k)) :
    ‖(restrictedFinAddEquiv (r := r)).symm g‖ = ‖g‖ := by
  rw [← norm_restrictedFinAddEquiv ((restrictedFinAddEquiv (r := r)).symm g),
    RingEquiv.apply_symm_apply]

/-- `restrictedFinAddEquiv` is an isometry for the Gauss norms. -/
theorem isometry_restrictedFinAddEquiv :
    Isometry (restrictedFinAddEquiv (k := k) (m := m) (R := R) (r := r)) :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr norm_restrictedFinAddEquiv

/-- The inverse of `restrictedFinAddEquiv` is an isometry for the Gauss norms. -/
theorem isometry_restrictedFinAddEquiv_symm :
    Isometry (restrictedFinAddEquiv (k := k) (m := m) (R := R) (r := r)).symm :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr norm_restrictedFinAddEquiv_symm

/-- `restrictedFinAddEquiv` sends a variable of the first block `Fin.castAdd m i` to the
corresponding variable of the inner algebra, read as a constant of the outer algebra. -/
@[simp]
theorem restrictedFinAddEquiv_X_castAdd (i : Fin k) :
    restrictedFinAddEquiv (⟨X (Fin.castAdd m i), isRestricted_X r _⟩ :
        IsRestricted.subring (R := R) r) =
      algebraMap (IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)) _
        ⟨X i, isRestricted_X (r ∘ Fin.castAdd m) i⟩ := by
  have hX : IsRestricted.renameAlgEquivOfEq
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m)))
      (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
      (funext fun l ↦ Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) l)
      (⟨X (Fin.castAdd m i), isRestricted_X r _⟩ : IsRestricted.subring (R := R) r) =
      (⟨X (.inr i), isRestricted_X _ _⟩ : IsRestricted.subring (R := R) _) :=
    Subtype.ext (by simp [renameEquiv_apply])
  simp [restrictedFinAddEquiv, hX]

/-- `restrictedFinAddEquiv` sends a variable of the second block `Fin.natAdd k j` to the `j`-th
variable of the outer algebra. -/
@[simp]
theorem restrictedFinAddEquiv_X_natAdd (j : Fin m) :
    restrictedFinAddEquiv (⟨X (Fin.natAdd k j), isRestricted_X r _⟩ :
        IsRestricted.subring (R := R) r) =
      ⟨X j, isRestricted_X (r ∘ Fin.natAdd k) j⟩ := by
  have hX : IsRestricted.renameAlgEquivOfEq
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m)))
      (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
      (funext fun l ↦ Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) l)
      (⟨X (Fin.natAdd k j), isRestricted_X r _⟩ : IsRestricted.subring (R := R) r) =
      (⟨X (.inl j), isRestricted_X _ _⟩ : IsRestricted.subring (R := R) _) :=
    Subtype.ext (by simp [renameEquiv_apply])
  simp [restrictedFinAddEquiv, hX]

/-- Splitting after including the first block of variables is the constant-series inclusion into
the outer algebra. -/
@[simp]
theorem restrictedFinAddEquiv_restrictedFinAddFirstBlockAlgHom
    (f : IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)) :
    restrictedFinAddEquiv (restrictedFinAddFirstBlockAlgHom f) =
      algebraMap (IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)) _ f := by
  apply eq_of_map_subtype_eq
  have hcomp : (Sum.swap ∘ ⇑finSumFinEquiv.symm) ∘ Fin.castAdd m =
      ⇑(Function.Embedding.inr (α := Fin m) (β := Fin k)) :=
    funext fun i ↦ by simp
  have hren : ((IsRestricted.renameAlgEquivOfEq
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin m)))
      (Sum.elim (r ∘ Fin.natAdd k) (r ∘ Fin.castAdd m))
      (funext fun l ↦ Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) l)).toRingEquiv
      (restrictedFinAddFirstBlockAlgHom f) : MvPowerSeries (Fin m ⊕ Fin k) R) =
      rename Function.Embedding.inr (f : MvPowerSeries (Fin k) R) := by
    simp [renameEquiv_apply, rename_rename, hcomp]
  rw [restrictedFinAddEquiv, RingEquiv.trans_apply, map_subtype_restrictedSumEquiv, hren]
  ext a b
  rw [coeff_coeff_sumAlgEquiv, coe_algebraMap_isRestrictedSubring_apply, map_C,
    Algebra.algebraMap_self_apply, Subring.subtype_apply, coeff_C]
  split_ifs with ha
  · subst ha
    have hb : (0 : Fin m →₀ ℕ).sumElim b = Finsupp.embDomain Function.Embedding.inr b := by
      ext (j | i) <;> simp
    rw [hb]
    exact coeff_embDomain_rename Function.Embedding.inr (f : MvPowerSeries (Fin k) R) b
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ha
    exact coeff_rename_eq_zero_of_apply_ne_zero Function.Embedding.inr
      (f : MvPowerSeries (Fin k) R) (j := .inl j) (by simp) (by simpa using hj)

/-- Including the first block of variables preserves the Gauss norm. -/
@[simp]
theorem norm_restrictedFinAddFirstBlockAlgHom
    (f : IsRestricted.subring (R := R) (r ∘ Fin.castAdd m)) :
    ‖restrictedFinAddFirstBlockAlgHom (m := m) f‖ = ‖f‖ := by
  rw [← norm_restrictedFinAddEquiv, restrictedFinAddEquiv_restrictedFinAddFirstBlockAlgHom,
    norm_algebraMap_isRestrictedSubring]

/-- Including the first block of variables is an isometry for the Gauss norms. -/
theorem isometry_restrictedFinAddFirstBlockAlgHom :
    Isometry (restrictedFinAddFirstBlockAlgHom (k := k) (m := m) (R := R) (r := r)) :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr norm_restrictedFinAddFirstBlockAlgHom

/-- Including the last block of variables preserves the Gauss norm. -/
@[simp]
theorem norm_restrictedFinAddLastBlockAlgHom
    (f : IsRestricted.subring (R := R) (r ∘ Fin.natAdd k)) :
    ‖restrictedFinAddLastBlockAlgHom (k := k) f‖ = ‖f‖ := by
  refine le_antisymm (norm_le_iff.mpr fun t ↦ ?_) (norm_le_iff.mpr fun u ↦ ?_)
  · rw [coe_restrictedFinAddLastBlockAlgHom]
    by_cases ht : t ∈ Set.range (Finsupp.mapDomain (Fin.natAddEmb k))
    · obtain ⟨u, rfl⟩ := ht
      rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, Finsupp.prod_embDomain]
      exact norm_coeff_mul_prod_le f u
    · rw [coeff_rename_eq_zero _ _ ht, norm_zero, zero_mul]
      exact norm_nonneg f
  · have h := norm_coeff_mul_prod_le (restrictedFinAddLastBlockAlgHom (k := k) f)
      (Finsupp.embDomain (Fin.natAddEmb k) u)
    rwa [coe_restrictedFinAddLastBlockAlgHom, coeff_embDomain_rename, Finsupp.prod_embDomain] at h

/-- Including the last block of variables is an isometry for the Gauss norms. -/
theorem isometry_restrictedFinAddLastBlockAlgHom :
    Isometry (restrictedFinAddLastBlockAlgHom (k := k) (m := m) (R := R) (r := r)) :=
  AddMonoidHomClass.isometry_iff_norm _ |>.mpr norm_restrictedFinAddLastBlockAlgHom

end FinAdd

end TauCeti.MvPowerSeries
