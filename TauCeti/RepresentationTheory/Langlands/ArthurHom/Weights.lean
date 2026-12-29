/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
public import TauCeti.NumberTheory.WeilNumber.Mixed
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Data.Multiset.Replicate
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.NumberTheory.WeilNumber.Twist

/-!
# Weights of the Langlands homomorphism of an Arthur homomorphism

Let `ψ` be an Arthur homomorphism with values in an affine group `G` over a field `k`, and let `V`
be a finite-dimensional representation of `G`. The cocharacter `u ↦ ψ(diag(u, u⁻¹))` decomposes `V`
into weight spaces `V_i`, for integers `i`. In characteristic zero `V_i` is the `i`-eigenspace of
the neutral element of `ψ`
(`TauCeti.Langlands.ArthurHom.cocharacterWeightSpace_cocharacter_eq_eigenspace`). The image of `W`
preserves each `V_i`, and on it the Langlands homomorphism `ψ(w, diag(χ w, (χ w)⁻¹))` acts as
`(χ w) ^ i` times `ψ(w)`.

Suppose that `ι (χ w)` has absolute value `q ^ (1/2)` for an embedding `ι` into `ℂ` and that the
eigenvalues of `ψ(w)` on `V` have absolute value one under `ι`, which holds if the integral powers
of `ψ(w)`, positive and negative, are bounded under `ι`. Then the `ι`-weights of
`ψ(w, diag(χ w, (χ w)⁻¹))` on `V` are the integers `i`, each with multiplicity `dim V_i`. This
multiset does not involve `w`, `q` or `ι`, so these weights are the same at all places and are read
off from the restriction of `ψ` to `SL₂`.

The hypothesis for one `ι` gives a statement about that `ι` only. If `χ w` is a Weil `q`-number of
weight one and `ψ(w)` is pure of weight zero on `V`, which are conditions on algebraic numbers and
all their embeddings, then the operator is mixed in the sense of Weil numbers, with the same
weights.

## Main results

* `TauCeti.Langlands.ArthurHom.charpoly_basePointsRepresentation_langlandsHom`: the factorization
  of the characteristic polynomial over the weight spaces.
* `ArthurHom.exists_forall_zpow_mul_mem_aroots_charpoly_basePointsRepresentation_langlandsHom`:
  every eigenvalue of `ψ(w)` gives one of the Langlands homomorphism.
* `ArthurHom.map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom`,
  `ArthurHom.map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom_of_isIotaPure`,
  `ArthurHom.count_map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom`:
  the `ι`-weights.
* `TauCeti.Langlands.ArthurHom.weightMultiset_basePointsRepresentation_langlandsHom`,
  `TauCeti.Langlands.ArthurHom.finrank_weightPart_basePointsRepresentation_langlandsHom`: the
  weights in the sense of Weil numbers.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §1.2.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2.
-/

public section

open Module Polynomial TauCeti.Cocharacter WithConv

namespace TauCeti.Langlands.ArthurHom

universe u

variable {W : Type*} [Monoid W] {k : Type u}

section CommRing

variable [CommRing k] {H : CommHopfAlgCat.{u} k} (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W)
  {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {i : ℤ}

/-- The image of `W` preserves the weight spaces of the cocharacter of `ψ`. -/
theorem mapsTo_basePointsRepresentation_weil_cocharacterWeightSpace (i : ℤ) :
    Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w))
      (ψ.cocharacter.cocharacterWeightSpace V i) (ψ.cocharacter.cocharacterWeightSpace V i) :=
  BialgHom.mapsTo_basePointsRepresentation_cocharacterWeightSpace V
    (ψ.conjCocharacter_weil_cocharacter w) i

/-- On a vector of weight `i`, the Langlands homomorphism acts at `w` as `(χ w) ^ i` times
`ψ(w)`. -/
theorem basePointsRepresentation_langlandsHom_of_mem_cocharacterWeightSpace {v : V}
    (hv : v ∈ ψ.cocharacter.cocharacterWeightSpace V i) :
    Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w) v =
      ((χ w ^ i : kˣ) : k) •
        Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w) v := by
  rw [langlandsHom_apply,
    ψ.cocharacter.basePointsRepresentation_mul_pointsHom_of_mem_cocharacterWeightSpace _ _ hv]

/-- A vector of weight `i` is an eigenvector of the Langlands homomorphism at `w` with eigenvalue
`α` exactly when it is an eigenvector of `ψ(w)` with eigenvalue `(χ w) ^ (-i) * α`. -/
theorem basePointsRepresentation_langlandsHom_eq_smul_iff {v : V} {α : k}
    (hv : v ∈ ψ.cocharacter.cocharacterWeightSpace V i) :
    Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w) v = α • v ↔
      Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w) v =
        (((χ w ^ (-i) : kˣ) : k) * α) • v := by
  rw [ψ.basePointsRepresentation_langlandsHom_of_mem_cocharacterWeightSpace χ w hv,
    ← Units.smul_def, ← eq_inv_smul_iff, ← zpow_neg, Units.smul_def, smul_smul]

/-- The Langlands homomorphism preserves the weight spaces of the cocharacter of `ψ`. -/
theorem mapsTo_basePointsRepresentation_langlandsHom_cocharacterWeightSpace (i : ℤ) :
    Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w))
      (ψ.cocharacter.cocharacterWeightSpace V i) (ψ.cocharacter.cocharacterWeightSpace V i) :=
  fun _ hv ↦ by
    rw [ψ.basePointsRepresentation_langlandsHom_of_mem_cocharacterWeightSpace χ w hv]
    exact Submodule.smul_mem _ _
      (ψ.mapsTo_basePointsRepresentation_weil_cocharacterWeightSpace w i hv)

end CommRing

section Field

variable [Field k] {H : CommHopfAlgCat.{u} k} (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W)
  (V : Type*) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]

/-- The characteristic polynomial of the Langlands homomorphism at `w` is the product over the
weights `i` of the characteristic polynomials of `(χ w) ^ i • ψ(w)` on the weight spaces. -/
theorem charpoly_basePointsRepresentation_langlandsHom :
    (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w)).charpoly =
      ∏ i ∈ (ψ.cocharacter.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset,
        (((χ w ^ i : kˣ) : k) • (Comodule.basePointsRepresentation (R := k) (H := H) V
          (ψ.weil w)).restrict
            (ψ.mapsTo_basePointsRepresentation_weil_cocharacterWeightSpace w i)).charpoly := by
  rw [langlandsHom_apply]
  exact BialgHom.charpoly_basePointsRepresentation_mul_pointsHom V
    (ψ.conjCocharacter_weil_cocharacter w) (χ w)

variable {V} in
/-- **The eigenvalues of the Langlands homomorphism.** For every characteristic root `β` of `ψ(w)`
on `V` there is a weight `i` of the cocharacter of `ψ` such that, for every `χ`, the product
`(χ w) ^ i * β` is a characteristic root of the Langlands homomorphism of `χ` at `w`. -/
theorem exists_forall_zpow_mul_mem_aroots_charpoly_basePointsRepresentation_langlandsHom
    {Ω : Type*} [Field Ω] [Algebra k Ω] {β : Ω} (hβ : β ∈ (Comodule.basePointsRepresentation
      (R := k) (H := H) V (ψ.weil w)).charpoly.aroots Ω) :
    ∃ i : ℤ, ψ.cocharacter.cocharacterWeightSpace V i ≠ ⊥ ∧ ∀ χ : W →* kˣ,
      algebraMap k Ω (χ w ^ i : kˣ) * β ∈ (Comodule.basePointsRepresentation (R := k) (H := H) V
        (ψ.langlandsHom χ w)).charpoly.aroots Ω := by
  rw [← langlandsHom_one ψ, LinearMap.mem_aroots_charpoly_iff,
    charpoly_basePointsRepresentation_langlandsHom, map_prod, Finset.prod_eq_zero_iff] at hβ
  obtain ⟨i, hi, hβ⟩ := hβ
  refine ⟨i, by simpa using hi, fun χ ↦ ?_⟩
  rw [LinearMap.mem_aroots_charpoly_iff, charpoly_basePointsRepresentation_langlandsHom, map_prod,
    Finset.prod_eq_zero_iff]
  refine ⟨i, hi, ?_⟩
  rw [← LinearMap.mem_aroots_charpoly_iff,
    LinearMap.aroots_charpoly_smul _ ((χ w ^ i).isUnit.map (algebraMap k Ω))]
  refine Multiset.mem_map_of_mem _ ((LinearMap.mem_aroots_charpoly_iff _).mpr ?_)
  simpa using hβ

variable {V} in
/-- If a function takes the constant value `c i` on the characteristic roots of `(χ w) ^ i • ψ(w)`
on the weight-`i` space, for every `i`, then its values on the characteristic roots of the Langlands
homomorphism at `w` are the `c i`, each repeated `dim V_i` times. -/
private theorem map_aroots_charpoly_basePointsRepresentation_langlandsHom {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {B : Type*} (f : Ω → B) (c : ℤ → B)
    (h : ∀ i, ∀ α ∈ (((χ w ^ i : kˣ) : k) • (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).restrict
        (ψ.mapsTo_basePointsRepresentation_weil_cocharacterWeightSpace w i)).charpoly.aroots Ω,
        f α = c i) :
    ((Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.langlandsHom χ w)).charpoly.aroots Ω).map f =
      ∑ᶠ i, Multiset.replicate (finrank k (ψ.cocharacter.cocharacterWeightSpace V i)) (c i) := by
  rw [charpoly_basePointsRepresentation_langlandsHom,
    aroots_prod _ _ fun i _ ↦ ((LinearMap.charpoly_monic _).map _).ne_zero,
    ← Multiset.coe_mapAddMonoidHom, map_sum, finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_congr rfl (h i), Multiset.map_const',
      LinearMap.card_aroots_charpoly]
  · intro i hi
    have hb : ψ.cocharacter.cocharacterWeightSpace V i ≠ ⊥ := fun hb ↦ hi <| by
      simp only [Submodule.finrank_eq_zero.mpr hb, Multiset.replicate_zero]
    simpa using hb

section Iota

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {ι : Ω →+* ℂ} {q : ℝ}

/-- **The `ι`-weights of the Langlands homomorphism, for `χ w` of any weight.** Take characteristic
roots in an algebraically closed field with an embedding `ι` into `ℂ`. If `χ w` has `ι`-weight `β`
and all characteristic roots of `ψ(w)` on `V` have `ι`-weight zero, then the `ι`-weights of the
characteristic roots of `ψ(w, diag(χ w, (χ w)⁻¹))` on `V` are the numbers `i * β` for the weights
`i` of the cocharacter of `ψ`, each repeated `dim V_i` times. If `χ` is a square root of
`w ↦ q ^ deg w` for a positive rational `q ≠ 1`, then `β = deg w`
(`TauCeti.isIotaPure_of_sq_eq_zpow`). -/
theorem map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom_of_isIotaPure {β : ℝ}
    (hχ : IsIotaPure ι q β (algebraMap k Ω (χ w)))
    (hw : ∀ α ∈ (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).charpoly.aroots Ω, IsIotaPure ι q 0 α) :
    ((Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.langlandsHom χ w)).charpoly.aroots Ω).map (iotaWeight ι q) =
      ∑ᶠ i : ℤ, Multiset.replicate
        (finrank k (ψ.cocharacter.cocharacterWeightSpace V i)) (i * β) := by
  refine ψ.map_aroots_charpoly_basePointsRepresentation_langlandsHom χ w _ _ fun i α hα ↦ ?_
  have hi : IsIotaPure ι q (i * β) (algebraMap k Ω (χ w ^ i : kˣ)) := by
    simpa using hχ.zpow i
  have hd : ((Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)).restrict
      (ψ.mapsTo_basePointsRepresentation_weil_cocharacterWeightSpace w i)).charpoly ∣
        (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)).charpoly :=
    LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp _ _ (Submodule.subtype _)
      (Submodule.subtype_injective _) (LinearMap.subtype_comp_restrict _)
  have h := (forall_isIotaPure_aroots_charpoly_smul_iff hi (β := 0)).mpr fun β hβ ↦ hw β <|
    Multiset.mem_of_le (roots.le_of_dvd ((LinearMap.charpoly_monic _).map _).ne_zero <|
      Polynomial.map_dvd _ hd) hβ
  simpa using (h α hα).iotaWeight_eq

/-- **The `ι`-weights of the Langlands homomorphism.** If `χ w` has `ι`-weight one and all
characteristic roots of `ψ(w)` on `V` have `ι`-weight zero, then the `ι`-weights of the
characteristic roots of `ψ(w, diag(χ w, (χ w)⁻¹))` on `V` are the weights `i` of the cocharacter of
`ψ`, each repeated `dim V_i` times. -/
theorem map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom
    (hχ : IsIotaPure ι q 1 (algebraMap k Ω (χ w)))
    (hw : ∀ α ∈ (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).charpoly.aroots Ω, IsIotaPure ι q 0 α) :
    ((Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.langlandsHom χ w)).charpoly.aroots Ω).map (iotaWeight ι q) =
      ∑ᶠ i : ℤ, Multiset.replicate
        (finrank k (ψ.cocharacter.cocharacterWeightSpace V i)) (i : ℝ) := by
  simpa only [mul_one] using
    ψ.map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom_of_isIotaPure χ w V hχ hw

/-- The integer `i` is the `ι`-weight of exactly `dim V_i` characteristic roots of the Langlands
homomorphism at `w`. -/
theorem count_map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom
    (hχ : IsIotaPure ι q 1 (algebraMap k Ω (χ w)))
    (hw : ∀ α ∈ (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).charpoly.aroots Ω, IsIotaPure ι q 0 α) (i : ℤ) :
    (((Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.langlandsHom χ w)).charpoly.aroots Ω).map (iotaWeight ι q)).count (i : ℝ) =
      finrank k (ψ.cocharacter.cocharacterWeightSpace V i) := by
  rw [ψ.map_iotaWeight_aroots_charpoly_basePointsRepresentation_langlandsHom χ w V hχ hw]
  exact Multiset.count_finsum_replicate Int.cast_injective
    (ψ.cocharacter.finite_support_finrank_cocharacterWeightSpace V) i

end Iota

section Arithmetic

variable [Algebra ℚ k] {q : ℝ}

/-- The operator `(χ w) ^ i • ψ(w)` on the weight-`i` space is pure of weight `i`. -/
private theorem isPure_smul_restrict (hχ : IsWeilNumber q 1 (χ w : k))
    (hw : IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w))) (i : ℤ) :
    IsPure q i (((χ w ^ i : kˣ) : k) • (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).restrict
        (ψ.mapsTo_basePointsRepresentation_weil_cocharacterWeightSpace w i)) := by
  have h := (hw.of_injective (Submodule.subtype_injective _)
    (F₁ := (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)).restrict
      (ψ.mapsTo_basePointsRepresentation_weil_cocharacterWeightSpace w i))
    (LinearMap.subtype_comp_restrict _).symm).smul (hχ.zpow i)
  simpa using h

/-- If `χ w` is a Weil `q`-number of weight one and `ψ(w)` is pure of weight zero on `V`, then the
Langlands homomorphism at `w` is mixed on `V`. -/
theorem isMixed_basePointsRepresentation_langlandsHom (hχ : IsWeilNumber q 1 (χ w : k))
    (hw : IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w))) :
    IsMixed q (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w)) := by
  refine (isMixed_iff_forall_mem_aroots (AlgebraicClosure k)).mpr fun α hα ↦ ?_
  rw [LinearMap.mem_aroots_charpoly_iff, charpoly_basePointsRepresentation_langlandsHom,
    map_prod, Finset.prod_eq_zero_iff] at hα
  obtain ⟨i, -, hi⟩ := hα
  exact ⟨i, (ψ.isPure_smul_restrict χ w V hχ hw i).isWeilNumber_of_mem_aroots
    ((LinearMap.mem_aroots_charpoly_iff _).mpr hi)⟩

/-- **The weights of the Langlands homomorphism.** If `χ w` is a Weil `q`-number of weight one and
`ψ(w)` is pure of weight zero on `V`, then the weights of `ψ(w, diag(χ w, (χ w)⁻¹))` on `V` are the
weights `i` of the cocharacter of `ψ`, each repeated `dim V_i` times. -/
theorem weightMultiset_basePointsRepresentation_langlandsHom (hχ : IsWeilNumber q 1 (χ w : k))
    (hw : IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w))) :
    weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w)) =
      ∑ᶠ i, Multiset.replicate (finrank k (ψ.cocharacter.cocharacterWeightSpace V i)) i := by
  rw [weightMultiset_def]
  exact ψ.map_aroots_charpoly_basePointsRepresentation_langlandsHom χ w _ _ fun i α hα ↦
    ((ψ.isPure_smul_restrict χ w V hχ hw i).isWeilNumber_of_mem_aroots hα).weilWeight_eq

/-- The weight-`i` part of the Langlands homomorphism at `w` has the dimension of the weight-`i`
space of the cocharacter of `ψ`. -/
theorem finrank_weightPart_basePointsRepresentation_langlandsHom (hχ : IsWeilNumber q 1 (χ w : k))
    (hw : IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w))) (i : ℤ) :
    finrank k (weightPart q i
      (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w))) =
      finrank k (ψ.cocharacter.cocharacterWeightSpace V i) := by
  rw [← count_weightMultiset (ψ.isMixed_basePointsRepresentation_langlandsHom χ w V hχ hw),
    ψ.weightMultiset_basePointsRepresentation_langlandsHom χ w V hχ hw]
  exact Multiset.count_finsum_replicate Function.injective_id
    (ψ.cocharacter.finite_support_finrank_cocharacterWeightSpace V) i

end Arithmetic

end Field

end TauCeti.Langlands.ArthurHom
