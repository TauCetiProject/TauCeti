/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.IotaWeight
public import TauCeti.NumberTheory.WeilNumber.Mixed
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.NumberTheory.WeilNumber.Twist

/-!
# Weights of the Langlands homomorphism of an Arthur homomorphism

Let `ψ` be an Arthur homomorphism with values in an affine group `G` over a field `k`, and let `V`
be a finite-dimensional representation of `G`. The cocharacter `u ↦ ψ(diag(u, u⁻¹))` decomposes `V`
into weight spaces `V_i`, for integers `i`. In characteristic zero `V_i` is the `i`-eigenspace of
the neutral element of `ψ` (`TauCeti.Langlands.ArthurHom.cocharacterWeightSpace_cocharacter`). The
image of `W` preserves each `V_i`, and on it the Langlands homomorphism `ψ(w, diag(χ w, (χ w)⁻¹))`
acts as `(χ w) ^ i` times `ψ(w)`.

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
* `TauCeti.Langlands.ArthurHom.map_iotaWeight_aroots_charpoly_langlandsHom`,
  `TauCeti.Langlands.ArthurHom.count_map_iotaWeight_aroots_charpoly_langlandsHom`: the `ι`-weights.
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
theorem mapsTo_basePointsRepresentation_weil (i : ℤ) :
    Set.MapsTo (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w))
      (ψ.cocharacter.cocharacterWeightSpace V i) (ψ.cocharacter.cocharacterWeightSpace V i) := by
  intro v hv
  have h := ψ.cocharacter.basePointsRepresentation_mem_cocharacterWeightSpace_conjCocharacter
    (ψ.weil w) hv
  rwa [ψ.conjCocharacter_weil_cocharacter w] at h

/-- On a vector of weight `i`, the Langlands homomorphism acts at `w` as `(χ w) ^ i` times
`ψ(w)`. -/
theorem basePointsRepresentation_langlandsHom_of_mem {v : V}
    (hv : v ∈ ψ.cocharacter.cocharacterWeightSpace V i) :
    Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w) v =
      ((χ w ^ i : kˣ) : k) •
        Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w) v := by
  rw [langlandsHom_apply, map_mul, mul_apply_eq_comp,
    ψ.cocharacter.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace (χ w) hv,
    _root_.map_smul]

end CommRing

section Field

variable [Field k] {H : CommHopfAlgCat.{u} k} (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W)
  (V : Type*) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]

/-- Only finitely many weights occur in a finite-dimensional representation. -/
theorem finite_setOf_cocharacterWeightSpace_ne_bot :
    {i | ψ.cocharacter.cocharacterWeightSpace V i ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep
    (ψ.cocharacter.isInternal_cocharacterWeightSpace V).submodule_iSupIndep

/-- The characteristic polynomial of the Langlands homomorphism at `w` is the product over the
weights `i` of the characteristic polynomials of `(χ w) ^ i • ψ(w)` on the weight spaces. -/
theorem charpoly_basePointsRepresentation_langlandsHom :
    (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w)).charpoly =
      ∏ i ∈ (ψ.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset,
        (((χ w ^ i : kˣ) : k) • (Comodule.basePointsRepresentation (R := k) (H := H) V
          (ψ.weil w)).restrict (ψ.mapsTo_basePointsRepresentation_weil w i)).charpoly := by
  have hf (i : ℤ) : Set.MapsTo
      (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w))
      (ψ.cocharacter.cocharacterWeightSpace V i) (ψ.cocharacter.cocharacterWeightSpace V i) :=
    fun v hv ↦ ψ.basePointsRepresentation_langlandsHom_of_mem χ w hv ▸
      Submodule.smul_mem _ _ (ψ.mapsTo_basePointsRepresentation_weil w i hv)
  rw [LinearMap.charpoly_eq_prod_charpoly_restrict'
    (ψ.cocharacter.isInternal_cocharacterWeightSpace V)
    (ψ.finite_setOf_cocharacterWeightSpace_ne_bot V) hf]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg _ <| LinearMap.ext fun v ↦ Subtype.ext ?_
  exact ψ.basePointsRepresentation_langlandsHom_of_mem χ w v.property

variable {V} in
/-- If a function takes the constant value `c i` on the characteristic roots of `(χ w) ^ i • ψ(w)`
on the weight-`i` space, for every `i`, then its values on the characteristic roots of the Langlands
homomorphism at `w` are the `c i`, each repeated `dim V_i` times. -/
private theorem map_aroots_charpoly_basePointsRepresentation_langlandsHom {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {B : Type*} (f : Ω → B) (c : ℤ → B)
    (h : ∀ i, ∀ α ∈ (((χ w ^ i : kˣ) : k) • (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).restrict (ψ.mapsTo_basePointsRepresentation_weil w i)).charpoly.aroots Ω,
        f α = c i) :
    ((Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.langlandsHom χ w)).charpoly.aroots Ω).map f =
      ∑ᶠ i, Multiset.replicate (finrank k (ψ.cocharacter.cocharacterWeightSpace V i)) (c i) := by
  rw [charpoly_basePointsRepresentation_langlandsHom, aroots_def, Polynomial.map_prod,
    roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ ↦
      ((LinearMap.charpoly_monic _).map _).ne_zero),
    Multiset.map_bind, Multiset.bind, Multiset.join, Finset.sum_map_val,
    finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Multiset.map_congr rfl (h i), Multiset.map_const', LinearMap.card_aroots_charpoly]
  · intro i hi
    have hb : ψ.cocharacter.cocharacterWeightSpace V i ≠ ⊥ := fun hb ↦ hi <| by
      simp only [Submodule.finrank_eq_zero.mpr hb, Multiset.replicate_zero]
    simpa using hb

/-- If `c` is injective, then `c i` occurs `dim V_i` times in the multiset in which every `c j` is
repeated `dim V_j` times. -/
private theorem count_finsum_replicate {B : Type*} [DecidableEq B] {c : ℤ → B}
    (hc : Function.Injective c) (i : ℤ) :
    (∑ᶠ j, Multiset.replicate (finrank k (ψ.cocharacter.cocharacterWeightSpace V j)) (c j)).count
      (c i) = finrank k (ψ.cocharacter.cocharacterWeightSpace V i) := by
  rw [← Multiset.coe_countAddMonoidHom, AddMonoidHom.map_finsum, finsum_eq_single _ i]
  · simp
  · intro j hj
    simp [Multiset.count_replicate, hc.ne hj]
  · refine (ψ.finite_setOf_cocharacterWeightSpace_ne_bot V).subset fun j hj hb ↦ hj ?_
    simp only [Submodule.finrank_eq_zero.mpr hb, Multiset.replicate_zero]

section Iota

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {ι : Ω →+* ℂ} {q : ℝ}

/-- **The `ι`-weights of the Langlands homomorphism.** If `χ w` has `ι`-weight one and all
characteristic roots of `ψ(w)` on `V` have `ι`-weight zero, then the `ι`-weights of the
characteristic roots of `ψ(w, diag(χ w, (χ w)⁻¹))` on `V` are the weights `i` of the cocharacter of
`ψ`, each repeated `dim V_i` times. -/
theorem map_iotaWeight_aroots_charpoly_langlandsHom
    (hχ : IsIotaPure ι q 1 (algebraMap k Ω (χ w)))
    (hw : ∀ α ∈ (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).charpoly.aroots Ω, IsIotaPure ι q 0 α) :
    ((Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.langlandsHom χ w)).charpoly.aroots Ω).map (iotaWeight ι q) =
      ∑ᶠ i : ℤ, Multiset.replicate
        (finrank k (ψ.cocharacter.cocharacterWeightSpace V i)) (i : ℝ) := by
  refine ψ.map_aroots_charpoly_basePointsRepresentation_langlandsHom χ w _ _ fun i α hα ↦ ?_
  have hi : IsIotaPure ι q i (algebraMap k Ω (χ w ^ i : kˣ)) := by
    simpa using hχ.zpow i
  have hd : ((Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)).restrict
      (ψ.mapsTo_basePointsRepresentation_weil w i)).charpoly ∣
        (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)).charpoly :=
    LinearMap.charpoly_dvd_of_injective_of_comp_eq_comp _ _ (Submodule.subtype _)
      (Submodule.subtype_injective _) (LinearMap.subtype_comp_restrict _)
  have h := (forall_isIotaPure_aroots_charpoly_smul_iff hi (β := 0)).mpr fun β hβ ↦ hw β <|
    Multiset.mem_of_le (roots.le_of_dvd ((LinearMap.charpoly_monic _).map _).ne_zero <|
      Polynomial.map_dvd _ hd) hβ
  simpa using (h α hα).iotaWeight_eq

/-- The integer `i` is the `ι`-weight of exactly `dim V_i` characteristic roots of the Langlands
homomorphism at `w`. -/
theorem count_map_iotaWeight_aroots_charpoly_langlandsHom
    (hχ : IsIotaPure ι q 1 (algebraMap k Ω (χ w)))
    (hw : ∀ α ∈ (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).charpoly.aroots Ω, IsIotaPure ι q 0 α) (i : ℤ) :
    (((Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.langlandsHom χ w)).charpoly.aroots Ω).map (iotaWeight ι q)).count (i : ℝ) =
      finrank k (ψ.cocharacter.cocharacterWeightSpace V i) := by
  rw [ψ.map_iotaWeight_aroots_charpoly_langlandsHom χ w V hχ hw]
  exact ψ.count_finsum_replicate V Int.cast_injective i

end Iota

section Arithmetic

variable [Algebra ℚ k] {q : ℝ}

/-- The operator `(χ w) ^ i • ψ(w)` on the weight-`i` space is pure of weight `i`. -/
private theorem isPure_smul_restrict (hχ : IsWeilNumber q 1 (χ w : k))
    (hw : IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w))) (i : ℤ) :
    IsPure q i (((χ w ^ i : kˣ) : k) • (Comodule.basePointsRepresentation (R := k) (H := H) V
      (ψ.weil w)).restrict (ψ.mapsTo_basePointsRepresentation_weil w i)) := by
  have h := (hw.of_injective (Submodule.subtype_injective _)
    (F₁ := (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)).restrict
      (ψ.mapsTo_basePointsRepresentation_weil w i))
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
  exact ψ.count_finsum_replicate V Function.injective_id i

end Arithmetic

end Field

end TauCeti.Langlands.ArthurHom
