/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.RingTheory.MilnorK.Transfer.BaseChange
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The transfer restricted to a splitting field

Let `π` be a monic irreducible polynomial over a field `F`, and `L / F` a field extension over
which `π` splits, for instance a normal extension containing a root of `π`. The base change
formula (`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer`) expresses the image in
`K_nᴹ(L)` of the transfer `N_π : K_nᴹ(F[t]/(π)) → K_nᴹ(F)` as a sum over the monic irreducible
factors of `π` over `L`. These factors are the `t - c` for the roots `c` of `π` in `L`, and the
roots correspond to the `F`-algebra maps `τ : F[t]/(π) → L`, by `c = τ(t)`. The transfer at a
place of degree one is the identity, read through the isomorphism of its residue field with the
base (`TauCeti.MilnorK.ratFuncPlaceTransfer_eq_degreeMap_algHom`, in
`TauCeti.RingTheory.MilnorK.Transfer`). So

`res_{L/F} ∘ N_π = Σ_τ m_τ · τ_*`,

the sum over the `F`-algebra maps `τ : F[t]/(π) → L`, where `m_τ` is the multiplicity of the root
`τ(t)` of `π` (`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits`). For a
separable `π` every `m_τ` is one, and for a purely inseparable `F[t]/(π)` there is a single `τ`,
with `m_τ = deg π`. This identity is the input, in Weibel's proof that the simple transfer of a
normal extension of prime degree does not depend on the generator, for the fact that the
difference of two such transfers vanishes in `K_*ᴹ(L)`.

The multiplicities `m_τ` do not depend on `τ`: they are all the inseparable degree of `F[t]/(π)`
over `F` (`TauCeti.rootMultiplicity_map_minpoly_eq_finInsepDegree`). For the simple transfer of
`F⟮a⟯ / F` and a field `L` over which the minimal polynomial of `a` splits, the identity therefore
reads

`res_{L/F} ∘ N_{a/F} = [F⟮a⟯ : F]_i · Σ_σ σ_*`,

the sum over the `F`-embeddings `σ : F⟮a⟯ → L`
(`TauCeti.MilnorK.degreeMap_algebraMap_simpleTransfer_of_splits`). In this form the generator `a`
no longer appears.

## Main results

* `TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits`: if `π` splits over `L`,
  then `res_{L/F} ∘ N_π = Σ_τ m_τ · τ_*`.
* `TauCeti.MilnorK.degreeMap_algebraMap_simpleTransfer_of_splits`: if the minimal polynomial of `a`
  splits over `L`, then `res_{L/F} ∘ N_{a/F} = [F⟮a⟯ : F]_i · Σ_σ σ_*`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.7 and the proof of Lemma III.7.6.2.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.MilnorK

variable {F : Type*} [Field F]

/-! ### Restriction to a splitting field -/

section Splits

variable {L : Type*} [Field L] [Algebra F L]

/-- The transfer at the place `t - c` of `L(t)`, a factor of `π` with `c = τ(t)`, applied to the
image of a class of `F[t]/(π)`, is the map induced by `τ : F[t]/(π) → L`. -/
private theorem ratFuncPlaceTransfer_X_sub_C {π : F[X]} (τ : (F[X] ⧸ Ideal.span {π}) →ₐ[F] L)
    {c : L} (hτ : τ (Ideal.Quotient.mk (Ideal.span {π}) X) = c)
    (h : X - C c ∣ π.map (algebraMap F L)) {n : ℕ} (x : degree (F[X] ⧸ Ideal.span {π}) n) :
    ratFuncPlaceTransfer L n ⟨X - C c, monic_X_sub_C c, irreducible_X_sub_C c⟩
      (degreeMap (Ideal.quotientMap (Ideal.span {X - C c}) (mapRingHom (algebraMap F L))
        (Ideal.span_singleton_le_comap_span_singleton_iff.2 h)) n x) =
      degreeMap (τ : (F[X] ⧸ Ideal.span {π}) →+* L) n x := by
  have hc : aeval c (X - C c) = 0 := by simp
  rw [ratFuncPlaceTransfer_eq_degreeMap_algHom
    ⟨X - C c, monic_X_sub_C c, irreducible_X_sub_C c⟩ ((quotientSpanAlgHomEquiv L _).symm ⟨c, hc⟩)]
  -- Both ring maps `F[t]/(π) → L` are `F`-linear and send `t` to `c`.
  rw [degreeMap_degreeMap, quotientSpanAlgHomEquiv_symm_comp_quotientMap h ⟨c, hc⟩ τ τ.commutes hτ]

/-- **The transfer restricted to a splitting field.** Let `π` be a monic irreducible polynomial
over `F` that splits over `L`. For `x ∈ K_nᴹ(F[t]/(π))`, the image of `N_π(x)` in `K_nᴹ(L)` is
`Σ_τ m_τ τ_*(x)`, the sum over the `F`-algebra maps `τ : F[t]/(π) → L`, where `m_τ` is the
multiplicity of `τ(t)` as a root of `π`. -/
theorem degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits
    (π : {π : F[X] // π.Monic ∧ Irreducible π})
    (hπ : ((π : F[X]).map (algebraMap F L)).Splits) {n : ℕ}
    (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    degreeMap (algebraMap F L) n (ratFuncPlaceTransfer F n π x) =
      ∑ᶠ τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L,
        ((π : F[X]).map (algebraMap F L)).rootMultiplicity
            (τ (Ideal.Quotient.mk (Ideal.span {(π : F[X])}) X)) •
          degreeMap (τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* L) n x := by
  classical
  set f := (π : F[X]).map (algebraMap F L) with hf
  have hf0 : f ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F L).injective).2 π.property.2.ne_zero
  -- The image of the class of `t` under an `F`-algebra map `τ : F[t]/(π) → L` is a root of `π`.
  have hroot (τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L) :
      f.IsRoot (τ (Ideal.Quotient.mk (Ideal.span {(π : F[X])}) X)) := by
    rw [IsRoot.def, hf, eval_map_algebraMap]
    exact aeval_algHom_quotientSpan_mk_X_eq_zero τ
  -- Every monic irreducible factor of the split polynomial `f` has degree one.
  have hq1 (q : f.Factors) : (q : L[X]).natDegree = 1 :=
    le_antisymm ((hπ.of_dvd hf0 q.dvd).natDegree_le_one_of_irreducible q.irreducible)
      q.irreducible.natDegree_pos
  -- The roots of `π` in `L` are the `τ(t)`, one for each `τ`, and they correspond to the linear
  -- factors of `f`, so the factors are the `t - τ(t)`.
  let e : ((F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L) ≃ f.Factors :=
    ((quotientSpanAlgHomEquiv L _).trans (Equiv.subtypeEquivRight fun c ↦ by
      rw [hf, eval_map_algebraMap])).trans
      (Factors.linearEquivRoots.symm.trans (Equiv.subtypeUnivEquiv hq1))
  have he (τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L) : e τ =
      ⟨X - C (τ (Ideal.Quotient.mk _ X)), irreducible_X_sub_C _, monic_X_sub_C _,
        dvd_iff_isRoot.2 (hroot τ)⟩ :=
    Subtype.ext ((Factors.linearEquivRoots_symm_apply _).trans
      (congrArg (X - C ·) (coe_quotientSpanAlgHomEquiv_apply τ)))
  rw [degreeMap_algebraMap_ratFuncPlaceTransfer]
  refine (finsum_eq_of_bijective e e.bijective fun τ ↦ ?_).symm
  rw [he]
  -- The multiplicity of the factor `t - τ(t)` is that of the root `τ(t)`, and the transfer at it
  -- is the map induced by `τ`.
  simp only [rootMultiplicity_eq_multiplicity, hf0, ↓reduceIte]
  exact congrArg _ (ratFuncPlaceTransfer_X_sub_C τ rfl (dvd_iff_isRoot.2 (hroot τ)) x).symm

/-- **The simple transfer restricted to a splitting field.** Let `a` be integral over `F`, with
minimal polynomial split over `L`. For `x ∈ K_nᴹ(F⟮a⟯)`, the image of `N_{a/F}(x)` in `K_nᴹ(L)` is
`[F⟮a⟯ : F]_i Σ_σ σ_*(x)`, the sum over the `F`-algebra maps `σ : F⟮a⟯ → L`. -/
theorem degreeMap_algebraMap_simpleTransfer_of_splits {E : Type*} [Field E] [Algebra F E] {a : E}
    (h : IsIntegral F a) (ha : ((minpoly F a).map (algebraMap F L)).Splits) {n : ℕ}
    (x : degree F⟮a⟯ n) :
    degreeMap (algebraMap F L) n (simpleTransfer h n x) =
      Field.finInsepDegree F F⟮a⟯ • ∑ᶠ σ : F⟮a⟯ →ₐ[F] L, degreeMap (σ : F⟮a⟯ →+* L) n x := by
  have := IntermediateField.adjoin.finiteDimensional h
  -- `AdjoinRoot (minpoly F a)` is by definition `F[t]/(π)`, and `minpoly F a` is by definition the
  -- polynomial of `minpolyPlace h`, as in `simpleTransfer` itself.
  let e : F⟮a⟯ ≃ₐ[F] (F[X] ⧸ Ideal.span {minpoly F a}) :=
    (IntermediateField.adjoinRootEquivAdjoin F h).symm
  rw [simpleTransfer_apply, smul_finsum' _ (Set.toFinite _)]
  refine (degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits (minpolyPlace h) ha _).trans ?_
  -- Reindex the sum by `τ ↦ τ ∘ e`.
  refine finsum_eq_of_bijective _ (e.symm.arrowCongr (AlgEquiv.refl (A₁ := L))).bijective
    fun (τ : (F[X] ⧸ Ideal.span {minpoly F a}) →ₐ[F] L) ↦ ?_
  have hτ : (e.symm.arrowCongr AlgEquiv.refl τ : F⟮a⟯ →+* L) =
      (τ : (F[X] ⧸ Ideal.span {minpoly F a}) →+* L).comp (e : F⟮a⟯ →+* _) := by
    ext
    simp
  rw [hτ, ← degreeMap_degreeMap]
  exact congrArg (· • _)
    (rootMultiplicity_map_minpoly_eq_finInsepDegree (aeval_algHom_quotientSpan_mk_X_eq_zero τ))

end Splits

end TauCeti.MilnorK
