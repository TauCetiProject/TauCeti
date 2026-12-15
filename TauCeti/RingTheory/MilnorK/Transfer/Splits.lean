/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer.BaseChange

/-!
# The transfer restricted to a splitting field

Let `π` be a monic irreducible polynomial over a field `F`, and `L / F` a field extension over
which `π` splits, for instance a normal extension containing a root of `π`. The base change
formula (`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer`) expresses the image in
`K_nᴹ(L)` of the transfer `N_π : K_nᴹ(F[t]/(π)) → K_nᴹ(F)` as a sum over the monic irreducible
factors of `π` over `L`. These factors are the `t - c` for the roots `c` of `π` in `L`, and the
roots correspond to the `F`-algebra maps `τ : F[t]/(π) → L`, by `c = τ(t)`. The transfer at a
place of degree one is the identity, read through the isomorphism of its residue field with the
base (`TauCeti.MilnorK.ratFuncPlaceTransfer_eq_degreeMap_algHom`). So

`res_{L/F} ∘ N_π = Σ_τ m_τ · τ_*`,

the sum over the `F`-algebra maps `τ : F[t]/(π) → L`, where `m_τ` is the multiplicity of the root
`τ(t)` of `π` (`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits`). For a
separable `π` every `m_τ` is one, and for a purely inseparable `F[t]/(π)` there is a single `τ`,
with `m_τ = deg π`. This identity is the input, in Weibel's proof that the simple transfer of a
normal extension of prime degree does not depend on the generator, for the fact that the
difference of two such transfers vanishes in `K_*ᴹ(E)`.

## Main results

* `TauCeti.MilnorK.ratFuncPlaceTransfer_eq_degreeMap_algHom`: at a place of degree one, `N_π` is
  the map induced by the `F`-algebra map `F[t]/(π) → F`.
* `TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_splits`: if `π` splits over `L`,
  then `res_{L/F} ∘ N_π = Σ_τ m_τ · τ_*`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.7 and the proof of Lemma III.7.6.2.
-/

public section

open Polynomial

namespace TauCeti.MilnorK

variable {F : Type*} [Field F]

/-! ### Places of degree one -/

/-- **The transfer at a place of degree one** is the map induced by the `F`-algebra map
`φ : F[t]/(π) → F`, the inverse of the structure map, which is an isomorphism. Such a `φ` exists
only when `π` has degree one. -/
theorem ratFuncPlaceTransfer_eq_degreeMap_algHom
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] F)
    {n : ℕ} (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    ratFuncPlaceTransfer F n π x = degreeMap (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* F) n x := by
  -- The field `F[t]/(π)` embeds in `F`, so `π` has degree one.
  have hπ : (π : F[X]).natDegree = 1 := by
    have : (Ideal.span {(π : F[X])}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible π.property.2
    let := Ideal.Quotient.field (Ideal.span {(π : F[X])})
    refine le_antisymm ?_ π.property.2.natDegree_pos
    rw [← finrank_quotient_span_eq_natDegree, ← Module.finrank_self F]
    exact LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap)
      (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* F).injective
  -- The class of `t` is the constant `-π(0)`, since `π = t + π(0)`.
  have hX : Ideal.Quotient.mk (Ideal.span {(π : F[X])}) X =
      algebraMap F (F[X] ⧸ Ideal.span {(π : F[X])}) (-(π : F[X]).coeff 0) := by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, Polynomial.algebraMap_eq, map_neg,
      sub_neg_eq_add, ← π.property.1.eq_X_add_C hπ]
    exact Ideal.mem_span_singleton_self _
  -- So `φ` is inverse to the structure map, and `x` is the image of `φ x`.
  have hφ : (Algebra.ofId F (F[X] ⧸ Ideal.span {(π : F[X])})).comp φ = AlgHom.id F _ :=
    Ideal.Quotient.algHom_ext F <| Polynomial.algHom_ext <| by simp [hX]
  have hx : degreeMap (algebraMap F (F[X] ⧸ Ideal.span {(π : F[X])})) n
      (degreeMap (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* F) n x) = x := by
    apply Subtype.ext
    rw [coe_degreeMap, coe_degreeMap, map_map]
    have : (algebraMap F (F[X] ⧸ Ideal.span {(π : F[X])})).comp
        (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* F) = RingHom.id _ :=
      congrArg AlgHom.toRingHom hφ
    rw [this, map_id, RingHom.id_apply]
  conv_lhs => rw [← hx]
  rw [ratFuncPlaceTransfer_degreeMap_algebraMap, hπ, one_smul]

/-! ### Restriction to a splitting field -/

section Splits

variable {L : Type*} [Field L] [Algebra F L]

/-- The `F`-algebra map `F[t]/(π) → L` sending the class of `t` to a root `c` of `π`; this is
`AdjoinRoot.liftAlgHom`, for the presentation `F[t]/(π)` used by the transfer, on which rewriting
with the `AdjoinRoot` API fails to type-check. -/
private noncomputable def liftRoot (π : F[X]) (c : L) (hc : aeval c π = 0) :
    (F[X] ⧸ Ideal.span {π}) →ₐ[F] L :=
  Ideal.Quotient.liftₐ _ (aeval c) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hc, mul_zero]

private theorem liftRoot_mk (π : F[X]) (c : L) (hc : aeval c π = 0) (g : F[X]) :
    liftRoot π c hc (Ideal.Quotient.mk (Ideal.span {π}) g) = aeval c g := by
  rw [← Ideal.Quotient.mkₐ_eq_mk F, ← AlgHom.comp_apply, liftRoot, Ideal.Quotient.liftₐ_comp]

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
    ⟨X - C c, monic_X_sub_C c, irreducible_X_sub_C c⟩ (liftRoot _ _ hc)]
  apply Subtype.ext
  rw [coe_degreeMap, coe_degreeMap, coe_degreeMap, map_map]
  congr 2
  -- Both ring maps `F[t]/(π) → L` are `F`-linear and send `t` to `c`.
  refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
  · simp only [RingHom.comp_apply, Ideal.quotientMap_mk, coe_mapRingHom, map_C,
      AlgHom.coe_toRingHom]
    rw [liftRoot_mk, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      ← Polynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
  · simp [liftRoot_mk, hτ]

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
  -- The image of the class of `t` under an `F`-algebra map `τ : F[t]/(π) → L` is a root of `π`;
  -- `AdjoinRoot π` is by definition `F[t]/(π)`, with root the class of `t`.
  have hroot (τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L) :
      f.IsRoot (τ (Ideal.Quotient.mk (Ideal.span {(π : F[X])}) X)) := by
    rw [IsRoot.def, hf, eval_map_algebraMap]
    exact AdjoinRoot.aeval_algHom_eq_zero _ τ
  -- The monic irreducible factors of `π` over `L` are the `t - τ(t)`, one for each `τ`.
  let e (τ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] L) : f.Factors :=
    ⟨X - C (τ (Ideal.Quotient.mk _ X)), irreducible_X_sub_C _, monic_X_sub_C _,
      dvd_iff_isRoot.2 (hroot τ)⟩
  have he : Function.Bijective e := by
    refine ⟨fun τ₁ τ₂ h ↦ ?_, fun q ↦ ?_⟩
    · have h' : τ₁ (Ideal.Quotient.mk _ X) = τ₂ (Ideal.Quotient.mk _ X) := by
        simpa [e] using congrArg (fun g : L[X] ↦ -g.coeff 0) (congrArg Subtype.val h)
      exact Ideal.Quotient.algHom_ext F <| Polynomial.algHom_ext <| by simpa using h'
    · -- A factor `q` of the split polynomial `f` has degree one, so it is `t - c` for a root `c`.
      have hq1 : (q : L[X]).natDegree = 1 :=
        le_antisymm ((hπ.of_dvd hf0 q.dvd).natDegree_le_one_of_irreducible q.irreducible)
          q.irreducible.natDegree_pos
      have hqc : (q : L[X]) = X - C (-(q : L[X]).coeff 0) := by
        rw [map_neg, sub_neg_eq_add]
        exact q.monic.eq_X_add_C hq1
      have hc : aeval (-(q : L[X]).coeff 0) (π : F[X]) = 0 := by
        rw [← eval_map_algebraMap, ← hf, ← IsRoot.def, ← dvd_iff_isRoot, ← hqc]
        exact q.dvd
      refine ⟨liftRoot _ _ hc, Subtype.ext ?_⟩
      -- `e` is a structure literal, with value `t - τ(t)`.
      change X - C (liftRoot _ _ hc (Ideal.Quotient.mk _ X)) = (q : L[X])
      rw [liftRoot_mk, aeval_X, ← hqc]
  rw [degreeMap_algebraMap_ratFuncPlaceTransfer]
  refine (finsum_eq_of_bijective e he fun τ ↦ ?_).symm
  -- The multiplicity of the factor `t - τ(t)` is that of the root `τ(t)`, and the transfer at it
  -- is the map induced by `τ`.
  simp only [rootMultiplicity_eq_multiplicity, hf0, ↓reduceIte]
  exact congrArg _ (ratFuncPlaceTransfer_X_sub_C τ rfl (dvd_iff_isRoot.2 (hroot τ)) x).symm

end Splits

end TauCeti.MilnorK
