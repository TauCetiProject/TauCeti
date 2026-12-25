/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuasiUnipotentPoint.Monodromy
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.Group.Semiconj

/-!
# Weil–Deligne data of the tame group with values in an affine group

Let `H` be a commutative Hopf algebra over `R` which is a `ℚ`-algebra, the coordinate ring of an
affine group `G`, and let `θ` be an endomorphism of `G`. A *tame pair* consists of points `u` and
`F` of `G` with

```text
F * θ u = u ^ q * F.
```

If `θ` is an automorphism, this is a crossed cocycle with values in `G` on the discrete tame group,
with generators `τ` and `F` and the relation `F * τ * F⁻¹ = τ ^ q`, where `τ` acts trivially and `F`
acts by `θ` (`TauCeti.CrossedCocycle.tameEquiv`).

The tame pairs with `u` quasi-unipotent correspond to the triples `(u₀, F, N)` where `(u₀, F)` is a
tame pair, `u₀` has finite order, and `N` is a tangent vector at the identity with locally nilpotent
invariant vector field such that

```text
Ad(u₀) N = N   and   Ad(F) (dθ N) = q • N.
```

Here `N` is the monodromy operator of `u` and `u = u₀ * exp N`. These triples are the Weil–Deligne
parameters of the tame group with values in `G`, in terms of the generators. The base ring may be
nonreduced, and no faithful representation is chosen. For `θ = 1` and the units of a `ℚ`-algebra the
analogous statement is `TauCeti.tamePairEquiv`; as there, `F` is an arithmetic Frobenius element.

## Main declarations

* `TauCeti.HopfAlgebra.IsQuasiUnipotentTamePair`: tame pairs with `u` quasi-unipotent.
* `TauCeti.HopfAlgebra.IsTameWeilDeligneTriple`: the triples `(u₀, F, N)`.
* `TauCeti.HopfAlgebra.tamePairEquiv`: the correspondence.
* `TauCeti.HopfAlgebra.tamePairEquiv_conj` and `TauCeti.HopfAlgebra.tamePairEquiv_symm_conj`: the
  correspondence and its inverse are equivariant for the change of a cocycle by a coboundary,
  `h • (u, F) = (h * u * h⁻¹, h * F * (θ h)⁻¹)`.
* `BialgHom.tamePairEquiv_map` and `BialgHom.tamePairEquiv_symm_map`: they are natural in the group.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4 and Proposition VIII.2.5.
-/

public section

open WithConv TauCeti.Bialgebra

namespace TauCeti.HopfAlgebra

variable {R H K : Type*} [CommRing R] [CommRing H] [CommRing K] [_root_.HopfAlgebra R H]
  [_root_.HopfAlgebra R K]

section Pair

variable {θ : H →ₐc[R] H} {q : ℕ}

/-- **Quasi-unipotent tame pairs**: points `(u, F)` with `F * θ u = u ^ q * F` and `u`
quasi-unipotent. -/
structure IsQuasiUnipotentTamePair (θ : H →ₐc[R] H) (q : ℕ)
    (z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) : Prop where
  /-- The twisted tame relation. -/
  mul_mapDomain_eq_pow_mul : z.2 * BialgHom.mapDomain θ z.1 = z.1 ^ q * z.2
  /-- The value at the generator of tame inertia is quasi-unipotent. -/
  isQuasiUnipotentPoint : IsQuasiUnipotentPoint z.1

/-- The characterization of the quasi-unipotent tame pairs. -/
theorem isQuasiUnipotentTamePair_iff (z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) :
    IsQuasiUnipotentTamePair θ q z ↔
      z.2 * BialgHom.mapDomain θ z.1 = z.1 ^ q * z.2 ∧ IsQuasiUnipotentPoint z.1 :=
  ⟨fun h ↦ ⟨h.mul_mapDomain_eq_pow_mul, h.isQuasiUnipotentPoint⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Weil–Deligne triples of the tame group with values in an affine group**: a tame pair
`(u₀, F)` with `u₀` of finite order, and a tangent vector `N` with locally nilpotent invariant
vector field, fixed by `Ad(u₀)` and with `Ad(F) (dθ N) = q • N`. -/
structure IsTameWeilDeligneTriple (θ : H →ₐc[R] H) (q : ℕ)
    (z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) ×
      Derivation R H (CounitAlgebra R H R)) : Prop where
  /-- The twisted tame relation. -/
  mul_mapDomain_eq_pow_mul : z.1.2 * BialgHom.mapDomain θ z.1.1 = z.1.1 ^ q * z.1.2
  /-- The inertial part has finite order. -/
  isOfFinOrder : IsOfFinOrder z.1.1
  /-- The invariant vector field of the monodromy operator is locally nilpotent. -/
  exists_iterate_eq_zero : ∀ x, ∃ n, (leftInvariantDerivation z.2)^[n] x = 0
  /-- The inertial part fixes the monodromy operator. -/
  derivationComp_pointConjugationBialgEquiv_eq :
    derivationComp (pointConjugationBialgEquiv z.1.1).toBialgHom z.2 = z.2
  /-- Frobenius scales the monodromy operator by `q`. -/
  derivationComp_pointConjugationBialgEquiv_derivationComp_eq_nsmul :
    derivationComp (pointConjugationBialgEquiv z.1.2).toBialgHom (derivationComp θ z.2) = q • z.2

/-- The characterization of the Weil–Deligne triples. -/
theorem isTameWeilDeligneTriple_iff (z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) ×
    Derivation R H (CounitAlgebra R H R)) :
    IsTameWeilDeligneTriple θ q z ↔
      (z.1.2 * BialgHom.mapDomain θ z.1.1 = z.1.1 ^ q * z.1.2 ∧ IsOfFinOrder z.1.1) ∧
        (∀ x, ∃ n, (leftInvariantDerivation z.2)^[n] x = 0) ∧
          derivationComp (pointConjugationBialgEquiv z.1.1).toBialgHom z.2 = z.2 ∧
            derivationComp (pointConjugationBialgEquiv z.1.2).toBialgHom (derivationComp θ z.2) =
              q • z.2 :=
  ⟨fun h ↦ ⟨⟨h.mul_mapDomain_eq_pow_mul, h.isOfFinOrder⟩, h.exists_iterate_eq_zero,
      h.derivationComp_pointConjugationBialgEquiv_eq,
      h.derivationComp_pointConjugationBialgEquiv_derivationComp_eq_nsmul⟩,
    fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Changing a quasi-unipotent tame pair by a coboundary gives a quasi-unipotent tame pair. -/
theorem IsQuasiUnipotentTamePair.conj {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)}
    (hz : IsQuasiUnipotentTamePair θ q z) (h : WithConv (H →ₐ[R] R)) :
    IsQuasiUnipotentTamePair θ q
      (h * z.1 * h⁻¹, h * z.2 * (BialgHom.mapDomain θ h)⁻¹) :=
  ⟨SemiconjBy.conj_map_pow (θ := BialgHom.mapDomain θ) hz.mul_mapDomain_eq_pow_mul h,
    (isQuasiUnipotentPoint_conj_iff h).mpr hz.isQuasiUnipotentPoint⟩

-- Not a `simp` lemma: `BialgHom.mapDomain_apply` rewrites the left-hand side.
/-- The change by a coboundary preserves and reflects quasi-unipotent tame pairs. -/
theorem isQuasiUnipotentTamePair_conj_iff (h u F : WithConv (H →ₐ[R] R)) :
    IsQuasiUnipotentTamePair θ q (h * u * h⁻¹, h * F * (BialgHom.mapDomain θ h)⁻¹) ↔
      IsQuasiUnipotentTamePair θ q (u, F) :=
  ⟨fun hz ↦ by simpa only [map_inv, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one] using hz.conj h⁻¹, fun hz ↦ hz.conj h⟩

/-- An equivariant homomorphism of affine groups preserves quasi-unipotent tame pairs. -/
theorem IsQuasiUnipotentTamePair.map {θ' : K →ₐc[R] K}
    {z : WithConv (K →ₐ[R] R) × WithConv (K →ₐ[R] R)} (hz : IsQuasiUnipotentTamePair θ' q z)
    {f : H →ₐc[R] K} (hf : θ'.comp f = f.comp θ) :
    IsQuasiUnipotentTamePair θ q (BialgHom.mapDomain f z.1, BialgHom.mapDomain f z.2) := by
  refine ⟨?_, hz.isQuasiUnipotentPoint.mapDomain f⟩
  have h : BialgHom.mapDomain f (BialgHom.mapDomain θ' z.1) =
      BialgHom.mapDomain θ (BialgHom.mapDomain f z.1) := by
    simpa only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] using
      congrArg (fun g : H →ₐc[R] K ↦ BialgHom.mapDomain (A := R) g z.1) hf
  rw [← h, ← map_mul, hz.mul_mapDomain_eq_pow_mul, map_mul, map_pow]

/-- Changing a Weil–Deligne triple by a coboundary gives a Weil–Deligne triple. -/
theorem IsTameWeilDeligneTriple.conj
    {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) × Derivation R H (CounitAlgebra R H R)}
    (hz : IsTameWeilDeligneTriple θ q z) (h : WithConv (H →ₐ[R] R)) :
    IsTameWeilDeligneTriple θ q
      ((h * z.1.1 * h⁻¹, h * z.1.2 * (BialgHom.mapDomain θ h)⁻¹),
        derivationComp (pointConjugationBialgEquiv h).toBialgHom z.2) := by
  refine ⟨SemiconjBy.conj_map_pow (θ := BialgHom.mapDomain θ) hz.mul_mapDomain_eq_pow_mul h,
    (isConj_iff.mpr ⟨h, rfl⟩).isOfFinOrder hz.isOfFinOrder,
    BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _ _
      hz.exists_iterate_eq_zero, ?_, ?_⟩
  · rw [← derivationComp_pointConjugationBialgEquiv_mul, inv_mul_cancel_right,
      derivationComp_pointConjugationBialgEquiv_mul,
      hz.derivationComp_pointConjugationBialgEquiv_eq]
  · rw [derivationComp_derivationComp_pointConjugationBialgEquiv,
      ← derivationComp_pointConjugationBialgEquiv_mul, inv_mul_cancel_right,
      derivationComp_pointConjugationBialgEquiv_mul,
      hz.derivationComp_pointConjugationBialgEquiv_derivationComp_eq_nsmul, map_nsmul]

-- Not a `simp` lemma: `BialgHom.mapDomain_apply` rewrites the left-hand side.
/-- The change by a coboundary preserves and reflects Weil–Deligne triples. -/
theorem isTameWeilDeligneTriple_conj_iff (h u F : WithConv (H →ₐ[R] R))
    (N : Derivation R H (CounitAlgebra R H R)) :
    IsTameWeilDeligneTriple θ q ((h * u * h⁻¹, h * F * (BialgHom.mapDomain θ h)⁻¹),
        derivationComp (pointConjugationBialgEquiv h).toBialgHom N) ↔
      IsTameWeilDeligneTriple θ q ((u, F), N) := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz.conj h⟩
  have hN : derivationComp (pointConjugationBialgEquiv h⁻¹).toBialgHom
      (derivationComp (pointConjugationBialgEquiv h).toBialgHom N) = N := by
    ext x
    simp
  simpa only [map_inv, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, hN] using
    hz.conj h⁻¹

/-- An equivariant homomorphism of affine groups preserves Weil–Deligne triples. -/
theorem IsTameWeilDeligneTriple.map {θ' : K →ₐc[R] K}
    {z : (WithConv (K →ₐ[R] R) × WithConv (K →ₐ[R] R)) × Derivation R K (CounitAlgebra R K R)}
    (hz : IsTameWeilDeligneTriple θ' q z) {f : H →ₐc[R] K} (hf : θ'.comp f = f.comp θ) :
    IsTameWeilDeligneTriple θ q
      ((BialgHom.mapDomain f z.1.1, BialgHom.mapDomain f z.1.2), derivationComp f z.2) := by
  have hθ : derivationComp θ (derivationComp f z.2) = derivationComp f (derivationComp θ' z.2) := by
    simpa only [derivationComp_comp, LinearMap.comp_apply] using
      congrArg (fun g : H →ₐc[R] K ↦ derivationComp (B := R) g z.2) hf.symm
  refine ⟨((IsQuasiUnipotentTamePair.mk hz.mul_mapDomain_eq_pow_mul
      hz.isOfFinOrder.isQuasiUnipotentPoint).map hf).mul_mapDomain_eq_pow_mul,
    (BialgHom.mapDomain f).isOfFinOrder hz.isOfFinOrder,
    f.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _ hz.exists_iterate_eq_zero,
    ?_, ?_⟩
  · rw [← derivationComp_derivationComp_pointConjugationBialgEquiv,
      hz.derivationComp_pointConjugationBialgEquiv_eq]
  · rw [hθ, ← derivationComp_derivationComp_pointConjugationBialgEquiv,
      hz.derivationComp_pointConjugationBialgEquiv_derivationComp_eq_nsmul, map_nsmul]

end Pair

section Equiv

variable [Algebra ℚ H] {θ : H →ₐc[R] H} {q : ℕ}

/-- A quasi-unipotent tame pair decomposes into a Weil–Deligne triple. -/
theorem IsQuasiUnipotentTamePair.isTameWeilDeligneTriple
    {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)} (hz : IsQuasiUnipotentTamePair θ q z) :
    IsTameWeilDeligneTriple θ q ((finOrderPart z.1, z.2), monodromy z.1) := by
  -- The homomorphism `Ad(F) ∘ θ` sends `u` to `u ^ q`; both parts of `u` are natural.
  have hu := hz.isQuasiUnipotentPoint
  have h : z.2 * BialgHom.mapDomain θ z.1 * z.2⁻¹ = z.1 ^ q :=
    mul_inv_eq_iff_eq_mul.mpr hz.mul_mapDomain_eq_pow_mul
  refine ⟨?_, isOfFinOrder_finOrderPart hu,
    exists_iterate_leftInvariantDerivation_monodromy_eq_zero _,
    derivationComp_pointConjugationBialgEquiv_finOrderPart_monodromy _, ?_⟩
  · rw [mapDomain_finOrderPart hu, ← mul_inv_eq_iff_eq_mul, ← finOrderPart_conj, h,
      finOrderPart_pow]
  · rw [derivationComp_monodromy hu, ← monodromy_conj, h, monodromy_pow]

section Triple

variable {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) × Derivation R H (CounitAlgebra R H R)}

/-- In a Weil–Deligne triple `(u₀, F, N)`, the point `u₀` commutes with `exp N`. -/
theorem IsTameWeilDeligneTriple.commute (hz : IsTameWeilDeligneTriple θ q z) :
    Commute z.1.1 (toConv (expPoint z.2 hz.exists_iterate_eq_zero)) :=
  (WithConv.commute_toConv_expPoint_iff _).mpr hz.derivationComp_pointConjugationBialgEquiv_eq

/-- The point `u₀ * exp N` of a Weil–Deligne triple `(u₀, F, N)` gives a quasi-unipotent tame
pair. -/
theorem IsTameWeilDeligneTriple.isQuasiUnipotentTamePair
    (hz : IsTameWeilDeligneTriple θ q z) :
    IsQuasiUnipotentTamePair θ q
      (z.1.1 * toConv (expPoint z.2 hz.exists_iterate_eq_zero), z.1.2) := by
  refine ⟨?_, isQuasiUnipotentPoint_mul_toConv_expPoint hz.isOfFinOrder _ hz.commute⟩
  have hN := (WithConv.derivationComp_derivationComp_eq_nsmul_iff hz.exists_iterate_eq_zero).mp
    hz.derivationComp_pointConjugationBialgEquiv_derivationComp_eq_nsmul
  rw [map_mul, hz.commute.mul_pow]
  exact SemiconjBy.mul_right hz.mul_mapDomain_eq_pow_mul hN

/-- The triple of the pair `(u₀ * exp N, F)` is `(u₀, F, N)`. -/
private theorem IsTameWeilDeligneTriple.decomposition (hz : IsTameWeilDeligneTriple θ q z) :
    ((finOrderPart (z.1.1 * toConv (expPoint z.2 hz.exists_iterate_eq_zero)), z.1.2),
      monodromy (z.1.1 * toConv (expPoint z.2 hz.exists_iterate_eq_zero))) = z :=
  Prod.ext (Prod.ext (finOrderPart_mul_toConv_expPoint hz.isOfFinOrder _ hz.commute) rfl)
    (monodromy_mul_toConv_expPoint hz.isOfFinOrder _ hz.commute)

end Triple

/-- **Weil–Deligne data of the tame group with values in an affine group.** Quasi-unipotent tame
pairs `(u, F)` correspond to Weil–Deligne triples `(u₀, F, N)`: `N` is the monodromy operator of
`u`, `u₀` is its part of finite order, and `u = u₀ * exp N`. -/
noncomputable def tamePairEquiv (θ : H →ₐc[R] H) (q : ℕ) :
    {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R) // IsQuasiUnipotentTamePair θ q z} ≃
      {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) ×
        Derivation R H (CounitAlgebra R H R) // IsTameWeilDeligneTriple θ q z} where
  toFun z := ⟨((finOrderPart z.val.1, z.val.2), monodromy z.val.1),
    z.property.isTameWeilDeligneTriple⟩
  invFun z := ⟨(z.val.1.1 * toConv (expPoint z.val.2 z.property.exists_iterate_eq_zero),
    z.val.1.2), z.property.isQuasiUnipotentTamePair⟩
  left_inv _ := Subtype.ext (Prod.ext (finOrderPart_mul_toConv_expPoint_monodromy _ _) rfl)
  right_inv z := Subtype.ext z.property.decomposition

/-- The Weil–Deligne triple of a tame pair `(u, F)`: the part of finite order of `u`, the point `F`
and the monodromy operator of `u`. -/
@[simp]
theorem coe_tamePairEquiv_apply
    (z : {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R) // IsQuasiUnipotentTamePair θ q z}) :
    (tamePairEquiv θ q z).val = ((finOrderPart z.val.1, z.val.2), monodromy z.val.1) :=
  (rfl)

/-- The tame pair of a Weil–Deligne triple `(u₀, F, N)` is `(u₀ * exp N, F)`. -/
@[simp]
theorem coe_tamePairEquiv_symm_apply
    (z : {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) ×
      Derivation R H (CounitAlgebra R H R) // IsTameWeilDeligneTriple θ q z}) :
    ((tamePairEquiv θ q).symm z).val =
      (z.val.1.1 * toConv (expPoint z.val.2 z.property.exists_iterate_eq_zero), z.val.1.2) :=
  (rfl)

/-- **The tame correspondence is equivariant for coboundaries**: replacing `(u, F)` by
`(h * u * h⁻¹, h * F * (θ h)⁻¹)` replaces `(u₀, F, N)` by
`(h * u₀ * h⁻¹, h * F * (θ h)⁻¹, Ad(h) N)`. -/
theorem tamePairEquiv_conj (h : WithConv (H →ₐ[R] R))
    (z : {z : WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R) // IsQuasiUnipotentTamePair θ q z}) :
    (tamePairEquiv θ q ⟨_, z.property.conj h⟩).val =
      ((h * (tamePairEquiv θ q z).val.1.1 * h⁻¹,
        h * (tamePairEquiv θ q z).val.1.2 * (BialgHom.mapDomain θ h)⁻¹),
        derivationComp (pointConjugationBialgEquiv h).toBialgHom (tamePairEquiv θ q z).val.2) := by
  simp only [coe_tamePairEquiv_apply, finOrderPart_conj, monodromy_conj]

/-- **The inverse tame correspondence is equivariant for coboundaries**: replacing `(u₀, F, N)` by
`(h * u₀ * h⁻¹, h * F * (θ h)⁻¹, Ad(h) N)` replaces `(u, F)` by
`(h * u * h⁻¹, h * F * (θ h)⁻¹)`. -/
theorem tamePairEquiv_symm_conj (h : WithConv (H →ₐ[R] R))
    (z : {z : (WithConv (H →ₐ[R] R) × WithConv (H →ₐ[R] R)) ×
      Derivation R H (CounitAlgebra R H R) // IsTameWeilDeligneTriple θ q z}) :
    ((tamePairEquiv θ q).symm ⟨_, z.property.conj h⟩).val =
      (h * ((tamePairEquiv θ q).symm z).val.1 * h⁻¹,
        h * ((tamePairEquiv θ q).symm z).val.2 * (BialgHom.mapDomain θ h)⁻¹) := by
  simp only [coe_tamePairEquiv_symm_apply,
    WithConv.toConv_expPoint_pointConjugation h _ z.property.exists_iterate_eq_zero, conj_mul]

/-- **The tame correspondence is natural in the group**: an equivariant homomorphism `f` sends the
Weil–Deligne triple of a tame pair to that of its image, and acts on the monodromy operator by its
differential. -/
theorem _root_.BialgHom.tamePairEquiv_map [Algebra ℚ K] {θ' : K →ₐc[R] K} (f : H →ₐc[R] K)
    (hf : θ'.comp f = f.comp θ)
    (z : {z : WithConv (K →ₐ[R] R) × WithConv (K →ₐ[R] R) // IsQuasiUnipotentTamePair θ' q z}) :
    (tamePairEquiv θ q ⟨_, z.property.map hf⟩).val =
      ((BialgHom.mapDomain f (tamePairEquiv θ' q z).val.1.1,
        BialgHom.mapDomain f (tamePairEquiv θ' q z).val.1.2),
        derivationComp f (tamePairEquiv θ' q z).val.2) := by
  simp only [coe_tamePairEquiv_apply, mapDomain_finOrderPart z.property.isQuasiUnipotentPoint,
    derivationComp_monodromy z.property.isQuasiUnipotentPoint]

/-- **The inverse tame correspondence is natural in the group**: an equivariant homomorphism `f`
sends the tame pair of a Weil–Deligne triple to that of its image. -/
theorem _root_.BialgHom.tamePairEquiv_symm_map [Algebra ℚ K] {θ' : K →ₐc[R] K} (f : H →ₐc[R] K)
    (hf : θ'.comp f = f.comp θ)
    (z : {z : (WithConv (K →ₐ[R] R) × WithConv (K →ₐ[R] R)) ×
      Derivation R K (CounitAlgebra R K R) // IsTameWeilDeligneTriple θ' q z}) :
    ((tamePairEquiv θ q).symm ⟨_, z.property.map hf⟩).val =
      (BialgHom.mapDomain f ((tamePairEquiv θ' q).symm z).val.1,
        BialgHom.mapDomain f ((tamePairEquiv θ' q).symm z).val.2) := by
  simp only [coe_tamePairEquiv_symm_apply, map_mul,
    f.mapDomain_toConv_expPoint _ z.property.exists_iterate_eq_zero
      (z.property.map hf).exists_iterate_eq_zero]

end Equiv

end TauCeti.HopfAlgebra
