/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
public import TauCeti.RepresentationTheory.IotaBounded.GroupValued
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Nilpotent
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Weights
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.Coalgebra.Comodule.Character
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.NumberTheory.WeilNumber.Embedding
import TauCeti.NumberTheory.WeilNumber.Power

/-!
# Arthur's weight prediction at an unramified place

Let `ψ` be an Arthur homomorphism with values in an affine group `G` over a field `k` of
characteristic zero, let `ι : k → ℂ` be an embedding and let `w` be an element of `W`,
thought of as a Frobenius element. Let `χ : W → kˣ` be a character whose value at `w` is a Weil
`q`-number of weight one, such as a square root of the norm character, with `χ(w)² = q`.

A point `s` of `G`, thought of as the Satake parameter of an unramified representation, *satisfies
the local prediction* of `ψ` (`TauCeti.Langlands.ArthurHom.IsLocalPrediction`) if

* every eigenvalue of `s` in every finite-dimensional representation of `G` is a Weil `q`-number of
  some integer weight;
* `s` is conjugate to `ψ(w, diag(χ w, (χ w)⁻¹))`;
* the restriction of `ψ` to `W` is bounded at `ι`.

These conditions imply that `ψ(w)` is pure of weight zero, a statement about all the complex
conjugates of its eigenvalues, although boundedness is assumed at `ι` alone. So the weights of `s`
in a representation `V` of `G` are the eigenvalues on `V` of the neutral element of `ψ`, with the
same multiplicities. They depend only on the restriction of `ψ` to `SL₂`: at any two places at which
the prediction of one `ψ` holds, the weights on `V` are the same.

Under the prediction, for such a `χ`, the nilpotent element `N_ψ` vanishes exactly when `s` is pure
of weight zero on every representation, or on one faithful representation, or when the integral
powers of `s` are bounded at `ι`. The last is the condition of the Ramanujan conjecture. The
conjugacy of `s` with the value of the given `ψ` is a hypothesis: the weights of `s` do not
determine `s`, so it does not follow from an equality of weights.

If `ψ` is unramified, so that its values on `W` are determined up to a finite group by `ψ(w)`, then
the prediction does not depend on `ι`.

## Main definitions

* `TauCeti.Langlands.ArthurHom.IsLocalPrediction`: the local prediction.

## Main results

* `TauCeti.Langlands.ArthurHom.IsLocalPrediction.isPure_basePointsRepresentation_weil`: under the
  prediction, `ψ(w)` is pure of weight zero.
* `TauCeti.Langlands.ArthurHom.IsLocalPrediction.weightMultiset_basePointsRepresentation`,
  `TauCeti.Langlands.ArthurHom.IsLocalPrediction.finrank_weightPart_basePointsRepresentation`: the
  weights of `s`, with multiplicity.
* `TauCeti.Langlands.ArthurHom.weightMultiset_eq_of_isLocalPrediction_comp`: the weights are the
  same at all places.
* `TauCeti.Langlands.ArthurHom.IsLocalPrediction.nilpotent_eq_zero_iff_forall_isPure`,
  `TauCeti.Langlands.ArthurHom.IsLocalPrediction.nilpotent_eq_zero_iff_isPure_of_isFaithful`,
  `ArthurHom.IsLocalPrediction.nilpotent_eq_zero_iff_isIotaBoundedHom_zpowersHom`:
  the criteria for `N_ψ = 0`.
* `TauCeti.Langlands.ArthurHom.isLocalPrediction_langlandsHom_iff_forall_isPure`,
  `TauCeti.Langlands.ArthurHom.IsLocalPrediction.of_finite_image_ker`: for unramified `ψ`, the
  prediction at one embedding gives it at every embedding.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §1.2, Conjectures 1.3 and 1.8 and Expectation 1.9.
-/

public section

open CategoryTheory Module TauCeti.Cocharacter WithConv

namespace TauCeti.Langlands.ArthurHom

universe u

variable {W : Type*} {k : Type u} [Field k] [Algebra ℚ k] {H H' : CommHopfAlgCat.{u} k}

/-- **The local prediction of an Arthur homomorphism.** The point `s` of the affine group `G`
satisfies the prediction of `ψ` at the element `w` of `W`, relative to the real number `q`, the
character `χ` and the embedding `ι`, if it is a mixed point, it is conjugate to
`ψ(w, diag(χ w, (χ w)⁻¹))`, and `ψ` is bounded at `ι` on `W`.

The conjugating element is required to lie in the subgroup `C`. If `G` is the dual group of a split
group then `C` is the whole group. If `G` is an L-group then `C` is the subgroup of points of the
dual group. -/
structure IsLocalPrediction [Monoid W] (ψ : ArthurHom W H) (C : Subgroup (WithConv (H →ₐ[k] k)))
    (χ : W →* kˣ) (ι : k →+* ℂ) (q : ℝ) (w : W) (s : WithConv (H →ₐ[k] k)) : Prop where
  /-- Every eigenvalue of `s` in a finite-dimensional representation is a Weil `q`-number of some
  integer weight. -/
  isMixedPoint : HopfAlgebra.IsMixedPoint q s
  /-- The point `s` is conjugate to the value at `w` of the Langlands homomorphism of `ψ`. -/
  exists_conj_eq : ∃ g ∈ C, g * ψ.langlandsHom χ w * g⁻¹ = s
  /-- The restriction of `ψ` to `W` is bounded at `ι`. -/
  isIotaBoundedHom : HopfAlgebra.IsIotaBoundedHom ι ψ.weil

section Monoid

variable [Monoid W] {ψ : ArthurHom W H} {C C' : Subgroup (WithConv (H →ₐ[k] k))} {χ : W →* kˣ}
  {ι : k →+* ℂ} {q : ℝ} {w : W} {s : WithConv (H →ₐ[k] k)}

/-- For the value of the Langlands homomorphism itself, the conjugacy condition is automatic. -/
theorem isLocalPrediction_langlandsHom_iff :
    ψ.IsLocalPrediction C χ ι q w (ψ.langlandsHom χ w) ↔
      HopfAlgebra.IsMixedPoint q (ψ.langlandsHom χ w) ∧ HopfAlgebra.IsIotaBoundedHom ι ψ.weil :=
  ⟨fun h ↦ ⟨h.isMixedPoint, h.isIotaBoundedHom⟩, fun h ↦ ⟨h.1, ⟨1, C.one_mem, by simp⟩, h.2⟩⟩

/-- The prediction is weaker for a larger group of conjugating elements. -/
theorem IsLocalPrediction.mono (h : ψ.IsLocalPrediction C χ ι q w s) (hC : C ≤ C') :
    ψ.IsLocalPrediction C' χ ι q w s :=
  ⟨h.isMixedPoint, h.exists_conj_eq.imp fun _ hg ↦ ⟨hC hg.1, hg.2⟩, h.isIotaBoundedHom⟩

/-- The prediction passes to the conjugates of `s` by the elements of `C`. -/
theorem IsLocalPrediction.conj (h : ψ.IsLocalPrediction C χ ι q w s)
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ C) : ψ.IsLocalPrediction C χ ι q w (g * s * g⁻¹) := by
  obtain ⟨x, hx, rfl⟩ := h.exists_conj_eq
  exact ⟨HopfAlgebra.isMixedPoint_conj_iff.mpr h.isMixedPoint,
    ⟨g * x, C.mul_mem hg hx, by group⟩, h.isIotaBoundedHom⟩

/-- The prediction depends only on the `C`-conjugacy class of `s`. -/
theorem isLocalPrediction_conj_iff {g : WithConv (H →ₐ[k] k)} (hg : g ∈ C) :
    ψ.IsLocalPrediction C χ ι q w (g * s * g⁻¹) ↔ ψ.IsLocalPrediction C χ ι q w s :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj (C.inv_mem hg), fun h ↦ h.conj hg⟩

/-- The prediction passes to the conjugates of `ψ` by the elements of `C`. -/
theorem IsLocalPrediction.smul (h : ψ.IsLocalPrediction C χ ι q w s)
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ C) : (g • ψ).IsLocalPrediction C χ ι q w s := by
  obtain ⟨x, hx, hs⟩ := h.exists_conj_eq
  refine ⟨h.isMixedPoint, ⟨x * g⁻¹, C.mul_mem hx (C.inv_mem hg), ?_⟩, ?_⟩
  · rw [langlandsHom_smul_apply, ← hs]
    group
  · have : (g • ψ).weil = (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k)).comp
        ψ.weil := by ext1 v; simp
    rw [this, HopfAlgebra.isIotaBoundedHom_conj_comp_iff]
    exact h.isIotaBoundedHom

/-- The prediction depends only on the `C`-conjugacy class of `ψ`. -/
theorem isLocalPrediction_smul_iff {g : WithConv (H →ₐ[k] k)} (hg : g ∈ C) :
    (g • ψ).IsLocalPrediction C χ ι q w s ↔ ψ.IsLocalPrediction C χ ι q w s :=
  ⟨fun h ↦ by simpa using h.smul (C.inv_mem hg), fun h ↦ h.smul hg⟩

/-- The prediction passes to the images of `s` and `ψ` under a homomorphism of affine groups. -/
theorem IsLocalPrediction.map (h : ψ.IsLocalPrediction C χ ι q w s) (f : H' ⟶ H) :
    (ψ.map f).IsLocalPrediction (C.map (BialgHom.mapDomain f.hom :
      WithConv (H →ₐ[k] k) →* WithConv (H' →ₐ[k] k))) χ ι q w
      (BialgHom.mapDomain f.hom s) := by
  obtain ⟨g, hg, rfl⟩ := h.exists_conj_eq
  exact ⟨h.isMixedPoint.mapDomain f.hom,
    ⟨BialgHom.mapDomain f.hom g, Subgroup.mem_map_of_mem _ hg, by
      rw [langlandsHom_map, MonoidHom.comp_apply, map_mul, map_mul, map_inv]⟩,
    by simpa using h.isIotaBoundedHom.mapDomain f.hom⟩

/-- If `s` satisfies the prediction of `ψ` at `f w'`, then it satisfies at `w'` the prediction of
the composite of `ψ` with `f : W' → W`, for example of the restriction to a decomposition group. -/
theorem IsLocalPrediction.comp {W' : Type*} [Monoid W'] {f : W' →* W} {w' : W'}
    (h : ψ.IsLocalPrediction C χ ι q (f w') s) :
    (ψ.comp f).IsLocalPrediction C (χ.comp f) ι q w' s :=
  ⟨h.isMixedPoint, by simpa using h.exists_conj_eq, by simpa using h.isIotaBoundedHom.comp f⟩

/-- Under the prediction, `s` and the value of the Langlands homomorphism at `w` have the same
characteristic polynomial on every finite-dimensional representation. -/
theorem IsLocalPrediction.charpoly_basePointsRepresentation (h : ψ.IsLocalPrediction C χ ι q w s)
    (V : Type*) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V] :
    (Comodule.basePointsRepresentation (R := k) (H := H) V s).charpoly =
      (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w)).charpoly := by
  obtain ⟨g, -, rfl⟩ := h.exists_conj_eq
  exact Comodule.charpoly_basePointsRepresentation_mul_mul_inv g _

/-- For an Arthur homomorphism trivial on `SL₂`, the prediction for `φ w` says that `φ w` is mixed
and `φ` is bounded at `ι`. -/
@[simp]
theorem isLocalPrediction_ofWeil_iff {φ : W →* WithConv (H →ₐ[k] k)} :
    (ofWeil φ).IsLocalPrediction C χ ι q w (φ w) ↔
      HopfAlgebra.IsMixedPoint q (φ w) ∧ HopfAlgebra.IsIotaBoundedHom ι φ := by
  simpa using isLocalPrediction_langlandsHom_iff (ψ := ofWeil φ) (C := C) (χ := χ) (ι := ι) (q := q)
    (w := w)

variable (ψ χ w) in
/-- If `χ w` is a Weil `q`-number of weight one and `ψ(w)` is pure of weight zero on every
finite-dimensional representation, then the value of the Langlands homomorphism at `w` is a mixed
point. -/
theorem isMixedPoint_langlandsHom (hχ : IsWeilNumber q 1 (χ w : k))
    (hw : ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V],
      IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w))) :
    HopfAlgebra.IsMixedPoint q (ψ.langlandsHom χ w) :=
  HopfAlgebra.isMixedPoint_def.mpr fun V _ _ _ _ ↦
    (Comodule.isMixed_basePointsRepresentation_iff _).mp
      (ψ.isMixed_basePointsRepresentation_langlandsHom χ w V hχ (hw V))

/-- If `χ w` is a Weil `q`-number of weight one, then the value at `w` of the Langlands homomorphism
of an Arthur homomorphism trivial on `W` satisfies the prediction. This is the case of the Satake
parameters of the trivial representation, for the principal homomorphism from `SL₂`. -/
theorem isLocalPrediction_ofSl2 (σ : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2)
    (hχ : IsWeilNumber q 1 (χ w : k)) :
    (ofSl2 W σ).IsLocalPrediction C χ ι q w ((ofSl2 W σ).langlandsHom χ w) := by
  refine isLocalPrediction_langlandsHom_iff.mpr
    ⟨isMixedPoint_langlandsHom _ _ _ hχ fun V _ _ _ _ ↦ ?_, by simp⟩
  exact isPure_zero_of_pow_eq_one hχ.one_lt one_ne_zero (by simp)

end Monoid

section Group

variable [Group W] {ψ : ArthurHom W H} {C : Subgroup (WithConv (H →ₐ[k] k))} {χ : W →* kˣ}
  {ι : k →+* ℂ} {q : ℝ} {w : W} {s : WithConv (H →ₐ[k] k)}

/-- **Purity of the Weil factor.** If the value of the Langlands homomorphism at `w` is mixed on `V`
and `ψ` is bounded at one embedding `ι` on `W`, then `ψ(w)` is pure of weight zero on `V`: its
eigenvalues are Weil numbers, and all their complex conjugates have absolute value one. Nothing is
assumed on `χ w`. -/
theorem isPure_basePointsRepresentation_weil (V : Type*) [AddCommGroup V] [Module k V]
    [Comodule k H V] [FiniteDimensional k V]
    (hs : IsMixed q (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ w)))
    (hb : HopfAlgebra.IsIotaBoundedHom ι ψ.weil) :
    IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)) := by
  obtain ⟨ι', rfl⟩ : ∃ ι' : AlgebraicClosure k →+* ℂ, ι'.comp (algebraMap k _) = ι :=
    ⟨_, NumberField.ComplexEmbedding.lift_comp_algebraMap _ ι⟩
  refine (isPure_iff_forall_mem_aroots (AlgebraicClosure k)).mpr fun β hβ ↦ ?_
  have hβ1 : ‖ι' β‖ = 1 := hb.norm_eq_one_of_mem_aroots (M := V) (w := w) <| by
    rwa [Comodule.basePointsRepresentation_eq_conj_endOfPoint, LinearEquiv.charpoly_conj] at hβ
  -- The operators for `χ` and `χ⁻¹` are conjugate, so both are mixed.
  have hs' : IsMixed q
      (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.langlandsHom χ⁻¹ w)) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (ψ.isConj_langlandsHom_inv χ w)
    rwa [← hg, isMixed_iff_of_charpoly_eq
      (Comodule.charpoly_basePointsRepresentation_mul_mul_inv g _)]
  -- For some `i`, both `(χ w) ^ i * β` and `(χ w) ^ (-i) * β` are Weil numbers. So is `β ^ 2`.
  obtain ⟨i, -, hi⟩ :=
    ψ.exists_forall_zpow_mul_mem_aroots_charpoly_basePointsRepresentation_langlandsHom w hβ
  obtain ⟨n, hn⟩ := (isMixed_iff_forall_mem_aroots (AlgebraicClosure k)).mp hs _ (hi χ)
  obtain ⟨m, hm⟩ := (isMixed_iff_forall_mem_aroots (AlgebraicClosure k)).mp hs' _ (hi χ⁻¹)
  have hβ2 : IsWeilNumber q (n + m) (β ^ 2) := by
    convert hn.mul hm using 1
    simp [field]
  rw [(hβ2.weight_eq_zero_iff_norm_apply_eq_one ι').mpr (by simp [hβ1])] at hβ2
  exact (isWeilNumber_zero_pow_iff two_ne_zero).mp hβ2

namespace IsLocalPrediction

/-- Under the prediction, `ψ(w)` is pure of weight zero on every finite-dimensional
representation. -/
theorem isPure_basePointsRepresentation_weil
    (h : ψ.IsLocalPrediction C χ ι q w s) (V : Type*)
    [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V] :
    IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)) := by
  obtain ⟨g, -, hs⟩ := h.exists_conj_eq
  have hm : HopfAlgebra.IsMixedPoint q (ψ.langlandsHom χ w) :=
    HopfAlgebra.isMixedPoint_conj_iff.mp (hs ▸ h.isMixedPoint)
  exact ArthurHom.isPure_basePointsRepresentation_weil V
    ((Comodule.isMixed_basePointsRepresentation_iff _).mpr (hm.isMixed_endOfPoint V))
    h.isIotaBoundedHom

variable (h : ψ.IsLocalPrediction C χ ι q w s) (hχ : IsWeilNumber q 1 (χ w : k)) (V : Type*)
  [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
include h hχ

/-- **The weights under the prediction.** Under the prediction, with `χ w` a Weil `q`-number of
weight one, the weights of `s` on `V` are the weights `i` of the cocharacter of `ψ`, each repeated
`dim V_i` times. -/
theorem weightMultiset_basePointsRepresentation :
    weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) V s) =
      ∑ᶠ i, Multiset.replicate (finrank k (ψ.cocharacter.cocharacterWeightSpace V i)) i :=
  (weightMultiset_eq_of_charpoly_eq (h.charpoly_basePointsRepresentation V)).trans <|
    ψ.weightMultiset_basePointsRepresentation_langlandsHom χ w V hχ
      (h.isPure_basePointsRepresentation_weil V)

/-- **The weights are the eigenvalues of the neutral element.** Under the prediction, with `χ w` a
Weil `q`-number of weight one, the integer `i` is a weight of `s` on `V` with multiplicity the
dimension of the `i`-eigenspace of the neutral element of `ψ`. -/
theorem finrank_weightPart_basePointsRepresentation (i : ℤ) :
    finrank k (weightPart q i (Comodule.basePointsRepresentation (R := k) (H := H) V s)) =
      finrank k (End.eigenspace
        (Comodule.differential (R := k) (H := H) (M := V) ψ.neutral) (i : k)) := by
  have : CharZero k := algebraRat.charZero k
  have hw := h.isPure_basePointsRepresentation_weil V
  rw [← cocharacterWeightSpace_cocharacter_eq_eigenspace,
    ← ψ.finrank_weightPart_basePointsRepresentation_langlandsHom χ w V hχ hw,
    ← count_weightMultiset (ψ.isMixed_basePointsRepresentation_langlandsHom χ w V hχ hw),
    ← count_weightMultiset ((Comodule.isMixed_basePointsRepresentation_iff s).mpr
      (h.isMixedPoint.isMixed_endOfPoint V)),
    weightMultiset_eq_of_charpoly_eq (h.charpoly_basePointsRepresentation V)]

/-- Under the prediction, with `χ w` a Weil `q`-number of weight one, `s` is pure of weight zero on
`V` exactly when the neutral element of `ψ` acts by zero on `V`. -/
theorem isPure_zero_iff_differential_neutral_eq_zero :
    IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V s) ↔
      Comodule.differential (R := k) (H := H) (M := V) ψ.neutral = 0 := by
  rw [← weightPart_eq_top_iff, Submodule.eq_top_iff_finrank_eq,
    h.finrank_weightPart_basePointsRepresentation hχ V 0, ← Submodule.eq_top_iff_finrank_eq,
    Int.cast_zero, End.eigenspace_zero, LinearMap.ker_eq_top]

/-- Under the prediction, with `χ w` a Weil `q`-number of weight one, `N_ψ = 0` exactly when `s` is
pure of weight zero on every finite-dimensional representation. Then the eigenvalues of `s` have
absolute value one under every embedding into `ℂ`. -/
theorem nilpotent_eq_zero_iff_forall_isPure :
    ψ.nilpotent = 0 ↔ ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V]
      [FiniteDimensional k V],
        IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V s) := by
  have : CharZero k := algebraRat.charZero k
  rw [← neutral_eq_zero_iff, Derivation.eq_zero_iff_forall_differential_eq_zero]
  exact forall₅_congr fun V _ _ _ _ ↦ (h.isPure_zero_iff_differential_neutral_eq_zero hχ V).symm

/-- Under the prediction, with `χ w` a Weil `q`-number of weight one, `N_ψ = 0` exactly when `s` is
pure of weight zero on one faithful representation. -/
theorem nilpotent_eq_zero_iff_isPure_of_isFaithful {V : Type u} [AddCommGroup V] [Module k V]
    [Comodule k H V] [FiniteDimensional k V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) :
    ψ.nilpotent = 0 ↔
      IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V s) := by
  have : CharZero k := algebraRat.charZero k
  rw [← neutral_eq_zero_iff, h.isPure_zero_iff_differential_neutral_eq_zero hχ V,
    map_eq_zero_iff _ hV.differential_injective]

/-- **The Ramanujan condition and `N_ψ`.** Under the prediction, with `χ w` a Weil `q`-number of
weight one, `N_ψ = 0` exactly when the integral powers of `s` are bounded at `ι`. -/
theorem nilpotent_eq_zero_iff_isIotaBoundedHom_zpowersHom :
    ψ.nilpotent = 0 ↔ HopfAlgebra.IsIotaBoundedHom ι (zpowersHom _ s) := by
  have : CharZero k := algebraRat.charZero k
  constructor
  · intro hN
    obtain ⟨g, -, hs⟩ := h.exists_conj_eq
    rw [ψ.nilpotent_eq_zero_iff.mp hN, langlandsHom_ofWeil] at hs
    have : zpowersHom _ s = (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k)).comp
        (ψ.weil.comp (zpowersHom _ w)) := by
      ext1
      simp [← hs]
    rw [this, HopfAlgebra.isIotaBoundedHom_conj_comp_iff]
    exact h.isIotaBoundedHom.comp _
  · intro hb
    refine (h.nilpotent_eq_zero_iff_forall_isPure hχ).mpr fun V _ _ _ _ ↦
      (isPure_iff_forall_mem_aroots (AlgebraicClosure k)).mpr fun α hα ↦ ?_
    obtain ⟨ι', rfl⟩ : ∃ ι' : AlgebraicClosure k →+* ℂ, ι'.comp (algebraMap k _) = ι :=
      ⟨_, NumberField.ComplexEmbedding.lift_comp_algebraMap _ ι⟩
    obtain ⟨n, hn⟩ := (isMixed_iff_forall_mem_aroots (AlgebraicClosure k)).mp
      ((Comodule.isMixed_basePointsRepresentation_iff s).mpr
        (h.isMixedPoint.isMixed_endOfPoint V)) α hα
    have hα1 : ‖ι' α‖ = 1 :=
      hb.norm_eq_one_of_mem_aroots (M := V) (w := Multiplicative.ofAdd 1) <| by
        rw [Comodule.basePointsRepresentation_eq_conj_endOfPoint, LinearEquiv.charpoly_conj] at hα
        simpa using hα
    rwa [(hn.weight_eq_zero_iff_norm_apply_eq_one ι').mpr hα1] at hn

end IsLocalPrediction

/-- **The weights do not depend on the place.** Let `ψ` be an Arthur homomorphism and let
`f₁ : W₁ → W` and `f₂ : W₂ → W` be homomorphisms, for example from the Weil groups at two places to
a global Weil group. If `s₁` and `s₂` satisfy the predictions of the two composites, relative to
possibly different numbers `q₁` and `q₂` and embeddings, and if `χ₁ w₁` and `χ₂ w₂` are Weil numbers
of weight one relative to `q₁` and `q₂`, then `s₁` and `s₂` have the same weights, with
multiplicity, on every finite-dimensional representation. -/
theorem weightMultiset_eq_of_isLocalPrediction_comp {W : Type*} [Monoid W]
    {ψ : ArthurHom W H} {W₁ W₂ : Type*} [Group W₁] [Group W₂] {f₁ : W₁ →* W} {f₂ : W₂ →* W}
    {C₁ C₂ : Subgroup (WithConv (H →ₐ[k] k))} {χ₁ : W₁ →* kˣ} {χ₂ : W₂ →* kˣ} {ι₁ ι₂ : k →+* ℂ}
    {q₁ q₂ : ℝ} {w₁ : W₁} {w₂ : W₂} {s₁ s₂ : WithConv (H →ₐ[k] k)}
    (h₁ : (ψ.comp f₁).IsLocalPrediction C₁ χ₁ ι₁ q₁ w₁ s₁)
    (h₂ : (ψ.comp f₂).IsLocalPrediction C₂ χ₂ ι₂ q₂ w₂ s₂)
    (hχ₁ : IsWeilNumber q₁ 1 (χ₁ w₁ : k)) (hχ₂ : IsWeilNumber q₂ 1 (χ₂ w₂ : k)) (V : Type*)
    [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V] :
    weightMultiset q₁ (Comodule.basePointsRepresentation (R := k) (H := H) V s₁) =
      weightMultiset q₂ (Comodule.basePointsRepresentation (R := k) (H := H) V s₂) := by
  rw [h₁.weightMultiset_basePointsRepresentation hχ₁,
    h₂.weightMultiset_basePointsRepresentation hχ₂, cocharacter_comp, cocharacter_comp]

section Unramified

variable {N : Type*} [Group N] {d : W →* N}

/-- If `ψ` has finite image on the kernel of a homomorphism `d` whose image is generated by `d w`,
and `ψ(w)` is semisimple and pure of weight zero, then `ψ` is bounded at every embedding. -/
private theorem isIotaBoundedHom_weil_of_forall_isPure
    (hd : (ψ.weil '' (d.ker : Set W)).Finite) (hw : ∀ v, d v ∈ Subgroup.zpowers (d w))
    (hs : HopfAlgebra.IsSemisimplePoint (ψ.weil w))
    (h : ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V],
      IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)))
    (ι : k →+* ℂ) : HopfAlgebra.IsIotaBoundedHom ι ψ.weil := by
  have : CharZero k := algebraRat.charZero k
  obtain ⟨ι', rfl⟩ : ∃ ι' : AlgebraicClosure k →+* ℂ, ι'.comp (algebraMap k _) = ι :=
    ⟨_, NumberField.ComplexEmbedding.lift_comp_algebraMap _ ι⟩
  rw [← Algebra.toRingHom_ofId, ← HopfAlgebra.isIotaBoundedHom_mapValue_comp_iff]
  refine (HopfAlgebra.isIotaBoundedHom_iff_forall_hasEigenvalue
    (MonoidHom.finite_image_comp hd _) hw (hs.mapValue _)).mpr fun V _ _ _ _ α hα ↦ ?_
  have hα' := isPure_iff_forall_hasEigenvalue.mp ((Comodule.isPure_endOfPoint_comp_iff
    (Algebra.ofId k (AlgebraicClosure k)) _).mpr
      ((Comodule.isPure_basePointsRepresentation_iff _).mp (h V))) α (by simpa using hα)
  exact (hα'.weight_eq_zero_iff_norm_apply_eq_one ι').mp rfl

/-- **The prediction for an unramified Arthur homomorphism.** Suppose that `ψ` has finite image on
the kernel of a homomorphism `d` whose image is generated by `d w`, that `ψ(w)` is semisimple, and
that `χ w` is a Weil `q`-number of weight one. Then the value of the Langlands homomorphism at `w`
satisfies the prediction exactly when `ψ(w)` is pure of weight zero on every finite-dimensional
representation. The right-hand side does not involve `ι`. -/
theorem isLocalPrediction_langlandsHom_iff_forall_isPure
    (hd : (ψ.weil '' (d.ker : Set W)).Finite) (hw : ∀ v, d v ∈ Subgroup.zpowers (d w))
    (hs : HopfAlgebra.IsSemisimplePoint (ψ.weil w)) (hχ : IsWeilNumber q 1 (χ w : k)) :
    ψ.IsLocalPrediction C χ ι q w (ψ.langlandsHom χ w) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V],
        IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) V (ψ.weil w)) := by
  exact ⟨fun h V _ _ _ _ ↦ h.isPure_basePointsRepresentation_weil V, fun h ↦
    isLocalPrediction_langlandsHom_iff.mpr ⟨isMixedPoint_langlandsHom ψ χ w hχ h,
      isIotaBoundedHom_weil_of_forall_isPure hd hw hs h ι⟩⟩

/-- **One embedding suffices.** If `ψ` has finite image on the kernel of a homomorphism `d` whose
image is generated by `d w`, then the prediction relative to one embedding `ι` implies the
prediction relative to every embedding. Boundedness at `ι` makes `ψ(w)` semisimple. -/
theorem IsLocalPrediction.of_finite_image_ker (h : ψ.IsLocalPrediction C χ ι q w s)
    (hd : (ψ.weil '' (d.ker : Set W)).Finite) (hw : ∀ v, d v ∈ Subgroup.zpowers (d w))
    (ι' : k →+* ℂ) : ψ.IsLocalPrediction C χ ι' q w s :=
  ⟨h.isMixedPoint, h.exists_conj_eq, isIotaBoundedHom_weil_of_forall_isPure hd hw
    (h.isIotaBoundedHom.isSemisimplePoint w)
    (fun V _ _ _ _ ↦ h.isPure_basePointsRepresentation_weil V) ι'⟩

end Unramified

end Group

end TauCeti.Langlands.ArthurHom
