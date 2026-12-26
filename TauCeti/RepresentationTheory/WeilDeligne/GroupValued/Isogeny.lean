/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Restriction
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Sl2Triple
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.IntegralEigenvalue
import TauCeti.Algebra.AlgebraicGroup.Representation.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Pure
import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Sl2Triple

/-!
# Pure Weil–Deligne parameters and isogenies

Let `f : G₂ → G₁` be an isogeny of affine groups of finite type over a field `E` of characteristic
zero, for instance `SL₂ → PGL₂`. The group `G₂` has more representations than `G₁`, and a point of
`G₂` whose image in `G₁` has eigenvalues of integer weight can have eigenvalues of half-integer
weight. This file shows that purity of Weil–Deligne parameters rules this out: a parameter with
values in `G₂` is pure as soon as its image in `G₁` is
(`TauCeti.GroupWeilDeligneParameter.isPure_map_iff_of_isIsogeny`).

The monodromy operator is essential. Let `(φ, N)` have pure image in `G₁`, with `N ≠ 0`, and let `Φ`
be a geometric Frobenius lift. The image of `N` belongs to an `sl₂` triple whose neutral element is
fixed by `Φ`, and the triple lifts to `G₂`, because `f` is an isomorphism on Lie algebras. The
neutral element of an `sl₂` triple has integer eigenvalues on every representation of `G₂`, and the
image of `Φ`, divided by the corresponding cocharacter, has weight `0` on the representations of
`G₁`. Weight `0`, unlike other weights, transfers through `f`. The kernel of `f` need not be
central, so the result applies to the isogeny `D_sc ⋊ Γ → D ⋊ Γ` of L-groups for a finite Galois
group `Γ`. Surjectivity of `f` cannot be dropped: for the inclusion of the upper triangular matrices
in `SL₂`, a parameter with pure image need not be pure.

A lift of a parameter through `f` is determined by the lift `φ'` of `φ`: the monodromy operator
lifts uniquely (`TauCeti.GroupWeilDeligneParameter.existsUnique_map_eq_of_isIsogeny`). So if
`(φ, N)` is a pure parameter with values in `G₁` and finite inertia image, every lift of `φ` to
`G₂`, defined on `W` or on the Weil group of a finite extension, is geometric: on every
representation of `G₂` its eigenvalues are Weil numbers of integer weight.

## Main results

* `TauCeti.GroupWeilDeligneParameter.isPure_map_iff_of_isIsogeny`: isogenies preserve and reflect
  purity.
* `TauCeti.GroupWeilDeligneParameter.existsUnique_map_eq_of_isIsogeny`: a lift of the homomorphism
  `φ` through an isogeny extends uniquely to a lift of the parameter.
* `TauCeti.GroupWeilDeligneParameter.IsPure.isGeometricHom_of_isIsogeny` and
  `TauCeti.GroupWeilDeligneParameter.IsPure.isGeometricHom_of_isIsogeny_of_comp`: lifts of pure
  parameters through isogenies are geometric, also after restriction to a finite extension.

## References

* D. Ciubotaru, M. Harris, *Geometric local parameters and the purity of discrete series*, proof of
  Theorem 5.4 and footnote 6.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter WithConv

namespace TauCeti

universe u

namespace GroupWeilDeligneParameter

variable {E : Type u} {W W' : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [Group W'] {H₁ H₂ : _root_.CommHopfAlgCat.{u} E}
  {deg : W →* Multiplicative ℤ} {deg' : W' →* Multiplicative ℤ} {q : ℕ} {f : H₁ ⟶ H₂} {Φ : W}

/-! ### Purity -/

section Purity

variable [SeparatelyContinuousMul W] {D : GroupWeilDeligneParameter E W H₂ deg q}

/-- Purity of a parameter with values in `G₂` at a geometric Frobenius lift `Φ`, given purity of its
image under an isogeny `G₂ → G₁`, for `N ≠ 0`. -/
private theorem isGradedPure_of_isPure_map [Algebra.FiniteType E H₁]
    (hf : CommHopfAlgCat.IsIsogeny f) (hD : (D.map f.hom).IsPure) (hN : D.N ≠ 0)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (M : Type u) [AddCommGroup M] [Module E M]
    [Comodule E H₂ M] [FiniteDimensional E M] :
    IsGradedPure (q : ℝ) 0 (D.algebraicComp M).N.monodromyFiltration
      ((D.algebraicComp M).r Φ) := by
  have : CharZero E := algebraRat.charZero E
  have := hf.finiteType_target
  have hq := hD.one_lt hΦ
  have hinj := (hf.derivationCompLieHom_bijective_of_etaleKernel (B := E)
    hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero).injective
  -- The `sl₂` triple of the image lifts to `G₂`.
  obtain ⟨h₁, e₁, t₁, hh₁⟩ := hD.exists_isSl2Triple (fun h0 ↦ hN (hinj (by simpa using h0))) hΦ
  rw [map_N] at t₁
  obtain ⟨h₂, e₂, t₂, rfl, -, hμ⟩ := hf.exists_isSl2Triple t₁
  have hh₂ : Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H₂ E).symm (D.φ Φ)) h₂ = h₂ := hinj <| by
    rw [derivationCompLieHom_apply, derivationCompLieHom_apply, derivationComp_adDerivation,
      Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply, ← map_φ]
    exact hh₁
  let s : Eˣ := Units.mk0 (q : E) (by exact_mod_cast (by omega : q ≠ 0))
  have hs : IsWeilNumber ((q : ℝ) ^ 2) 1 (s : E) := by
    have := (isWeilNumber_ratCast_iff (K := E) (q := (q : ℝ) ^ 2) (n := 1) (r := (q : ℚ))).2
      ⟨one_lt_pow₀ (by exact_mod_cast hq) two_ne_zero, by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]; simp⟩
    simpa [s] using this
  have hμs : BialgHom.mapDomain f.hom (pointsHom E t₂.cocharacter s) =
      pointsHom E t₁.cocharacter s := by
    rw [pointsHom_apply, pointsHom_apply, ← hμ, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  -- Purity at `Φ` is weight `0` of `φ(Φ) ^ 2` divided by the cocharacter, which transfers.
  rw [algebraicComp_N, algebraicComp_r,
    t₂.isGradedPure_basePointsRepresentation_iff hh₂ (Nat.cast_nonneg q) hs]
  refine (HopfAlgebra.forall_isPure_zero_basePointsRepresentation_mapDomain_iff_of_isIntegral
    hf.finite.to_isIntegral _).1 (fun V _ _ _ _ ↦ ?_) M
  rw [map_mul, map_pow, map_inv, hμs, ← map_φ,
    ← t₁.isGradedPure_basePointsRepresentation_iff hh₁ (Nat.cast_nonneg q) hs, ← map_N,
    ← algebraicComp_N, ← algebraicComp_r]
  exact (hD.isPure_algebraicComp V).isGradedPure hΦ

/-- **Isogenies preserve and reflect purity.** Let `f : G₂ → G₁` be an isogeny of affine groups of
finite type over a field of characteristic zero. A Weil–Deligne parameter with values in `G₂` is
pure exactly when its image in `G₁` is. The kernel need not be central, and the groups need not be
connected or reductive. -/
theorem isPure_map_iff_of_isIsogeny [Algebra.FiniteType E H₁] (hf : CommHopfAlgCat.IsIsogeny f) :
    (D.map f.hom).IsPure ↔ D.IsPure := by
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.map f.hom⟩
  by_cases hN : D.N = 0
  · -- Without monodromy, purity is weight zero of `φ(Φ)`, which transfers directly.
    have hN₁ : (D.map f.hom).N = 0 := by rw [map_N, hN, map_zero]
    refine isPure_iff_forall_comodule.2 fun M _ _ _ _ ↦
      (WeilDeligneParameter.isPure_iff_of_N_eq_zero (by rw [algebraicComp_N, hN, map_zero])).2
        fun Φ hΦ ↦ ?_
    rw [algebraicComp_r]
    refine (HopfAlgebra.forall_isPure_zero_basePointsRepresentation_mapDomain_iff_of_isIntegral
      hf.finite.to_isIntegral _).1 (fun V _ _ _ _ ↦ ?_) M
    rw [← map_φ, ← algebraicComp_r]
    exact (WeilDeligneParameter.isPure_iff_of_N_eq_zero
      (by rw [algebraicComp_N, hN₁, map_zero])).1 (hD.isPure_algebraicComp V) Φ hΦ
  · exact isPure_iff_forall_comodule.2 fun M _ _ _ _ ↦ WeilDeligneParameter.isPure_iff.2
      fun Φ hΦ ↦ isGradedPure_of_isPure_map hf hD hN hΦ M

end Purity

/-! ### Lifts of parameters -/

section Lift

/-- **Lifting a parameter through an isogeny.** Let `(φ, N)` be a Weil–Deligne parameter with values
in `G₁` for `q > 1` and a nontrivial degree map, and let `φ'` be a lift of `φ` with open kernel
through an isogeny `G₂ → G₁` of affine groups of finite type over a field of characteristic zero.
Then there is a unique parameter with values in `G₂` with underlying homomorphism `φ'` that maps to
`(φ, N)`. -/
theorem existsUnique_map_eq_of_isIsogeny [SeparatelyContinuousMul W] [Algebra.FiniteType E H₁]
    (hf : CommHopfAlgCat.IsIsogeny f) (hq : 1 < q) (hdeg : deg ≠ 1)
    (D : GroupWeilDeligneParameter E W H₁ deg q) (φ' : W →* WithConv (H₂ →ₐ[E] E))
    (hφ' : IsOpen (φ'.ker : Set W)) (hlift : ∀ w, BialgHom.mapDomain f.hom (φ' w) = D.φ w) :
    ∃! D' : GroupWeilDeligneParameter E W H₂ deg q, D'.φ = φ' ∧ D'.map f.hom = D := by
  have : CharZero E := algebraRat.charZero E
  have := hf.finiteType_target
  have hbij := hf.derivationCompLieHom_bijective_of_etaleKernel (B := E)
    hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  obtain ⟨N', hN'⟩ := hbij.surjective D.N
  have hAd (w : W) : Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H₂ E).symm (φ' w)) N' =
        (q : E) ^ (deg w).toAdd • N' := hbij.injective <| by
    rw [map_smul, hN', derivationCompLieHom_apply, derivationComp_adDerivation,
      Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply, hlift,
      ← derivationCompLieHom_apply, hN', D.adDerivation_N]
  -- An element of nonzero degree scales `N'` by a power of `q` that is not a root of unity.
  obtain ⟨w, hw⟩ : ∃ w, deg w ≠ 1 := by
    by_contra! h
    exact hdeg (MonoidHom.ext h)
  have hc : ¬IsOfFinOrder ((q : E) ^ (deg w).toAdd) := fun h ↦ by
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← zpow_natCast, ← zpow_mul] at h
    have h' : (q : ℚ) ^ ((deg w).toAdd * n) = (q : ℚ) ^ (0 : ℤ) :=
      (algebraMap ℚ E).injective (by simpa using h)
    have := zpow_right_injective₀ (by positivity) (by exact_mod_cast hq.ne') h'
    exact hw (toAdd_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by exact_mod_cast hn.ne')))
  let D' : GroupWeilDeligneParameter E W H₂ deg q :=
    { φ := φ'
      isOpen_ker := hφ'
      N := N'
      exists_iterate_N :=
        Derivation.exists_iterate_leftInvariantDerivation_eq_zero_of_adDerivation_eq_smul hc
          (hAd w)
      adDerivation_N := hAd }
  refine ⟨D', ⟨rfl, GroupWeilDeligneParameter.ext
    (MonoidHom.ext fun w ↦ (map_φ f.hom D' w).trans (hlift w)) ?_⟩, ?_⟩
  · rw [map_N, ← derivationCompLieHom_apply]
    exact hN'
  · rintro D'' ⟨rfl, hD''⟩
    refine GroupWeilDeligneParameter.ext rfl (hbij.injective (Eq.trans ?_ hN'.symm))
    rw [derivationCompLieHom_apply, ← map_N, hD'']

/-- **Lifts of pure parameters over a finite extension are geometric.** Let `(φ, N)` be a pure
parameter with values in `G₁` such that the elements of degree `0` have finite image, and let
`ι : W' → W` be a homomorphism that multiplies degrees by `n ≠ 0`, for instance the inclusion of the
Weil group of a finite extension of residue degree `n`. Let both groups contain a geometric
Frobenius lift. If `φ'` is a lift of `φ ∘ ι` through an isogeny `G₂ → G₁` of affine groups of finite
type over a field of characteristic zero, then on every representation of `G₂` the eigenvalues of
every `φ'(w)` are Weil `q ^ n`-numbers of integer weight. No continuity of `ι` or `φ'` is needed. -/
theorem IsPure.isGeometricHom_of_isIsogeny_of_comp [SeparatelyContinuousMul W]
    [Algebra.FiniteType E H₁] {D : GroupWeilDeligneParameter E W H₁ deg q} (hD : D.IsPure)
    (hf : CommHopfAlgCat.IsIsogeny f) (hfin : (D.φ '' (deg.ker : Set W)).Finite)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) {ι : W' →* W} {n : ℕ} (hn : n ≠ 0)
    (hdeg : ∀ w, (deg (ι w)).toAdd = n * (deg' w).toAdd) {Φ' : W'}
    (hΦ' : deg' Φ' = Multiplicative.ofAdd (-1)) {φ' : W' →* WithConv (H₂ →ₐ[E] E)}
    (hlift : ∀ w, BialgHom.mapDomain f.hom (φ' w) = D.φ (ι w)) :
    HopfAlgebra.IsGeometricHom φ' ((q : ℝ) ^ n) := by
  -- For the discrete topology on `W'`, the homomorphism `φ'` underlies a lift of the restriction.
  let _ : TopologicalSpace W' := ⊥
  have : DiscreteTopology W' := ⟨rfl⟩
  have hD' := (isPure_restrict_iff (hι := continuous_of_discreteTopology) (hf := hdeg)
    hfin hΦ hn hΦ').2 hD
  obtain ⟨D', ⟨rfl, hDD'⟩, -⟩ := existsUnique_map_eq_of_isIsogeny hf (hD'.one_lt hΦ')
    (by rintro rfl; exact absurd (congrArg Multiplicative.toAdd hΦ') (by simp))
    (D.restrict ι continuous_of_discreteTopology n hdeg) φ' (isOpen_discrete _)
    fun w ↦ (hlift w).trans (restrict_φ_apply D w).symm
  rw [← Nat.cast_pow]
  refine ((isPure_map_iff_of_isIsogeny hf).1 (hDD' ▸ hD')).isGeometricHom ?_ hΦ'
  -- The kernel of the isogeny on points is finite, so the inertia image stays finite.
  have := BialgHom.finite_ker_mapDomain (K := E) hf.finite
  have hker := Set.toFinite ((BialgHom.mapDomain (A := E) f.hom).ker : Set (WithConv (H₂ →ₐ[E] E)))
  refine Set.Finite.of_finite_fibers (BialgHom.mapDomain f.hom) (hfin.subset ?_) ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨ι w, WeilDeligneParameter.ker_le_comap_ker_of_deg hdeg hw, (hlift w).symm⟩
  · rintro _ ⟨y, -, rfl⟩
    refine (hker.image (y * ·)).subset fun z hz ↦ ⟨y⁻¹ * z, ?_, mul_inv_cancel_left y z⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact hz.2.symm

/-- **Lifts of pure parameters through isogenies are geometric.** Let `(φ, N)` be a pure parameter
with values in `G₁` such that the elements of degree `0` have finite image, and suppose that there
is a geometric Frobenius lift. If `φ'` is a lift of `φ` through an isogeny `G₂ → G₁` of affine
groups of finite type over a field of characteristic zero, then on every representation of `G₂` the
eigenvalues of every `φ'(w)` are Weil `q`-numbers of integer weight. -/
theorem IsPure.isGeometricHom_of_isIsogeny [SeparatelyContinuousMul W] [Algebra.FiniteType E H₁]
    {D : GroupWeilDeligneParameter E W H₁ deg q} (hD : D.IsPure) (hf : CommHopfAlgCat.IsIsogeny f)
    (hfin : (D.φ '' (deg.ker : Set W)).Finite) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    {φ' : W →* WithConv (H₂ →ₐ[E] E)} (hlift : ∀ w, BialgHom.mapDomain f.hom (φ' w) = D.φ w) :
    HopfAlgebra.IsGeometricHom φ' (q : ℝ) := by
  simpa using hD.isGeometricHom_of_isIsogeny_of_comp hf hfin hΦ (ι := MonoidHom.id W) one_ne_zero
    (by simp) hΦ hlift

end Lift

end GroupWeilDeligneParameter

end TauCeti
