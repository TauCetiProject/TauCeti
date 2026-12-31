/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.EssentiallyTempered
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Restriction
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Sl2Triple
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.IntegralEigenvalue
import TauCeti.Algebra.AlgebraicGroup.Representation.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Intertwining
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Pure
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.OrderOfElement.InfiniteOrder
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Langlands.ArthurHom.Isogeny
import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Sl2Triple

/-!
# Pure and essentially tempered Weil–Deligne parameters under isogenies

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
lifts uniquely (`TauCeti.GroupWeilDeligneParameter.existsUnique_map_eq_of_isIsogeny`), and for this
the groups need not be of finite type. So if
`(φ, N)` is a pure parameter with values in `G₁` and finite inertia image, every lift of `φ` to
`G₂`, defined on `W` or on the Weil group of a finite extension, is geometric: on every
representation of `G₂` its eigenvalues are Weil numbers of integer weight.

Essential temperedness at an embedding `ι : E → ℂ` is likewise preserved and reflected by isogenies
(`TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_map_iff_of_isIsogeny`): the homomorphism
from `W × SL₂` with which a parameter is associated lifts to `G₂`, and the adjoint representations
of `G₂` and `G₁` agree.

## Main results

* `TauCeti.GroupWeilDeligneParameter.isPure_map_iff_of_isIsogeny`: isogenies preserve and reflect
  purity.
* `TauCeti.GroupWeilDeligneParameter.isEssentiallyTempered_map_iff_of_isIsogeny`: isogenies
  preserve and reflect essential temperedness at `ι`.
* `TauCeti.GroupWeilDeligneParameter.existsUnique_map_eq_of_isIsogeny`: for `q ≠ 1` and a
  nontrivial degree map, a lift of the homomorphism `φ` with open kernel through an isogeny extends
  uniquely to a lift of the parameter.
* `TauCeti.GroupWeilDeligneParameter.IsPure.isGeometricHom_of_isIsogeny` and
  `TauCeti.GroupWeilDeligneParameter.IsPure.isGeometricHom_of_isIsogeny_of_comp`: lifts of pure
  parameters through isogenies are geometric, also after restriction to a finite extension.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, proof of Theorem 5.4 and footnote 6.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
-/

public section

open CategoryTheory Module TauCeti TauCeti.Cocharacter TauCeti.Langlands WithConv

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
  -- The number `q` has weight `2` relative to `q`, so weight `1` relative to `q ^ 2`.
  have hs : IsWeilNumber ((q : ℝ) ^ 2) 1 (s : E) :=
    (isWeilNumber_pow_left_iff two_ne_zero (Nat.cast_nonneg q)).2 <| by
      simpa [s] using isWeilNumber_ratCast (K := E) (q := (q : ℚ)) (by exact_mod_cast hq)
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

/-! ### Essential temperedness -/

section EssentiallyTempered

attribute [local instance] Derivation.adjointComodule

omit [Algebra ℚ E] in
/-- **Isogenies preserve and reflect essential temperedness.** Let `f : G₂ → G₁` be an isogeny of
affine groups of finite type. A Weil–Deligne parameter with values in `G₂` is essentially tempered
at `ι` exactly when its image in `G₁` is. The kernel of `f` need not be central. -/
theorem isEssentiallyTempered_map_iff_of_isIsogeny [SeparatelyContinuousMul W]
    [Algebra.FiniteType E H₁] [Module.Finite E (Bialgebra.CotangentSpace E H₂)] {ι : E →+* ℂ}
    {D : GroupWeilDeligneParameter E W H₂ deg q} (hf : CommHopfAlgCat.IsIsogeny f) :
    (D.map f.hom).IsEssentiallyTempered ι ↔ D.IsEssentiallyTempered ι := by
  have := ι.charZero
  have hbij := hf.dualCotangentMap_bijective_of_charZero
  -- The isogeny identifies the adjoint representations.
  have hAd (ψ : ArthurHom W H₂) :
      Representation.IsIotaBounded ι ((Comodule.basePointsRepresentation (H := H₂)
        (Dual E (Bialgebra.CotangentSpace E H₂))).comp ψ.weil) ↔
      Representation.IsIotaBounded ι ((Comodule.basePointsRepresentation (H := H₁)
        (Dual E (Bialgebra.CotangentSpace E H₁))).comp (ψ.map f).weil) := by
    have hu : ⇑(f.hom.dualCotangentIntertwiner.res ψ.weil) = Derivation.dualCotangentMap f.hom :=
      (Representation.IntertwiningMap.coe_res _ _).trans
        (funext f.hom.dualCotangentIntertwiner_apply)
    rw [ArthurHom.weil_map, ← MonoidHom.comp_assoc]
    exact ⟨fun h ↦ h.of_surjective _ (hu ▸ hbij.surjective),
      fun h ↦ h.of_injective _ (hu ▸ hbij.injective)⟩
  simp only [isEssentiallyTempered_iff_exists]
  constructor
  · rintro ⟨ψ, χ, hχ, hψ, hD, hb⟩
    obtain ⟨ψ', ⟨rfl, hφ⟩, -⟩ := ψ.existsUnique_map_eq_of_isIsogeny hf χ D.φ <| by
      rw [← ofArthurHom_φ ψ χ hχ hψ, ← hD]
      exact (MonoidHom.ext fun w ↦ map_φ f.hom D w).symm
    refine ⟨ψ', χ, hχ, hφ ▸ D.isOpen_ker, GroupWeilDeligneParameter.ext
      (hφ.symm.trans (ofArthurHom_φ ..).symm) ?_, (hAd ψ').2 hb⟩
    refine (hf.derivationCompLieHom_bijective_of_etaleKernel (B := E)
      hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero).injective ?_
    rw [derivationCompLieHom_apply, derivationCompLieHom_apply, ← map_N, hD, ofArthurHom_N,
      ofArthurHom_N, ArthurHom.nilpotent_map]
  · rintro ⟨ψ, χ, hχ, hψ, rfl, hb⟩
    exact ⟨ψ.map f, χ, hχ, _, map_ofArthurHom ψ χ hχ hψ f, (hAd ψ).1 hb⟩

end EssentiallyTempered

/-! ### Lifts of parameters -/

section Lift

/-- **Lifting a parameter through an isogeny.** Let `(φ, N)` be a Weil–Deligne parameter with values
in `G₁` for `q ≠ 1` and a nontrivial degree map, and let `φ'` be a lift of `φ` with open kernel
through an isogeny `G₂ → G₁` of affine groups over a field of characteristic zero. Then there is a
unique parameter with values in `G₂` with underlying homomorphism `φ'` that maps to `(φ, N)`. The
groups need not be of finite type. -/
theorem existsUnique_map_eq_of_isIsogeny [SeparatelyContinuousMul W]
    (hf : CommHopfAlgCat.IsIsogeny f) (hq : q ≠ 1) (hdeg : deg ≠ 1)
    (D : GroupWeilDeligneParameter E W H₁ deg q) (φ' : W →* WithConv (H₂ →ₐ[E] E))
    (hφ' : IsOpen (φ'.ker : Set W)) (hlift : ∀ w, BialgHom.mapDomain f.hom (φ' w) = D.φ w) :
    ∃! D' : GroupWeilDeligneParameter E W H₂ deg q, D'.φ = φ' ∧ D'.map f.hom = D := by
  have : CharZero E := algebraRat.charZero E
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
  have hc : ¬IsOfFinOrder ((q : E) ^ (deg w).toAdd) := by simp [hq, hw]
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
  obtain ⟨D', ⟨rfl, hDD'⟩, -⟩ := existsUnique_map_eq_of_isIsogeny hf (hD'.one_lt hΦ').ne'
    (by rintro rfl; exact absurd (congrArg Multiplicative.toAdd hΦ') (by simp))
    (D.restrict ι continuous_of_discreteTopology n hdeg) φ' (isOpen_discrete _)
    fun w ↦ (hlift w).trans (restrict_φ_apply D w).symm
  rw [← Nat.cast_pow]
  refine ((isPure_map_iff_of_isIsogeny hf).1 (hDD' ▸ hD')).isGeometricHom ?_ hΦ'
  -- The kernel of the isogeny on points is finite, so the inertia image stays finite.
  have := BialgHom.finite_ker_mapDomain (K := E) hf.finite
  refine (hfin.preimage' fun b _ ↦
    Set.finite_coe_iff.1 ((BialgHom.mapDomain (A := E) f.hom).finite_fiber b)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨ι w, WeilDeligneParameter.ker_le_comap_ker_of_deg hdeg hw, (hlift w).symm⟩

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
