/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.RepresentationTheory.WeilDeligne.Local.CocycleExponential
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.FGContinuous
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.FiniteWildRamification
import TauCeti.NumberTheory.Padics.FGContinuous
import TauCeti.Topology.Algebra.Module.FGContinuous.Compacts

/-!
# Grothendieck's monodromy theorem for crossed cocycles of the Weil group

Let `K` be a nonarchimedean local field, with Weil group `W_K` and inertia group `I_K`, and let `ℓ`
be a prime different from the residue characteristic. Let `G = Spec H` be an affine group of finite
type over a field `k` of characteristic zero. Let `W_K` act on `G` through a continuous homomorphism
`η : W_K → Q` to a finite group `Q`, and let `Λ` be a commutative algebra over `k` and over `ℚ_ℓ`.
Let `t : I_K → ℤ_ℓ` be the tame coordinate of inertia for an isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ`.

This file shows that a crossed cocycle `c` of `W_K` with values in `G(Λ)` is continuous on inertia,
in the sense that `σ ↦ c σ h` is FG-continuous over `ℚ_ℓ` for each function `h` on `G`, if and only
if there is a `Λ`-point `N` of the nilpotent cone with `c σ = exp (t σ • N)` on an open subgroup of
inertia. The first condition is the continuity of Fargues and Scholze. The algebra `Λ` carries no
topology, and it can have nilpotent elements. For `G = GL_n` and coefficients in a normed extension
of `ℚ_ℓ`, compare `TauCeti.exists_hasExpMonodromy_weilGroup_iff`.

The proof has three steps. The kernel of `t` has pro-order prime to `ℓ`, so `c` is trivial on the
intersection of this kernel with an open subgroup `J` of inertia. Let `ψ` be a power of a Frobenius
element that acts trivially on `G`. Conjugation by `ψ` multiplies `t` by a power `q > 1` of the
order of the residue field, so `c τ` is conjugate to `(c τ) ^ q` for `τ ∈ J` near `1`. Hence a
positive power of `c τ` has a logarithm, and this determines `N`
(`TauCeti.exists_openSubgroup_forall_eq_nilpotentConeExp_smul_of_mul_eq_pow_mul`).

## Main results

* `TauCeti.CrossedCocycle.exists_hasExpMonodromy_iff_forall_fgContinuous`: **the monodromy
  theorem**, that is, the equivalence above.
* `TauCeti.CrossedCocycle.HasExpMonodromy.eq_smul_of_apply_eq_nilpotentConeExp`: if `σ ∈ I_K` acts
  trivially on `G(Λ)` and `c σ = exp z`, then `z = t σ • N`. So `N` can be computed from the
  logarithm of `c (τ ^ m)` for each `m` for which it exists, and the result does not depend on `m`
  and `τ`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.2.5 and the construction before it.
* X. Zhu, *Coherent sheaves on the stack of Langlands parameters*, arXiv:2008.02998, §3.1.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* J.-P. Serre, J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968), appendix.
-/

public section

noncomputable section

open CategoryTheory Coalgebra WithConv
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti

open ClassFieldTheory GaloisRep PadicTateTwist _root_.TauCeti.CommHopfAlgCat

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])

namespace CrossedCocycle

/-- **Frobenius conjugation on the values of a crossed cocycle.** Let `c` be a crossed cocycle of
`W_K` in a group `G`, for an action through a homomorphism `η` to a finite group. Let `J` be an open
subgroup of inertia, and let `c` be trivial on the elements of `J` with tame coordinate zero. Then
`J` contains an element `τ` with nonzero tame coordinate such that `c τ` is conjugate to
`(c τ) ^ q` for some `q > 1`. -/
theorem exists_mul_eq_pow_mul_of_openSubgroup_inertia {Q G : Type*} [Group Q] [Finite Q]
    [Group G] {β : Q →* MulAut G} {η : WeilGroup K →* Q} {c : CrossedCocycle (β.comp η)}
    {J : OpenSubgroup (inertiaSubgroup K)}
    (hc : ∀ σ ∈ J, inertiaTameCoordinate K hℓ T σ = 1 → c (inertiaToWeil K σ) = 1) :
    ∃ τ ∈ J, inertiaTameCoordinate K hℓ T τ ≠ 1 ∧ ∃ (F : G) (q : ℕ), 1 < q ∧
      F * c (inertiaToWeil K τ) = c (inertiaToWeil K τ) ^ q * F := by
  obtain ⟨Φ, hΦ⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  have hΦ : weilDegree K Φ = .ofAdd 1 := weilDegree_eq_ofAdd_one_iff.2 hΦ
  -- The `m`-th powers act trivially on `G`.
  set m := Nat.card Q
  have hm : m ≠ 0 := Nat.card_pos.ne'
  have hβ (w : WeilGroup K) : β (η (w ^ m)) = 1 := by simp [m]
  have hq : 1 < Nat.card 𝓀[K] ^ m := Nat.one_lt_pow hm Finite.one_lt_card
  let κ := MulAut.conjNormal (H := inertiaSubgroup K) (weilToAbsolute K (Φ ^ m))
  obtain ⟨σ, hσ, hσ0⟩ := exists_toAdd_inertiaTameCoordinate_ne_zero hℓ T
    (J := J.toSubgroup ⊓ J.toSubgroup.comap κ.toMonoidHom) (J.isOpen.inter
      (J.isOpen.preimage (ContinuousAut.continuous_mulAut_conjNormal (weilToAbsolute K (Φ ^ m)))))
  obtain ⟨τ, hτσ⟩ : ∃ τ, τ = σ ^ m := ⟨_, rfl⟩
  have hτ : τ ∈ J := hτσ ▸ pow_mem hσ.1 m
  have hκσ : κ σ ∈ J := hσ.2
  have hκτ : κ τ ∈ J := by simpa only [hτσ, map_pow] using pow_mem hκσ m
  have hβτ : β (η (inertiaToWeil K τ)) = 1 := by rw [hτσ, map_pow, hβ]
  have hβκτ : β (η (inertiaToWeil K (κ τ))) = 1 := by rw [hτσ, map_pow, map_pow, hβ]
  have ht : inertiaTameCoordinate K hℓ T (κ τ * (τ ^ (Nat.card 𝓀[K] ^ m))⁻¹) = 1 := by
    have h : ((inertiaTameCoordinate K hℓ T (κ τ)).toAdd : ℚ_[ℓ]) =
        ((Nat.card 𝓀[K] ^ m : ℕ) : ℚ_[ℓ]) * (inertiaTameCoordinate K hℓ T τ).toAdd := by
      rw [toAdd_inertiaTameCoordinate_conjNormal, PadicInt.coe_mul,
        coe_localCyclotomicCharacter_weilToAbsolute hℓ, map_pow, hΦ]
      simp
    rw [map_mul, map_inv, map_pow, mul_inv_eq_one]
    refine Multiplicative.toAdd.injective (PadicInt.ext ?_)
    rw [h, toAdd_pow, nsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast]
  have hconj : Φ ^ m * inertiaToWeil K τ = inertiaToWeil K (κ τ) * Φ ^ m :=
    injective_weilToAbsolute K <| by
      simp only [κ, map_mul, weilToAbsolute_inertiaToWeil, MulAut.conjNormal_apply,
        inv_mul_cancel_right]
  refine ⟨τ, hτ, fun h ↦ hσ0 (by simpa [hτσ, hm] using h), c (Φ ^ m), _, hq, ?_⟩
  have hmul {w : WeilGroup K} (hw : β (η w) = 1) (w' : WeilGroup K) : c (w * w') = c w * c w' := by
    simp [c.apply_mul, hw]
  have hu := hc _ (mul_mem hκτ (inv_mem (pow_mem hτ _))) ht
  rw [map_mul, map_inv, c.apply_mul_inv_eq_one_iff (by simp [hβκτ, hβτ]), map_pow,
    c.apply_pow_of_eq_one hβτ] at hu
  rw [← hmul (hβ Φ), hconj, hmul hβκτ, hu]

variable {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1) {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} {Λ : Type*} [CommRing Λ] [Algebra k Λ] [Algebra ℚ_[ℓ] Λ]
  {Q : Type*} [Group Q] [TopologicalSpace Q] {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q}
  {c : CrossedCocycle ((pointsAction ρ Λ).comp (η : WeilGroup K →* Q))}

section Finite

variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}

/-- **The monodromy is a rescaled logarithm.** Let the crossed cocycle `c` have exponential
monodromy `N`. If `σ ∈ I_K` acts trivially on `G(Λ)` and `c σ = exp z` for a point `z` of the
nilpotent cone, then `z = t σ • N` for the tame coordinate `t` of inertia. For an element `τ` that
acts trivially with `t τ ≠ 0`, this gives `N = (m * t τ)⁻¹ • log (c (τ ^ m))` for all `m > 0` for
which the logarithm exists, so the right-hand side does not depend on `m`. An element that acts
trivially on `G` acts trivially on `G(Λ)`, by `TauCeti.CommHopfAlgCat.ker_le_ker_pointsAction`. -/
theorem HasExpMonodromy.eq_smul_of_apply_eq_nilpotentConeExp
    (hc : c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N)
    {σ : inertiaSubgroup K} (hσ : pointsAction ρ Λ (η (inertiaToWeil K σ)) = 1)
    {z : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)} (hz : z ∈ nilpotentConePoints k H Λ)
    (h : c (inertiaToWeil K σ) = nilpotentConeExp z hz) :
    z = algebraMap ℚ_[ℓ] Λ (inertiaTameCoordinate K hℓ T σ).toAdd • N := by
  obtain ⟨hN, U, hU⟩ := (hasExpMonodromy_weilTameCoordinate_iff hℓ T hΦ).1 hc
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have : Finite (inertiaSubgroup K ⧸ U.toSubgroup) :=
    U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  -- Compare the two exponentials at a power of `σ` in `U`.
  obtain ⟨n, hn, -, hσn⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero U.toSubgroup.index_ne_zero_of_finite σ
  have h' := hU _ hσn
  rw [map_pow, c.apply_pow_of_eq_one (by simp [hσ]), h, ← nilpotentConeExp_nsmul,
    nilpotentConeExp_inj, map_pow, toAdd_pow, nsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast,
    map_mul, map_natCast, mul_smul, ← Nat.cast_smul_eq_nsmul Λ] at h'
  exact (isUnit_natCast_of_ne_zero (A := Λ) k hn.ne').smul_left_cancel.1 h'

/-- **A crossed cocycle with exponential monodromy is continuous on inertia**: its coordinates are
FG-continuous over `ℚ_ℓ`. The group `Q` need not be finite or discrete here. -/
theorem HasExpMonodromy.fgContinuous_inertia
    (hc : c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N)
    (h : H) :
    FGContinuous ℚ_[ℓ] fun σ : inertiaSubgroup K ↦ (c (inertiaToWeil K σ)).ofConv h := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  obtain ⟨hN, U, hU⟩ := (hasExpMonodromy_weilTameCoordinate_iff hℓ T hΦ).1 hc
  have ht : FGContinuous ℚ_[ℓ] fun u : U ↦
      algebraMap ℚ_[ℓ] Λ (inertiaTameCoordinate K hℓ T u).toAdd :=
    .of_continuous (continuous_subtypeVal.comp (continuous_toAdd.comp
      ((inertiaTameCoordinate K hℓ T).continuous.comp continuous_subtypeVal)))
        (Algebra.linearMap _ Λ)
  -- On a coset `σ U`, the cocycle is the product of `c σ` and the family `η σ • exp (t u • N)`.
  refine fgContinuousOnCompacts_iff_fgContinuous.1
    ((fgContinuousOnCompacts_iff_openSubgroup U).2 fun σ ↦ FGContinuous.fgContinuousOnCompacts ?_)
  have hx (y : WithConv (H →ₐ[k] Λ)) : (c (inertiaToWeil K σ) * y).ofConv h =
      ∑ i ∈ (ℛ k h).index,
        (c (inertiaToWeil K σ)).ofConv ((ℛ k h).left i) * y.ofConv ((ℛ k h).right i) := by
    rw [AlgHom.convMul_apply, ← (ℛ k h).eq]
    simp
  simp only [map_mul, c.apply_mul, hx, hU _ (Subtype.property _)]
  refine .sum fun i _ ↦ (FGContinuous.const _).mul ?_
  simpa using fgContinuous_nilpotentConeExp_smul_apply hN ht
    (((ρ (η (inertiaToWeil K σ)))⁻¹).asIso.hom.hom ((ℛ k h).right i))

end Finite

/-- **Grothendieck's monodromy theorem for crossed cocycles.** Let `G` be an affine group of finite
type over a field `k` of characteristic zero, on which the Weil group acts through a finite group,
and let `Λ` be a commutative algebra over `k` and over `ℚ_ℓ`. A crossed cocycle of the Weil group in
`G(Λ)` whose coordinates are FG-continuous on inertia has exponential monodromy for the tame
coordinate. -/
theorem exists_hasExpMonodromy_of_forall_fgContinuous [Finite Q] [DiscreteTopology Q]
    [Algebra.FiniteType k H]
    (hc : ∀ h : H,
      FGContinuous ℚ_[ℓ] fun σ : inertiaSubgroup K ↦ (c (inertiaToWeil K σ)).ofConv h) :
    ∃ N, c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  let : Algebra ℤ_[ℓ] Λ := Algebra.compHom Λ (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] Λ := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨J, hJ⟩ := exists_openSubgroup_inertia_forall_apply_eq_one hℓ
    fun h ↦ fgContinuous_padicInt_iff_padic.2 (hc h)
  simp only [← inertiaTameCoordinate_eq_one_iff hℓ T] at hJ
  obtain ⟨τ, hτ, ht, F, q, hq, hF⟩ := exists_mul_eq_pow_mul_of_openSubgroup_inertia hℓ T
    (η := (η : WeilGroup K →* Q)) fun σ hσ ↦ (hJ σ hσ).2
  have : CompactSpace J := isCompact_iff_compactSpace.1 J.isClosed.isCompact
  -- The restriction of `c` to `J` is a homomorphism.
  let f : J →* WithConv (H →ₐ[k] Λ) := MonoidHom.mk' (fun σ ↦ c (inertiaToWeil K σ))
    fun σ σ' ↦ by simp [c.apply_mul, (hJ σ σ.property).1]
  obtain ⟨N, hN, U, hU⟩ :=
    exists_openSubgroup_forall_eq_nilpotentConeExp_smul_of_mul_eq_pow_mul (f := f) (g₀ := ⟨τ, hτ⟩)
      (t := (inertiaTameCoordinate K hℓ T).comp ⟨J.toSubgroup.subtype, continuous_subtypeVal⟩)
      (fun h ↦ (hc h).comp continuous_subtypeVal) (fun σ hσ ↦ (hJ σ σ.property).2 hσ) ht hq.ne' hF
  refine ⟨N, (hasExpMonodromy_weilTameCoordinate_iff hℓ T hΦ).2
    ⟨hN, ⟨U.toSubgroup.map J.toSubgroup.subtype, J.isOpen.isOpenMap_subtypeVal _ U.isOpen⟩, ?_⟩⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact hU σ hσ

/-- **A crossed cocycle has exponential monodromy exactly when it is continuous on inertia.** Let
`G` be an affine group of finite type over a field `k` of characteristic zero, on which the Weil
group acts through a finite group, and let `Λ` be a commutative algebra over `k` and over `ℚ_ℓ`. A
crossed cocycle `c` of the Weil group in `G(Λ)` is of the form `exp (t σ • N)` on an open subgroup
of inertia, for a point `N` of the nilpotent cone, if and only if `σ ↦ c σ h` is FG-continuous over
`ℚ_ℓ` on inertia for each function `h` on `G`.

The group `Q` has to be finite: for the scaling action of `W_K` on the additive group through the
degree, the tame coordinate of the Weil group is a continuous crossed cocycle, but the nilpotent
cone is the origin. -/
theorem exists_hasExpMonodromy_iff_forall_fgContinuous [Finite Q] [DiscreteTopology Q]
    [Algebra.FiniteType k H] :
    (∃ N, c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N) ↔
      ∀ h : H, FGContinuous ℚ_[ℓ] fun σ : inertiaSubgroup K ↦
        (c (inertiaToWeil K σ)).ofConv h :=
  ⟨fun ⟨_, hc⟩ ↦ hc.fgContinuous_inertia hℓ T hΦ,
    exists_hasExpMonodromy_of_forall_fgContinuous hℓ T hΦ⟩

end CrossedCocycle

end TauCeti
