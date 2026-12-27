/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.RepresentationTheory.WeilDeligne.Local.CocycleExponential
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.FGContinuous
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.FiniteWildRamification
import TauCeti.NumberTheory.Padics.FGContinuous
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Module.FGContinuous.Compacts

/-!
# Grothendieck's monodromy theorem for crossed cocycles of the Weil group

Let `K` be a nonarchimedean local field, with Weil group `W_K` and inertia group `I_K`, and let `ℓ`
be a prime different from the residue characteristic. Let `G = Spec H` be an affine group of finite
type over a field `k` of characteristic zero. Let `W_K` act on `G` through a homomorphism
`η : W_K → Q` with open kernel to a finite group `Q`, and let `Λ` be a commutative algebra over `k`
and over `ℚ_ℓ`. Let `t : I_K → ℤ_ℓ` be the tame coordinate of inertia for an isomorphism
`T : ℤ_ℓ(1) ≃ ℤ_ℓ`.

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
positive power of `c τ` has a logarithm `z`. Since `t τ ≠ 0`, this determines `N`: if `z` is the
logarithm of `(c τ) ^ m` for `m > 0`, then `N = (m * t τ)⁻¹ • z`
(`TauCeti.exists_openSubgroup_forall_eq_nilpotentConeExp_smul_of_mul_eq_pow_mul`).

## Main results

* `TauCeti.CrossedCocycle.exists_hasExpMonodromy_iff_forall_fgContinuous`: **the monodromy
  theorem**, that is, the equivalence above.
* `TauCeti.CrossedCocycle.HasExpMonodromy.fgContinuous_inertia` and
  `TauCeti.CrossedCocycle.exists_hasExpMonodromy_of_forall_fgContinuous`: the two directions, each
  under weaker hypotheses on the action.

The formula for `N` in terms of a logarithm is
`TauCeti.CrossedCocycle.HasExpMonodromy.eq_smul_of_apply_eq_nilpotentConeExp`.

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

variable {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1) {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} {Λ : Type*} [CommRing Λ] [Algebra k Λ] [Algebra ℚ_[ℓ] Λ]

/-- **A crossed cocycle with exponential monodromy is continuous on inertia**: its coordinates are
FG-continuous over `ℚ_ℓ`. The Weil group acts on `G` through a homomorphism `η` to a monoid `Q`,
which need not be finite, and `η` need not be continuous. -/
theorem HasExpMonodromy.fgContinuous_inertia [Module.Finite k (Bialgebra.CotangentSpace k H)]
    {Q : Type*} [Monoid Q] {ρ : Q →* Aut H} {η : WeilGroup K →* Q}
    {c : CrossedCocycle ((pointsAction ρ Λ).comp η)}
    {N : Λ ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}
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
    simpa only [← AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_apply] using
      (ℛ k h).convMul_apply (toConv (c (inertiaToWeil K σ)).ofConv.toLinearMap)
        (toConv y.ofConv.toLinearMap)
  simp only [map_mul, c.apply_mul, hx, hU _ (Subtype.property _)]
  refine .sum fun i _ ↦ (FGContinuous.const _).mul ?_
  simpa using fgContinuous_nilpotentConeExp_smul_apply hN ht
    (((ρ (η (inertiaToWeil K σ)))⁻¹).asIso.hom.hom ((ℛ k h).right i))

variable {Q : Type*} [Group Q] [Finite Q] {η : WeilGroup K →* Q} [Algebra.FiniteType k H]

/-- **Grothendieck's monodromy theorem for crossed cocycles.** Let `G` be an affine group of finite
type over a field `k` of characteristic zero, and let `Λ` be a commutative algebra over `k` and over
`ℚ_ℓ`. Let the Weil group act on the group `G(Λ)` through a homomorphism `η` with open kernel to a
finite group; the action need not come from an action on `G`. A crossed cocycle of the Weil group in
`G(Λ)` whose coordinates are FG-continuous on inertia has exponential monodromy for the tame
coordinate. -/
theorem exists_hasExpMonodromy_of_forall_fgContinuous {β : Q →* MulAut (WithConv (H →ₐ[k] Λ))}
    {c : CrossedCocycle (β.comp η)} (hη : IsOpen (η.ker : Set (WeilGroup K)))
    (hc : ∀ h : H,
      FGContinuous ℚ_[ℓ] fun σ : inertiaSubgroup K ↦ (c (inertiaToWeil K σ)).ofConv h) :
    ∃ N, c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  let : Algebra ℤ_[ℓ] Λ := Algebra.compHom Λ (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] Λ := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨J, hJ⟩ :=
    exists_openSubgroup_inertia_forall_apply_eq_one_of_inertiaPadicTameCharacter_eq_one hℓ
      hη fun h ↦ fgContinuous_padicInt_iff_padic.2 (hc h)
  simp only [← inertiaTameCoordinate_eq_one_iff hℓ T] at hJ
  obtain ⟨τ, hτ, ht, F, q, hq, hF⟩ := exists_mul_eq_pow_mul_of_openSubgroup_inertia hℓ T
    fun σ hσ ↦ (hJ σ hσ).2
  -- The restriction of `c` to `J` is a homomorphism `f`, with the values of `c` by definition.
  let f : J →* WithConv (H →ₐ[k] Λ) := MonoidHom.mk' (fun σ ↦ c (inertiaToWeil K σ))
    fun σ σ' ↦ by simp [c.apply_mul, (hJ σ σ.property).1]
  obtain ⟨N, hN, U, hU⟩ :=
    exists_openSubgroup_forall_eq_nilpotentConeExp_smul_of_mul_eq_pow_mul (f := f) (g₀ := ⟨τ, hτ⟩)
      (t := (inertiaTameCoordinate K hℓ T).comp ⟨J.toSubgroup.subtype, continuous_subtypeVal⟩)
      (fun h ↦ (hc h).comp continuous_subtypeVal)
      (fun σ hσ ↦ MonoidHom.mem_ker.2 ((hJ σ σ.property).2 (MonoidHom.mem_ker.1 hσ))) ht hq.ne' hF
  exact ⟨N, (hasExpMonodromy_weilTameCoordinate_iff hℓ T hΦ).2
    ⟨hN, (J.toSubgroup.subtype.exists_openSubgroup_forall_iff continuous_subtypeVal
      J.isOpen.isOpenMap_subtypeVal).2 ⟨U, hU⟩⟩⟩

/-- **A crossed cocycle has exponential monodromy exactly when it is continuous on inertia.** Let
`G` be an affine group of finite type over a field `k` of characteristic zero, on which the Weil
group acts through a homomorphism `η` with open kernel to a finite group, and let `Λ` be a
commutative algebra over `k` and over `ℚ_ℓ`. A crossed cocycle `c` of the Weil group in `G(Λ)` is of
the form `exp (t σ • N)` on an open subgroup of inertia, for a point `N` of the nilpotent cone, if
and only if `σ ↦ c σ h` is FG-continuous over `ℚ_ℓ` on inertia for each function `h` on `G`.

The group `Q` has to be finite: for the scaling action of `W_K` on the additive group through the
degree, the tame coordinate of the Weil group is a continuous crossed cocycle, but the nilpotent
cone is the origin. -/
theorem exists_hasExpMonodromy_iff_forall_fgContinuous {ρ : Q →* Aut H}
    {c : CrossedCocycle ((pointsAction ρ Λ).comp η)} (hη : IsOpen (η.ker : Set (WeilGroup K))) :
    (∃ N, c.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N) ↔
      ∀ h : H, FGContinuous ℚ_[ℓ] fun σ : inertiaSubgroup K ↦
        (c (inertiaToWeil K σ)).ofConv h :=
  ⟨fun ⟨_, hc⟩ ↦ hc.fgContinuous_inertia hℓ T hΦ,
    exists_hasExpMonodromy_of_forall_fgContinuous hℓ T hΦ hη⟩

end CrossedCocycle

end TauCeti
