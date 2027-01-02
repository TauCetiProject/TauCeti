/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Algebra homomorphisms and geometric points

Let `R` be a commutative ring. A homomorphism `H → O` of `R`-algebras, with `O` commutative, gives a
map from the `k`-valued points of `O` to those of `H` for every algebraically closed field `k`. If
`O` is reduced, these maps determine the homomorphism.

Conversely, let `O` be a domain and let `φ` be a family of maps on points over algebraically closed
fields. It need not be natural in the field. Suppose instead that `φ` is *locally liftable*: for
every point `p` of `O` over a local ring `A` there is a point `q` of `H` over `A` such that `φ`
sends each specialization of `p` to the same specialization of `q`. Then `φ` comes from a unique
homomorphism `H → O`.

The image of the generic point is a point `y` of `H` over an algebraic closure of the fraction
field `K` of `O`. Local liftability at the localization `O_𝔪` shows that `y` has coordinates in
`O_𝔪 ⊆ K`, for every maximal ideal `𝔪`. A domain is the intersection of these localizations, so `y`
has coordinates in `O`. Local liftability at the localization at the kernel of a point `O → k` then
shows that the homomorphism `y` induces `φ` at that point.

## Main results

* `AlgHom.ext_of_forall_isAlgClosed`: homomorphisms into a reduced ring that agree on the points
  over all algebraically closed fields are equal.
* `AlgHom.exists_isAlgClosed_comp_eq`: a point over an algebraically closed field in any universe
  comes from a point over an algebraically closed field in the universe of the algebra.
* `TauCeti.existsUnique_algHom_of_forall_isAlgClosed`: a locally liftable family of maps on
  geometric points is induced by a unique homomorphism.

## References

* H. Matsumura, *Commutative Ring Theory*, Theorem 4.7, for a domain as the intersection of its
  localizations at maximal ideals.
-/

public section

universe u v w

/-- **Algebra homomorphisms into a reduced ring are determined on geometric points**: they are equal
if they agree after every homomorphism to an algebraically closed field. -/
theorem AlgHom.ext_of_forall_isAlgClosed {R : Type v} {S : Type u} {H : Type w} [CommRing R]
    [CommRing S] [IsReduced S] [Algebra R S] [Semiring H] [Algebra R H] {f g : H →ₐ[R] S}
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (p : S →ₐ[R] k),
      p.comp f = p.comp g) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  rw [← sub_eq_zero, ← isNilpotent_iff_eq_zero, nilpotent_iff_mem_prime]
  intro P hP
  rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, sub_eq_zero]
  apply (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField)).injective
  exact DFunLike.congr_fun (h _ ((IsScalarTower.toAlgHom R P.ResidueField _).comp
    (IsScalarTower.toAlgHom R S P.ResidueField))) x

/-- A point of an `R`-algebra `H` over an algebraically closed field comes from a point over an
algebraically closed field in the universe of `H`. -/
theorem AlgHom.exists_isAlgClosed_comp_eq {R : Type v} {H : Type u} {F : Type w} [CommRing R]
    [CommRing H] [Algebra R H] [Field F] [IsAlgClosed F] [Algebra R F] (g : H →ₐ[R] F) :
    ∃ (E : Type u) (_ : Field E) (_ : IsAlgClosed E) (_ : Algebra R E) (x : H →ₐ[R] E)
      (θ : E →ₐ[R] F), θ.comp x = g := by
  -- Take an algebraic closure of the residue field of `H` at the kernel of the point.
  let 𝔭 := RingHom.ker (g : H →+* F)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  let _ : Algebra 𝔭.ResidueField F := g.residueEmbedding.toRingHom.toAlgebra
  have : IsScalarTower R 𝔭.ResidueField F := .of_algHom g.residueEmbedding
  let φ : AlgebraicClosure 𝔭.ResidueField →ₐ[𝔭.ResidueField] F := IsAlgClosed.lift
  have hφ : (φ.restrictScalars R).comp (IsScalarTower.toAlgHom R 𝔭.ResidueField _) =
      g.residueEmbedding := AlgHom.ext fun y ↦ by
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.toAlgHom_apply, φ.commutes,
      AlgHom.algebraMap_toAlgebra_apply]
  exact ⟨_, inferInstance, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom R 𝔭.ResidueField _).comp (IsScalarTower.toAlgHom R H _),
    φ.restrictScalars R, by rw [← AlgHom.comp_assoc, hφ, g.residueEmbedding_comp]⟩

namespace TauCeti

/-- The value of a locally liftable family at the geometric generic point is regular at every prime
`P`, and specializes correctly along every homomorphism from the localization at `P`. -/
private theorem exists_algHom_localization_atPrime {R : Type v} {O : Type u} {H : Type w}
    [CommRing R] [CommRing O] [IsDomain O] [Algebra R O] [Semiring H] [Algebra R H]
    (φ : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k], (O →ₐ[R] k) → (H →ₐ[R] k))
    (hφ : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] (p : O →ₐ[R] A),
      ∃ q : H →ₐ[R] A, ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (g : A →ₐ[R] k),
        φ k (g.comp p) = g.comp q) (P : Ideal O) [P.IsPrime] :
    ∃ q : H →ₐ[R] Localization.AtPrime P,
      (∀ x, φ (AlgebraicClosure (FractionRing O)) (IsScalarTower.toAlgHom R O _) x =
        algebraMap (FractionRing O) _ (algebraMap (Localization.AtPrime P) _ (q x))) ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (g : Localization.AtPrime P →ₐ[R] k),
        φ k (g.comp (IsScalarTower.toAlgHom R O _)) = g.comp q := by
  let K := FractionRing O
  let L := AlgebraicClosure K
  obtain ⟨q, hq⟩ := hφ _ (IsScalarTower.toAlgHom R O (Localization.AtPrime P))
  have : IsScalarTower R (Localization.AtPrime P) K := .to₁₃₄ R O _ _
  let g : Localization.AtPrime P →ₐ[R] L :=
    (IsScalarTower.toAlgHom R K L).comp (IsScalarTower.toAlgHom R _ K)
  have hg : g.comp (IsScalarTower.toAlgHom R O (Localization.AtPrime P)) =
      IsScalarTower.toAlgHom R O L := AlgHom.ext fun a ↦ by
    simp [g, ← IsScalarTower.algebraMap_apply O]
  exact ⟨q, fun x ↦ DFunLike.congr_fun (hg ▸ hq L g) x, hq⟩

/-- **A locally liftable family of maps on geometric points is a morphism.** Let `O` be a domain
over `R`. For every algebraically closed field `k` let `φ k` be a map from the `k`-valued points of
`O` to those of `H`. Suppose that for every point `p` of `O` over a local ring `A` there is a point
`q` of `H` over `A` such that `φ` sends every specialization of `p` to the specialization of `q`.
Then `φ` is composition with a unique `R`-algebra homomorphism `H → O`. -/
theorem existsUnique_algHom_of_forall_isAlgClosed {R : Type v} {O : Type u} {H : Type w}
    [CommRing R] [CommRing O] [IsDomain O] [Algebra R O] [Semiring H] [Algebra R H]
    (φ : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k], (O →ₐ[R] k) → (H →ₐ[R] k))
    (hφ : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] (p : O →ₐ[R] A),
      ∃ q : H →ₐ[R] A, ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (g : A →ₐ[R] k),
        φ k (g.comp p) = g.comp q) :
    ∃! f : H →ₐ[R] O, ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (p : O →ₐ[R] k),
      φ k p = p.comp f := by
  let K := FractionRing O
  let L := AlgebraicClosure K
  have hKL : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have key (P : Ideal O) [P.IsPrime] := exists_algHom_localization_atPrime φ hφ P
  obtain ⟨y, hyL⟩ : ∃ y : H →ₐ[R] K, ∀ x,
      φ L (IsScalarTower.toAlgHom R O L) x = algebraMap K L (y x) := by
    obtain ⟨q, hq, -⟩ := key ⊥
    have : IsScalarTower R (Localization.AtPrime (⊥ : Ideal O)) K := .to₁₃₄ R O _ _
    exact ⟨(IsScalarTower.toAlgHom R _ K).comp q, hq⟩
  have hy (x : H) : y x ∈ Set.range (IsScalarTower.toAlgHom R O K) := by
    rw [IsScalarTower.coe_toAlgHom', ← Algebra.mem_bot,
      ← MaximalSpectrum.iInf_localization_eq_bot O K, Algebra.mem_iInf]
    intro m
    obtain ⟨q, hq, -⟩ := key m.asIdeal
    obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj m.asIdeal.primeCompl (q x)
    refine ⟨n, d, d.property, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (m.asIdeal.primeCompl_le_nonZeroDivisors d.property)), hKL ((hyL x).symm.trans (hq x)),
      IsScalarTower.algebraMap_apply O (Localization.AtPrime m.asIdeal) K, ← map_mul, hd,
      ← IsScalarTower.algebraMap_apply]
  have hinj : Function.Injective (IsScalarTower.toAlgHom R O K) := IsFractionRing.injective O K
  obtain ⟨f, hfy⟩ := (AlgHom.range_comp_left_of_injective (A := H) _ hinj).ge hy
  have hf (x : H) : algebraMap O K (f x) = y x := by
    rw [← hfy, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
  refine ⟨f, fun k _ _ _ p ↦ ?_, fun g hg ↦ AlgHom.ext fun x ↦ hinj ?_⟩
  · let P : Ideal O := RingHom.ker (p : O →+* k)
    have hP : P.IsPrime := RingHom.ker_isPrime _
    obtain ⟨q, hq, hq'⟩ := key P
    have hu (s : P.primeCompl) : IsUnit (p s) := IsUnit.mk0 _ s.property
    let g : Localization.AtPrime P →ₐ[R] k := IsLocalization.liftAlgHom (f := p) hu
    have hg : g.comp (IsScalarTower.toAlgHom R O _) = p := AlgHom.ext fun a ↦ by simp [g]
    have hfq (x : H) : algebraMap O (Localization.AtPrime P) (f x) = q x := by
      apply IsFractionRing.injective (Localization.AtPrime P) K
      rw [← hKL ((hyL x).symm.trans (hq x)), ← hf, ← IsScalarTower.algebraMap_apply]
    calc φ k p = g.comp q := by rw [← hq', hg]
      _ = (g.comp (IsScalarTower.toAlgHom R O _)).comp f :=
        AlgHom.ext fun x ↦ congrArg g (hfq x).symm
      _ = p.comp f := by rw [hg]
  · apply hKL
    refine (IsScalarTower.algebraMap_apply O K L (g x)).symm.trans ?_
    exact (DFunLike.congr_fun (hg L (IsScalarTower.toAlgHom R O L)) x).symm.trans <|
      (hyL x).trans (congrArg _ (hf x).symm)

end TauCeti
