/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Embedding finite-type domains into finite extensions of a large field

Let `k` be a field and `A` a finitely generated `k`-algebra which is a domain. If `Ω` is a field
extension of `k` whose transcendence degree over `k` is at least that of `A`, then `A` embeds over
`k` into a finite field extension `K` of `Ω` (`TauCeti.exists_injective_algHom_of_trdeg_le`).

By Noether normalization `A` is finite over a polynomial ring `P = k[X₀, …, X_{s-1}]` with
`s ≤ trdeg k A`. Choosing `s` elements of `Ω` algebraically independent over `k`
(`TauCeti.exists_algebraicIndependent_fin`) embeds `P` into `Ω`. The ring `Ω ⊗[P] A` is then a
nonzero finite `Ω`-algebra, and its quotient `K` by a maximal ideal is a finite extension of `Ω`.
The map `A → K` is injective because its kernel lies over the zero ideal of `P` and `A` is integral
over `P` (`TauCeti.injective_quotient_comp_includeRight`).

Applied to the coordinate ring of an affine open subset of an integral scheme of finite type over
`k`, this produces points over finite extensions of `Ω` lying over the generic point. For instance
the completed maximal unramified extension of a `p`-adic field has infinite transcendence degree,
so every variety over a finite extension of `ℚ_p` has a generic point defined over a finite
extension of `Breve ℚ_p`.

## Main results

* `TauCeti.exists_algebraicIndependent_fin`: an algebra of transcendence degree at least `n`
  contains an algebraically independent family indexed by `Fin n`.
* `TauCeti.injective_quotient_comp_includeRight`: a domain `A` integral over `P` embeds into every
  residue field of `Ω ⊗[P] A`, for `P → Ω` an injective map into a field.
* `TauCeti.exists_injective_algHom_of_trdeg_le`: a finite-type domain over `k` embeds into a finite
  extension of any extension field `Ω` of `k` of at least the same transcendence degree.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, Lemma 5.10.
* The Stacks Project, [Tag 00OW](https://stacks.math.columbia.edu/tag/00OW) (Noether
  normalization).
-/

public section

open Cardinal TensorProduct

universe u v

namespace TauCeti

/-- An algebra whose transcendence degree over `R` is at least `n` contains an algebraically
independent family over `R` indexed by `Fin n`. -/
theorem exists_algebraicIndependent_fin {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [FaithfulSMul R A] {n : ℕ} (hn : (n : Cardinal) ≤ Algebra.trdeg R A) :
    ∃ x : Fin n → A, AlgebraicIndependent R x := by
  by_contra! h
  -- Every algebraically independent set has fewer than `n` elements.
  have hlt (s : {s : Set A // AlgebraicIndepOn R id s}) : #s.val < n := by
    by_contra! hle
    obtain ⟨e⟩ : Nonempty (Fin n ↪ s.val) := by
      rwa [← lift_mk_le', mk_fin, lift_natCast, lift_uzero]
    exact h _ (s.property.comp e e.injective)
  cases n with
  | zero =>
    exact h Fin.elim0
      (algebraicIndependent_empty_type_iff.2 (FaithfulSMul.algebraMap_injective R A))
  | succ m =>
    have hle : Algebra.trdeg R A ≤ m :=
      ciSup_le' fun s ↦ lt_natCast_add_one_iff.1 (by exact_mod_cast hlt s)
    have := hn.trans hle
    norm_cast at this
    omega

/-- Let `A` be a domain integral over `P`, and `P → Ω` an injective map into a field. Then `A` maps
injectively to the quotient of `Ω ⊗[P] A` by any maximal ideal `m`, a field extension of `Ω`. -/
theorem injective_quotient_comp_includeRight {P A Ω : Type*} [CommRing P] [CommRing A]
    [IsDomain A] [Algebra P A] [Algebra.IsIntegral P A] [Field Ω] [Algebra P Ω]
    (hΩ : Function.Injective (algebraMap P Ω)) (m : Ideal (Ω ⊗[P] A)) [m.IsMaximal] :
    Function.Injective ((Ideal.Quotient.mk m).comp
      (Algebra.TensorProduct.includeRight : A →ₐ[P] Ω ⊗[P] A).toRingHom) := by
  let _ := Ideal.Quotient.field m
  have : Nontrivial P := (algebraMap P A).domain_nontrivial
  set f := (Ideal.Quotient.mk m).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[P] Ω ⊗[P] A).toRingHom
  -- The kernel of `f` lies over the kernel of `P → Ω → Ω ⊗[P] A ⧸ m`, which is zero.
  have hunder : (RingHom.ker f).under P = ⊥ := by
    refine eq_bot_iff.2 fun c hc ↦ ?_
    have h1 : (Ideal.Quotient.mk m) (algebraMap Ω (Ω ⊗[P] A) (algebraMap P Ω c)) = 0 := by
      rw [← IsScalarTower.algebraMap_apply,
        ← AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[P] Ω ⊗[P] A)]
      exact hc
    exact hΩ <| ((map_eq_zero_iff ((Ideal.Quotient.mk m).comp (algebraMap Ω (Ω ⊗[P] A)))
      (RingHom.injective _)).1 h1).trans (map_zero _).symm
  rw [injective_iff_map_eq_zero]
  intro a ha
  simpa [Ideal.eq_bot_of_under_eq_bot hunder] using (RingHom.mem_ker (f := f)).2 ha

variable {k : Type u} {A Ω : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Field Ω] [Algebra k Ω]

/-- A finitely generated `k`-algebra `A` which is a domain embeds over `k` into a finite field
extension `K` of any extension field `Ω` of `k` whose transcendence degree over `k` is at least
that of `A`. -/
theorem exists_injective_algHom_of_trdeg_le (hΩ : Algebra.trdeg k A ≤ Algebra.trdeg k Ω) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra k K)
      (_ : IsScalarTower k Ω K) (_ : Module.Finite Ω K) (f : A →ₐ[k] K),
      Function.Injective f := by
  -- Noether normalization: `A` is finite over `P = k[X₀, …, X_{s-1}]`.
  obtain ⟨s, g, hg, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  set P := MvPolynomial (Fin s) k
  have hs : (s : Cardinal) ≤ Algebra.trdeg k Ω := by
    have h := lift_trdeg_le_of_injective g hg
    simp only [MvPolynomial.trdeg_of_isDomain, mk_fin, lift_natCast, nat_le_lift_iff] at h
    exact h.trans hΩ
  -- Embed `P` into `Ω` by sending the variables to algebraically independent elements.
  obtain ⟨x, hx⟩ := exists_algebraicIndependent_fin hs
  let : Algebra P A := g.toRingHom.toAlgebra
  let : Algebra P Ω := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have : Module.Finite P A := hgfin
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : IsScalarTower k P Ω :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((MvPolynomial.aeval x).commutes c).symm
  have hPΩ : Function.Injective (algebraMap P Ω) := hx
  have : Nontrivial (Ω ⊗[P] A) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain P Ω A hPΩ hg
  -- The residue field `K` of a maximal ideal of `Ω ⊗[P] A` is finite over `Ω`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Ω ⊗[P] A)
  let : Field (Ω ⊗[P] A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite Ω (Ω ⊗[P] A ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ Ω m).toLinearMap Ideal.Quotient.mk_surjective
  let f : A →+* Ω ⊗[P] A ⧸ m := (Ideal.Quotient.mk m).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[P] Ω ⊗[P] A).toRingHom
  have hf : ∀ c : k, f (algebraMap k A c) = algebraMap k (Ω ⊗[P] A ⧸ m) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k P A, IsScalarTower.algebraMap_apply k Ω (Ω ⊗[P] A ⧸ m),
      IsScalarTower.algebraMap_apply k P Ω, ← Ideal.Quotient.mk_algebraMap,
      ← IsScalarTower.algebraMap_apply P Ω (Ω ⊗[P] A)]
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    { f with commutes' := hf }, injective_quotient_comp_includeRight hPΩ m⟩

end TauCeti
