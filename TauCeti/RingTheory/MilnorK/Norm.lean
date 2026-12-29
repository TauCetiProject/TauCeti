/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer.TensorProduct
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.MilnorK.RestrictionKernel
import TauCeti.FieldTheory.PExtension.Basic
import TauCeti.RingTheory.MilnorK.Transfer.KatoSquare

/-!
# Kato's theorem and the norm in Milnor K-theory

Let `E / F` be a finite field extension. A list `l = [a₁, …, aᵣ]` generating `E` over `F` gives a
tower `F ⊆ F(a₁) ⊆ ⋯ ⊆ E` of simple extensions, and the composite `N_l : K_nᴹ(E) → K_nᴹ(F)` of the
simple transfers along it (`TauCeti.MilnorK.towerTransfer`). This file proves the theorem of Kato
that `N_l` does not depend on `l` (`TauCeti.MilnorK.towerTransfer_eq_towerTransfer`). There is no
hypothesis on the extension, which may be inseparable, and the statement is integral: torsion is not
neglected.

The common value of the `N_l` is the **norm** `N_{E/F} : K_nᴹ(E) → K_nᴹ(F)`
(`TauCeti.MilnorK.norm`). It is the simple transfer `N_{a/F}` for every generator `a` of a simple
extension, it is transitive in towers of finite extensions, and it satisfies the projection formula;
in degree zero it is multiplication by `[E : F]`, and in degree one it is the field norm.

*Proof of Kato's theorem.* Let `d = N_l(x) - N_{l'}(x)`, and let `p` be a prime. Let `M / F` be a
prime-to-`p` closure, so that every finite extension of `M` has degree a power of `p`, and transfers
of finite extensions of `M` do not depend on the lists
(`TauCeti.MilnorK.towerTransfer_eq_towerTransfer_of_maximal_isPExtension`). By the base change
formula (`TauCeti.MilnorK.degreeMap_algebraMap_towerTransfer_eq_finsum`) the images of `N_l(x)` and
`N_{l'}(x)` in `K_nᴹ(M)` are the same combination of such transfers, so `d` vanishes in `K_nᴹ(M)`,
and is killed by an integer prime to `p`. As this holds for every `p`, `d = 0`.

## Main definitions

* `TauCeti.MilnorK.norm F E n`: the norm `K_nᴹ(E) → K_nᴹ(F)` of a finite extension `E / F`.

## Main results

* `TauCeti.MilnorK.towerTransfer_eq_towerTransfer`: Kato's theorem.
* `TauCeti.MilnorK.norm_eq_towerTransfer`: the norm is the composite of the simple transfers along
  any tower of simple extensions.
* `TauCeti.MilnorK.norm_degreeMap_algebraMap_adjoin`, `TauCeti.MilnorK.norm_adjoin_simple`: the norm
  of a simple extension is the simple transfer, for every generator.
* `TauCeti.MilnorK.norm_norm`: transitivity.
* `TauCeti.MilnorK.norm_degreeMap_algebraMap`: `N_{E/F}(res x) = [E : F] x`.
* `TauCeti.MilnorK.norm_degreeZeroEquiv`, `TauCeti.MilnorK.norm_degreeOneEquiv`: degrees zero and
  one.
* `TauCeti.MilnorK.coe_norm_map_algebraMap_mul`, `TauCeti.MilnorK.coe_norm_mul_map_algebraMap`: the
  projection formula.
* `TauCeti.MilnorK.degreeMap_norm`, `TauCeti.MilnorK.norm_degreeMap_algEquiv`: compatibility with
  isomorphisms.
* `TauCeti.MilnorK.degreeMap_algebraMap_norm`: base change along an arbitrary extension.
* `TauCeti.MilnorK.degreeMap_algebraMap_norm_of_splits`: the restriction of the norm to a splitting
  field.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Definition III.7.6 and Theorem III.7.6.1.
* K. Kato, *A generalization of local class field theory by using K-groups. II*, J. Fac. Sci. Univ.
  Tokyo Sect. IA Math. 27 (1980), 603–683.
-/

public section

open IntermediateField Module
open scoped TensorProduct

universe u

namespace TauCeti.MilnorK

/-! ### Kato's theorem -/

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- **Kato's theorem**: the transfer `N_l : K_nᴹ(E) → K_nᴹ(F)` of a finite extension `E / F` along a
list `l` of generators does not depend on `l`. -/
theorem towerTransfer_eq_towerTransfer {l l' : List E} (h : adjoin F {b | b ∈ l} = ⊤)
    (h' : adjoin F {b | b ∈ l'} = ⊤) {n : ℕ} (x : degree E n) :
    towerTransfer h n x = towerTransfer h' n x := by
  -- No prime `p` divides the order of the difference.
  rw [← sub_eq_zero, ← AddMonoid.addOrderOf_eq_one_iff, Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hdvd
  -- Over a prime-to-`p` closure `M` of `F` all transfers are independent of the lists.
  obtain ⟨M, hM⟩ := exists_maximal_isPExtension (P := {p}ᶜ) (K := F) (M := AlgebraicClosure F)
  have h0 : degreeMap (algebraMap F M) n (towerTransfer h n x - towerTransfer h' n x) = 0 := by
    rw [map_sub, sub_eq_zero, degreeMap_algebraMap_towerTransfer_eq_finsum,
      degreeMap_algebraMap_towerTransfer_eq_finsum]
    exact finsum_congr fun P ↦ congrArg _
      (towerTransfer_eq_towerTransfer_of_maximal_isPExtension hM _ _ _)
  obtain ⟨k, hk, hkx⟩ := exists_isPNumber_nsmul_eq_zero_of_degreeMap_algebraMap_eq_zero hM.prop h0
  exact hk.mem_of_prime_of_dvd hp (hdvd.trans (addOrderOf_dvd_of_nsmul_eq_zero hkx)) rfl

/-! ### The norm -/

variable (F E) in
/-- A finite extension is generated by the elements of a list. -/
private theorem exists_list_adjoin_eq_top : ∃ l : List E, adjoin F {b | b ∈ l} = ⊤ := by
  obtain ⟨s, hs⟩ := fg_top F E
  exact ⟨s.toList, by simpa using hs⟩

variable (F E) in
/-- **The norm in Milnor K-theory** `N_{E/F} : K_nᴹ(E) → K_nᴹ(F)` of a finite extension `E / F`: the
composite of the simple transfers `TauCeti.MilnorK.simpleTransfer` along any tower
`F ⊆ F(a₁) ⊆ F(a₁, a₂) ⊆ ⋯ ⊆ E` of simple extensions. By Kato's theorem it does not depend on the
tower; `TauCeti.MilnorK.norm_eq_towerTransfer` computes it through any of them. -/
noncomputable def norm (n : ℕ) : degree E n →ₗ[ℤ] degree F n :=
  towerTransfer (exists_list_adjoin_eq_top F E).choose_spec n

/-- The norm of `E / F` is the tower transfer along any list generating `E / F`. -/
theorem norm_eq_towerTransfer {l : List E} (h : adjoin F {b | b ∈ l} = ⊤) (n : ℕ) :
    norm F E n = towerTransfer h n :=
  LinearMap.ext (towerTransfer_eq_towerTransfer _ h)

/-- **The norm of a simple extension**: if `a` generates `E / F`, then `N_{E/F}` is the simple
transfer `N_{a/F}`, through the isomorphism `F⟮a⟯ → E`. -/
theorem norm_degreeMap_algebraMap_adjoin {a : E} (h : F⟮a⟯ = ⊤) {n : ℕ} (x : degree F⟮a⟯ n) :
    norm F E n (degreeMap (algebraMap F⟮a⟯ E) n x) = simpleTransfer (.of_finite F a) n x := by
  have h' : adjoin F {b | b ∈ [a]} = ⊤ := by simpa using h
  rw [norm_eq_towerTransfer h', towerTransfer_singleton_degreeMap_algebraMap]

omit [FiniteDimensional F E] in
/-- The norm of `F⟮a⟯ / F` is the simple transfer `N_{a/F}`. -/
theorem norm_adjoin_simple {a : E} [FiniteDimensional F F⟮a⟯] (h : IsIntegral F a) (n : ℕ) :
    norm F F⟮a⟯ n = simpleTransfer h n := by
  have h' : adjoin F {b | b ∈ [AdjoinSimple.gen F a]} = ⊤ := by simp
  rw [norm_eq_towerTransfer h']
  exact LinearMap.ext (towerTransfer_singleton_gen h h')

/-- **Transitivity of the norm**: `N_{E/F} = N_{K/F} ∘ N_{E/K}` in a tower `F ⊆ K ⊆ E`. -/
@[simp]
theorem norm_norm (K : Type u) [Field K] [Algebra F K] [Algebra K E] [IsScalarTower F K E]
    [FiniteDimensional F K] [FiniteDimensional K E] {n : ℕ} (x : degree E n) :
    norm F K n (norm K E n x) = norm F E n x := by
  obtain ⟨m, hm⟩ := exists_list_adjoin_eq_top F K
  obtain ⟨l, hl⟩ := exists_list_adjoin_eq_top K E
  have h : adjoin F {b | b ∈ m.map (algebraMap K E) ++ l} = ⊤ := by
    simpa [Set.ofPred_or, Set.image] using
      TauCeti.IntermediateField.adjoin_image_union_eq_top hm hl
  rw [norm_eq_towerTransfer hm, norm_eq_towerTransfer hl, norm_eq_towerTransfer h,
    towerTransfer_append hm hl]

/-- **The norm on the image of `K_nᴹ(F)`**: `N_{E/F}(res x) = [E : F] x`. -/
@[simp]
theorem norm_degreeMap_algebraMap {n : ℕ} (x : degree F n) :
    norm F E n (degreeMap (algebraMap F E) n x) = finrank F E • x :=
  towerTransfer_degreeMap_algebraMap _ x

variable (F) in
/-- The norm of the trivial extension is the identity. -/
@[simp]
theorem norm_self (n : ℕ) : norm F F n = LinearMap.id := by
  ext1 x
  simpa using norm_degreeMap_algebraMap (E := F) x

/-- **The norm in degree zero** is multiplication by `[E : F]` on `K_0ᴹ = ℤ`. -/
@[simp]
theorem norm_degreeZeroEquiv (m : ℤ) :
    norm F E 0 (degreeZeroEquiv m) = degreeZeroEquiv ((finrank F E : ℤ) * m) :=
  towerTransfer_degreeZeroEquiv _ m

/-- **The norm in degree one** is the field norm: `N_{E/F}{u} = {N(u)}` for a unit `u` of `E`. -/
@[simp]
theorem norm_degreeOneEquiv (u : Eˣ) :
    norm F E 1 (degreeOneEquiv (Additive.ofMul u)) =
      degreeOneEquiv (Additive.ofMul (Units.map (Algebra.norm F : E →* F) u)) :=
  towerTransfer_degreeOneEquiv _ u

/-- **The projection formula**: `N_{E/F}(res x · y) = x · N_{E/F}(y)` for `x ∈ K_iᴹ(F)` and
`y ∈ K_jᴹ(E)`, where `res x` is the image of `x` in `K_iᴹ(E)`; here `z` is `res x · y`, as an
element of degree `i + j`. -/
theorem coe_norm_map_algebraMap_mul {i j : ℕ} (x : degree F i) (y : degree E j)
    (z : degree E (i + j))
    (hz : (z : MilnorK E) = map (algebraMap F E) (x : MilnorK F) * (y : MilnorK E)) :
    (norm F E (i + j) z : MilnorK F) = x * norm F E j y :=
  coe_towerTransfer_map_algebraMap_mul _ x y z hz

/-- **The projection formula, with the class of the base on the right**:
`N_{E/F}(y · res x) = N_{E/F}(y) · x` for `y ∈ K_jᴹ(E)` and `x ∈ K_iᴹ(F)`, where `res x` is the
image of `x` in `K_iᴹ(E)`; here `z` is `y · res x`, as an element of degree `j + i`. -/
theorem coe_norm_mul_map_algebraMap {i j : ℕ} (y : degree E j) (x : degree F i)
    (z : degree E (j + i))
    (hz : (z : MilnorK E) = (y : MilnorK E) * map (algebraMap F E) (x : MilnorK F)) :
    (norm F E (j + i) z : MilnorK F) = norm F E j y * x :=
  coe_towerTransfer_mul_map_algebraMap _ y x z hz

/-! ### Isomorphisms and base change -/

/-- **The norm commutes with isomorphisms of extensions**: if `f : F ≃ F'` and `g : E ≃ E'` are
compatible with `F → E` and `F' → E'`, then `f_* ∘ N_{E/F} = N_{E'/F'} ∘ g_*`. -/
theorem degreeMap_norm {F' E' : Type u} [Field F'] [Field E'] [Algebra F' E']
    [FiniteDimensional F' E'] (f : F ≃+* F') (g : E ≃+* E')
    (hfg : ∀ c, g (algebraMap F E c) = algebraMap F' E' (f c)) {n : ℕ} (x : degree E n) :
    degreeMap (f : F →+* F') n (norm F E n x) =
      norm F' E' n (degreeMap (g : E →+* E') n x) := by
  obtain ⟨l, hl⟩ := exists_list_adjoin_eq_top F E
  have hl' : adjoin F' {b | b ∈ l.map (g : E →+* E')} = ⊤ := by
    simpa [Set.image] using
      TauCeti.IntermediateField.adjoin_image_eq_top_of_ringEquiv (f : F →+* F') g hfg hl
  rw [norm_eq_towerTransfer hl, norm_eq_towerTransfer hl']
  exact degreeMap_towerTransfer_of_comp_algebraMap_eq (RingHom.ext hfg) hl hl'
    (Algebra.finrank_eq_of_equiv_equiv f g (RingHom.ext fun c ↦ (hfg c).symm)).symm x

/-- The norm is invariant under isomorphisms of extensions of `F`: `N_{E'/F}(σ x) = N_{E/F}(x)` for
`σ : E ≃ E'`. For `E' = E` this says that conjugate classes have the same norm. -/
@[simp]
theorem norm_degreeMap_algEquiv {E' : Type u} [Field E'] [Algebra F E'] [FiniteDimensional F E']
    (σ : E ≃ₐ[F] E') {n : ℕ} (x : degree E n) :
    norm F E' n (degreeMap (σ : E →+* E') n x) = norm F E n x := by
  simpa using (degreeMap_norm (.refl F) (σ : E ≃+* E') σ.commutes x).symm

/-- **Base change of the norm** along an arbitrary field extension `F' / F`, not necessarily finite
or algebraic: `res_{F'/F} ∘ N_{E/F} = Σ_P m_P · N_{κ(P)/F'} ∘ res_P`, the sum over the primes `P` of
`F' ⊗[F] E`, where `κ(P)` is the residue field of `P`, `res_P` is induced by the embedding
`E → κ(P)`, and `m_P = [E : F]_i / [κ(P) : F']_i`. The quotient is an integer by
`PrimeSpectrum.finInsepDegree_residueField_dvd`. -/
theorem degreeMap_algebraMap_norm {F' : Type u} [Field F'] [Algebra F F'] {n : ℕ}
    (x : degree E n) :
    degreeMap (algebraMap F F') n (norm F E n x) =
      ∑ᶠ P : PrimeSpectrum (F' ⊗[F] E),
        (Field.finInsepDegree F E / Field.finInsepDegree F' P.asIdeal.ResidueField) •
          norm F' P.asIdeal.ResidueField n
            (degreeMap (P.includeRightResidueField : E →+* P.asIdeal.ResidueField) n x) := by
  obtain ⟨l, hl⟩ := exists_list_adjoin_eq_top F E
  rw [norm_eq_towerTransfer hl, degreeMap_algebraMap_towerTransfer_eq_finsum]
  exact finsum_congr fun P ↦ by rw [← norm_eq_towerTransfer]

/-- **The norm restricted to a splitting field.** Let `M / F` be a field extension over which the
minimal polynomials over `F` of the elements of `E` split, for instance a normal extension with an
`F`-embedding `E → M` (`AlgHom.splits_map_minpoly`). Then
`res_{M/F}(N_{E/F}(x)) = [E : F]_i Σ_σ σ_*(x)`, the sum over the `F`-embeddings `σ : E → M`. -/
theorem degreeMap_algebraMap_norm_of_splits {M : Type*} [Field M] [Algebra F M]
    (hM : ∀ y : E, ((minpoly F y).map (algebraMap F M)).Splits) {n : ℕ} (x : degree E n) :
    degreeMap (algebraMap F M) n (norm F E n x) =
      Field.finInsepDegree F E • ∑ σ : E →ₐ[F] M, degreeMap (σ : E →+* M) n x :=
  degreeMap_algebraMap_towerTransfer_of_splits _ hM x

end TauCeti.MilnorK
