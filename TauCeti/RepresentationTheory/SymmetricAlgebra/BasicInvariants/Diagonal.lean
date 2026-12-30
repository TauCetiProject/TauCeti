/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Pi.External
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Data.Finsupp.DivMod
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.SymmetricAlgebra.Diagonal
import TauCeti.RepresentationTheory.Pseudoreflection

/-!
# Basic invariants of diagonal actions

Let `G` act on a free module over an integral domain, multiplying the vectors `b i` of a basis by
scalars `χ i g`. The invariants of the symmetric algebra are spanned by the invariant monomials in
the `b i` (`Representation.mem_symmetricAlgebraInvariants_iff_of_apply_eq_smul`). If the invariant
monomials are those whose exponents `e i` are divisible by given integers `m i ≠ 0`, they are the
monomials in the powers `(b i) ^ m i`, and these powers are a system of basic invariants, of degrees
`m i`.

For instance, let `G` act on the line `K` through a character of finite order `m`. The invariant
polynomials in the coordinate `x` are the polynomials in `x ^ m`: there is one basic invariant, of
degree `m`. This is the action of the `m`-th roots of unity when `K` contains a primitive one. More
generally, for a finite set `σ`, a product of groups acting on the coordinates of `K^σ` through
characters of finite orders `m i` has the basic invariants `(x i) ^ m i`.

## Main results

* `Representation.isBasicInvariants_of_apply_eq_smul` and
  `Representation.exists_isBasicInvariants_dual_of_apply_eq_smul`: when powers of the vectors of an
  eigenbasis, or of the coordinates in one, are basic invariants.
* `IsOfFinOrder.exists_isBasicInvariants_ofLinearCharacter_dual` and
  `Representation.exists_isBasicInvariants_rootsOfUnity_dual`: a character of finite order on a
  line, and the group of `m`-th roots of unity.
* `Representation.exists_isBasicInvariants_externalPi_ofLinearCharacter_dual`: a product of
  characters of finite order, acting on the coordinates of `K^σ`.
-/

public section

open MvPolynomial TauCeti.SymmetricAlgebra

namespace Representation

section Monoid

variable {R G M σ : Type*} [CommRing R] [NoZeroDivisors R] [Monoid G] [AddCommMonoid M]
  [Module R M] {ρ : Representation R G M} {b : Module.Basis σ R M} {χ : σ → G → R}

/-- **Basic invariants of a diagonal action.** Let each `g` multiply the vectors `b i` of a basis by
`χ i g`, and let `m i ≠ 0` divide the exponent `e i` whenever the monomial with exponent vector `e`
is invariant. If the powers `(b i) ^ m i` are invariant, they are a system of basic invariants, of
degrees `m i`. -/
theorem isBasicInvariants_of_apply_eq_smul (h : ∀ g i, ρ g (b i) = χ i g • b i) {m : σ → ℕ}
    (hm : ∀ i, m i ≠ 0)
    (hχ : ∀ e : σ →₀ ℕ, (∀ g, (e.prod fun i k ↦ χ i g ^ k) = 1) → ∀ i, m i ∣ e i)
    {f : σ → ρ.symmetricAlgebraInvariants}
    (hf : ∀ i, (f i : SymmetricAlgebra R M) = SymmetricAlgebra.ι R M (b i) ^ m i) :
    ρ.IsBasicInvariants f m := by
  refine ρ.isBasicInvariants_iff.2 ⟨fun i ↦ ?_, ?_,
    Algebra.adjoin_range_eq_top_of_adjoin_range_coe_eq f <| le_antisymm
      (Algebra.adjoin_le <| Set.range_subset_iff.2 fun i ↦ (f i).property) fun p hp ↦ ?_⟩
  · rw [hf]
    simpa using SetLike.pow_mem_graded (m i) (ι_mem_homogeneousSubmodule R M (b i))
  · -- The `b i` are the variables of a polynomial ring, and their powers are transcendental.
    have hb := ((algebraicIndependent_X σ R).polynomial_aeval_of_transcendental
      (f := fun i ↦ Polynomial.X ^ m i) fun i ↦
        (Polynomial.transcendental_X R).pow (Nat.pos_of_ne_zero (hm i))).map'
          (f := (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom)
          (SymmetricAlgebra.equivMvPolynomial b).symm.injective
    refine .of_comp ρ.symmetricAlgebraInvariants.val ?_
    simpa [Function.comp_def, hf] using hb
  · -- An invariant is a combination of monomials whose exponents are divisible by the `m i`.
    rw [← (SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply p,
      (SymmetricAlgebra.equivMvPolynomial b p).as_sum, map_sum]
    refine sum_mem fun e he ↦ ?_
    obtain ⟨μ, rfl⟩ := Finsupp.exists_pointwise_smul_eq_of_forall_dvd <|
      hχ e ((mem_symmetricAlgebraInvariants_iff_of_apply_eq_smul h).1 hp e he)
    rw [monomial_eq, map_mul, map_finsuppProd, ← algebraMap_eq, AlgEquiv.commutes]
    refine mul_mem (Subalgebra.algebraMap_mem _ _) (prod_mem fun i _ ↦ ?_)
    dsimp only
    rw [map_pow, SymmetricAlgebra.equivMvPolynomial_symm_X, Finsupp.coe_pointwise_smul,
      Pi.smul_apply', smul_eq_mul, pow_mul, ← hf]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

end Monoid

section Dual

variable {K G V σ : Type*} [CommRing K] [NoZeroDivisors K] [Group G]

/-- **Basic invariants of a diagonal action, on polynomial functions.** Let each `g` multiply the
vectors `b i` of a finite basis of `V` by `χ i g`, and let `m i ≠ 0` be such that the monomial with
exponent vector `e` is invariant, `∏ᵢ χ i g ^ e i = 1` for all `g`, exactly when every `m i` divides
`e i`. Then the powers `(x i) ^ m i` of the coordinates `x i` are a system of basic invariants of
the polynomial functions on `V`, of degrees `m i`. -/
theorem exists_isBasicInvariants_dual_of_apply_eq_smul [AddCommMonoid V] [Module K V] [Finite σ]
    [DecidableEq σ] {ρ : Representation K G V} {b : Module.Basis σ K V} {χ : σ → G → K}
    (h : ∀ g i, ρ g (b i) = χ i g • b i) {m : σ → ℕ} (hm : ∀ i, m i ≠ 0)
    (hχ : ∀ e : σ →₀ ℕ, (∀ g, (e.prod fun i k ↦ χ i g ^ k) = 1) ↔ ∀ i, m i ∣ e i) :
    ∃ f : σ → ρ.dual.symmetricAlgebraInvariants,
      (∀ i, (f i : SymmetricAlgebra K (Module.Dual K V)) =
        SymmetricAlgebra.ι K _ (b.dualBasis i) ^ m i) ∧ ρ.dual.IsBasicInvariants f m := by
  -- The coordinates are also eigenvectors, with `g` acting by the inverse scalars.
  have hdual (g : G) (i : σ) : ρ.dual g (b.dualBasis i) = χ i g⁻¹ • b.dualBasis i :=
    b.ext fun j ↦ by
      rw [dual_apply_apply, h, map_smul]
      by_cases hij : i = j <;> simp [hij]
  have hpow (i : σ) (g : G) : χ i g⁻¹ ^ m i = 1 := by
    simpa using (hχ (Finsupp.single i (m i))).2 (fun j ↦ by
      by_cases hij : i = j <;> simp [hij]) g⁻¹
  exact ⟨fun i ↦ ⟨_, ι_pow_mem_symmetricAlgebraInvariants (hdual · i) (hpow i)⟩, fun _ ↦ rfl,
    isBasicInvariants_of_apply_eq_smul hdual hm
      (fun e he ↦ (hχ e).1 fun g ↦ by simpa using he g⁻¹) fun _ ↦ rfl⟩

/-- **Rank one.** Let `G` act on the line `K` through a character `χ` of finite order. The power
`x ^ orderOf χ` of the coordinate `x` is a system of basic invariants with one member: the invariant
polynomial functions are the polynomials in it. -/
theorem _root_.IsOfFinOrder.exists_isBasicInvariants_ofLinearCharacter_dual {χ : G →* Kˣ}
    (hχ : IsOfFinOrder χ) :
    ∃ f : Fin 1 → (ofLinearCharacter χ).dual.symmetricAlgebraInvariants,
      (f 0 : SymmetricAlgebra K (Module.Dual K K)) =
        SymmetricAlgebra.ι K _ LinearMap.id ^ orderOf χ ∧
      (ofLinearCharacter χ).dual.IsBasicInvariants f fun _ ↦ orderOf χ := by
  have hb : (Module.Basis.singleton (Fin 1) K).dualBasis 0 = LinearMap.id := by
    ext
    simp
  obtain ⟨f, hf, h⟩ := exists_isBasicInvariants_dual_of_apply_eq_smul
    (ρ := ofLinearCharacter χ) (b := Module.Basis.singleton (Fin 1) K)
    (χ := fun _ g ↦ (χ g : K)) (m := fun _ ↦ orderOf χ) (fun g i ↦ by simp)
    (fun _ ↦ hχ.orderOf_pos.ne') fun e ↦ by
      rw [Fin.forall_fin_one, orderOf_dvd_iff_pow_eq_one, MonoidHom.ext_iff]
      refine forall_congr' fun g ↦ ?_
      rw [Finsupp.prod_unique (by simp), ← Units.val_inj]
      simp
  exact ⟨f, by rw [hf, hb], h⟩

/-- **Roots of unity on a line.** If `K` contains a primitive `m`-th root of unity, `m ≠ 0`, the
group of `m`-th roots of unity acting on `K` by multiplication has one basic invariant, the power
`x ^ m` of the coordinate. -/
theorem exists_isBasicInvariants_rootsOfUnity_dual {m : ℕ} (hm : m ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    ∃ f : Fin 1 → (ofLinearCharacter (rootsOfUnity m K).subtype).dual.symmetricAlgebraInvariants,
      (f 0 : SymmetricAlgebra K (Module.Dual K K)) = SymmetricAlgebra.ι K _ LinearMap.id ^ m ∧
      (ofLinearCharacter (rootsOfUnity m K).subtype).dual.IsBasicInvariants f fun _ ↦ m := by
  have : NeZero m := ⟨hm⟩
  have hpow : (rootsOfUnity m K).subtype ^ m = 1 := MonoidHom.ext fun u ↦ by
    rw [pow_apply]
    exact (mem_rootsOfUnity _ _).1 u.property
  have hord : orderOf (rootsOfUnity m K).subtype = m := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) (hζ.dvd_of_pow_eq_one _ ?_)
    have h := DFunLike.congr_fun (pow_orderOf_eq_one (rootsOfUnity m K).subtype) hζ.toRootsOfUnity
    rw [pow_apply, Units.ext_iff, Units.val_pow_eq_pow_val] at h
    rwa [← hζ.val_toRootsOfUnity_coe]
  simpa only [hord] using (isOfFinOrder_iff_pow_eq_one.2
    ⟨m, Nat.pos_of_ne_zero hm, hpow⟩).exists_isBasicInvariants_ofLinearCharacter_dual

/-- **A product of characters of finite order.** Let the group `∀ i, H i` act on `K^σ`, with `H i`
acting on the `i`-th coordinate through a character `χ i` of finite order. The powers
`(x i) ^ orderOf (χ i)` of the coordinates `x i` are a system of basic invariants. -/
theorem exists_isBasicInvariants_externalPi_ofLinearCharacter_dual [Finite σ] {H : σ → Type*}
    [∀ i, Group (H i)] {χ : ∀ i, H i →* Kˣ} (hχ : ∀ i, IsOfFinOrder (χ i)) :
    ∃ f : σ → (externalPi fun i ↦ ofLinearCharacter (χ i)).dual.symmetricAlgebraInvariants,
      (∀ i, (f i : SymmetricAlgebra K (Module.Dual K (σ → K))) =
        SymmetricAlgebra.ι K _ (LinearMap.proj i) ^ orderOf (χ i)) ∧
      (externalPi fun i ↦ ofLinearCharacter (χ i)).dual.IsBasicInvariants f
        fun i ↦ orderOf (χ i) := by
  classical
  have hb (i : σ) : (Pi.basisFun K σ).dualBasis i = LinearMap.proj i := by
    ext
    simp
  obtain ⟨f, hf, h⟩ := exists_isBasicInvariants_dual_of_apply_eq_smul
    (ρ := externalPi fun i ↦ ofLinearCharacter (χ i)) (b := Pi.basisFun K σ)
    (χ := fun i g ↦ (χ i (g i) : K)) (m := fun i ↦ orderOf (χ i))
    (fun g i ↦ funext fun j ↦ by
      rw [Pi.basisFun_apply, ← Pi.single_smul', externalPi_apply,
        LinearMap.apply_single (fun k ↦ ofLinearCharacter (χ k) (g k)), ofLinearCharacter_apply,
        smul_eq_mul])
    (fun i ↦ (hχ i).orderOf_pos.ne') fun e ↦ by
      refine ⟨fun he i ↦ orderOf_dvd_of_pow_eq_one <| MonoidHom.ext fun g ↦ Units.ext ?_,
        fun he g ↦ Finset.prod_eq_one fun i _ ↦ ?_⟩
      · -- Test invariance on the elements of a single factor.
        have h := he (Pi.mulSingle i g)
        rw [Finsupp.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)] at h
        simpa using h
      · simpa using congrArg Units.val
          (DFunLike.congr_fun (orderOf_dvd_iff_pow_eq_one.1 (he i)) (g i))
  exact ⟨f, fun i ↦ by rw [hf, hb], h⟩

end Dual

open Module SymmetricAlgebra

variable {K M n : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Let the group `I` act faithfully on `M`, by scalars `χ g` on a basis vector `ℓ` and trivially on
the other vectors of the basis. For `e = |I|`, `χ ^ k = 1` exactly when
`e` divides `k`. -/
private theorem forall_pow_eq_one_iff_card_dvd {I : Type*} [Group I] [Finite I]
    {τ : Representation K I M} (hinj : Function.Injective τ)
    {ℓ : M} {b : Basis n K M} {i₀ : n}
    (hb : b i₀ = ℓ) (hfix : ∀ g, ∀ i ≠ i₀, τ g (b i) = b i) {χ : I → K}
    (hχ : ∀ g, τ g ℓ = χ g • ℓ) (k : ℕ) : (∀ g, χ g ^ k = 1) ↔ Nat.card I ∣ k := by
  have hℓ : ℓ ≠ 0 := hb ▸ b.ne_zero i₀
  let ψ : I →* K :=
    { toFun := χ
      map_one' := smul_left_injective K hℓ (by
        dsimp only
        rw [← hχ, map_one, one_apply_eq_self, one_smul])
      map_mul' g h := smul_left_injective K hℓ (by
        dsimp only
        rw [← hχ, map_mul, mul_apply_eq_comp, hχ h, map_smul, hχ g, smul_smul, mul_comm]) }
  have hψ : Function.Injective ψ := by
    intro g h he
    apply hinj
    apply b.ext
    intro i
    by_cases hi : i = i₀
    · rw [hi, hb, hχ, hχ, show χ g = χ h from he]
    · rw [hfix _ i hi, hfix _ i hi]
  have : IsCyclic I := isCyclic_of_injective_ringHom ψ hψ
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := I)
  refine ⟨fun hk ↦ ?_, ?_⟩
  · rw [← hγ, ← orderOf_injective ψ hψ, orderOf_dvd_iff_pow_eq_one]
    exact hk γ
  · rintro ⟨j, rfl⟩ g
    change ψ g ^ (Nat.card I * j) = 1
    rw [pow_mul, ← map_pow, pow_card_eq_one', map_one, one_pow]

/-- Let the group `I` act faithfully on `M` and move every vector by a multiple of `ℓ ≠ 0`. If
the order `e` of `I` is invertible, then `(Sym M)^I` has polynomial generators `ℓ ^ e` and
the other vectors of some basis containing `ℓ`. -/
theorem exists_basis_bijective_aeval_of_sub_mem_span_singleton
    [Finite n] [DecidableEq n] {I : Type*} [Group I]
    {τ : Representation K I M} (hinj : Function.Injective τ) (hI : (Nat.card I : K) ≠ 0)
    (b₀ : Basis n K M) {ℓ : M} (hℓ : ℓ ≠ 0) (hτ : ∀ g m, m - τ g m ∈ K ∙ ℓ) :
    ∃ (b : Basis n K M) (i₀ : n) (c : n → τ.symmetricAlgebraInvariants), b i₀ = ℓ ∧
      Function.Bijective (aeval (R := K) c) ∧
      ∀ i, (c i : SymmetricAlgebra K M) = ι K M (b i) ^ if i = i₀ then Nat.card I else 1 := by
  have : Finite I := Nat.finite_of_card_ne_zero fun h ↦ hI (by simp [h])
  have := Fintype.ofFinite n
  obtain ⟨b, i₀, hb, hfix⟩ :=
    τ.exists_basis_forall_apply_eq_of_sub_mem_span_singleton hI b₀ hℓ hτ
  have hχ (g : I) : ∃ a : K, τ g ℓ = a • ℓ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hτ g ℓ)
    exact ⟨1 - c, by rw [sub_smul, one_smul, hc, sub_sub_cancel]⟩
  choose χ hχ using hχ
  have hdvd := forall_pow_eq_one_iff_card_dvd hinj hb hfix hχ
  have hb' (g : I) (i : n) : τ g (b i) = (if i = i₀ then χ g else 1) • b i := by
    by_cases hi : i = i₀
    · simp [hi, hb, hχ]
    · simp [hi, hfix]
  have hmem (i : n) : ι K M (b i) ^ (if i = i₀ then Nat.card I else 1) ∈
      τ.symmetricAlgebraInvariants := by
    refine (τ.mem_symmetricAlgebraInvariants _).2 fun g ↦ ?_
    by_cases hi : i = i₀
    · let := τ.symmetricAlgebraMulSemiringAction
      rw [ite_eq_left hi, hi, hb, ← symmetricAlgebraMulSemiringAction_smul, smul_pow',
        symmetricAlgebraMulSemiringAction_smul, symmetricAlgebra_ι, hχ, map_smul, smul_pow,
        (hdvd _).2 dvd_rfl, one_smul]
    · simp [hi, hfix]
  refine ⟨b, i₀, fun i ↦ ⟨_, hmem i⟩, hb, (isBasicInvariants_of_apply_eq_smul (σ := n) hb'
    (fun i ↦ ?_) (fun e he i ↦ ?_) fun i ↦ rfl).bijective_aeval, fun i ↦ rfl⟩
  · split_ifs
    exacts [Nat.card_pos.ne', one_ne_zero]
  · split_ifs with hi
    · refine (hdvd _).1 fun g ↦ ?_
      have h := he g
      rwa [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Finset.prod_eq_single i₀
        (fun j _ hj ↦ by simp [hj]) (by simp), ite_eq_left rfl, ← hi] at h
    · exact one_dvd _

end Representation
