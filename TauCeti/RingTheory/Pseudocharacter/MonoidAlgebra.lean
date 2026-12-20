/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.Bilinear
public import TauCeti.Algebra.MonoidAlgebra.Basis
public import TauCeti.RingTheory.Pseudocharacter.Basic

/-!
# Pseudocharacters on an algebra with a basis and on a monoid algebra

Let `T : R → A` be a linear map with `T(xy) = T(yx)`. The alternating sum of the cycle terms of
`T` is multilinear in its entries. So the identities of a pseudocharacter hold on `R` when they
hold on a basis of `R`.

For the monoid algebra `A[Γ]` this gives an inverse pair of bijections between the `d`-dimensional
pseudocharacters on `A[Γ]` and the functions `τ : Γ → A` with `τ(xy) = τ(yx)`, `τ(1) = d` and
`∑_{σ ∈ S_{d+1}} sgn(σ) τ^σ(γ₁, …, γ_{d+1}) = 0` for all `γᵢ ∈ Γ`. The first map restricts to `Γ`,
and the second one extends linearly. Both maps commute with a change of the coefficient ring.

## Main declarations

* `TauCeti.cycleSumMultilinear`: the alternating sum of the cycle terms, as a multilinear map.
* `TauCeti.isPseudocharacter_iff_basis`: the pseudocharacter identities can be checked on a basis.
* `TauCeti.pseudocharacterMonoidAlgebraEquiv`: pseudocharacters on `A[Γ]` are functions on `Γ`.
* `TauCeti.map_cycleSum`: a ring homomorphism takes cycle sums to cycle sums.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Remark 11.8.
* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.10](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open Function

namespace TauCeti

section Multilinear

variable {A R : Type*} [CommRing A] [Semiring R] [Algebra A R]

/-- The alternating sum of the cycle terms of a central linear map is linear in each entry. -/
private theorem isLinearMap_cycleSum_update {T : R →ₗ[A] A} (hT : ∀ a b, T (a * b) = T (b * a)) :
    ∀ {n : ℕ} (x : Fin n → R) (i : Fin n), IsLinearMap A fun a ↦ cycleSum T (update x i a)
  | 0, _, i => i.elim0
  | n + 1, x, i => by
    have IH (p : Fin n → R) (k : Fin n) := isLinearMap_cycleSum_update hT p k
    rw [← Fin.snoc_init_self x]
    generalize Fin.init x = p, x (Fin.last n) = y
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · -- The last entry: each term of the recursion is linear in it.
      let L : R →ₗ[A] A := (LinearMap.mulRight A (cycleSum T p)).comp T -
        ∑ k, ((IH p k).mk' _).comp (LinearMap.mulRight A (p k))
      convert L.isLinear using 2 with a
      rw [Fin.update_snoc_last, cycleSum_snoc hT]
      simp [L, LinearMap.sum_apply]
    · -- Another entry: it occurs in one place in each term of the recursion.
      let L : R →ₗ[A] A := T y • (IH p i).mk' _ -
        ∑ k, if k = i then ((IH p i).mk' _).comp (LinearMap.mulLeft A y)
          else (IH (update p k (y * p k)) i).mk' _
      convert L.isLinear using 2 with a
      rw [← Fin.snoc_update, cycleSum_snoc hT]
      simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        IsLinearMap.mk'_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · subst hk
        simp
      · rw [update_of_ne hk, update_comm (Ne.symm hk)]
        rfl

/-- The alternating sum `∑_σ sgn(σ) T^σ(x)` of the cycle terms of a central linear map, as a
multilinear map. -/
def cycleSumMultilinear (T : R →ₗ[A] A) (hT : ∀ a b, T (a * b) = T (b * a)) (n : ℕ) :
    MultilinearMap (RingHom.id A) (fun _ : Fin n ↦ R) A where
  toFun := cycleSum T
  map_update_add' x i a b := by
    convert (isLinearMap_cycleSum_update hT x i).map_add a b
  map_update_smul' x i c a := by
    convert (isLinearMap_cycleSum_update hT x i).map_smul c a

@[simp]
theorem cycleSumMultilinear_apply (T : R →ₗ[A] A) (hT : ∀ a b, T (a * b) = T (b * a)) {n : ℕ}
    (x : Fin n → R) : cycleSumMultilinear T hT n x = cycleSum T x :=
  (rfl)

/-- **The identities of a pseudocharacter can be checked on a basis.** -/
theorem isPseudocharacter_iff_basis {ι : Type*} (b : Module.Basis ι A R) (T : R →ₗ[A] A) (d : ℕ) :
    IsPseudocharacter T d ↔ (∀ i j, T (b i * b j) = T (b j * b i)) ∧ T 1 = d ∧
      ∀ v : Fin (d + 1) → ι, cycleSum T (b ∘ v) = 0 := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ h.map_mul_comm _ _, h.map_one, fun _ ↦ h.cycleSum_eq_zero _⟩,
    fun ⟨hmul, hone, hsum⟩ ↦ ?_⟩
  have hT (x y : R) : T (x * y) = T (y * x) := by
    let B := (LinearMap.mul A R).compr₂ T
    have hB : B = B.flip := LinearMap.ext_basis b b fun i j ↦ by simpa [B] using hmul i j
    simpa [B] using LinearMap.congr_fun₂ hB x y
  refine ⟨hT, hone, fun x ↦ ?_⟩
  have h0 : cycleSumMultilinear T hT (d + 1) = 0 :=
    Module.Basis.ext_multilinear (fun _ ↦ b) fun v ↦ by simpa [comp_def] using hsum v
  simpa using DFunLike.congr_fun h0 x

end Multilinear

section RingHom

variable {A B R : Type*} [CommRing A] [CommRing B] [Monoid R]

/-- A ring homomorphism takes the cycle sums of `T` to the cycle sums of its composite with `T`. -/
theorem map_cycleSum (f : A →+* B) (T : R → A) {n : ℕ} (x : Fin n → R) :
    f (cycleSum T x) = cycleSum (f ∘ T) x := by
  simp [cycleSum_def, cycleTerm_def]

end RingHom

section MonoidAlgebra

variable {A Γ : Type*} [CommRing A] [Monoid Γ]

open MonoidAlgebra

/-- **A linear map on a monoid algebra is a pseudocharacter when its restriction to the monoid
satisfies the pseudocharacter identities.** -/
theorem isPseudocharacter_monoidAlgebra_iff (T : MonoidAlgebra A Γ →ₗ[A] A) (d : ℕ) :
    IsPseudocharacter T d ↔
      (∀ x y, T (single (x * y) 1) = T (single (y * x) 1)) ∧ T (single 1 1) = d ∧
        ∀ γ : Fin (d + 1) → Γ, cycleSum (fun g ↦ T (single g 1)) γ = 0 := by
  have key := isPseudocharacter_iff_basis (A := A) (R := MonoidAlgebra A Γ) (basis Γ A) T d
  refine key.trans ?_
  refine and_congr (by simp [single_mul_single]) (and_congr (by rw [one_def]) ?_)
  refine forall_congr' fun γ ↦ ?_
  have h : basis Γ A ∘ γ = MonoidAlgebra.of A Γ ∘ γ := funext fun i ↦ by simp
  rw [h, cycleSum_comp]
  rfl

variable (A Γ) in
/-- **Pseudocharacters on a monoid algebra are functions on the monoid.** Restriction to the monoid
and linear extension are inverse bijections between the `d`-dimensional pseudocharacters on `A[Γ]`
and the functions on `Γ` that satisfy the pseudocharacter identities. -/
def pseudocharacterMonoidAlgebraEquiv (d : ℕ) :
    {T : MonoidAlgebra A Γ →ₗ[A] A // IsPseudocharacter T d} ≃
      {τ : Γ → A // (∀ x y, τ (x * y) = τ (y * x)) ∧ τ 1 = d ∧
        ∀ γ : Fin (d + 1) → Γ, cycleSum τ γ = 0} :=
  ((basis Γ A).constr A).symm.toEquiv.subtypeEquiv fun T ↦
    (isPseudocharacter_monoidAlgebra_iff T d).trans (by
      have h : ((basis Γ A).constr A).symm T = fun g ↦ T (single g 1) := funext fun g ↦ by simp
      simp [h])

@[simp]
theorem pseudocharacterMonoidAlgebraEquiv_apply {d : ℕ}
    (T : {T : MonoidAlgebra A Γ →ₗ[A] A // IsPseudocharacter T d}) (g : Γ) :
    (pseudocharacterMonoidAlgebraEquiv A Γ d T).val g = T.val (single g 1) := by
  simp [pseudocharacterMonoidAlgebraEquiv]

@[simp]
theorem pseudocharacterMonoidAlgebraEquiv_symm_apply {d : ℕ}
    (τ : {τ : Γ → A // (∀ x y, τ (x * y) = τ (y * x)) ∧ τ 1 = d ∧
      ∀ γ : Fin (d + 1) → Γ, cycleSum τ γ = 0}) :
    ((pseudocharacterMonoidAlgebraEquiv A Γ d).symm τ).val = (basis Γ A).constr A τ.val :=
  (rfl)

/-- **Change of coefficients.** If the linear extension of `τ` to `A[Γ]` is a pseudocharacter, then
the linear extension of `f ∘ τ` to `B[Γ]` is a pseudocharacter, for a ring homomorphism
`f : A → B`. -/
theorem IsPseudocharacter.basis_constr_comp {B : Type*} [CommRing B] (f : A →+* B) {τ : Γ → A}
    {d : ℕ} (h : IsPseudocharacter ((basis Γ A).constr A τ) d) :
    IsPseudocharacter ((basis Γ B).constr B (f ∘ τ)) d := by
  have hA (g : Γ) : (basis Γ A).constr A τ (single g 1) = τ g := by
    rw [← basis_apply A g, Module.Basis.constr_basis]
  have hB (g : Γ) : (basis Γ B).constr B (f ∘ τ) (single g 1) = f (τ g) := by
    rw [← basis_apply B g, Module.Basis.constr_basis, comp_apply]
  rw [isPseudocharacter_monoidAlgebra_iff] at h ⊢
  simp only [hA, hB] at h ⊢
  refine ⟨fun x y ↦ congrArg f (h.1 x y), by rw [h.2.1, map_natCast], fun γ ↦ ?_⟩
  exact (map_cycleSum f τ γ).symm.trans (by rw [h.2.2 γ, map_zero])

end MonoidAlgebra

end TauCeti
