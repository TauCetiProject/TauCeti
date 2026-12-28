/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.JetAlgebra.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.Derivation.TwistedLeibniz
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Derivations of the arc algebra

A vector field on an affine scheme `Spec A` over `R` moves its arcs. More generally, for a
derivation `D` of `A` and a power series `f = ∑ fᵢ uⁱ`, the infinitesimal motion `f(u) D` of an arc
is a vector field on the arc space, that is, a derivation `D[f]` of the arc algebra. On the jet
coordinates it is

`D[f] (a⁽ᵏ⁾) = ∑_{i + j = k} fᵢ (D a)⁽ʲ⁾`,

so that `D[uⁿ]` sends `a⁽ᵏ⁾` to `(D a)⁽ᵏ⁻ⁿ⁾`, which is zero for `k < n`. The bracket is
`⁅D[f], E[g]⁆ = ⁅D, E⁆[f g]`. Hence an action of a Lie algebra `L` on `A` by derivations gives an
action of the formal currents `R⟦u⟧ ⊗ L` on the arc algebra, and we study its invariants.

An element of the arc algebra involves finitely many jet coordinates, so it is killed by `D[f]` for
every `f` as soon as it is killed by all the modes `D[uⁿ]`.

## Main definitions

* `TauCeti.ArcAlgebra.mkDerivation`: the derivation of the arc algebra with prescribed values on the
  jet coordinates.
* `TauCeti.ArcAlgebra.derivation`: the derivation `D[f]` of the arc algebra.
* `TauCeti.ArcAlgebra.currentAction`: the action of the currents `R⟦X⟧ ⊗[R] L` on the arc algebra of
  `A` induced by an action `ρ : L →ₗ⁅R⁆ Derivation R A A`.
* `TauCeti.ArcAlgebra.currentInvariants`: the subalgebra of invariants of this action.

## Main results

* `TauCeti.ArcAlgebra.lie_derivation`: the bracket `⁅D[f], E[g]⁆ = ⁅D, E⁆[f g]`.
* `TauCeti.ArcAlgebra.mem_currentInvariants_iff_forall_X_pow`: invariance is tested on the modes
  `uⁿ ⊗ x`.
* `TauCeti.ArcAlgebra.currentInvariants_comp_of_surjective`: the invariants depend only on the image
  of the acting Lie algebra.
* `TauCeti.ArcAlgebra.map_mem_currentInvariants`: an equivariant algebra map sends invariants to
  invariants.
* `TauCeti.ArcAlgebra.map_mapEquiv_currentInvariants`: an equivariant isomorphism identifies the
  invariants.
* `TauCeti.ArcAlgebra.jetCoord_mem_currentInvariants`: the jet coordinates of an invariant are
  invariant.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, 335–361, 2007.
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge University Press, 2007, Chapter
  3.
-/

public section

noncomputable section

open Finset PowerSeries
open scoped TensorProduct

namespace TauCeti.ArcAlgebra

open HasseSchmidtAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-! ### Derivations of the arc algebra from their values on the jet coordinates -/

section OfCoord

variable (δ : ℕ → A →ₗ[R] ArcAlgebra R A)
  (hδ : ∀ k a b, δ k (a * b) =
    ∑ q ∈ antidiagonal k, (jetCoord R ⊤ a q.1 * δ q.2 b + δ q.1 a * jetCoord R ⊤ b q.2))

/-- The point `a ↦ a⁽ᵏ⁾ + ε δₖ a` of the arc space over the dual numbers. -/
private def dualNumberDerivation :
    HasseSchmidtDerivation R A (TrivSqZeroExt (ArcAlgebra R A) (ArcAlgebra R A)) ⊤ where
  toFun k := (TrivSqZeroExt.inlAlgHom R _ _).toLinearMap ∘ₗ universalDerivation R A ⊤ k +
    (TrivSqZeroExt.inrHom _ _).restrictScalars R ∘ₗ δ k
  zeroth_map_one' := by
    have h : δ 0 1 = 0 := by simpa using hδ 0 1 1
    simp [h]
  leibniz' k _ a b := by
    ext
    · simp [jetCoord_mul (n := ⊤) le_top, TrivSqZeroExt.fst_sum]
    · simp [hδ, TrivSqZeroExt.snd_sum, mul_comm]
  eq_zero_of_lt' k hk := absurd hk (by simp)

private theorem fst_dualNumberDerivation (G : ArcAlgebra R A) :
    ((HasseSchmidtAlgebra.homEquiv R A ⊤ _).symm (dualNumberDerivation δ hδ) G).fst = G := by
  have h : (TrivSqZeroExt.fstHom R (ArcAlgebra R A) (ArcAlgebra R A)).comp
      ((HasseSchmidtAlgebra.homEquiv R A ⊤ _).symm (dualNumberDerivation δ hδ)) =
        AlgHom.id R _ := by
    ext a k
    simp [dualNumberDerivation]
  exact DFunLike.congr_fun h G

/-- **The derivation of the arc algebra with prescribed values on the jet coordinates**: the linear
maps `δₖ` satisfying the Leibniz rule for the products `(a b)⁽ᵏ⁾ = ∑_{i + j = k} a⁽ⁱ⁾ b⁽ʲ⁾` define
a derivation which sends `a⁽ᵏ⁾` to `δₖ a`. It is unique by
`TauCeti.HasseSchmidtAlgebra.derivation_ext`. -/
def mkDerivation : Derivation R (ArcAlgebra R A) (ArcAlgebra R A) :=
  (derivationToTrivSqZeroExtEquivLift R (ArcAlgebra R A) (ArcAlgebra R A)).symm
    ⟨(HasseSchmidtAlgebra.homEquiv R A ⊤ _).symm (dualNumberDerivation δ hδ),
      AlgHom.ext fun G ↦ fst_dualNumberDerivation δ hδ G⟩

@[simp]
theorem mkDerivation_jetCoord (a : A) (k : ℕ) :
    mkDerivation δ hδ (jetCoord R ⊤ a k) = δ k a := by
  simp only [mkDerivation, derivationToTrivSqZeroExtEquivLift_symm_apply, dualNumberDerivation]
  simp

end OfCoord

/-! ### The derivation attached to a derivation and a power series -/

section Construction

variable (f : R⟦X⟧) (D : Derivation R A A)

/-- The value of `D[f]` at the jet coordinate `a⁽ᵏ⁾`. -/
private def derivationCoord (k : ℕ) : A →ₗ[R] ArcAlgebra R A :=
  ∑ q ∈ antidiagonal k, coeff q.1 f • (universalDerivation R A ⊤ q.2 ∘ₗ D.toLinearMap)

private theorem derivationCoord_apply (k : ℕ) (a : A) :
    derivationCoord f D k a = ∑ q ∈ antidiagonal k, coeff q.1 f • jetCoord R ⊤ (D a) q.2 := by
  simp [derivationCoord]

/-- The generating series of the values of `D[f]` at the jet coordinates of `a` is the product of
`f` with the universal arc at `D a`. -/
private theorem coeff_map_mul_homEquiv_id (k : ℕ) (a : A) :
    coeff k (f.map (algebraMap R (ArcAlgebra R A)) * homEquiv R A _ (AlgHom.id R _) a) =
      ∑ q ∈ antidiagonal k, coeff q.1 f • jetCoord R ⊤ a q.2 := by
  simp [PowerSeries.coeff_mul, Algebra.smul_def]

private theorem derivationCoord_mul (k : ℕ) (a b : A) :
    derivationCoord f D k (a * b) =
      ∑ q ∈ antidiagonal k, (jetCoord R ⊤ a q.1 * derivationCoord f D q.2 b +
        derivationCoord f D q.1 a * jetCoord R ⊤ b q.2) := by
  let γ := homEquiv R A (ArcAlgebra R A) (AlgHom.id R _)
  have hγ (a : A) (k : ℕ) : jetCoord R ⊤ a k = coeff k (γ a) := by simp [γ]
  have hD (k : ℕ) (a : A) : derivationCoord f D k a =
      coeff k (f.map (algebraMap R (ArcAlgebra R A)) * γ (D a)) := by
    rw [derivationCoord_apply, coeff_map_mul_homEquiv_id]
  simp only [hD, hγ, sum_add_distrib, ← PowerSeries.coeff_mul, ← map_add]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add γ, map_mul γ, map_mul γ]
  congr 1
  ring

end Construction

/-- The derivation `D[f]` of the arc algebra, before recording that it is bilinear. -/
private def derivationAux (f : R⟦X⟧) (D : Derivation R A A) :
    Derivation R (ArcAlgebra R A) (ArcAlgebra R A) :=
  mkDerivation (derivationCoord f D) (derivationCoord_mul f D)

private theorem derivationAux_jetCoord (f : R⟦X⟧) (D : Derivation R A A) (a : A) (k : ℕ) :
    derivationAux f D (jetCoord R ⊤ a k) = derivationCoord f D k a :=
  mkDerivation_jetCoord _ _ a k

/-- The **derivation `D[f]` of the arc algebra** attached to a power series `f` and a derivation `D`
of `A`, as a bilinear map in `f` and `D`: the vector field on the arc space of `Spec A` moving an
arc in the direction `f(u) D`. See `TauCeti.ArcAlgebra.derivation_jetCoord` for its values. -/
def derivation :
    R⟦X⟧ →ₗ[R] Derivation R A A →ₗ[R] Derivation R (ArcAlgebra R A) (ArcAlgebra R A) :=
  LinearMap.mk₂ R derivationAux
    (fun f g D ↦ by
      ext a k
      simp [derivationAux_jetCoord, derivationCoord_apply, add_smul, sum_add_distrib])
    (fun c f D ↦ by
      ext a k
      simp [derivationAux_jetCoord, derivationCoord_apply, smul_sum, mul_smul])
    (fun f D E ↦ by
      ext a k
      simp [derivationAux_jetCoord, derivationCoord_apply, sum_add_distrib])
    (fun c f D ↦ by
      ext a k
      simp [derivationAux_jetCoord, derivationCoord_apply, smul_sum, smul_comm c])

/-- **The value of `D[f]` at a jet coordinate**: `D[f] (a⁽ᵏ⁾) = ∑_{i + j = k} fᵢ (D a)⁽ʲ⁾`. -/
theorem derivation_jetCoord (f : R⟦X⟧) (D : Derivation R A A) (a : A) (k : ℕ) :
    derivation f D (jetCoord R ⊤ a k) =
      ∑ q ∈ antidiagonal k, coeff q.1 f • jetCoord R ⊤ (D a) q.2 := by
  rw [derivation, LinearMap.mk₂_apply, derivationAux_jetCoord, derivationCoord_apply]

/-- The value of `D[f]` at a jet coordinate as a coefficient of the product of `f` with the
universal arc at `D a`. -/
theorem derivation_jetCoord_eq_coeff (f : R⟦X⟧) (D : Derivation R A A) (a : A) (k : ℕ) :
    derivation f D (jetCoord R ⊤ a k) = coeff k (f.map (algebraMap R (ArcAlgebra R A)) *
      homEquiv R A (ArcAlgebra R A) (AlgHom.id R _) (D a)) := by
  rw [derivation_jetCoord, coeff_map_mul_homEquiv_id]

/-- The mode `D[uⁿ]` lowers the order of a jet coordinate by `n`. -/
@[simp]
theorem derivation_X_pow_jetCoord (n : ℕ) (D : Derivation R A A) (a : A) (k : ℕ) :
    derivation (X ^ n) D (jetCoord R ⊤ a k) =
      if n ≤ k then jetCoord R ⊤ (D a) (k - n) else 0 := by
  rw [derivation_jetCoord, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [coeff_X_pow]

/-- The derivation `D[1]` acts on the jet coordinates of each order by `D`. -/
@[simp]
theorem derivation_one_jetCoord (D : Derivation R A A) (a : A) (k : ℕ) :
    derivation 1 D (jetCoord R ⊤ a k) = jetCoord R ⊤ (D a) k := by
  simpa using derivation_X_pow_jetCoord 0 D a k

/-- **The bracket of two vector fields on the arc space**: `⁅D[f], E[g]⁆ = ⁅D, E⁆[f g]`. -/
theorem lie_derivation (f g : R⟦X⟧) (D E : Derivation R A A) :
    ⁅derivation f D, derivation g E⁆ = derivation (f * g) ⁅D, E⁆ := by
  let γ := homEquiv R A (ArcAlgebra R A) (AlgHom.id R _)
  -- `F f` is the power series `f` over the arc algebra.
  let F := PowerSeries.map (algebraMap R (ArcAlgebra R A))
  have h (f : R⟦X⟧) (D : Derivation R A A) (a : A) (k : ℕ) :
      derivation f D (jetCoord R ⊤ a k) = coeff k (F f * γ (D a)) :=
    derivation_jetCoord_eq_coeff f D a k
  -- Both composites are computed by the generating series `f g γ(D (E a))`.
  have key (f g : R⟦X⟧) (D E : Derivation R A A) (a : A) (k : ℕ) :
      derivation f D (derivation g E (jetCoord R ⊤ a k)) = coeff k (F (g * f) * γ (D (E a))) := by
    rw [derivation_jetCoord, map_mul F, mul_assoc, PowerSeries.coeff_mul]
    simp only [map_sum, Derivation.map_smul, h]
    simp only [F, coeff_map, Algebra.smul_def]
  ext a k
  rw [Derivation.commutator_apply, key, key, h, mul_comm g f, Derivation.commutator_apply]
  simp only [map_sub, mul_sub]

/-- **Naturality**: if an algebra map `φ : A → A'` intertwines `D` and `D'`, then the induced map of
arc algebras intertwines `D[f]` and `D'[f]`. -/
theorem map_derivation {A' : Type*} [CommRing A'] [Algebra R A'] {φ : A →ₐ[R] A'}
    {D : Derivation R A A} {D' : Derivation R A' A'} (h : ∀ a, φ (D a) = D' (φ a)) (f : R⟦X⟧)
    (G : ArcAlgebra R A) : map φ (derivation f D G) = derivation f D' (map φ G) := by
  -- Both sides are linear in `G`, satisfy the Leibniz rule over `map φ`, and agree on generators.
  have key : (map φ).toLinearMap ∘ₗ (derivation f D).toLinearMap =
      (derivation f D').toLinearMap ∘ₗ (map φ).toLinearMap :=
    eq_of_twistedLeibniz_of_adjoin_eq_top (map φ) (map φ) (by simp [mul_comm])
      (by simp [mul_comm]) adjoin_range_jetCoord
      (Set.forall_mem_range.2 fun p ↦ by simp [derivation_jetCoord, h])
  exact LinearMap.congr_fun key G

/-- **Local finiteness**: an element of the arc algebra involves finitely many jet coordinates, so
it is killed by `D[f]` for every power series `f` of sufficiently high order. -/
theorem exists_forall_X_pow_dvd_derivation_eq_zero (D : Derivation R A A) (G : ArcAlgebra R A) :
    ∃ N : ℕ, ∀ f : R⟦X⟧, X ^ N ∣ f → derivation f D G = 0 := by
  have hG : G ∈ Algebra.adjoin R (Set.range fun p : A × ℕ ↦ jetCoord R ⊤ p.1 p.2) :=
    adjoin_range_jetCoord (R := R) (A := A) (n := ⊤) ▸ Algebra.mem_top
  induction hG using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨⟨a, k⟩, rfl⟩ := hx
    refine ⟨k + 1, fun f hf ↦ ?_⟩
    rw [derivation_jetCoord]
    refine sum_eq_zero fun q hq ↦ ?_
    rw [X_pow_dvd_iff.1 hf q.1 (by have := mem_antidiagonal.1 hq; omega), zero_smul]
  | algebraMap r => exact ⟨0, fun f _ ↦ Derivation.map_algebraMap _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨max M N, fun f hf ↦ ?_⟩
    rw [map_add, hM f ((pow_dvd_pow _ (le_max_left M N)).trans hf),
      hN f ((pow_dvd_pow _ (le_max_right M N)).trans hf), add_zero]
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨max M N, fun f hf ↦ ?_⟩
    rw [Derivation.leibniz, hM f ((pow_dvd_pow _ (le_max_left M N)).trans hf),
      hN f ((pow_dvd_pow _ (le_max_right M N)).trans hf), smul_zero, smul_zero, add_zero]

/-- An element of the arc algebra killed by all the modes `D[uⁿ]` is killed by `D[f]` for every
power series `f`. -/
theorem derivation_eq_zero_of_forall_X_pow {D : Derivation R A A} {G : ArcAlgebra R A}
    (h : ∀ n : ℕ, derivation (X ^ n) D G = 0) (f : R⟦X⟧) : derivation f D G = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_X_pow_dvd_derivation_eq_zero D G
  -- `f` is the sum of its truncation, a polynomial, and a multiple of `u ^ N`.
  have hp (p : Polynomial R) : derivation (p : R⟦X⟧) D G = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, h]
  rw [← sub_add_cancel f (trunc N f : R⟦X⟧), map_add, LinearMap.add_apply, add_apply,
    hN _ (X_pow_dvd_sub_trunc N f), hp, add_zero]

/-! ### The action of formal currents -/

section Currents

variable {L : Type*} [LieRing L] [LieAlgebra R L]

/-- **The action of formal currents on the arc algebra**: if a Lie algebra `L` acts on `A` by
derivations through `ρ`, then the formal currents `R⟦X⟧ ⊗[R] L` act on the arc algebra of `A` by
derivations, `f ⊗ x` acting by `(ρ x)[f]`. -/
def currentAction (ρ : L →ₗ⁅R⁆ Derivation R A A) :
    R⟦X⟧ ⊗[R] L →ₗ⁅R⁆ Derivation R (ArcAlgebra R A) (ArcAlgebra R A) where
  toLinearMap := TensorProduct.lift (derivation.compl₂ (ρ : L →ₗ[R] Derivation R A A))
  map_lie' {u v} := by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp_all
    | tmul f x =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp_all
      | tmul g y => simp [lie_derivation]

@[simp]
theorem currentAction_tmul (ρ : L →ₗ⁅R⁆ Derivation R A A) (f : R⟦X⟧) (x : L) :
    currentAction ρ (f ⊗ₜ x) = derivation f (ρ x) := by
  -- `currentAction ρ` is `TensorProduct.lift` of the bilinear map `(f, x) ↦ (ρ x)[f]`
  exact TensorProduct.lift.tmul f x

/-- The **invariants of the formal currents** in the arc algebra: the functions on the arc space of
`Spec A` killed by the action `TauCeti.ArcAlgebra.currentAction ρ` of `R⟦X⟧ ⊗[R] L`. -/
def currentInvariants (ρ : L →ₗ⁅R⁆ Derivation R A A) : Subalgebra R (ArcAlgebra R A) :=
  ⨅ u : R⟦X⟧ ⊗[R] L, (currentAction ρ u).kerSubalgebra

variable {ρ : L →ₗ⁅R⁆ Derivation R A A}

@[simp]
theorem mem_currentInvariants {G : ArcAlgebra R A} :
    G ∈ currentInvariants ρ ↔ ∀ u : R⟦X⟧ ⊗[R] L, currentAction ρ u G = 0 := by
  simp [currentInvariants, Algebra.mem_iInf]

/-- An element of the arc algebra is invariant exactly when it is killed by `(ρ x)[f]` for all `f`
and `x`. -/
theorem mem_currentInvariants_iff_forall_derivation {G : ArcAlgebra R A} :
    G ∈ currentInvariants ρ ↔ ∀ (f : R⟦X⟧) (x : L), derivation f (ρ x) G = 0 := by
  refine mem_currentInvariants.trans ⟨fun h f x ↦ by simpa using h (f ⊗ₜ x), fun h u ↦ ?_⟩
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp [hu, hv]
  | tmul f x => simpa using h f x

/-- **Invariance is tested on modes**: an element of the arc algebra is invariant under all formal
currents exactly when it is killed by the currents `uⁿ ⊗ x`. -/
theorem mem_currentInvariants_iff_forall_X_pow {G : ArcAlgebra R A} :
    G ∈ currentInvariants ρ ↔ ∀ (n : ℕ) (x : L), derivation (X ^ n) (ρ x) G = 0 := by
  rw [mem_currentInvariants_iff_forall_derivation]
  exact ⟨fun h n ↦ h _, fun h f x ↦ derivation_eq_zero_of_forall_X_pow (h · x) f⟩

/-- **The jet coordinates of an invariant are invariant**: if `a : A` is killed by `L`, then every
`a⁽ᵏ⁾` is killed by the formal currents. -/
theorem jetCoord_mem_currentInvariants {a : A} (ha : ∀ x, ρ x a = 0) (k : ℕ) :
    jetCoord R ⊤ a k ∈ currentInvariants ρ :=
  mem_currentInvariants_iff_forall_derivation.2 fun f x ↦ by simp [derivation_jetCoord, ha]

/-- Letting a Lie algebra act through a surjective homomorphism does not change the invariants of
the formal currents. -/
theorem currentInvariants_comp_of_surjective {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (ρ : L →ₗ⁅R⁆ Derivation R A A) {f : L' →ₗ⁅R⁆ L} (hf : Function.Surjective f) :
    currentInvariants (ρ.comp f) = currentInvariants ρ := by
  ext G
  simp only [mem_currentInvariants_iff_forall_derivation, LieHom.comp_apply, hf.forall]

variable {A' : Type*} [CommRing A'] [Algebra R A'] {ρ' : L →ₗ⁅R⁆ Derivation R A' A'}

/-- An `L`-equivariant algebra map `A → A'` induces a map of arc algebras that is equivariant for
the formal currents. -/
theorem map_currentAction {φ : A →ₐ[R] A'} (h : ∀ x a, φ (ρ x a) = ρ' x (φ a)) (u : R⟦X⟧ ⊗[R] L)
    (G : ArcAlgebra R A) : map φ (currentAction ρ u G) = currentAction ρ' u (map φ G) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp [hu, hv]
  | tmul f x => simpa using map_derivation (h x) f G

/-- An `L`-equivariant algebra map `A → A'` sends the invariants of the formal currents to
invariants. -/
theorem map_mem_currentInvariants {φ : A →ₐ[R] A'} (h : ∀ x a, φ (ρ x a) = ρ' x (φ a))
    {G : ArcAlgebra R A} (hG : G ∈ currentInvariants ρ) : map φ G ∈ currentInvariants ρ' :=
  mem_currentInvariants.2 fun u ↦ by
    rw [← map_currentAction h, mem_currentInvariants.1 hG u, map_zero]

/-- **An equivariant isomorphism identifies the invariants**: an `L`-equivariant isomorphism
`A ≃ A'` induces an isomorphism of arc algebras which carries the invariants of the formal currents
onto the invariants. -/
theorem map_mapEquiv_currentInvariants (e : A ≃ₐ[R] A') (h : ∀ x a, e (ρ x a) = ρ' x (e a)) :
    (currentInvariants ρ).map (mapEquiv ⊤ e : ArcAlgebra R A →ₐ[R] ArcAlgebra R A') =
      currentInvariants ρ' := by
  refine le_antisymm (Subalgebra.map_le.2 fun G hG ↦ ?_) fun G hG ↦ ?_
  · simpa using map_mem_currentInvariants (φ := (e : A →ₐ[R] A')) h hG
  · have h' (x a) : e.symm (ρ' x a) = ρ x (e.symm a) := e.injective <| by simp [h]
    exact ⟨mapEquiv ⊤ e.symm G, by
      simpa using map_mem_currentInvariants (φ := (e.symm : A' →ₐ[R] A)) h' hG, by
      simp [← mapEquiv_symm]⟩

end Currents

end TauCeti.ArcAlgebra
