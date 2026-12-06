/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.AdicCompletion.FactorialPower
public import TauCeti.RingTheory.Idempotents.Localization
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# The Taylor–Wiles projector

Let `R` be a commutative ring with an ideal `I`, and let `S` be a commutative `R`-algebra which is
`I`-adically complete with finite quotients `S ⧸ I ^ k • S`; the typical case is a finite algebra
over a complete noetherian local ring `O` with finite residue field, such as a Hecke algebra
at Taylor–Wiles level. Fix a finite set `Q`, and for each `x ∈ Q` an element `V x : S` and a
polynomial `q x : R[X]`. The **Taylor–Wiles projector** is the `I`-adic limit

  `e_Q = lim_n (∏ x ∈ Q, q x (V x)) ^ n !`,

the factorial idempotent (`Ideal.factorialIdempotent`) of `∏ x ∈ Q, q x (V x)`.

In the application, `V x` is the Hecke operator at an auxiliary prime `x`, and the reduction of
`P_x = (X - α_x) * q x` is the characteristic polynomial of a residual Frobenius at `x` with
simple root `α_x`. When every residual eigenvalue of every `V x` is a root of `P_x`, the
projector `e_Q` cuts out the part of the Hecke algebra where `V x` has residual eigenvalue `α_x`
for every `x ∈ Q`. This file proves the ring-theoretic properties behind that:

* `Ideal.isIdempotentElem_taylorWilesProjector`: `e_Q` is idempotent;
* `Ideal.taylorWilesProjector_eq_prod`: `e_Q` is the product over `x ∈ Q` of the factorial
  idempotents of the `q x (V x)`; in particular `e_∅ = 1`;
* `Ideal.taylorWilesProjector_congr`: `e_Q` depends on the polynomials `q x` only through their
  reductions modulo `I`, so it does not depend on the choice of lifts of residual polynomials;
* `Ideal.Quotient.mk_taylorWilesProjector_eq_one_iff`,
  `Ideal.Quotient.mk_taylorWilesProjector_eq_zero_iff`: modulo a prime `𝔭` over `I`, `e_Q` is
  `1` if no `V x` is a root of `q x` modulo `𝔭`, and `0` otherwise;
* `Ideal.Quotient.mk_taylorWilesProjector_eq_one_iff_of_mem`: if moreover every `V x` is a root
  of `(X - a x) * q x` modulo `𝔭`, with `a x` not a root of `q x` modulo `𝔭`, then `e_Q` is `1`
  modulo `𝔭` exactly when `V x ≡ a x` modulo `𝔭` for every `x ∈ Q`;
* `AlgHom.map_taylorWilesProjector`: `e_Q` is natural for algebra homomorphisms between
  commutative algebras, for instance for the surjection of a Hecke algebra onto the commutative
  algebra by which it acts on a single module.

On an `S`-module `M` the projector cuts out the part of `M` living at the maximal ideals of `S`
where no `V x` is a root of `q x` (every maximal ideal of `S` contains the extension of `I`,
because `S` is `I`-adically complete): localized at such a maximal ideal `𝔫`, the module `e_Q M`
is `M_𝔫`, and localized at any other maximal ideal it is zero. For a finite module over a finite
algebra over a complete local ring, which is the sum of its localizations at maximal ideals, this
is the statement that `e_Q M` is the sum of the `M_𝔫` over the selected `𝔫`.

* `Ideal.taylorWilesProjector_smul_localizedModule_eq_self`,
  `Ideal.taylorWilesProjector_smul_localizedModule_eq_zero`: on the localization `M_𝔭` at a prime
  `𝔭` over `I`, `e_Q` acts as the identity if no `V x` is a root of `q x` modulo `𝔭`, and as zero
  otherwise;
* `Ideal.mem_taylorWilesProjector_smul_top_iff`: an element of `M` lies in `e_Q M` exactly when it
  vanishes in `M_𝔫` for every maximal ideal `𝔫` at which some `V x` is a root of `q x`;
* `Ideal.isLocalizedModule_smulTopRetraction_taylorWilesProjector`: if `𝔪` is the only maximal
  ideal in the support of `M` at which no `V x` is a root of `q x`, then the projection
  `M → e_Q M` is the localization of `M` at `𝔪`;
* `Ideal.isLocalizedModule_smulTopRetraction_taylorWilesProjector_of_mem`: in particular, if every
  `V x` acts on `M` with residual eigenvalues that are roots of `(X - a x) * q x`, with `q x (a x)`
  a unit, then `e_Q M` is the localization of `M` at the maximal ideal `𝔪` where `V x ≡ a x` for
  every `x ∈ Q`, provided `𝔪` is the only such maximal ideal in the support of `M`.

## References

* F. Calegari, D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §7.1 and §9.3, Conjecture B(5).
* F. Calegari, D. Geraghty, M. Harris, *Bloch–Kato conjectures for automorphic motives*,
  appendix to Duke Math. J. 169 (2020), arXiv:1907.08694v1, §3.1, Theorem 3.2.
-/

public section

open Polynomial
open scoped Pointwise

namespace Ideal

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)

/-- The **Taylor–Wiles projector** `e_Q = lim_n (∏ x ∈ Q, q x (V x)) ^ n !`: the factorial
idempotent of the product over `x ∈ Q` of the values `q x (V x)`. -/
noncomputable def taylorWilesProjector (Q : Finset ι) (q : ι → R[X]) (V : ι → S) : S :=
  I.factorialIdempotent (∏ x ∈ Q, aeval (V x) (q x))

theorem taylorWilesProjector_def (Q : Finset ι) (q : ι → R[X]) (V : ι → S) :
    I.taylorWilesProjector Q q V = I.factorialIdempotent (∏ x ∈ Q, aeval (V x) (q x)) := by
  rw [taylorWilesProjector]

variable {I} {Q : Finset ι} {q : ι → R[X]} {V : ι → S}

/-- The Taylor–Wiles projector of the empty set is `1`. -/
@[simp]
theorem taylorWilesProjector_empty [IsHausdorff I S] :
    I.taylorWilesProjector (∅ : Finset ι) q V = 1 := by
  simp [taylorWilesProjector_def]

variable [∀ k, Finite (S ⧸ (I ^ k • ⊤ : Submodule R S))]

section Complete

variable [IsAdicComplete I S]

/-- The Taylor–Wiles projector is idempotent. -/
theorem isIdempotentElem_taylorWilesProjector :
    IsIdempotentElem (I.taylorWilesProjector Q q V) :=
  isIdempotentElem_factorialIdempotent _

/-- The Taylor–Wiles projector is the product over `x ∈ Q` of the factorial idempotents of the
values `q x (V x)`. -/
theorem taylorWilesProjector_eq_prod :
    I.taylorWilesProjector Q q V = ∏ x ∈ Q, I.factorialIdempotent (aeval (V x) (q x)) :=
  factorialIdempotent_prod _ _

/-- Adding a point `y` to `Q` multiplies the Taylor–Wiles projector by the factorial idempotent of
`q y (V y)`. -/
theorem taylorWilesProjector_insert [DecidableEq ι] {y : ι} (hy : y ∉ Q) :
    I.taylorWilesProjector (insert y Q) q V =
      I.factorialIdempotent (aeval (V y) (q y)) * I.taylorWilesProjector Q q V := by
  rw [taylorWilesProjector_eq_prod, taylorWilesProjector_eq_prod, Finset.prod_insert hy]

/-- **The Taylor–Wiles projector does not depend on the lifts of the polynomials.** If `q x` and
`q' x` have the same reduction modulo `I` for every `x ∈ Q`, the two Taylor–Wiles projectors
agree. -/
theorem taylorWilesProjector_congr {q' : ι → R[X]}
    (h : ∀ x ∈ Q, (q x).map (Quotient.mk I) = (q' x).map (Quotient.mk I)) :
    I.taylorWilesProjector Q q V = I.taylorWilesProjector Q q' V := by
  refine factorialIdempotent_eq_of_sub_mem_radical (le_radical ?_)
  rw [← Quotient.eq, map_prod, map_prod]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  -- Modulo `I S`, the value `p (V x)` is computed from the reduction of `p` modulo `I`.
  simp only [aeval_def, hom_eval₂, ← quotientMap_comp_mk le_comap_map, ← eval₂_map, h x hx]

end Complete

section Precomplete

variable [IsPrecomplete I S]

/-- **The Taylor–Wiles projector modulo a prime.** Modulo a prime ideal `𝔭` containing the
extension of `I`, the Taylor–Wiles projector is `1` exactly when no `V x` is a root of `q x`
modulo `𝔭`. -/
theorem Quotient.mk_taylorWilesProjector_eq_one_iff (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) :
    Quotient.mk 𝔭 (I.taylorWilesProjector Q q V) = 1 ↔ ∀ x ∈ Q, aeval (V x) (q x) ∉ 𝔭 := by
  classical
  rw [taylorWilesProjector_def, Quotient.mk_factorialIdempotent 𝔭 hI, IsPrime.prod_mem_iff]
  split_ifs with h
  · obtain ⟨x, hx, hmem⟩ := h
    exact iff_of_false zero_ne_one fun h' ↦ h' x hx hmem
  · exact iff_of_true rfl fun x hx hmem ↦ h ⟨x, hx, hmem⟩

/-- Modulo a prime ideal `𝔭` containing the extension of `I`, the Taylor–Wiles projector is `0`
exactly when some `V x` is a root of `q x` modulo `𝔭`. -/
theorem Quotient.mk_taylorWilesProjector_eq_zero_iff (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) :
    Quotient.mk 𝔭 (I.taylorWilesProjector Q q V) = 0 ↔ ∃ x ∈ Q, aeval (V x) (q x) ∈ 𝔭 := by
  classical
  rw [taylorWilesProjector_def, Quotient.mk_factorialIdempotent 𝔭 hI, IsPrime.prod_mem_iff]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_zero h

/-- A prime ideal `𝔭` containing the extension of `I` contains the Taylor–Wiles projector exactly
when some `V x` is a root of `q x` modulo `𝔭`. -/
theorem taylorWilesProjector_mem_iff (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) :
    I.taylorWilesProjector Q q V ∈ 𝔭 ↔ ∃ x ∈ Q, aeval (V x) (q x) ∈ 𝔭 := by
  rw [← Quotient.eq_zero_iff_mem, Quotient.mk_taylorWilesProjector_eq_zero_iff 𝔭 hI]

/-- **The Taylor–Wiles projector selects the eigenvalue `a x`.** Let `𝔭` be a prime ideal
containing the extension of `I` such that, for every `x ∈ Q`, `V x` is a root of
`P_x = (X - a x) * q x` modulo `𝔭` and `a x` is not a root of `q x` modulo `𝔭`. Then the
Taylor–Wiles projector is `1` modulo `𝔭` exactly when `V x ≡ a x` modulo `𝔭` for every `x ∈ Q`,
that is, when `𝔭` contains every `V x - a x`. -/
theorem Quotient.mk_taylorWilesProjector_eq_one_iff_of_mem (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) (a : ι → R)
    (hroot : ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔭)
    (hsimple : ∀ x ∈ Q, algebraMap R S ((q x).eval (a x)) ∉ 𝔭) :
    Quotient.mk 𝔭 (I.taylorWilesProjector Q q V) = 1 ↔
      ∀ x ∈ Q, V x - algebraMap R S (a x) ∈ 𝔭 := by
  rw [mk_taylorWilesProjector_eq_one_iff 𝔭 hI]
  refine forall₂_congr fun x hx ↦ ⟨fun hq ↦ ?_, fun hV hq ↦ hsimple x hx ?_⟩
  · have h := hroot x hx
    rw [map_mul, map_sub, aeval_X, aeval_C] at h
    exact (IsPrime.mem_or_mem ‹_› h).resolve_right hq
  · -- Modulo `𝔭`, `V x` is `a x`, so `q x (V x)` is `q x (a x)`.
    have key := aeval_sub_algebraMap_eval_mul_mem (e := 1) (by rwa [mul_one] : _ ∈ 𝔭) (q x)
    rw [mul_one] at key
    simpa using sub_mem hq key

/-- **Naturality of the Taylor–Wiles projector.** An algebra homomorphism into an `I`-adically
separated commutative algebra carries the Taylor–Wiles projector of `V` to that of its image. -/
@[simp]
theorem _root_.AlgHom.map_taylorWilesProjector {S' : Type*} [CommRing S'] [Algebra R S']
    [IsHausdorff I S'] (f : S →ₐ[R] S') :
    f (I.taylorWilesProjector Q q V) = I.taylorWilesProjector Q q (f ∘ V) := by
  simp [taylorWilesProjector_def, map_prod, aeval_algHom_apply]

end Precomplete

section Module

/-! ### The Taylor–Wiles projector on modules -/

variable [IsAdicComplete I S] {M : Type*} [AddCommMonoid M] [Module S M]

/-- **The Taylor–Wiles projector is the identity at a selected prime.** On the localization `M_𝔭`
at a prime `𝔭` over `I` at which no `V x` is a root of `q x`, the Taylor–Wiles projector acts as
the identity. -/
theorem taylorWilesProjector_smul_localizedModule_eq_self (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) (h : ∀ x ∈ Q, aeval (V x) (q x) ∉ 𝔭)
    (y : LocalizedModule 𝔭.primeCompl M) : I.taylorWilesProjector Q q V • y = y :=
  isIdempotentElem_taylorWilesProjector.smul_localizedModule_eq_self
    ((taylorWilesProjector_mem_iff 𝔭 hI).not.2 fun ⟨x, hx, hmem⟩ ↦ h x hx hmem) y

/-- **The Taylor–Wiles projector vanishes at a discarded prime.** On the localization `M_𝔭` at a
prime `𝔭` over `I` at which some `V x` is a root of `q x`, the Taylor–Wiles projector acts as
zero. -/
theorem taylorWilesProjector_smul_localizedModule_eq_zero (𝔭 : Ideal S) [𝔭.IsPrime]
    (hI : I.map (algebraMap R S) ≤ 𝔭) (h : ∃ x ∈ Q, aeval (V x) (q x) ∈ 𝔭)
    (y : LocalizedModule 𝔭.primeCompl M) : I.taylorWilesProjector Q q V • y = 0 :=
  isIdempotentElem_taylorWilesProjector.smul_localizedModule_eq_zero
    (isIdempotentElem_taylorWilesProjector.one_sub_mem_iff_notMem.not.2
      (not_not.2 ((taylorWilesProjector_mem_iff 𝔭 hI).2 h))) y

/-- **The range of the Taylor–Wiles projector on a module.** An element of an `S`-module `M`
lies in `e_Q M` exactly when it maps to zero in `M_𝔫` for every maximal ideal `𝔫` of `S` at
which some `V x` is a root of `q x`. -/
theorem mem_taylorWilesProjector_smul_top_iff {m : M} :
    m ∈ I.taylorWilesProjector Q q V • (⊤ : Submodule S M) ↔
      ∀ (𝔫 : Ideal S) [𝔫.IsMaximal], (∃ x ∈ Q, aeval (V x) (q x) ∈ 𝔫) →
        LocalizedModule.mk m (1 : 𝔫.primeCompl) = 0 := by
  -- Every maximal ideal contains the extension of `I`, which lies in the Jacobson radical.
  have hJ := (TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := S)).map_le_jacobson
  rw [isIdempotentElem_taylorWilesProjector.mem_smul_top_iff_forall_isMaximal]
  exact forall_congr' fun 𝔫 ↦ forall_congr' fun _ ↦ by
    rw [taylorWilesProjector_mem_iff 𝔫 (hJ.trans (Ring.jacobson_le_of_isMaximal 𝔫))]

/-- **The Taylor–Wiles projector cuts out a localization.** Let `𝔪` be a maximal ideal of `S` at
which no `V x` is a root of `q x`, such that `M_𝔫 = 0` at every other maximal ideal `𝔫` with this
property. Then the projection `m ↦ e_Q • m` of `M` onto `e_Q M` is a localization of `M` at
`𝔪`. -/
theorem isLocalizedModule_smulTopRetraction_taylorWilesProjector (𝔪 : Ideal S) [𝔪.IsMaximal]
    (h𝔪 : ∀ x ∈ Q, aeval (V x) (q x) ∉ 𝔪)
    (h : ∀ (𝔫 : Ideal S) [𝔫.IsMaximal], (∀ x ∈ Q, aeval (V x) (q x) ∉ 𝔫) → 𝔫 ≠ 𝔪 →
      Subsingleton (LocalizedModule 𝔫.primeCompl M)) :
    IsLocalizedModule 𝔪.primeCompl (TauCeti.smulTopRetraction (S := S)
      (I.taylorWilesProjector Q q V) :
        M →ₗ[S] ↥(I.taylorWilesProjector Q q V • (⊤ : Submodule S M))) := by
  -- Every maximal ideal contains the extension of `I`, which lies in the Jacobson radical.
  have hJ := (TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := S)).map_le_jacobson
  refine isIdempotentElem_taylorWilesProjector.isLocalizedModule_smulTopRetraction 𝔪 ?_
    fun 𝔫 _ he h𝔫 ↦ h 𝔫 (fun x hx hmem ↦ he ?_) h𝔫
  · exact (taylorWilesProjector_mem_iff 𝔪 (hJ.trans (Ring.jacobson_le_of_isMaximal 𝔪))).not.2
      fun ⟨x, hx, hmem⟩ ↦ h𝔪 x hx hmem
  · exact (taylorWilesProjector_mem_iff 𝔫 (hJ.trans (Ring.jacobson_le_of_isMaximal 𝔫))).2
      ⟨x, hx, hmem⟩

/-- **The Taylor–Wiles projector cuts out the localization at `m_Q`.** Suppose that `q x (a x)`
is a unit for every `x ∈ Q`, that at every maximal ideal in the support of `M` each `V x` is a
root of `(X - a x) * q x`, and that `𝔪` is a maximal ideal containing every `V x - a x` which is
the only such maximal ideal in the support of `M`. Then the projection `m ↦ e_Q • m` of `M` onto
`e_Q M` is a localization of `M` at `𝔪`. -/
theorem isLocalizedModule_smulTopRetraction_taylorWilesProjector_of_mem (𝔪 : Ideal S)
    [𝔪.IsMaximal] (a : ι → R)
    (hsimple : ∀ x ∈ Q, IsUnit (algebraMap R S ((q x).eval (a x))))
    (h𝔪 : ∀ x ∈ Q, V x - algebraMap R S (a x) ∈ 𝔪)
    (hroot : ∀ (𝔫 : Ideal S) [𝔫.IsMaximal], Nontrivial (LocalizedModule 𝔫.primeCompl M) →
      ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔫)
    (huniq : ∀ (𝔫 : Ideal S) [𝔫.IsMaximal], Nontrivial (LocalizedModule 𝔫.primeCompl M) →
      (∀ x ∈ Q, V x - algebraMap R S (a x) ∈ 𝔫) → 𝔫 = 𝔪) :
    IsLocalizedModule 𝔪.primeCompl (TauCeti.smulTopRetraction (S := S)
      (I.taylorWilesProjector Q q V) :
        M →ₗ[S] ↥(I.taylorWilesProjector Q q V • (⊤ : Submodule S M))) := by
  -- Every maximal ideal contains the extension of `I`, which lies in the Jacobson radical.
  have hJ := (TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := S)).map_le_jacobson
  have hsimple' (𝔫 : Ideal S) [𝔫.IsMaximal] (x : ι) (hx : x ∈ Q) :
      algebraMap R S ((q x).eval (a x)) ∉ 𝔫 :=
    fun hmem ↦ Ideal.IsMaximal.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ hmem (hsimple x hx))
  -- At a maximal ideal over which every `V x` is a root of `P_x`, the projector is `1` exactly
  -- when every `V x` is congruent to `a x`.
  have key (𝔫 : Ideal S) [𝔫.IsMaximal] (hr : ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔫) :
      (∀ x ∈ Q, aeval (V x) (q x) ∉ 𝔫) ↔ ∀ x ∈ Q, V x - algebraMap R S (a x) ∈ 𝔫 := by
    have hI := hJ.trans (Ring.jacobson_le_of_isMaximal 𝔫)
    rw [← Quotient.mk_taylorWilesProjector_eq_one_iff 𝔫 hI,
      Quotient.mk_taylorWilesProjector_eq_one_iff_of_mem 𝔫 hI a hr (hsimple' 𝔫)]
  refine isLocalizedModule_smulTopRetraction_taylorWilesProjector 𝔪
    ((key 𝔪 fun x hx ↦ ?_).2 h𝔪) fun 𝔫 _ h𝔫 hne ↦ ?_
  · rw [map_mul, map_sub, aeval_X, aeval_C]
    exact Ideal.mul_mem_right _ _ (h𝔪 x hx)
  · by_contra hM
    rw [not_subsingleton_iff_nontrivial] at hM
    exact hne (huniq 𝔫 hM ((key 𝔫 (hroot 𝔫 hM)).1 h𝔫))

end Module

end Ideal
