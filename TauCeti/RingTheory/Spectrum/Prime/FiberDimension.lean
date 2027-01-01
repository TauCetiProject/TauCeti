/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.LocalRing.Localization

/-!
# Fibre dimensions of finite modules

The dimension of the fibre of a finite module is unchanged by extending its residue field.
In particular, the fibre dimension function of a base-changed module is the pullback of the
original dimension function on prime spectra. No flatness of the change of scalars is needed.

The fibre of a product of finite modules has dimension the sum of the dimensions of the fibres.

Over a Jacobson ring the fibre dimensions of a finite module are determined by its closed fibres:
if all closed points specializing a prime `p` have fibre dimension `k`, then so does `p`. This is
how a constant rank condition checked at closed points of a scheme of finite type over a field
propagates to all points.

Over a local ring `R`, the dimension of the closed fibre of a finite module is its minimal number of
generators, by Nakayama's lemma. It follows that base change to an `R`-algebra `S` with `𝔪_R S ≠ S`,
for instance along a local homomorphism, preserves the minimal number of generators
(`TauCeti.Module.spanFinrank_top_tensorProduct_of_map_maximalIdeal_ne_top`). It also follows that
the rank of a submodule `N` of a finite module is at most the rank of its base change to a field, or
to any domain, if the quotient by `N` is flat. The submodule `N` need not be finite or free.

The base-change and Jacobson statements use the fibre-dimension characterization of Fitting
ideals.
-/

public section

open TensorProduct Module

namespace Ideal

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
  (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Extending the residue field does not change the dimension of the fibre of a finite module.
The field `K` may be any `R`-algebra whose structure map has kernel `p`. -/
theorem finrank_tensorProduct_eq_finrank_fiber (K : Type*) [Field K] [Algebra R K]
    (hK : RingHom.ker (algebraMap R K) = p) :
    finrank K (K ⊗[R] M) = finrank p.ResidueField (p.Fiber M) := by
  apply eq_of_forall_lt_iff
  intro n
  rw [← TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank,
    Ideal.map_eq_bot_iff_le_ker, hK, TauCeti.fittingIdeal_le_iff_lt_finrank]

variable {M}

/-- Fibre dimensions commute with arbitrary base change of the ring: the fibre over `q` of
`S ⊗[R] M` has the same dimension as the fibre of `M` at the inverse image of `q`. -/
theorem finrank_fiber_baseChange {S : Type*} [CommRing S] [Algebra R S] (q : Ideal S)
    [q.IsPrime] :
    finrank q.ResidueField (q.Fiber (S ⊗[R] M)) =
      finrank (q.comap (algebraMap R S)).ResidueField
        ((q.comap (algebraMap R S)).Fiber M) := by
  apply eq_of_forall_lt_iff
  intro n
  rw [← TauCeti.fittingIdeal_le_iff_lt_finrank,
    ← TauCeti.fittingIdeal_le_iff_lt_finrank,
    TauCeti.fittingIdeal_baseChange, Ideal.map_le_iff_le_comap]

variable (M)

/-- The fibre of a product of finite modules has dimension the sum of the dimensions of the
fibres. -/
@[simp]
theorem finrank_fiber_prod (N : Type*) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    finrank p.ResidueField (p.Fiber (M × N)) =
      finrank p.ResidueField (p.Fiber M) + finrank p.ResidueField (p.Fiber N) := by
  rw [(TensorProduct.prodRight R p.ResidueField p.ResidueField M N).finrank_eq, finrank_prod]

/-- Over a Jacobson ring, the fibres of a finite module at closed points determine all fibre
dimensions: if every maximal ideal containing the prime `p` has fibre dimension `k`, then the
fibre at `p` has dimension `k` too. -/
theorem finrank_fiber_eq_of_forall_isMaximal [IsJacobsonRing R] {k : ℕ}
    (h : ∀ (m : Ideal R) [m.IsMaximal], p ≤ m → finrank m.ResidueField (m.Fiber M) = k) :
    finrank p.ResidueField (p.Fiber M) = k := by
  obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal ‹p.IsPrime›.ne_top
  apply le_antisymm
  · -- Fibre dimensions can only grow under specialization.
    by_contra! hlt
    have hle := ((TauCeti.fittingIdeal_le_iff_lt_finrank p k).2 hlt).trans hpm
    rw [TauCeti.fittingIdeal_le_iff_lt_finrank, h m hpm] at hle
    exact lt_irrefl k hle
  · -- The prime `p` is the intersection of the maximal ideals containing it.
    cases k with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [Nat.succ_le_iff, ← TauCeti.fittingIdeal_le_iff_lt_finrank,
        ← IsJacobsonRing.out ‹_› ‹p.IsPrime›.isRadical]
      refine le_sInf fun n ⟨hpn, hn⟩ ↦ ?_
      rw [TauCeti.fittingIdeal_le_iff_lt_finrank, h n hpn]
      exact Nat.lt_succ_self j

end Ideal

/-- **Nakayama's lemma.** The minimal number of generators of a finite module over a local ring is
the dimension of its closed fibre. The field `K` may be any extension of the residue field. The ring
`R` is local because it has a local homomorphism to a field. -/
theorem Module.spanFinrank_top_eq_finrank_tensorProduct {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (K : Type*) [Field K] [Algebra R K]
    [IsLocalHom (algebraMap R K)] :
    (⊤ : Submodule R M).spanFinrank = finrank K (K ⊗[R] M) := by
  have : IsLocalRing R := (algebraMap R K).domain_isLocalRing
  have hK : RingHom.ker (algebraMap R K) = IsLocalRing.maximalIdeal R := by
    ext x
    simp [← isUnit_map_iff (algebraMap R K) x]
  rw [Ideal.finrank_tensorProduct_eq_finrank_fiber _ M K hK,
    ← Ideal.finrank_tensorProduct_eq_finrank_fiber _ M (IsLocalRing.ResidueField R)
      IsLocalRing.ker_residue,
    ← (Submodule.topEquiv.baseChange R (IsLocalRing.ResidueField R) (⊤ : Submodule R M)
      M).finrank_eq, finrank_eq_spanFinrank_of_free (R := IsLocalRing.ResidueField R),
    spanFinrank_top_eq_of_residueField (⊤ : Submodule R M) Module.Finite.fg_top]

/-- A finite module `M` over a local ring `R` and its base change to an `R`-algebra `S` with
`𝔪_R S ≠ S` have the same minimal number of generators. The hypothesis holds for every local
homomorphism `R → S` of local rings, flat or not. -/
theorem TauCeti.Module.spanFinrank_top_tensorProduct_of_map_maximalIdeal_ne_top {R : Type*}
    [CommRing R] [IsLocalRing R] (S : Type*) [CommSemiring S] [Algebra R S]
    (h : (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≠ ⊤) (M : Type*) [AddCommMonoid M]
    [Module R M] [Module.Finite R M] :
    (⊤ : Submodule S (S ⊗[R] M)).spanFinrank = (⊤ : Submodule R M).spanFinrank := by
  let : CommRing S := (algebraMap R S).commSemiringToCommRing
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  refine le_antisymm ?_ ?_
  · rw [← Submodule.baseChange_top]
    exact Module.Finite.fg_top.spanFinrank_baseChange_le
  -- Compare the fibres at the residue field of a maximal ideal of `S` containing `𝔪_R S`.
  obtain ⟨n, _, hn⟩ := Ideal.exists_le_maximal _ h
  let : Field (S ⧸ n) := Ideal.Quotient.field n
  have : IsLocalHom (algebraMap R (S ⧸ n)) := ⟨fun r hr ↦ by_contra fun h ↦ hr.ne_zero <|
    Ideal.Quotient.eq_zero_iff_mem.2 <|
      hn (Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal r).2 h))⟩
  rw [Module.spanFinrank_top_eq_finrank_tensorProduct M (S ⧸ n),
    ← (AlgebraTensorModule.cancelBaseChange R S (S ⧸ n) (S ⧸ n) M).finrank_eq,
    Module.finrank_eq_spanFinrank_of_free, ← Submodule.baseChange_top]
  exact Module.Finite.fg_top.spanFinrank_baseChange_le

/-- Let `N` be a submodule of a finite module, with flat quotient. Then the rank of `N` is at most
the rank of its base change to any domain `K`, for example the dimension if `K` is a field. -/
theorem Submodule.finrank_le_finrank_baseChange_of_flat_quotient {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (N : Submodule R M) [Module.Flat R (M ⧸ N)]
    (K : Type*) [CommRing K] [IsDomain K] [Algebra R K] :
    finrank R N ≤ finrank K (N.baseChange K) := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  let F := FractionRing K
  have : (RingHom.ker (algebraMap R F)).IsPrime := RingHom.ker_isPrime _
  let q := RingHom.ker (algebraMap R F)
  let S := Localization.AtPrime q
  have : Module.Flat R S := IsLocalization.flat S q.primeCompl
  obtain ⟨_, _, _⟩ :=
    IsLocalization.AtPrime.exists_algebra_isScalarTower_isLocalHom (S := S) q F rfl
  -- Over the local ring `S` the quotient is free, so that `N` becomes finite.
  have : Module.Free S (S ⊗[R] (M ⧸ N)) := free_of_flat_of_isLocalRing
  have := finitePresentation_of_projective S (S ⊗[R] (M ⧸ N))
  have : Module.Finite S (S ⊗[R] N) := by
    have h := FinitePresentation.fg_ker (N.mkQ.baseChange S)
      (LinearMap.lTensor_surjective S N.mkQ_surjective)
    rw [LinearMap.ker_baseChange, N.ker_mkQ] at h
    have := Module.Finite.iff_fg.mpr h
    exact .equiv (Submodule.toBaseChange.toLinearEquiv S N).symm
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := N) le_rfl
  have hinj : Function.Injective (N.subtype.lTensor K) :=
    LinearMap.lTensor_injective_of_exact_of_flat N.mkQ N.mkQ_surjective _ N.injective_subtype
      (LinearMap.exact_subtype_mkQ N) K
  calc finrank R N ≤ finrank S (S ⊗[R] N) := by
        simpa using (Flat.linearIndependent_one_tmul (S := S) hv).fintype_card_le_finrank
    _ ≤ (⊤ : Submodule S (S ⊗[R] N)).spanFinrank :=
      Cardinal.toNat_le_toNat rank_le_spanRank (spanRank_finite_iff_fg.mpr Finite.fg_top)
    _ = finrank F (F ⊗[S] (S ⊗[R] N)) := spanFinrank_top_eq_finrank_tensorProduct _ F
    _ = finrank F (F ⊗[R] N) := (AlgebraTensorModule.cancelBaseChange R S F F N).finrank_eq
    _ = finrank F (F ⊗[K] (K ⊗[R] N)) :=
      (AlgebraTensorModule.cancelBaseChange R K F F N).symm.finrank_eq
    _ = finrank K (K ⊗[R] N) := (TensorProduct.isBaseChange K (K ⊗[R] N) F).finrank_eq
    _ = finrank K (N.baseChange K) := (N.baseChangeEquivOfInjective hinj).finrank_eq
