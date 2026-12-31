/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.RingTheory.Flat.CompletelyFlat
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.DirectedUnion
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.Algebra.Module.Torsion.Ideal.Power
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.CategoryTheory.Monoidal.Tor.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Complete flatness and power torsion modules

Let `I` be an ideal of a commutative ring `A`. An `A`-module `M` is `I`-completely flat
(`TauCeti.DerivedDeRham.IsCompletelyFlatModule`) when the higher `Tor_n^A(M, A/I)` vanish and
`A/I ⊗_A M` is flat over `A/I`. We prove that this holds exactly when the higher `Tor_n^A(M, N)`
vanish for every `A`-module `N` killed by `I`, and exactly when they vanish for every `I`-power
torsion module `N`, that is, when `M ⊗^L_A N` is discrete for all these `N`. No finiteness is asked
of `I`; an element of `N` is `I`-power torsion when some power of `I` kills it.

For `N` killed by `I`, shift dimensions along free presentations of `N` over `A/I`: the higher `Tor`
of `M` with a free `A/I`-module vanish, and flatness of `A/I ⊗_A M` over `A/I` gives the vanishing
of `Tor_1^A(M, N)`. For `N` killed by a power of `I`, filter `N` by the submodules `I^k N`. An
arbitrary `I`-power torsion module is the increasing union of its submodules killed by the powers of
`I`, and `Tor` commutes with filtered colimits.

## Main results

* `TauCeti.DerivedDeRham.IsCompletelyFlatModule.isZero_Tor_of_isTorsionBySet`: the higher
  `Tor_n^A(N, M)` vanish for `M` completely flat and `N` killed by `I`.
* `TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_isTorsionBySet`: the criterion by modules
  killed by `I`.
* `TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_primaryComponent_eq_top`: the criterion
  by `I`-power torsion modules.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2.
-/

public section

open CategoryTheory Limits TensorProduct MonoidalCategory

universe u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A} {M : ModuleCat.{u} A}

/-- The higher `Tor` of a completely flat module with a free `A/I`-module vanish. -/
private lemma isZero_Tor_succ_finsupp_quotient (h : IsCompletelyFlatModule A I M) (n : ℕ)
    (ι : Type u) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A (ι →₀ (A ⧸ I)))).obj M) := by
  let f := algebraMap A (A ⧸ I)
  let e₁ := ModuleCat.restrictScalarsAlgebraMapIso (R := A) (S := A ⧸ I) (A ⧸ I)
  let e₂ := ModuleCat.restrictScalarsAlgebraMapIso (R := A) (S := A ⧸ I) (ι →₀ (A ⧸ I))
  have h₀ := ((isCompletelyFlatModule_iff.1 h).1 (n + 1) n.succ_pos).of_iso
    (((torSwapIso A (n + 1)).app _).app _)
  exact (ModuleCat.isZero_Tor_restrictScalars_of_projective f (.of (A ⧸ I) (ι →₀ (A ⧸ I))) M (n + 1)
    (h₀.of_iso (((Tor (ModuleCat.{u} A) (n + 1)).mapIso e₁).app M))).of_iso
      (((Tor (ModuleCat.{u} A) (n + 1)).mapIso e₂.symm).app M)

/-- The higher `Tor` of a completely flat module with an `A/I`-module vanish. -/
private lemma isZero_Tor_succ_of_module_quotient (h : IsCompletelyFlatModule A I M) (n : ℕ)
    (N : Type u) [AddCommGroup N] [Module A N] [Module (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N] :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A N)).obj M) := by
  -- A free presentation of an `A/I`-module, viewed as a short exact sequence of `A`-modules.
  have hS (N : Type u) [AddCommGroup N] [Module A N] [Module (A ⧸ I) N]
      [IsScalarTower A (A ⧸ I) N] :
      (ModuleCat.shortComplexOfCompEqZero
        (M := LinearMap.ker (Finsupp.linearCombination (A ⧸ I) (id : N → N)))
        ((LinearMap.ker (Finsupp.linearCombination (A ⧸ I) (id : N → N))).subtype.restrictScalars A)
        ((Finsupp.linearCombination (A ⧸ I) (id : N → N)).restrictScalars A)
        (LinearMap.ext (LinearMap.exact_subtype_ker_map _).apply_apply_eq_zero)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_ker_map _)
      (Submodule.injective_subtype _) (Finsupp.linearCombination_id_surjective _ _)
  induction n generalizing N with
  | zero =>
    have := (isCompletelyFlatModule_iff.1 h).2
    exact (hS N).isZero_Tor_one_X₃ M (isZero_Tor_succ_finsupp_quotient h 0 N)
      ((LinearMap.injective_rTensor_iff_injective_rTensor_restrictScalars M _).1
        (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)))
  | succ n ih =>
    exact (hS N).isZero_Tor_succ_X₃ M (isZero_Tor_succ_finsupp_quotient h (n + 1) N)
      (ih (LinearMap.ker (Finsupp.linearCombination (A ⧸ I) (id : N → N))))

/-- The higher `Tor` of a completely flat module with a module killed by a power of `I` vanish. -/
private lemma isZero_Tor_succ_of_isTorsionBySet_pow (h : IsCompletelyFlatModule A I M) (n k : ℕ)
    (N : Type u) [AddCommGroup N] [Module A N]
    (hN : Module.IsTorsionBySet A N (I ^ k : Ideal A)) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A N)).obj M) := by
  refine hN.induction_pow
    (motive := fun N _ _ ↦ IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (.of A N)).obj M))
    (fun N _ _ hN ↦ ?_) fun N _ _ K h₁ h₃ ↦ K.shortExact_quotientShortComplex.isZero_Tor_X₂ M h₁ h₃
  let := hN.module
  have := hN.isScalarTower (S := A)
  exact isZero_Tor_succ_of_module_quotient h n N

/-- If `M` is `I`-completely flat and `N` is killed by `I`, then `Tor_n^A(N, M) = 0` for every
`n > 0`. Here `N` is the first argument of `Tor`; for `Tor_n^A(M, N)`, see
`TauCeti.DerivedDeRham.isCompletelyFlatModule_iff_forall_isTorsionBySet`. -/
theorem IsCompletelyFlatModule.isZero_Tor_of_isTorsionBySet
    (h : IsCompletelyFlatModule A I M) {N : ModuleCat.{u} A} (hN : Module.IsTorsionBySet A N I)
    {n : ℕ} (hn : 0 < n) : IsZero (((Tor (ModuleCat.{u} A) n).obj N).obj M) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact isZero_Tor_succ_of_isTorsionBySet_pow h n 1 N (by rwa [pow_one])

/-- The higher `Tor` of a completely flat module with an `I`-power torsion module vanish. -/
theorem IsCompletelyFlatModule.isZero_Tor_of_primaryComponent_eq_top
    (h : IsCompletelyFlatModule A I M) {N : ModuleCat.{u} A} (hN : I.primaryComponent N = ⊤)
    {n : ℕ} (hn : 0 < n) : IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine IsZero.of_iso ?_ (((torSwapIso A (n + 1)).app M).app N)
  let K (k : ℕ) : Submodule A N := Submodule.torsionBySet A N (I ^ k : Ideal A)
  have hK : Monotone K := fun i j hij ↦
    Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_pow_right hij)
  have htop : ⨆ k, K k = ⊤ := by simpa only [Ideal.primaryComponent] using hN
  have := isZero_Tor_of_isColimit (ModuleCat.submoduleCoconeIsColimit K hK ⊤ htop) M
      (n := n + 1) fun k ↦ by
    rw [ModuleCat.submoduleFunctor_obj]
    exact isZero_Tor_succ_of_isTorsionBySet_pow h n k (K k)
      (Submodule.torsionBySet_isTorsionBySet _)
  rw [ModuleCat.submoduleCocone_pt] at this
  exact this.of_iso (((Tor (ModuleCat.{u} A) (n + 1)).mapIso
    (Submodule.topEquiv (R := A) (M := N)).symm.toModuleIso).app M)

/-- **Complete flatness by modules killed by `I`.** An `A`-module `M` is `I`-completely flat exactly
when `Tor_n^A(M, N) = 0` for every `n > 0` and every `A`-module `N` killed by `I`. -/
theorem isCompletelyFlatModule_iff_forall_isTorsionBySet :
    IsCompletelyFlatModule A I M ↔ ∀ N : ModuleCat.{u} A, Module.IsTorsionBySet A N I →
      ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  exact ⟨fun h N hN n hn ↦ (h.isZero_Tor_of_isTorsionBySet hN hn).of_iso
      (((torSwapIso A n).app M).app N), fun h ↦ isCompletelyFlatModule_iff.2
    ⟨h _ (I.isTorsionBySet_of_isScalarTower (A ⧸ I)),
      ModuleCat.flat_baseChange_of_forall_isZero_Tor_one M fun J ↦
        (h _ (I.isTorsionBySet_of_isScalarTower ((A ⧸ I) ⧸ J)) 1 one_pos).of_iso
          (((torSwapIso A 1).app _).app M)⟩⟩

/-- **Complete flatness by `I`-power torsion modules.** An `A`-module `M` is `I`-completely flat
exactly when `Tor_n^A(M, N) = 0` for every `n > 0` and every `I`-power torsion `A`-module `N`, that
is, every `N` each of whose elements is killed by a power of `I`. -/
theorem isCompletelyFlatModule_iff_forall_primaryComponent_eq_top :
    IsCompletelyFlatModule A I M ↔ ∀ N : ModuleCat.{u} A, I.primaryComponent N = ⊤ →
      ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj N) := by
  refine ⟨fun h N hN n hn ↦ h.isZero_Tor_of_primaryComponent_eq_top hN hn,
    fun h ↦ isCompletelyFlatModule_iff_forall_isTorsionBySet.2 fun N hN ↦ h N ?_⟩
  refine I.primaryComponent_eq_top_of_le_annihilator (n := 1) ?_
  rw [pow_one]
  exact (Module.isTorsionBySet_iff_subset_annihilator _ _).1 hN

/-- Complete flatness passes to retracts because higher Tor preserves retracts. -/
theorem IsCompletelyFlatModule.of_retract {M N : ModuleCat.{u} A}
    (h : IsCompletelyFlatModule A I M) (r : Retract N M) : IsCompletelyFlatModule A I N := by
  refine isCompletelyFlatModule_iff_forall_isTorsionBySet.2 fun N hN n hn ↦ ?_
  exact (isCompletelyFlatModule_iff_forall_isTorsionBySet.1 h N hN n hn).of_mono
    ((r.map (Tor (ModuleCat.{u} A) n)).app N).i

end TauCeti.DerivedDeRham
